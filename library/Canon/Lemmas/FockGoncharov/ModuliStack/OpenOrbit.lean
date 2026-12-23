/-
The orbits of a family of framed representations.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.LocalMatrices
import Canon.Lemmas.FockGoncharov.ModuliStack.Nullstellensatz
import Canon.Lemmas.FockGoncharov.ModuliStack.OpenImmersion
import Canon.Lemmas.FockGoncharov.ModuliStack.OpenTranslates
import Canon.Lemmas.FockGoncharov.ModuliStack.Smooth
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Orbits of a family of framed representations

Let the members of a family of framed representations over a domain `A` have no automorphisms and
lie in different orbits over fields.  After one element of `A` is made invertible the same holds
over all local rings, and the orbits form an open part of the scheme of framed representations.

## Main statements

* `FockGoncharov.FramedMatrices.isTranslate_iff`: translates of families of matrices are translates
  of framed representations.
* `FockGoncharov.inClosure_of_tendsto`: limits satisfy the equations of the translates.
* `FockGoncharov.exists_open_orbit`: the orbits over all algebras.
-/

open ComplementaryLemmas CategoryTheory Filter Matrix Topology
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

variable {m g n : ℕ}

/-- Translates of families of matrices in terms of automorphisms of the algebra of matrices. -/
theorem isTranslate_iff_conj {L F R : Type*} [CommRing R] {a : GL (Fin m) R}
    {y' y : L ⊕ F → GL (Fin m) R} : IsTranslate a y' y ↔
      (∀ l, MatrixAut.conj a * MatrixAut.conj (y (.inl l)) * (MatrixAut.conj a)⁻¹ =
        MatrixAut.conj (y' (.inl l))) ∧
      ∀ f, MatrixAut.conj a •
        ((MatrixAut.conj (y (.inr f)) : MatrixAut m R) : MatrixAut m R ⧸ MatrixAut.borel m R) =
          (MatrixAut.conj (y' (.inr f)) : MatrixAut m R) := by
  have hloop : ∀ u v : GL (Fin m) R, (∃ c : Rˣ, (u : Matrix (Fin m) (Fin m) R) =
      (c : R) • ((a * v * a⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R)) ↔
        MatrixAut.conj a * MatrixAut.conj v * (MatrixAut.conj a)⁻¹ = MatrixAut.conj u := by
    intro u v
    rw [← map_mul, ← map_inv, ← map_mul, MatrixAut.conj_eq_conj_iff, ProjGenLinGroup.mk_eq_mk_iff]
    refine exists_congr fun c => ?_
    have h : ((a * v * a⁻¹ * .scalar (Fin m) c : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) =
        (c : R) • ((a * v * a⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) := by
      ext i j
      simp [mul_comm]
    rw [← h, Units.ext_iff, eq_comm]
  have hflag : ∀ u v : GL (Fin m) R, (((a * v)⁻¹ * u : GL (Fin m) R) :
      Matrix (Fin m) (Fin m) R).IsUpperTriangular ↔
        MatrixAut.conj a •
          ((MatrixAut.conj v : MatrixAut m R) : MatrixAut m R ⧸ MatrixAut.borel m R) =
            (MatrixAut.conj u : MatrixAut m R) := fun u v => by
    rw [← MatrixAut.conj_mem_borel_iff, map_mul, map_inv, map_mul]
    exact QuotientGroup.eq.symm
  exact ⟨fun h => ⟨fun l => (hloop _ _).1 (h.loop l), fun f => (hflag _ _).1 (h.flag f)⟩,
    fun h => ⟨fun l => (hloop _ _).2 (h.1 l), fun f => (hflag _ _).2 (h.2 f)⟩⟩

namespace FramedMatrices

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The matrices of the loops and flags. -/
def family (y : FramedMatrices m g n R) : (Fin g ⊕ Fin g ⊕ Fin n) ⊕ Fin n → GL (Fin m) R
  | .inl (.inl i) => y.a i
  | .inl (.inr (.inl i)) => y.b i
  | .inl (.inr (.inr k)) => y.h k * y.t k * (y.h k)⁻¹
  | .inr k => y.h k

theorem family_map (f : R →+* S) (y : FramedMatrices m g n R) (q) :
    (y.map f).family q = GeneralLinearGroup.map f (y.family q) := by
  rcases q with (i | i | k) | k
  · rfl
  · rfl
  · simp only [family, map_mul, map_inv]
    rfl
  · rfl

/-- **Translates of matrices and of framed representations.** -/
theorem isTranslate_iff {a : GL (Fin m) R} {y' y : FramedMatrices m g n R} :
    IsTranslate a y'.family y.family ↔
      MatrixAut.conj a • y.representation = y'.representation := by
  rw [isTranslate_iff_conj]
  constructor
  · intro h
    exact FramedRepresentation.ext (funext fun i => h.1 (.inl i))
      (funext fun i => h.1 (.inr (.inl i))) (funext fun k => h.1 (.inr (.inr k))) (funext h.2)
  · intro h
    refine ⟨?_, congrFun (congrArg FramedRepresentation.flag h)⟩
    rintro (i | i | k)
    · exact congrFun (congrArg FramedRepresentation.α h) i
    · exact congrFun (congrArg FramedRepresentation.β h) i
    · exact congrFun (congrArg FramedRepresentation.γ h) k

/-- Invertible matrices whose conjugations and flags form a framed representation are the family of
matrices of a framed representation. -/
theorem exists_family_eq {y : (Fin g ⊕ Fin g ⊕ Fin n) ⊕ Fin n → GL (Fin m) R}
    {r : FramedRepresentation (MatrixAut m R) (MatrixAut.borel m R) g n
      (some : Fin n → Option (Fin n))}
    (hα : ∀ i, r.α i = MatrixAut.conj (y (.inl (.inl i))))
    (hβ : ∀ i, r.β i = MatrixAut.conj (y (.inl (.inr (.inl i)))))
    (hγ : ∀ k, r.γ k = MatrixAut.conj (y (.inl (.inr (.inr k)))))
    (hflag : ∀ k, r.flag k = (MatrixAut.conj (y (.inr k)) : MatrixAut m R)) :
    ∃ x : FramedMatrices m g n R, x.family = y ∧ x.representation = r := by
  obtain ⟨x, hx, ha, hb, hh, hc⟩ := exists_representation_eq_of_conj r hα hβ hγ hflag
  refine ⟨x, funext ?_, hx⟩
  rintro ((i | i | k) | k)
  exacts [congrFun ha i, congrFun hb i, hc k, congrFun hh k]

/-- A translate of the matrices of a framed representation consists of matrices of one. -/
theorem exists_family_eq_of_isTranslate {a : GL (Fin m) R}
    {y : (Fin g ⊕ Fin g ⊕ Fin n) ⊕ Fin n → GL (Fin m) R} {x : FramedMatrices m g n R}
    (h : IsTranslate a y x.family) : ∃ x' : FramedMatrices m g n R, x'.family = y :=
  let h := isTranslate_iff_conj.1 h
  let ⟨x', hx', _⟩ := exists_family_eq (r := MatrixAut.conj a • x.representation)
    (fun i => h.1 (.inl i)) (fun i => h.1 (.inr (.inl i))) (fun k => h.1 (.inr (.inr k))) h.2
  ⟨x', hx'⟩

end FramedMatrices

/-- The base change of a framed representation given by matrices. -/
theorem FramedMatrices.framedReps_map_representation {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S)
    (y : FramedMatrices m g n R) :
    (framedReps m g n).map f y.representation = (y.map f.hom.toRingHom).representation :=
  FramedRepresentation.ext (funext fun i => MatrixAut.map_conj _ _)
    (funext fun i => MatrixAut.map_conj _ _)
    (funext fun k => (MatrixAut.map_conj _ _).trans (congrArg MatrixAut.conj (by
      rw [map_mul, map_mul, map_inv]
      rfl)))
    (funext fun k => congrArg (fun e : MatrixAut m S => (e : MatrixAut m S ⧸ MatrixAut.borel m S))
      (MatrixAut.map_conj f.hom.toRingHom (y.h k)))

/-- Matrices of a framed representation that no automorphism but `1` fixes have no automorphisms. -/
theorem FramedMatrices.isRigid_of_forall {K : Type} [Field K] {y : FramedMatrices m g n K}
    (h : ∀ b : MatrixAut m K, b • y.representation = y.representation → b = 1) : y.IsRigid := by
  intro x ha hb hc hh
  have key : ∀ u : GL (Fin m) K, Commute x u →
      MatrixAut.conj x * MatrixAut.conj u * (MatrixAut.conj x)⁻¹ = MatrixAut.conj u := by
    intro u hu
    rw [← map_mul, hu.eq, map_mul, mul_inv_cancel_right]
  have h1 := h (MatrixAut.conj x) (FramedRepresentation.ext (funext fun i => key _ (ha i))
    (funext fun i => key _ (hb i)) (funext fun k => key _ (hc k)) (funext fun k => ?_))
  · rw [← map_one MatrixAut.conj, MatrixAut.conj_eq_conj_iff, eq_comm,
      ProjGenLinGroup.mk_eq_mk_iff] at h1
    obtain ⟨c, hc⟩ := h1
    refine ⟨c, ?_⟩
    rw [← hc, one_mul]
    ext i j
    simp [Matrix.one_apply, diagonal_apply]
  · refine QuotientGroup.eq.2 ?_
    have h2 := (MatrixAut.borel m K).inv_mem (MatrixAut.conj_mem_borel_iff.2 (hh k))
    rw [map_mul, map_mul, map_inv] at h2
    convert h2 using 1
    simp only [smul_eq_mul]
    group

theorem FramedMatrices.map_map' {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (f' : S →+* T) (y : FramedMatrices m g n R) :
    (y.map f).map f' = y.map (f'.comp f) :=
  rfl

variable {A : Type} [CommRing A] {s : FramedMatrices m g n A}

/-- If all complex families of matrices of framed representations are limits of translates of
members of `s`, then over all fields they satisfy the equations of these translates. -/
theorem inClosure_of_tendsto (h : ∀ y : FramedMatrices m g n ℂ, ∃ z : ℕ → FramedMatrices m g n ℂ,
      (∀ q, Tendsto (fun k => ((z k).family q : Matrix (Fin m) (Fin m) ℂ)) atTop
        (𝓝 (y.family q))) ∧
      ∀ k, ∃ (v : A →+* ℂ) (b : MatrixAut m ℂ), b • (s.map v).representation = (z k).representation)
    (K : Type) [Field K] [CharZero K] (y : FramedMatrices m g n K) :
    InClosure s.family y.family := by
  intro P hP
  obtain ⟨κ, rfl⟩ := FramedMatrices.exists_map_universal_eq y
  have hmap : ∀ (K' : Type) [Field K'] [CharZero K'] (f : FramedMatrices.Ring m g n →+* K'),
      valueAt ((FramedMatrices.universal m g n).map f).family P =
        f (valueAt (FramedMatrices.universal m g n).family P) := fun K' _ _ f => by
    rw [map_entryEval, funext (FramedMatrices.family_map f (FramedMatrices.universal m g n))]
    rfl
  refine (hmap K κ.toRingHom).trans (by_contra fun h0 => ?_)
  obtain ⟨f, hf⟩ := exists_algHom_complex_ne_zero fun h => h0 (h.map κ).eq_zero
  obtain ⟨z, hz, hs⟩ := h ((FramedMatrices.universal m g n).map f.toRingHom)
  refine hf (((hmap ℂ f.toRingHom).symm.trans (tendsto_nhds_unique
    (f := fun k => valueAt (z k).family P) (l := atTop) ?_ (tendsto_const_nhds.congr fun k => ?_))))
  · have : Continuous fun x : (((Fin g ⊕ Fin g ⊕ Fin n) ⊕ Fin n) × Fin m × Fin m) → ℂ =>
        MvPolynomial.aeval x P :=
      (MvPolynomial.continuous_eval (P.map (algebraMap ℚ ℂ))).congr fun x =>
        MvPolynomial.eval_map _ _ _
    exact (this.tendsto _).comp (tendsto_pi_nhds.2 fun q =>
      ((continuous_apply_apply q.2.1 q.2.2).tendsto _).comp (hz q.1))
  · obtain ⟨v, b, hb⟩ := hs k
    obtain ⟨a, rfl⟩ := MatrixAut.conj_surjective b
    refine (hP ℂ v a _ ?_).symm
    have := FramedMatrices.isTranslate_iff.2 hb
    rwa [funext (FramedMatrices.family_map _ _)] at this

variable [NeZero m] [NeZero n] [IsDomain A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]

/-- **The orbits of a family of framed representations.**  Let the members of the family `s` over a
domain have no automorphisms, lie in different orbits over fields and have dense orbits.  Then where
one element `δ` of the domain is invertible

* over local rings they have no automorphisms and lie in different orbits;
* a framed representation over any `ℚ`-algebra that lies in the orbit of a member at one point does
  so near this point. -/
theorem exists_open_orbit
    (hinj : ∀ (K : Type) [Field K] (v v' : A →+* K) (b : MatrixAut m K),
      b • (s.map v).representation = (s.map v').representation → v' = v ∧ b = 1)
    (hdense : ∀ (K : Type) [Field K] [CharZero K] (y : FramedMatrices m g n K),
      InClosure s.family y.family) :
    ∃ δ : A, δ ≠ 0 ∧
      (∀ (R : Type) [CommRing R] [Algebra ℚ R] [IsLocalRing R] (v v' : A →+* R) (b : MatrixAut m R),
        IsUnit (v' δ) → b • (s.map v).representation = (s.map v').representation → v' = v ∧ b = 1) ∧
      ∀ (R : CommAlgCat.{0} ℚ) (r : (framedReps m g n).obj R) (K : Type) [Field K] [Algebra ℚ K]
        (f : R ⟶ .of ℚ K) (v : A →+* K) (b : MatrixAut m K), v δ ≠ 0 →
        b • (s.map v).representation = (framedReps m g n).map f r →
          ∃ h : R, f.hom h ≠ 0 ∧
            ∃ (v' : A →+* Localization.Away h) (b' : MatrixAut m (Localization.Away h)),
              IsUnit (v' δ) ∧ b' • (s.map v').representation =
                (framedReps m g n).map (toAway h) r := by
  have hs : TranslatesInjective s.family := fun K _ v v' a h => by
    simp only [← FramedMatrices.family_map] at h
    obtain ⟨hv, h1⟩ := hinj K v v' _ (FramedMatrices.isTranslate_iff.1 h)
    rw [← map_one MatrixAut.conj, MatrixAut.conj_eq_conj_iff, eq_comm,
      ProjGenLinGroup.mk_eq_mk_iff] at h1
    obtain ⟨c, hc⟩ := h1
    refine ⟨hv, c, ?_⟩
    rw [← hc, one_mul]
    ext i j
    simp [Matrix.one_apply, diagonal_apply]
  obtain ⟨δ, hδ, h1, h2⟩ := hs.exists_ne_zero
  refine ⟨δ, hδ, fun R _ _ _ v v' b hv hb => ?_, fun R r K _ _ f v b hv hb => ?_⟩
  · obtain ⟨a, rfl⟩ := MatrixAut.conj_surjective b
    have h := FramedMatrices.isTranslate_iff.2 hb
    simp only [funext (FramedMatrices.family_map _ _)] at h
    obtain ⟨hv', c, hc⟩ := h1 R v v' a hv h
    refine ⟨hv', AlgEquiv.ext fun x => ?_⟩
    have hx : (a : Matrix (Fin m) (Fin m) R) * x = x * a := by
      rw [hc, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    rw [MatrixAut.conj_apply, hx, mul_assoc, Units.mul_inv, mul_one, AlgEquiv.one_apply]
  · have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    -- matrices near the point
    obtain ⟨h₁, hh₁, y, hy⟩ := FramedMatrices.exists_representation_away r
      ⟨RingHom.ker f.hom, RingHom.ker_isPrime f.hom⟩
    let f₁ : CommAlgCat.of ℚ (Localization.Away h₁) ⟶ .of ℚ K := awayLift f (IsUnit.mk0 _ hh₁)
    have hf₁ : toAway h₁ ≫ f₁ = f := toAway_awayLift _ _
    obtain ⟨κ, hκ⟩ := FramedMatrices.exists_map_universal_eq y
    have hyK : (y.map f₁.hom.toRingHom).representation = b • (s.map v).representation := by
      rw [hb, ← hf₁, Functor.map_comp_apply]
      exact (FramedMatrices.framedReps_map_representation f₁ y).symm.trans
        (congrArg ((framedReps m g n).map f₁) hy)
    have hrigid : (y.map f₁.hom.toRingHom).IsRigid := by
      refine FramedMatrices.isRigid_of_forall fun x hx => ?_
      rw [hyK, smul_smul, ← inv_smul_eq_iff, smul_smul] at hx
      have := (hinj K v v _ hx).2
      rw [inv_mul_eq_one] at this
      exact mul_eq_right.1 this.symm
    -- the universal matrices near the point
    obtain ⟨d, hd, _⟩ := FramedMatrices.exists_isReduced 0 (f₁.hom.comp κ).toRingHom (by
      rwa [← hκ] at hrigid)
    let z := (FramedMatrices.universal m g n).map (algebraMap _ (Localization.Away d))
    let fz : Localization.Away d →+* K :=
      IsLocalization.Away.lift d (g := (f₁.hom.comp κ).toRingHom) (IsUnit.mk0 _ hd)
    have hz : z.map fz = y.map f₁.hom.toRingHom := by
      rw [FramedMatrices.map_map', IsLocalization.Away.lift_comp, ← hκ]
      rfl
    obtain ⟨a, rfl⟩ := MatrixAut.conj_surjective b
    obtain ⟨x, hx, hS⟩ := h2 (Localization.Away d) z.family (fun K' _ _ f' a' y' hy' => by
      rw [← funext (FramedMatrices.family_map _ _)] at hy'
      obtain ⟨y'', rfl⟩ := FramedMatrices.exists_family_eq_of_isTranslate hy'
      exact hdense K' y'') K fz v a hv (by
        rw [← funext (FramedMatrices.family_map _ _), ← funext (FramedMatrices.family_map _ _), hz]
        exact FramedMatrices.isTranslate_iff.2 hyK.symm)
    -- an element of `R` that is invertible only where these matrices are defined and translates
    obtain ⟨N, x₀, hx₀⟩ := IsLocalization.Away.surj d x
    obtain ⟨M, w₀, hw₀⟩ := IsLocalization.Away.surj h₁ (κ (d * x₀))
    have hf₁' : ∀ x : R, f₁.hom (algebraMap R _ x) = f.hom x := fun x =>
      congrArg (fun φ => φ.hom x) hf₁
    have hx₀' : f₁.hom (κ x₀) ≠ 0 := by
      have := congrArg fz hx₀
      rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
      exact this ▸ mul_ne_zero hx (pow_ne_zero _ hd)
    have hw₀' : f.hom w₀ ≠ 0 := by
      have := congrArg f₁.hom hw₀
      rw [map_mul, map_pow, map_mul, map_mul, hf₁', hf₁'] at this
      exact this ▸ mul_ne_zero (mul_ne_zero hd hx₀') (pow_ne_zero _ hh₁)
    obtain ⟨h, hh⟩ : ∃ h : R, h = h₁ * w₀ := ⟨_, rfl⟩
    let k₁ : CommAlgCat.of ℚ (Localization.Away h₁) ⟶ .of ℚ (Localization.Away h) :=
      awayLift (toAway h) (IsLocalization.Away.isUnit_of_dvd h ⟨w₀, hh⟩)
    have hk₁ : toAway h₁ ≫ k₁ = toAway h := toAway_awayLift _ _
    have hu : IsUnit (k₁.hom (κ d)) ∧ IsUnit (k₁.hom (κ x₀)) := by
      rw [← IsUnit.mul_iff, ← map_mul, ← map_mul]
      refine isUnit_of_mul_isUnit_left (y := k₁.hom (algebraMap R _ h₁ ^ M)) ?_
      rw [← map_mul, hw₀]
      exact (congrArg (fun φ => IsUnit (φ.hom w₀)) hk₁).mpr
        (IsLocalization.Away.isUnit_of_dvd h ⟨h₁, hh.trans (mul_comm _ _)⟩)
    obtain ⟨k, hk₀⟩ : ∃ k : Localization.Away d →+* Localization.Away h,
        ∀ x, k (algebraMap _ _ x) = k₁.hom (κ x) :=
      ⟨IsLocalization.Away.lift d (g := (k₁.hom.comp κ).toRingHom) hu.1,
        IsLocalization.Away.lift_eq d hu.1⟩
    have hk : z.map k = y.map k₁.hom.toRingHom := by
      rw [FramedMatrices.map_map', ← hκ, FramedMatrices.map_map']
      exact congrArg (FramedMatrices.universal m g n).map (RingHom.ext hk₀)
    obtain ⟨v', a', hv', ha'⟩ := hS _ k (by
      refine isUnit_of_mul_isUnit_left (y := k (algebraMap _ _ d ^ N)) ?_
      rw [← map_mul, hx₀, hk₀]
      exact hu.2)
    refine ⟨h, by rw [hh, map_mul]; exact mul_ne_zero hh₁ hw₀', v', MatrixAut.conj a', hv', ?_⟩
    rw [← funext (FramedMatrices.family_map _ _), ← funext (FramedMatrices.family_map _ _),
      hk] at ha'
    rw [FramedMatrices.isTranslate_iff.1 ha', ← hk₁, Functor.map_comp_apply]
    exact (FramedMatrices.framedReps_map_representation k₁ y).symm.trans
      (congrArg ((framedReps m g n).map k₁) hy)

end FockGoncharov
