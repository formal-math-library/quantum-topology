/-
Translates of a family of matrices over all algebras over the rationals.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.InverseMap
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Translates of a family over all algebras

Let `s` be a family of matrices over a domain `A` of finite type over `ℚ` whose translates are all
different over fields.  After one element `δ` of `A` is made invertible the translates are different
over all local rings, and a family `z` of matrices over a reduced ring that is a translate of a
member of `s` at one point is one near this point.

## Main definitions and statements

* `FockGoncharov.InClosure s y`: the matrices `y` satisfy the equations of the translates of `s`.
* `FockGoncharov.TranslatesInjective.exists_ne_zero`: the translates of a family over all algebras.
-/

open Matrix MvPolynomial
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

/-- A nonzero polynomial over a field of characteristic zero is not zero at some rational point. -/
theorem exists_rat_eval_ne_zero {K W : Type*} [Field K] [CharZero K] {p : MvPolynomial W K}
    (hp : p ≠ 0) : ∃ x : W → ℚ, eval (fun w => (x w : K)) p ≠ 0 := by
  by_contra! h
  refine hp (funext_set (fun _ => Set.range fun q : ℚ => (q : K))
    (fun _ => Set.infinite_range_of_injective Rat.cast_injective) fun x hx => ?_)
  choose y hy using fun w => hx w trivial
  rw [map_zero, ← h y]
  congr 2
  exact funext fun w => (hy w).symm

/-- If a homomorphism is, after one element of its range is made invertible, an isomorphism onto its
range, then homomorphisms that kill its kernel extend where this element is invertible. -/
theorem exists_ringHom_of_bijective {S B R : Type*} [CommRing S] [CommRing B] [CommRing R]
    [Algebra ℚ S] [Algebra ℚ B] (f : S →ₐ[ℚ] B) {P₀ : S} (hc : Function.Bijective
      (Localization.awayMap (algebraMap f.range B) ⟨f P₀, P₀, rfl⟩)) (g : S →+* R)
    (hg : IsUnit (g P₀)) (h : ∀ P, f P = 0 → g P = 0) : ∃ Φ : B →+* R, ∀ P, Φ (f P) = g P := by
  obtain ⟨φ, hφ⟩ : ∃ φ : f.range →+* R, ∀ P, φ ⟨f P, P, rfl⟩ = g P :=
    ⟨f.rangeRestrict.toRingHom.liftOfSurjective f.rangeRestrict_surjective
      ⟨g, fun P hP => h P (congrArg Subtype.val hP)⟩,
      RingHom.liftOfSurjective_comp_apply _ _ _⟩
  let c : f.range := ⟨f P₀, P₀, rfl⟩
  let e := RingEquiv.ofBijective (Localization.awayMap (algebraMap f.range B) c) hc
  have hcu : IsUnit (φ c) := by rwa [hφ]
  refine ⟨(IsLocalization.Away.lift (S := Localization.Away c) c hcu).comp
    (e.symm.toRingHom.comp (algebraMap B _)), fun P => ?_⟩
  have h1 : e.symm (algebraMap B _ (f P)) = algebraMap f.range _ ⟨f P, P, rfl⟩ :=
    (RingEquiv.symm_apply_eq e).2 (by
      show _ = Localization.awayMap (algebraMap f.range B) c _
      rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
      rfl)
  show IsLocalization.Away.lift (S := Localization.Away c) c hcu (e.symm (algebraMap B _ (f P))) = _
  rw [h1, IsLocalization.Away.lift_eq, hφ]

variable {m : ℕ} [NeZero m]

open TranslateVar TranslateRing

section

variable {L F A : Type} [Fintype L] [Fintype F] {f₀ : F} [CommRing A] [IsDomain A]

/-- Where one element of `A` does not vanish, a nonzero function on the translates does not vanish
at some rational parameters. -/
theorem exists_rat_param {c : TranslateRing m L f₀ A} (hc : c ≠ 0) : ∃ δ : A, δ ≠ 0 ∧
    ∀ (K : Type) [Field K] [CharZero K] (v : A →+* K), v δ ≠ 0 →
      ∃ (θ : TranslateVar m L f₀ → ℚ) (h : IsUnit (discr fun w => (θ w : K))),
        TranslateRing.eval v h c ≠ 0 := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (genericDiscr m L f₀ A) c
  have hinj : Function.Injective (algebraMap (MvPolynomial (TranslateVar m L f₀) A)
      (TranslateRing m L f₀ A)) := IsLocalization.injective _
        (powers_le_nonZeroDivisors_of_noZeroDivisors (genericDiscr_ne_zero f₀ A))
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp
    exact hc ((IsUnit.mul_left_eq_zero
      ((IsLocalization.Away.algebraMap_isUnit (genericDiscr m L f₀ A)).pow n)).1 hp)
  obtain ⟨e, he⟩ := ne_zero_iff.1 hp0
  refine ⟨p.coeff e, he, fun K _ _ v hv => ?_⟩
  have h1 : p.map v ≠ 0 := ne_zero_iff.2 ⟨e, by rwa [coeff_map]⟩
  obtain ⟨θ, hθ⟩ := exists_rat_eval_ne_zero (mul_ne_zero h1 (genericDiscr_ne_zero f₀ K))
  rw [map_mul] at hθ
  have hd : IsUnit (discr fun w => (θ w : K)) := by
    have := eval₂_genericDiscr f₀ K (RingHom.id K) fun w => (θ w : K)
    exact this ▸ (right_ne_zero_of_mul hθ).isUnit
  refine ⟨θ, hd, fun h0 => left_ne_zero_of_mul hθ ?_⟩
  have := congrArg (TranslateRing.eval v hd) hp
  rw [map_mul, h0, zero_mul, TranslateRing.eval, IsLocalization.Away.lift_eq] at this
  rw [eval_map]
  exact this.symm

end

variable {L F A : Type} [Fintype L] [Fintype F] {f₀ : F} [CommRing A] [Algebra ℚ A]
  {s : L ⊕ F → GL (Fin m) A} {R : Type} [CommRing R] [Algebra ℚ R]

/-- The value of a polynomial at the entries of matrices. -/
def entryEval (y : L ⊕ F → Matrix (Fin m) (Fin m) R) :
    MvPolynomial ((L ⊕ F) × Fin m × Fin m) ℚ →ₐ[ℚ] R :=
  aeval fun q => y q.1 q.2.1 q.2.2

/-- The value of a polynomial at the entries of invertible matrices. -/
abbrev valueAt (z : L ⊕ F → GL (Fin m) R) : MvPolynomial ((L ⊕ F) × Fin m × Fin m) ℚ →ₐ[ℚ] R :=
  entryEval fun q => (z q : Matrix (Fin m) (Fin m) R)

omit [NeZero m] [Fintype L] [Fintype F] in
theorem map_entryEval {S : Type} [CommRing S] [Algebra ℚ S] (g : R →+* S)
    (y : L ⊕ F → Matrix (Fin m) (Fin m) R) (P : MvPolynomial ((L ⊕ F) × Fin m × Fin m) ℚ) :
    g (entryEval y P) = entryEval (fun q => (y q).map g) P :=
  DFunLike.congr_fun (comp_aeval (fun q : (L ⊕ F) × Fin m × Fin m => y q.1 q.2.1 q.2.2)
    g.toRatAlgHom) P

theorem eval_entries (v : A →+* R) {θ : TranslateVar m L f₀ → R} (h : IsUnit (discr θ))
    (P : MvPolynomial ((L ⊕ F) × Fin m × Fin m) ℚ) : TranslateRing.eval v h (entries f₀ s P) =
      entryEval (translate θ fun q => GeneralLinearGroup.map v (s q)) P := by
  refine (map_entryEval _ (generic s) P).trans ?_
  congr 2
  funext q
  rw [map_generic]
  simp only [eval_param]
  congr 1
  funext q
  congr 3
  exact RingHom.ext (eval_algebraMap v h)

omit [CommRing A] [Algebra ℚ A] in
/-- Rational parameters give translates over all algebras when they do so over one field. -/
theorem isUnit_discr_algebraMap {K : Type} [Field K] [CharZero K] {θ : TranslateVar m L f₀ → ℚ}
    (h : IsUnit (discr fun w => (θ w : K))) : IsUnit (discr fun w => algebraMap ℚ R (θ w)) := by
  rw [← map_discr]
  refine IsUnit.map _ (IsUnit.mk0 _ fun h0 => h.ne_zero ?_)
  have h1 := map_discr (algebraMap ℚ K) θ
  rw [h0, map_zero] at h1
  exact h1.symm

omit [Algebra ℚ A] [Algebra ℚ R] in
theorem map_eval {S : Type} [CommRing S] (g : R →+* S) (v : A →+* R)
    {θ : TranslateVar m L f₀ → R} (h : IsUnit (discr θ)) (h' : IsUnit (discr fun w => g (θ w)))
    (b : TranslateRing m L f₀ A) :
    g (TranslateRing.eval v h b) = TranslateRing.eval (g.comp v) h' b :=
  DFunLike.congr_fun (hom_ext (g := g.comp (TranslateRing.eval v h)) (RingHom.ext fun a => by simp)
    fun w => by simp) b

omit [Algebra ℚ R] in
/-- Homomorphisms that agree on the entries of the generic translate agree where the inverse is
defined. -/
theorem eq_of_entries_eq {c : (entries f₀ s).range} (hc : Function.Surjective
      (Localization.awayMap (algebraMap (entries f₀ s).range (TranslateRing m L f₀ A)) c))
    {g g' : TranslateRing m L f₀ A →+* R} (hg : IsUnit (g c))
    (h : ∀ P, g (entries f₀ s P) = g' (entries f₀ s P)) : g = g' := by
  have h' : ∀ e : (entries f₀ s).range, g e = g' e := fun ⟨_, P, hP⟩ => by
    subst hP
    exact h P
  refine RingHom.ext fun b => ?_
  obtain ⟨e, n, he⟩ := Localization.awayMap_surjective_iff.1 hc b
  refine (hg.pow n).mul_left_cancel ?_
  have h1 := congrArg g he
  have h2 := congrArg g' he
  rw [map_mul, map_pow] at h1 h2
  exact h1.symm.trans ((h' e).trans (h2.trans (by
    rw [show g' (algebraMap (entries f₀ s).range _ c) = g c from (h' c).symm])))

/-- **Injectivity where the inverse is defined.** -/
theorem eq_of_isTranslate {c : (entries f₀ s).range} (hc : Function.Surjective
      (Localization.awayMap (algebraMap (entries f₀ s).range (TranslateRing m L f₀ A)) c))
    {v v' : A →+* R} {a : GL (Fin m) R} {θ : TranslateVar m L f₀ → R}
    (hθ : IsUnit (discr θ)) (hv : IsUnit (TranslateRing.eval v' hθ c))
    (h : IsTranslate a (fun q => GeneralLinearGroup.map v' (s q))
        (fun q => GeneralLinearGroup.map v (s q))) : v' = v ∧
          ∃ c : R, (a : Matrix (Fin m) (Fin m) R) = c • (1 : Matrix (Fin m) (Fin m) R) := by
  obtain ⟨b, z, hb, hz, hbz⟩ := exists_isTranslate hθ fun q => GeneralLinearGroup.map v' (s q)
  obtain ⟨θ', u, hu, hθ', hz'⟩ := (hbz.trans h).exists_translate_eq f₀
  have e := eq_of_entries_eq hc hv (g' := TranslateRing.eval v hθ') fun P => by
    rw [eval_entries, eval_entries]
    congr 2
    funext q
    exact (hz q).symm.trans (hz' q).symm
  have e' : θ = θ' := funext fun w => by
    rw [← eval_param v' hθ w, e, eval_param]
  refine ⟨RingHom.ext fun x => by rw [← eval_algebraMap v' hθ x, e, eval_algebraMap], ↑u⁻¹, ?_⟩
  rw [← e', ← hb, Units.val_mul, ← Matrix.mul_smul] at hu
  have := b.isUnit.mul_left_cancel ((mul_one (b : Matrix (Fin m) (Fin m) R)).trans hu)
  rw [this, smul_smul, Units.inv_mul, one_smul]

/-- **Where the inverse is defined families are translates.**  A family of matrices that satisfies
the equations of the generic translate is a translate of a member of `s`. -/
theorem exists_isTranslate_of_isUnit {P₀ : MvPolynomial ((L ⊕ F) × Fin m × Fin m) ℚ}
    (hc : Function.Bijective (Localization.awayMap
      (algebraMap (entries f₀ s).range (TranslateRing m L f₀ A)) ⟨entries f₀ s P₀, P₀, rfl⟩))
    {z : L ⊕ F → GL (Fin m) R} (hz : IsUnit (valueAt z P₀))
    (h : ∀ P, entries f₀ s P = 0 → valueAt z P = 0) :
    ∃ (v : A →+* R) (a : GL (Fin m) R), IsTranslate a z (fun q => GeneralLinearGroup.map v (s q)) ∧
      ∀ P Q x, entries f₀ s P = entries f₀ s Q * algebraMap A _ x →
        valueAt z P = valueAt z Q * v x := by
  obtain ⟨Φ, hΦ⟩ := exists_ringHom_of_bijective (entries f₀ s) hc (valueAt z).toRingHom hz h
  replace hΦ : ∀ P, Φ (entries f₀ s P) = valueAt z P := hΦ
  have hd : IsUnit (discr fun w => Φ (param (m := m) (L := L) (f₀ := f₀) (A := A) w)) := by
    rw [← map_discr]
    exact isUnit_discr_param.map Φ
  obtain ⟨a, y, -, hy, hay⟩ := exists_isTranslate hd fun q =>
    GeneralLinearGroup.map (Φ.comp (algebraMap A _)) (s q)
  refine ⟨Φ.comp (algebraMap A _), a, ?_, fun P Q x hx => ?_⟩
  · obtain rfl : y = z := funext fun q => Units.ext (by
      rw [hy, ← map_generic]
      ext i j
      have := hΦ (X (q, i, j))
      simpa [entries, entryEval] using this)
    exact hay
  · rw [← hΦ, ← hΦ, hx, map_mul]
    rfl

/-- The family `y` of matrices over a field satisfies the equations over `ℚ` that hold for all
translates of members of `s`. -/
def InClosure (s : L ⊕ F → GL (Fin m) A) {K : Type} [Field K] [CharZero K]
    (y : L ⊕ F → GL (Fin m) K) : Prop :=
  ∀ P, (∀ (K' : Type) [Field K'] [CharZero K'] (v : A →+* K') (a : GL (Fin m) K')
    (y' : L ⊕ F → GL (Fin m) K'), IsTranslate a y' (fun q => GeneralLinearGroup.map v (s q)) →
      valueAt y' P = 0) → valueAt y P = 0

theorem InClosure.valueAt_eq_zero {K : Type} [Field K] [CharZero K] {y : L ⊕ F → GL (Fin m) K}
    (h : InClosure s y) {P : MvPolynomial ((L ⊕ F) × Fin m × Fin m) ℚ} (hP : entries f₀ s P = 0) :
    valueAt y P = 0 :=
  h P fun K' _ _ v a y' hy' => by
    obtain ⟨θ, -, -, hθ, e⟩ := hy'.exists_translate_eq f₀
    have := eval_entries (s := s) v hθ P
    rw [hP, map_zero, funext e] at this
    exact this.symm

/-- **Translates near a point.** -/
theorem TranslatesInjective.exists_forall_isTranslate (hs : TranslatesInjective s)
    {P₀ : MvPolynomial ((L ⊕ F) × Fin m × Fin m) ℚ}
    (hc : Function.Bijective (Localization.awayMap
      (algebraMap (entries f₀ s).range (TranslateRing m L f₀ A)) ⟨entries f₀ s P₀, P₀, rfl⟩))
    {δ : A} (hδ : ∀ (K : Type) [Field K] [CharZero K] (v : A →+* K), v δ ≠ 0 →
      ∃ (θ : TranslateVar m L f₀ → ℚ) (h : IsUnit (discr fun w => (θ w : K))),
        TranslateRing.eval v h (entries f₀ s P₀) ≠ 0)
    [IsReduced R] {z : L ⊕ F → GL (Fin m) R}
    (hz : ∀ (K : Type) [Field K] [CharZero K] (g : R →+* K) (a : GL (Fin m) K) y,
      IsTranslate a y (fun q => GeneralLinearGroup.map g (z q)) → InClosure s y)
    {K : Type} [Field K] [CharZero K] {g : R →+* K} {v : A →+* K} {a : GL (Fin m) K} (hv : v δ ≠ 0)
    (h : IsTranslate a (fun q => GeneralLinearGroup.map g (z q))
      (fun q => GeneralLinearGroup.map v (s q))) :
    ∃ x : R, g x ≠ 0 ∧ ∀ (S : Type) [CommRing S] [Algebra ℚ S] (k : R →+* S), IsUnit (k x) →
      ∃ (v' : A →+* S) (a' : GL (Fin m) S), IsUnit (v' δ) ∧
        IsTranslate a' (fun q => GeneralLinearGroup.map k (z q))
          (fun q => GeneralLinearGroup.map v' (s q)) := by
  -- rational parameters that move `z` at the point to where the inverse is defined
  obtain ⟨θ₂, h₂, hne⟩ := hδ K v hv
  obtain ⟨a₂, y₂, -, hy₂, hay₂⟩ := exists_isTranslate h₂ fun q => GeneralLinearGroup.map v (s q)
  obtain ⟨θ₁, -, -, hθ₁, e₁⟩ := (hay₂.trans h.symm).exists_translate_eq f₀
  have hne₁ : valueAt y₂ P₀ ≠ 0 := by
    rwa [eval_entries, ← funext hy₂] at hne
  let Q : MvPolynomial (TranslateVar m L f₀) K := entryEval (translate X fun q =>
    ((GeneralLinearGroup.map g (z q) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).map C) P₀
  have hQ : ∀ θ, eval θ Q = entryEval (translate θ fun q =>
      ((GeneralLinearGroup.map g (z q) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) P₀ := by
    intro θ
    refine (map_entryEval (MvPolynomial.eval θ) _ P₀).trans ?_
    congr 2
    funext q
    rw [map_translate]
    simp only [eval_X, Matrix.map_map]
    congr 1
    funext q
    ext i j
    simp
  have hQ0 : Q * genericDiscr m L f₀ K ≠ 0 := by
    refine mul_ne_zero (fun h0 => hne₁ ?_) (genericDiscr_ne_zero f₀ K)
    have := hQ θ₁
    rw [h0, map_zero, funext e₁] at this
    exact this.symm
  obtain ⟨θ, hθ⟩ := exists_rat_eval_ne_zero hQ0
  rw [map_mul, hQ] at hθ
  -- the family `z` moved by these parameters
  have hd : IsUnit (discr fun w => algebraMap ℚ R (θ w)) := isUnit_discr_algebraMap (K := K) (by
    have := eval₂_genericDiscr f₀ K (RingHom.id K) fun w => (θ w : K)
    exact this ▸ (right_ne_zero_of_mul hθ).isUnit)
  obtain ⟨b, z', -, hz', hbz⟩ := exists_isTranslate hd z
  have hmap : ∀ {S : Type} [CommRing S] [Algebra ℚ S] (k : R →+* S) P,
      valueAt (fun q => GeneralLinearGroup.map k (z' q)) P = k (valueAt z' P) := fun k P =>
    (map_entryEval k _ P).symm
  have hgz : ∀ P, g (valueAt z' P) = entryEval (translate (fun w => (θ w : K)) fun q =>
      ((GeneralLinearGroup.map g (z q) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) P := fun P => by
    rw [valueAt, map_entryEval]
    congr 2
    funext q
    rw [hz', map_translate]
    congr 1
    exact funext fun w => eq_ratCast (g.comp (algebraMap ℚ R)) (θ w)
  have heq : ∀ P, entries f₀ s P = 0 → valueAt z' P = 0 := fun P hP => by
    refine (nilpotent_iff_mem_prime.2 fun p hp => ?_).eq_zero
    let π : R →+* FractionRing (R ⧸ p) := (algebraMap _ _).comp (Ideal.Quotient.mk p)
    have : CharZero (FractionRing (R ⧸ p)) :=
      charZero_of_injective_ringHom (π.comp (algebraMap ℚ R)).injective
    have h0 : π (valueAt z' P) = 0 := by
      rw [← hmap]
      exact (hz _ π _ _ (hbz.map π)).valueAt_eq_zero hP
    exact Ideal.Quotient.eq_zero_iff_mem.1
      (IsFractionRing.injective _ (FractionRing (R ⧸ p)) (h0.trans (map_zero _).symm))
  obtain ⟨⟨_, P₁, rfl⟩, n, hn⟩ := Localization.awayMap_surjective_iff.1 hc.2 (algebraMap A _ δ)
  have hn' : entries f₀ s P₁ = entries f₀ s (P₀ ^ n) * algebraMap A _ δ := by
    rw [map_pow]
    exact hn
  refine ⟨valueAt z' P₀ * valueAt z' P₁, ?_, fun S _ _ k hk => ?_⟩
  · have h0 : valueAt (fun q => GeneralLinearGroup.map g (z' q)) P₀ ≠ 0 := by
      rw [hmap, hgz]
      exact left_ne_zero_of_mul hθ
    obtain ⟨v', a', ha', hδ'⟩ := exists_isTranslate_of_isUnit hc h0.isUnit fun P hP => by
      rw [hmap, heq P hP, map_zero]
    obtain ⟨rfl, -⟩ := hs K _ _ _ (ha'.symm.trans ((hbz.map g).trans h))
    rw [map_mul, ← hmap, ← hmap, hδ' _ _ _ hn', map_pow]
    exact mul_ne_zero h0 (mul_ne_zero (pow_ne_zero _ h0) hv)
  · rw [map_mul, IsUnit.mul_iff, ← hmap, ← hmap] at hk
    obtain ⟨v', a', ha', hδ'⟩ := exists_isTranslate_of_isUnit hc hk.1 fun P hP => by
      rw [hmap, heq P hP, map_zero]
    refine ⟨v', _, ?_, (hbz.map k).symm.trans ha'⟩
    have := hδ' _ _ _ hn'
    rw [this] at hk
    exact (IsUnit.mul_iff.1 hk.2).2

/-- **The translates of a family over all algebras over `ℚ`.**  If the translates of the members of
a family over a domain are different over fields, then where one element `δ` of the domain is
invertible

* they are different over local rings;
* a family of matrices over a reduced ring, which satisfies the equations of the translates, is a
  translate near each point where it is one. -/
theorem TranslatesInjective.exists_ne_zero [IsDomain A] [Algebra.FiniteType ℚ A] [Nonempty F]
    (hs : TranslatesInjective s) : ∃ δ : A, δ ≠ 0 ∧
      (∀ (R : Type) [CommRing R] [Algebra ℚ R] [IsLocalRing R] (v v' : A →+* R) (a : GL (Fin m) R),
        IsUnit (v' δ) → IsTranslate a (fun q => GeneralLinearGroup.map v' (s q))
          (fun q => GeneralLinearGroup.map v (s q)) → v' = v ∧
            ∃ c : R, (a : Matrix (Fin m) (Fin m) R) = c • (1 : Matrix (Fin m) (Fin m) R)) ∧
      ∀ (R : Type) [CommRing R] [Algebra ℚ R] [IsReduced R] (z : L ⊕ F → GL (Fin m) R),
        (∀ (K : Type) [Field K] [CharZero K] (g : R →+* K) (a : GL (Fin m) K) y,
          IsTranslate a y (fun q => GeneralLinearGroup.map g (z q)) → InClosure s y) →
        ∀ (K : Type) [Field K] [CharZero K] (g : R →+* K) (v : A →+* K) (a : GL (Fin m) K),
          v δ ≠ 0 → IsTranslate a (fun q => GeneralLinearGroup.map g (z q))
            (fun q => GeneralLinearGroup.map v (s q)) →
          ∃ x : R, g x ≠ 0 ∧ ∀ (S : Type) [CommRing S] [Algebra ℚ S] (k : R →+* S), IsUnit (k x) →
            ∃ (v' : A →+* S) (a' : GL (Fin m) S), IsUnit (v' δ) ∧
              IsTranslate a' (fun q => GeneralLinearGroup.map k (z q))
                (fun q => GeneralLinearGroup.map v' (s q)) := by
  obtain ⟨f₀⟩ := ‹Nonempty F›
  obtain ⟨⟨_, P₀, rfl⟩, hc0, hc⟩ := hs.exists_inverse (f₀ := f₀)
  obtain ⟨δ, hδ, hr⟩ := exists_rat_param (f₀ := f₀) (A := A) fun h => hc0 (Subtype.ext h)
  refine ⟨δ, hδ, fun R _ _ _ v v' a hv h => ?_, fun R _ _ _ z hz K _ _ g v a hv h =>
    hs.exists_forall_isTranslate hc hr hz hv h⟩
  obtain ⟨k, _, π, hπ⟩ : ∃ (k : Type) (_ : Field k) (π : R →+* k), ∀ x, π x ≠ 0 → IsUnit x :=
    ⟨IsLocalRing.ResidueField R, inferInstance, IsLocalRing.residue R, fun x hx =>
      (isUnit_map_iff (IsLocalRing.residue R) x).1 (IsUnit.mk0 _ hx)⟩
  have : CharZero k := charZero_of_injective_ringHom (π.comp (algebraMap ℚ R)).injective
  obtain ⟨θ, hθ, hne⟩ := hr _ (π.comp v') (hv.map π).ne_zero
  have e : (fun w => π (algebraMap ℚ R (θ w))) = fun w => (θ w : k) :=
    funext fun w => eq_ratCast (π.comp (algebraMap ℚ R)) (θ w)
  refine eq_of_isTranslate hc.2 (isUnit_discr_algebraMap hθ) (hπ _ ?_) h
  rw [map_eval π v' _ (by rwa [e])]
  convert hne

end FockGoncharov
