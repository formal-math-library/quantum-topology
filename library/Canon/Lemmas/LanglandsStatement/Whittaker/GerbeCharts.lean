import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.PicardGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Charts of the gerbe of square roots

Take a family of points of a prestack and a class of maps of algebras that is closed under
composition and contains the étale maps. The gerbe of square roots of a line then has a family
that locally reaches a point whenever the given family locally reaches the point below it: its
members lie over basic opens of the given charts on which the line has a generator, and their
roots are trivial. Étale locally a square root of the unit that compares two trivialisations
exists, as `2` is invertible.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.IsLocallyReached`: locally a point receives a map from a
  member of a family.
* `LanglandsStatement.SquareRootPoint.hasInfinitesimalLifting_ofGenerator`: a chart with trivial
  root lifts along square-zero thickenings when the point under it does.
* `LanglandsStatement.exists_isLocallyReached_squareRootGerbe`: charts of the gerbe.
-/

noncomputable section

universe w u

open CategoryTheory TensorProduct Polynomial

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- Locally, for the maps of algebras with a property, a point receives a map from a member of
the family: over each prime of its algebra there is such a map of points out of it whose target
receives one. -/
def IsLocallyReached (P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop)
    {ι : Type w} (a : ι → X.obj) (b : X.obj) : Prop :=
  ∀ q : PrimeSpectrum (X.p.obj b), ∃ (c : X.obj) (m : b ⟶ c),
    P (X.p.map m).hom.toRingHom ∧
      q ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
      ∃ i, Nonempty (a i ⟶ c)

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement

open DerivedGeometry

section Algebra

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N]

/-- At each prime an invertible module has an element and a form with value outside the prime. -/
theorem exists_dual_apply_notMem [Module.Invertible R M] (q : PrimeSpectrum R) :
    ∃ (x : M) (φ : Module.Dual R M), φ x ∉ q.asIdeal := by
  by_contra h
  push Not at h
  obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := R) (M := M)).2 1
  have hmem : ∀ t, contractLeft R M t ∈ q.asIdeal := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul φ x => simpa using h x φ
    | add a b ha hb => simpa using add_mem ha hb
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (ht ▸ hmem t))

/-- The two ways to use a form on an invertible module agree. -/
theorem apply_smul_swap [Module.Invertible R M] (φ : Module.Dual R M) (x y : M) :
    φ x • y = φ y • x := by
  have h := congrArg (TensorProduct.lid R M) (congrArg (φ.rTensor M)
    (Module.Invertible.tmul_comm (R := R) (m₁ := x) (m₂ := y)))
  simpa using h

/-- An element on which a form becomes a unit generates after a semilinear map whose image spans. -/
theorem span_singleton_eq_top [Module.Invertible R M] (f : M →+ N)
    (hf : ∀ r x, f (r • x) = σ r • f x) (hspan : Submodule.span S (Set.range f) = ⊤) (x : M)
    (φ : Module.Dual R M) (hu : IsUnit (σ (φ x))) : Submodule.span S {f x} = ⊤ := by
  refine top_unique (hspan ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨y, rfl⟩
  obtain ⟨v, hv⟩ := hu
  have hy : f y = ((v⁻¹ : Sˣ) : S) • σ (φ y) • f x := by
    rw [← hf, ← apply_smul_swap φ x y, hf, smul_smul, ← hv, Units.inv_mul, one_smul]
  rw [hy, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Multiples of a generator of an invertible module determine their coefficient. -/
theorem smul_left_injective_of_span_eq_top [Module.Invertible S N] {e : N}
    (he : Submodule.span S {e} = ⊤) {r r' : S} (h : r • e = r' • e) : r = r' := by
  refine (Module.Invertible.bijective_of_surjective (f := LinearMap.toSpanSingleton S N e)
    (fun y => ?_)).1 h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top (x := y))
  exact ⟨a, ha⟩

/-- Where `2` is invertible, a unit has a square root étale locally. -/
theorem exists_etale_sqrt {k : Type u} [CommRing k] (h2 : IsUnit (2 : k)) (T : CommAlgCat.{u} k)
    {v : T} (hv : IsUnit v) :
    ∃ (T' : CommAlgCat.{u} k) (f : T ⟶ T'), f.hom.toRingHom.Etale ∧
      Function.Surjective (PrimeSpectrum.comap f.hom.toRingHom) ∧
      ∃ t : T', t * t = f.hom v := by
  have h2T : IsUnit (2 : T) := by
    have h := h2.map (algebraMap k T)
    rwa [map_ofNat] at h
  obtain ⟨c, hc⟩ := (h2T.mul hv).exists_right_inv
  let P : StandardEtalePair T :=
    { f := X ^ 2 - C v
      monic_f := monic_X_pow_sub_C v two_ne_zero
      g := 1
      cond := ⟨X * C c, C (-2 * c), 1, by
        have hd : derivative (X ^ 2 - C v : T[X]) = C 2 * X := by
          rw [map_sub, derivative_X_pow, derivative_C, sub_zero]
          norm_num
        have h1 : C (2 : T) * C v * C c = 1 := by rw [← C_mul, ← C_mul, hc, C_1]
        rw [hd, C_mul, C_neg, pow_one]
        linear_combination h1⟩ }
  let _ : Algebra k P.Ring := ((algebraMap T P.Ring).comp (algebraMap k T)).toAlgebra
  have : IsScalarTower k T P.Ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨CommAlgCat.of k P.Ring, CommAlgCat.ofHom (IsScalarTower.toAlgHom k T P.Ring),
    RingHom.etale_algebraMap.2 (inferInstance : Algebra.Etale T P.Ring), fun q => ?_, P.X, ?_⟩
  · let K := AlgebraicClosure q.asIdeal.ResidueField
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap T K v) two_pos
    let l : P.Ring →ₐ[T] K := P.lift t ⟨by simp [P, ht], by simp [P]⟩
    refine ⟨PrimeSpectrum.comap l.toRingHom ⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    ext r
    change l (algebraMap T P.Ring r) ∈ (⊥ : Ideal K) ↔ r ∈ q.asIdeal
    rw [AlgHom.commutes, Ideal.mem_bot, IsScalarTower.algebraMap_apply T q.asIdeal.ResidueField K,
      map_eq_zero_iff _ (algebraMap q.asIdeal.ResidueField K).injective,
      Ideal.algebraMap_residueField_eq_zero]
  · have h := (StandardEtalePair.hasMap_X (P := P)).1
    simpa [P, sub_eq_zero, sq] using h

end Algebra

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- A lift of a map of algebras to the gerbe, with the comparison of the algebra of its target. -/
theorem SquareRootPoint.exists_lift_iso (Q : SquareRootPoint L) {S : CommAlgCat.{u} k}
    (f : X.p.obj Q.point ⟶ S) :
    ∃ (Q' : SquareRootPoint L) (μ : Q ⟶ Q') (e : S ≅ X.p.obj Q'.point),
      X.p.map μ.point = f ≫ e.hom :=
  ClassicalPrestack.exists_lift_iso (squareRootGerbe L) Q f

/-- The chart of the gerbe over a point where the line has a generator: the root is trivial. -/
def SquareRootPoint.ofGenerator (a : X.obj) (e : L.module a)
    (he : Submodule.span (X.p.obj a) {e} = ⊤) : SquareRootPoint L where
  point := a
  root := ModuleCat.of (X.p.obj a) (X.p.obj a)
  invertible := inferInstanceAs (Module.Invertible (X.p.obj a) (X.p.obj a))
  square := LinearMap.mk₂ (X.p.obj a) (fun r s => (r * s) • e)
    (fun r r' s => by rw [add_mul, add_smul])
    (fun c r s => by rw [smul_eq_mul, mul_assoc, mul_smul])
    (fun r s s' => by rw [mul_add, add_smul])
    (fun c r s => by rw [smul_eq_mul, mul_left_comm, mul_smul])
  square_surjective y := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top (x := y))
    exact ⟨r ⊗ₜ 1, by simp⟩

/-- A map of points carrying the generator to the square of a generator of the root gives a map
from the chart, taking `1` to that generator. -/
theorem SquareRootPoint.exists_hom_ofGenerator {a : X.obj} {e : L.module a}
    {he : Submodule.span (X.p.obj a) {e} = ⊤} (Q : SquareRootPoint L) (χ : a ⟶ Q.point)
    (δ : Q.root) (hδ : Submodule.span (X.p.obj Q.point) {δ} = ⊤)
    (hsq : Q.square δ δ = L.map χ e) :
    ∃ μ : ofGenerator a e he ⟶ Q, μ.point = χ ∧ μ.root (1 : X.p.obj a) = δ :=
  ⟨{ point := χ
     root :=
      ({ toFun := fun r => (X.p.map χ).hom r • δ
         map_zero' := by rw [map_zero, zero_smul]
         map_add' := fun r r' => by rw [map_add, add_smul] } : X.p.obj a →+ Q.root)
     root_smul := fun (r r' : X.p.obj a) => by
      change (X.p.map χ).hom (r * r') • δ = _
      rw [map_mul, mul_smul]; rfl
     span_range_root := by
      refine top_unique (hδ ▸ Submodule.span_le.2 (Set.singleton_subset_iff.2
        (Submodule.subset_span ⟨(1 : X.p.obj a), ?_⟩)))
      change (X.p.map χ).hom (1 : X.p.obj a) • δ = δ
      rw [map_one, one_smul]
     map_square := fun (r r' : X.p.obj a) => by
      change L.map χ ((r * r') • e) =
        Q.square ((X.p.map χ).hom r • δ) ((X.p.map χ).hom r' • δ)
      rw [L.map_smul, ← hsq, map_mul, LinearMap.map_smul₂, map_smul, smul_smul] },
    rfl, show (X.p.map χ).hom (1 : X.p.obj a) • δ = δ by rw [map_one, one_smul]⟩

/-- A map out of a chart is determined by its map of points and the value at `1`. -/
theorem SquareRootPoint.hom_ofGenerator_ext {a : X.obj} {e : L.module a}
    {he : Submodule.span (X.p.obj a) {e} = ⊤} {Q : SquareRootPoint L}
    {μ ν : ofGenerator a e he ⟶ Q} (hp : μ.point = ν.point)
    (h : μ.root (1 : X.p.obj a) = ν.root (1 : X.p.obj a)) : μ = ν := by
  refine Hom.ext hp (AddMonoidHom.ext fun (r : X.p.obj a) => ?_)
  have h1 : (r : X.p.obj a) = r • (1 : X.p.obj a) := (mul_one r).symm
  rw [h1]
  refine (μ.root_smul r _).trans (Eq.trans ?_ (ν.root_smul r _).symm)
  exact congr_arg₂ (fun f z => (X.p.map f).hom r • z) hp h

/-- A chart with trivial root lifts along square-zero thickenings when the point under it does. -/
theorem SquareRootPoint.hasInfinitesimalLifting_ofGenerator (h2 : IsUnit (2 : k)) {a : X.obj}
    {e : L.module a} (he : Submodule.span (X.p.obj a) {e} = ⊤) (ha : X.HasInfinitesimalLifting a) :
    (squareRootGerbe L).HasInfinitesimalLifting (ofGenerator a e he) := by
  intro (Q : SquareRootPoint L) (Q₀ : SquareRootPoint L) (p : Q ⟶ Q₀) hs hz
    (f : ofGenerator a e he ⟶ Q₀)
  change Function.Surjective (X.p.map p.point).hom at hs
  change ∀ x y, (X.p.map p.point).hom x = 0 → (X.p.map p.point).hom y = 0 → x * y = 0 at hz
  let σ : X.p.obj Q.point →+* X.p.obj Q₀.point := (X.p.map p.point).hom.toRingHom
  obtain ⟨χ, hχ⟩ := ha p.point hs hz f.point
  obtain ⟨δ, hδ⟩ : ∃ δ, p.root δ = f.root (1 : X.p.obj a) := by
    have h : f.root (1 : X.p.obj a) ∈ Submodule.span (X.p.obj Q₀.point) (Set.range p.root) :=
      p.span_range_root.symm ▸ Submodule.mem_top
    revert h
    generalize f.root (1 : X.p.obj a) = z
    intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩
    | smul r x _ hx =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨r', rfl⟩ := hs r
      exact ⟨r' • x', p.root_smul r' x'⟩
  have hspan : ∀ {b : X.obj} (φ : a ⟶ b), Submodule.span (X.p.obj b) {L.map φ e} = ⊤ := fun φ => by
    refine top_unique (L.span_range_map φ ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨y, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top (x := y))
    rw [L.map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  -- the coefficient of the square of the lift, which is one up to the kernel
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1
    (hspan χ ▸ Submodule.mem_top (x := Q.square δ δ))
  have hσv : σ v = 1 := by
    refine smul_left_injective_of_span_eq_top (hspan f.point) ?_
    have h1 : Q₀.square (f.root (1 : X.p.obj a)) (f.root (1 : X.p.obj a)) = L.map f.point e := by
      refine (f.map_square (1 : X.p.obj a) (1 : X.p.obj a)).symm.trans ?_
      exact congrArg (L.map f.point) (show ((1 : X.p.obj a) * 1) • e = e by rw [one_mul, one_smul])
    rw [one_smul]
    refine Eq.trans ?_ h1
    rw [← hδ, ← p.map_square, ← hv, L.map_smul, ← L.map_comp, hχ]
    rfl
  obtain ⟨c, hc⟩ := (show IsUnit (2 : X.p.obj Q.point) by
    have h := h2.map (algebraMap k (X.p.obj Q.point))
    rwa [map_ofNat] at h).exists_right_inv
  let s : X.p.obj Q.point := 1 - c * (v - 1)
  have hv1 : σ (v - 1) = 0 := by rw [map_sub, hσv, map_one, sub_self]
  have hsv : s * s * v = 1 := by
    have h := hz _ _ hv1 hv1
    simp only [s]
    linear_combination (c * c * v - 2 * c) * h - (v - 1) * hc
  have hu : IsUnit (s * s * v) := hsv ▸ isUnit_one
  have hδspan : Submodule.span (X.p.obj Q.point) {δ} = ⊤ := by
    let ψ : Module.Dual (X.p.obj Q.point) Q.root := (LinearEquiv.ofBijective _
      (Module.Invertible.bijective_of_surjective
        (f := LinearMap.toSpanSingleton _ _ (L.map χ e)) fun y =>
          Submodule.mem_span_singleton.1
            (hspan χ ▸ Submodule.mem_top (x := y)))).symm.toLinearMap ∘ₗ Q.square δ
    have hψ : ψ δ = v :=
      (LinearEquiv.symm_apply_eq _).2 hv.symm
    refine span_singleton_eq_top (σ := RingHom.id _) (AddMonoidHom.id Q.root) (fun _ _ => rfl)
      (by simp) δ ψ ?_
    change IsUnit (ψ δ)
    rw [hψ]
    exact (IsUnit.mul_iff.1 hu).2
  obtain ⟨μ, hμp, hμr⟩ := exists_hom_ofGenerator (he := he) Q χ (s • δ)
    (by rw [Submodule.span_singleton_smul_eq
      (IsUnit.mul_iff.1 (IsUnit.mul_iff.1 hu).1).1, hδspan])
    (by rw [LinearMap.map_smul₂, map_smul, ← hv, smul_smul, smul_smul, hsv, one_smul])
  refine ⟨μ, hom_ofGenerator_ext ?_ ?_⟩
  · change μ.point ≫ p.point = f.point
    exact (congrArg (fun g => g ≫ p.point) hμp).trans hχ
  · change p.root (μ.root (1 : X.p.obj a)) = _
    rw [hμr, p.root_smul, hδ, show (X.p.map p.point).hom s = 1 from
      (show σ s = 1 by rw [map_sub, map_one, map_mul, hv1, mul_zero, sub_zero]), one_smul]

variable (L) in
/-- **Charts of the gerbe of square roots.** A family of points of the prestack gives one of the
gerbe that locally reaches a point of the gerbe whenever the given family locally reaches its
image, and whose members lie over localisations of the given points at one element and lift along
square-zero thickenings when these do. -/
theorem exists_isLocallyReached_squareRootGerbe (h2 : IsUnit (2 : k))
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hcomp : RingHom.StableUnderComposition P)
    (het : ∀ {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S), f.Etale → P f)
    {ι : Type w} (a : ι → X.obj) :
    ∃ (J : Type (max w u)) (b : J → (squareRootGerbe L).obj),
      (∀ Q : SquareRootPoint L, X.IsLocallyReached P a Q.point →
        (squareRootGerbe L).IsLocallyReached P b Q) ∧
      (∀ j, X.HasInfinitesimalLifting (b j).point →
        (squareRootGerbe L).HasInfinitesimalLifting (b j)) ∧
      ∀ j, ∃ (i : ι) (g : X.p.obj (a i)) (m : a i ⟶ (b j).point)
        (e : CommAlgCat.of k (Localization.Away g) ≅ X.p.obj (b j).point),
        X.p.map m = CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj (a i))
          (Localization.Away g)) ≫ e.hom := by
  choose a' m₀ e₀ hm₀ using fun (j : Σ i, L.module (a i) × Module.Dual (X.p.obj (a i))
      (L.module (a i))) => ClassicalPrestack.exists_lift_iso X (a j.1)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj (a j.1))
      (Localization.Away (j.2.2 j.2.1))))
  have hgen : ∀ j, Submodule.span (X.p.obj (a' j)) {L.map (m₀ j) j.2.1} = ⊤ := fun j => by
    refine span_singleton_eq_top (σ := (X.p.map (m₀ j)).hom.toRingHom) _ (L.map_smul _)
      (L.span_range_map _) _ j.2.2 ?_
    rw [hm₀ j]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (j.2.2 j.2.1))
      (j.2.2 j.2.1)).map (e₀ j).hom.hom.toRingHom
  refine ⟨_, fun j => SquareRootPoint.ofGenerator (a' j) _ (hgen j), fun Q ha q => ?_,
    fun j => SquareRootPoint.hasInfinitesimalLifting_ofGenerator h2 (hgen j),
    fun j => ⟨j.1, _, m₀ j, e₀ j, hm₀ j⟩⟩
  have hiso : ∀ {S T : CommAlgCat.{u} k} (e : S ≅ T), P e.hom.hom.toRingHom ∧
      Function.Surjective (PrimeSpectrum.comap e.hom.hom.toRingHom) := fun e =>
    ⟨het _ (RingHom.Etale.of_bijective (CommAlgCat.algEquivOfIso e).bijective),
      (PrimeSpectrum.comapEquiv (CommAlgCat.algEquivOfIso e).toRingEquiv).symm.surjective⟩
  -- the point reached by a chart of the prestack, lifted to the gerbe
  obtain ⟨c, m, hm, ⟨q₀, hq₀⟩, i, ⟨n⟩⟩ := ha q
  obtain ⟨Q₀, μ₀, e, hμ₀⟩ := Q.exists_lift_iso (X.p.map m)
  obtain ⟨χ₀, -, -⟩ := X.exists_factor m μ₀.point e.hom hμ₀
  obtain ⟨q₁, hq₁⟩ := (hiso e).2 q₀
  -- localise so that the line and the root have generators
  obtain ⟨x, φ, hφ⟩ := exists_dual_apply_notMem (M := L.module (a i))
    (PrimeSpectrum.comap (X.p.map (n ≫ χ₀)).hom.toRingHom q₁)
  obtain ⟨y, ψ, hψ⟩ := exists_dual_apply_notMem (M := Q₀.root) q₁
  let h : X.p.obj Q₀.point := (X.p.map (n ≫ χ₀)).hom (φ x) * ψ y
  obtain ⟨Q₁, μ₁, e₁, hμ₁⟩ := Q₀.exists_lift_iso (CommAlgCat.ofHom (IsScalarTower.toAlgHom k
    (X.p.obj Q₀.point) (Localization.Away h)))
  have hh : IsUnit ((X.p.map μ₁.point).hom h) := by
    rw [hμ₁]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h).map
      e₁.hom.hom.toRingHom
  rw [show (X.p.map μ₁.point).hom h = (X.p.map μ₁.point).hom ((X.p.map (n ≫ χ₀)).hom (φ x)) *
    (X.p.map μ₁.point).hom (ψ y) from map_mul _ _ _, IsUnit.mul_iff] at hh
  obtain ⟨q₂', hq₂'⟩ : q₁ ∈ Set.range
      (PrimeSpectrum.comap (algebraMap (X.p.obj Q₀.point) (Localization.Away h))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ h]
    exact fun hmem => (q₁.isPrime.mem_or_mem hmem).elim hφ hψ
  obtain ⟨q₂, hq₂⟩ := (hiso e₁).2 q₂'
  let e' : L.module Q₁.point := L.map (n ≫ χ₀ ≫ μ₁.point) x
  have he' : Submodule.span (X.p.obj Q₁.point) {e'} = ⊤ :=
    span_singleton_eq_top (σ := (X.p.map (n ≫ χ₀ ≫ μ₁.point)).hom.toRingHom) _ (L.map_smul _)
      (L.span_range_map _) x φ (by
        rw [← Category.assoc, Functor.map_comp]
        exact hh.1)
  let δ₀ : Q₁.root := μ₁.root y
  have hδ₀ : Submodule.span (X.p.obj Q₁.point) {δ₀} = ⊤ :=
    span_singleton_eq_top (σ := (X.p.map μ₁.point).hom.toRingHom) _ μ₁.root_smul
      μ₁.span_range_root y ψ hh.2
  -- the unit comparing the square of the root with the generator, and its square root
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1
    (he' ▸ Submodule.mem_top (x := Q₁.square δ₀ δ₀))
  have hvu : IsUnit v := by
    obtain ⟨t, ht⟩ := Q₁.square_surjective e'
    obtain ⟨r, hr⟩ : ∃ r : X.p.obj Q₁.point,
        r • Q₁.square δ₀ δ₀ = TensorProduct.lift Q₁.square t := by
      refine TensorProduct.induction_on t ⟨0, by simp⟩ (fun z w => ?_) fun z w hz hw => ?_
      · obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 (hδ₀ ▸ Submodule.mem_top (x := z))
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 (hδ₀ ▸ Submodule.mem_top (x := w))
        exact ⟨c₁ * c₂, by simp [smul_smul, mul_comm]⟩
      · obtain ⟨c₁, hc₁⟩ := hz
        obtain ⟨c₂, hc₂⟩ := hw
        exact ⟨c₁ + c₂, by rw [map_add, add_smul, hc₁, hc₂]⟩
    refine IsUnit.of_mul_eq_one_right r (smul_left_injective_of_span_eq_top he' ?_)
    rw [mul_smul, hv, hr, ht, one_smul]
  obtain ⟨T, f, hf, hfs, t, ht⟩ := exists_etale_sqrt h2 (X.p.obj Q₁.point) hvu
  obtain ⟨Q₂, μ₂, e₂, hμ₂⟩ := Q₁.exists_lift_iso f
  obtain ⟨q₃', hq₃'⟩ := hfs q₂
  obtain ⟨q₃, hq₃⟩ := (hiso e₂).2 q₃'
  have hvu' : IsUnit (e₂.hom.hom t) := by
    refine IsUnit.map e₂.hom.hom.toRingHom (isUnit_of_mul_isUnit_left (y := t) ?_)
    rw [ht]
    exact hvu.map f.hom.toRingHom
  obtain ⟨s, hs⟩ := hvu'.exists_left_inv
  refine ⟨Q₂, μ₀ ≫ μ₁ ≫ μ₂, ?_, ⟨q₃, ?_⟩, ⟨i, x, φ⟩, ?_⟩
  · change P (X.p.map (μ₀.point ≫ μ₁.point ≫ μ₂.point)).hom.toRingHom
    rw [Functor.map_comp, Functor.map_comp, hμ₀, hμ₁, hμ₂]
    refine hcomp _ _ (hcomp _ _ hm (hiso e).1) (hcomp _ _ (hcomp _ _ (het _ ?_) (hiso e₁).1)
      (hcomp _ _ (het _ hf) (hiso e₂).1))
    exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway h)
  · change PrimeSpectrum.comap (X.p.map (μ₀.point ≫ μ₁.point ≫ μ₂.point)).hom.toRingHom q₃ = q
    rw [Functor.map_comp, Functor.map_comp, hμ₀, hμ₁, hμ₂, ← hq₀, ← hq₁, ← hq₂', ← hq₂, ← hq₃',
      ← hq₃]
    rfl
  -- the map from the chart
  have hu : IsUnit ((X.p.map (n ≫ χ₀ ≫ μ₁.point ≫ μ₂.point)).hom (φ x)) := by
    rw [show n ≫ χ₀ ≫ μ₁.point ≫ μ₂.point = ((n ≫ χ₀) ≫ μ₁.point) ≫ μ₂.point by
      simp only [Category.assoc], Functor.map_comp, Functor.map_comp]
    exact hh.1.map (X.p.map μ₂.point).hom.toRingHom
  let j : Σ i, L.module (a i) × Module.Dual (X.p.obj (a i)) (L.module (a i)) := ⟨i, x, φ⟩
  let l : CommAlgCat.of k (Localization.Away (φ x)) ⟶ X.p.obj Q₂.point :=
    CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers (φ x))
      (f := (X.p.map (n ≫ χ₀ ≫ μ₁.point ≫ μ₂.point)).hom) (fun ⟨_, p, hp⟩ => by
        subst hp; rw [map_pow]; exact hu.pow p))
  obtain ⟨χ, -, hχ'⟩ := X.exists_factor (m₀ j) (n ≫ χ₀ ≫ μ₁.point ≫ μ₂.point)
    ((e₀ j).inv ≫ l) (by
      rw [hm₀, Category.assoc, Iso.hom_inv_id_assoc]
      ext r
      exact (IsLocalization.lift_eq _ r).symm)
  refine (SquareRootPoint.exists_hom_ofGenerator Q₂ χ (s • μ₂.root δ₀) ?_ ?_).nonempty
  · rw [Submodule.span_singleton_smul_eq (IsUnit.of_mul_eq_one _ hs)]
    refine top_unique (μ₂.span_range_root ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨z, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hδ₀ ▸ Submodule.mem_top (x := z))
    exact (μ₂.root_smul r δ₀).symm ▸
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · have hv' : (X.p.map μ₂.point).hom v = e₂.hom.hom t * e₂.hom.hom t := by
      rw [hμ₂, ← map_mul, ht]; rfl
    rw [LinearMap.map_smul₂, map_smul, ← μ₂.map_square, ← hv, L.map_smul, ← L.map_comp,
      ← L.map_comp, hχ', hv', smul_smul, smul_smul,
      show s * s * (e₂.hom.hom t * e₂.hom.hom t) = (s * e₂.hom.hom t) * (s * e₂.hom.hom t) by
        ring, hs, one_mul, one_smul]
    simp only [Category.assoc]

end LanglandsStatement

end
