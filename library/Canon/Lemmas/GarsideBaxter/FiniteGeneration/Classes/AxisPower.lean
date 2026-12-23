import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.RowPower

/-!
# The power through a map into the row complex

Short exact sequences with maps to the slices of the row complex, compatible with the action and
the differentials, inherit the computation of the row complex: a cocycle sent to
`x(v, 1) ^ (q * p)`, read at `x(l, 0) ^ (q * p)`, gives the `q`th power of the class of the member
`(l, v)`.

## Main statements

* `GarsideBaxter.FiniteGeneration.of_comp_eq_glMemberClass_pow_of_map`.
-/

noncomputable section

universe u

open MvPolynomial CategoryTheory Abelian Limits CentralRegular
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration

variable {k : Type u} [Field k] {m : Type} [Fintype m] [DecidableEq m]
  {H : Type u} [Ring H] [HopfAlgebra k H] {p : ℕ} [Fact p.Prime] [CharP k p]
  {π : UniversalEnvelopingAlgebra k (Matrix m m k) →ₐ[k] H}

/-- The rows act trivially on the polynomials in the `x(a, 0) ^ p`. -/
theorem rowAction_frobeniusZero (A : Matrix m m k) (g : MvPolynomial m k) :
    rowAction k m (Fin p) A (frobeniusZero k p m g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq, derivation_C]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f z hf =>
    rw [map_mul, Derivation.leibniz, hf, smul_zero, add_zero,
      show frobeniusZero k p m (X z) = X (zeroVar p z) ^ p from aeval_X _ z,
      derivation_pow_eq_zero p _ _ dvd_rfl, smul_zero]

/-- **The power through a map into the row complex.** -/
theorem of_comp_eq_glMemberClass_pow_of_map
    (hπ : IsQuotientBy (glCentralFamily k m p) π Finset.univ)
    (hι : ∀ A, Bialgebra.counitAlgHom k H (π (UniversalEnvelopingAlgebra.ι k A)) = 0) {q : ℕ}
    (R : RowComplex p π q) (R₁ : RowComplex p π 1) {T Z : ℕ → ModuleCat.{u} H}
    (i : ∀ n, Z n ⟶ T n) (d : ∀ n, T n ⟶ Z (n + 1)) (w : ∀ n, i n ≫ d n = 0)
    (hex : ∀ n, (ShortComplex.mk (i n) (d n) (w n)).ShortExact)
    (ψ : ∀ n, T n →ₗ[k] MvPolynomial (m × Fin p) k)
    (hmem : ∀ n x, ψ n x ∈ rowPiece k m p q n)
    (hψA : ∀ n A x, ψ n (π (UniversalEnvelopingAlgebra.ι k A) • x) =
      rowAction k m (Fin p) A (ψ n x))
    (hψd : ∀ n x, ψ (n + 1) (i (n + 1) (d n x)) =
      (shiftDerivation k p m)^[rowStep p n] (ψ n x))
    (C : ∀ n, Ext.{u} (Z n) (Z 0) n) (hC₀ : C 0 = Ext.mk₀ (𝟙 _))
    (hC : ∀ n, C (n + 1) = (hex n).extClass.comp (C n) (add_comm 1 n))
    (v l : m) (θ : Z 0 ⟶ Bialgebra.trivialModule k H)
    (hθ : ∀ c, Bialgebra.trivialModuleEquiv k H (θ c) =
      coeff (Finsupp.single (zeroVar p l) (q * p)) (ψ 0 (i 0 c)))
    (z : Bialgebra.trivialModule k H ⟶ Z (2 * q))
    (hz : ψ _ (i _ (z (counitHom (k := k) (1 : H)))) = X (oneVar p v) ^ (q * p)) :
    ExtAlgebra.of (2 * q)
        ((Ext.mk₀ z).comp ((C (2 * q)).comp (Ext.mk₀ θ) (add_zero _)) (zero_add _)) =
      ExtAlgebra.of 2 (glMemberClass hπ (l, v)).cls ^ q := by
  -- the maps on the terms
  have hT : ∀ n, ∃ φ : T n ⟶ R.T n, ∀ x, R.inc n (φ x) = ψ n x := fun n => by
    have h : ∀ x, ∃ y, R.inc n y = ψ n x := fun x => by
      rw [← LinearMap.mem_range, R.range_inc]
      exact hmem n x
    choose f hf using h
    let f' : T n →ₗ[k] R.T n :=
      { toFun := f
        map_add' := fun a b => R.inc_injective n (by
          rw [map_add (R.inc n), hf, hf, hf, map_add])
        map_smul' := fun r a => R.inc_injective n (by
          rw [map_smul (R.inc n), hf, hf, RingHom.id_apply, map_smul]) }
    obtain ⟨φ, hφ⟩ := exists_hom_of_commute hπ.surjective f' fun A x => R.inc_injective n (by
      show R.inc n (f _) = R.inc n (_ • f x)
      rw [R.inc_smul, hf, hf, hψA])
    exact ⟨φ, fun x => by rw [hφ]; exact hf x⟩
  choose φ hφ using hT
  -- the maps on the cycles
  have hdi : ∀ n c, d n (i n c) = 0 := fun n c => ConcreteCategory.congr_hom (w n) c
  have hcyc : ∀ n c, ∃ e, R.i n e = φ n (i n c) := fun n c => R.exists_eq_i _ (by
    rw [hφ, ← hψd, hdi, map_zero, map_zero])
  have hinj := fun n => (ModuleCat.mono_iff_injective (R.i n)).1 (R.shortExact n).mono_f
  choose e he using hcyc
  let μ : ∀ n, Z n ⟶ R.Z n := fun n => ModuleCat.ofHom
    { toFun := e n
      map_add' := fun a b => hinj n (by rw [map_add, he, he, he, map_add, map_add])
      map_smul' := fun r a => hinj n (by
        rw [RingHom.id_apply, map_smul, he, he, map_smul, map_smul]) }
  have hμ : ∀ n c, R.inc n (R.i n (μ n c)) = ψ n (i n c) := fun n c => by
    show R.inc n (R.i n (e n c)) = _
    rw [he, hφ]
  have hE : ∀ n, (hex n).extClass.comp (Ext.mk₀ (μ n)) (add_zero 1) =
      (Ext.mk₀ (μ (n + 1))).comp (R.shortExact n).extClass (zero_add 1) := fun n =>
    ShortComplex.ShortExact.extClass_naturality (hex n) (R.shortExact n)
      { τ₁ := μ n
        τ₂ := φ n
        τ₃ := μ (n + 1)
        comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun c => he n c)
        comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun x => R.inc_i_injective _ (by
          show R.inc _ (R.i _ (R.d n (φ n x))) = R.inc _ (R.i _ (μ (n + 1) (d n x)))
          rw [R.inc_d, hφ, hμ, hψd])) }
  -- the reading of the cycles of degree zero
  let f₀ : R.Z 0 →ₗ[k] Bialgebra.trivialModule k H :=
    (Bialgebra.trivialModuleEquiv k H).symm.toLinearMap.comp
      ((lcoeff k (Finsupp.single (zeroVar p l) (q * p))).comp
        ((R.inc 0).comp ((R.i 0).hom.restrictScalars k)))
  obtain ⟨θ', hθ'⟩ := exists_hom_of_commute hπ.surjective f₀ fun A c => by
    refine (Bialgebra.trivialModuleEquiv k H).injective ?_
    show coeff _ (R.inc 0 (R.i 0 (_ • c))) =
      Bialgebra.counitAlgHom k H (π (UniversalEnvelopingAlgebra.ι k A)) *
        Bialgebra.trivialModuleEquiv k H (f₀ c)
    obtain ⟨g, hg⟩ := R.exists_eq_frobeniusZero c
    rw [hι, zero_mul, map_smul, R.inc_smul, hg, rowAction_frobeniusZero, coeff_zero]
  have hθμ : θ = μ 0 ≫ θ' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    refine (Bialgebra.trivialModuleEquiv k H).injective ((hθ c).trans ?_)
    show _ = Bialgebra.trivialModuleEquiv k H (θ' (μ 0 c))
    rw [hθ', ← hμ]
    exact ((Bialgebra.trivialModuleEquiv k H).apply_symm_apply _).symm
  -- the iterated classes of the row complex
  let C' : ∀ n, Ext.{u} (R.Z n) (R.Z 0) n := fun n => Nat.rec (motive := fun n => Ext.{u} (R.Z n)
    (R.Z 0) n) (Ext.mk₀ (𝟙 _)) (fun n c => (R.shortExact n).extClass.comp c (add_comm 1 n)) n
  have hnat := comp_iterated_naturality C C' (fun n => (hex n).extClass)
    (fun n => (R.shortExact n).extClass) hC₀ hC rfl (fun _ => rfl) μ hE (2 * q)
  have key := RowComplex.of_comp_eq_glMemberClass_pow hπ hι R R₁ C' rfl (fun _ => rfl) v l θ'
    (fun c => by rw [hθ']; exact (Bialgebra.trivialModuleEquiv k H).apply_symm_apply _)
    (z ≫ μ (2 * q)) ((hμ _ _).trans hz)
  rw [← key, hθμ, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀]
  refine congrArg (ExtAlgebra.of (2 * q)) ?_
  calc _ = (Ext.mk₀ z).comp (((C (2 * q)).comp (Ext.mk₀ (μ 0)) (add_zero _)).comp (Ext.mk₀ θ')
        (add_zero _)) (zero_add _) :=
        congrArg (fun t => (Ext.mk₀ z).comp t (zero_add _))
          (Ext.comp_assoc _ _ _ (add_zero _) (zero_add 0) (by omega)).symm
    _ = (Ext.mk₀ z).comp (((Ext.mk₀ (μ (2 * q))).comp (C' (2 * q)) (zero_add _)).comp
        (Ext.mk₀ θ') (add_zero _)) (zero_add _) := by rw [hnat]
    _ = (Ext.mk₀ z).comp ((Ext.mk₀ (μ (2 * q))).comp ((C' (2 * q)).comp (Ext.mk₀ θ') (add_zero _))
        (zero_add _)) (zero_add _) := by rw [Ext.comp_assoc_of_third_deg_zero]
    _ = _ := (Ext.comp_assoc _ _ _ (zero_add 0) (zero_add _) (by omega)).symm

end GarsideBaxter.FiniteGeneration
