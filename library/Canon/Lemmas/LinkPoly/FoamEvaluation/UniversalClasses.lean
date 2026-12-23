/-
Modules as universal constructions.
-/
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Modules as universal constructions

A universal construction divides the module spanned by a set `A` by the combinations that pair to
zero with all members of a set `B`.  It is a given module when `A` gives classes that span the
module and `B` functionals that tell its elements apart.

* `LinkPoly.UniversalConstruction.equivOfClasses`: the isomorphism.
* `LinkPoly.UniversalConstruction.exists_dual`: combinations that form a basis and its dual.
-/

namespace LinkPoly.UniversalConstruction

variable {R V A B : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The pairing of combinations is the value of a combination of functionals at one of classes. -/
theorem apply_eq_linearCombination (p : (A →₀ R) →ₗ[R] (B →₀ R) →ₗ[R] R) {κ : A → V}
    {f : B → V →ₗ[R] R} (hp : ∀ a b, p (Finsupp.single a 1) (Finsupp.single b 1) = f b (κ a))
    (u : A →₀ R) (v : B →₀ R) :
    p u v = Finsupp.linearCombination R f v (Finsupp.linearCombination R κ u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | single a r =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']
    | single b s =>
      rw [← Finsupp.smul_single_one, ← Finsupp.smul_single_one b s, map_smul, map_smul,
        LinearMap.smul_apply, hp]
      simp [mul_left_comm]

/-- **A module as a universal construction.**  If the classes `κ a` span a module, the functionals
`f b` tell its elements apart and `p` pairs `a` with `b` to the value of `f b` at `κ a`, the
universal construction for `p` is that module. -/
noncomputable def equivOfClasses (p : (A →₀ R) →ₗ[R] (B →₀ R) →ₗ[R] R) {κ : A → V}
    (hκ : Submodule.span R (Set.range κ) = ⊤) {f : B → V →ₗ[R] R}
    (hf : ∀ x, (∀ b, f b x = 0) → x = 0)
    (hp : ∀ a b, p (Finsupp.single a 1) (Finsupp.single b 1) = f b (κ a)) :
    ((A →₀ R) ⧸ LinearMap.ker p) ≃ₗ[R] V :=
  have hval : ∀ u b, p u (Finsupp.single b 1) = f b (Finsupp.linearCombination R κ u) :=
    fun u b => by
    rw [apply_eq_linearCombination p hp, Finsupp.linearCombination_single, one_smul]
  have hker : LinearMap.ker p = LinearMap.ker (Finsupp.linearCombination R κ) := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hu
      exact hf _ fun b => by rw [← hval, hu, LinearMap.zero_apply]
    · intro hu
      refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
      rw [LinearMap.comp_apply, Finsupp.lsingle_apply, hval, hu, map_zero]
      simp
  (Submodule.quotEquivOfEq _ _ hker).trans
    ((Finsupp.linearCombination R κ).quotKerEquivOfSurjective
      (LinearMap.range_eq_top.1 ((Finsupp.range_linearCombination R).trans hκ)))

/-- The class of `a` is sent to `κ a`. -/
theorem equivOfClasses_mk_single (p : (A →₀ R) →ₗ[R] (B →₀ R) →ₗ[R] R) {κ : A → V}
    (hκ : Submodule.span R (Set.range κ) = ⊤) {f : B → V →ₗ[R] R}
    (hf : ∀ x, (∀ b, f b x = 0) → x = 0)
    (hp : ∀ a b, p (Finsupp.single a 1) (Finsupp.single b 1) = f b (κ a)) (a : A) :
    equivOfClasses p hκ hf hp (Submodule.Quotient.mk (Finsupp.single a 1)) = κ a := by
  show Finsupp.linearCombination R κ (Finsupp.single a 1) = κ a
  simp

/-- **Dual families.**  If the classes span a module with a basis and the functionals all its
linear forms, combinations of them give the basis and its dual. -/
theorem exists_dual {ι : Type*} [DecidableEq ι] (b : Module.Basis ι R V)
    (p : (A →₀ R) →ₗ[R] (B →₀ R) →ₗ[R] R) {κ : A → V}
    (hκ : Submodule.span R (Set.range κ) = ⊤) {f : B → V →ₗ[R] R}
    (hf : Submodule.span R (Set.range f) = ⊤)
    (hp : ∀ a b, p (Finsupp.single a 1) (Finsupp.single b 1) = f b (κ a)) :
    ∃ (v : ι → A →₀ R) (w : ι → B →₀ R), ∀ i j, p (v i) (w j) = if i = j then 1 else 0 := by
  choose v hv using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1
    (hκ.symm ▸ Submodule.mem_top : b i ∈ Submodule.span R (Set.range κ))
  choose w hw using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1
    (hf.symm ▸ Submodule.mem_top : b.coord i ∈ Submodule.span R (Set.range f))
  refine ⟨v, w, fun i j => ?_⟩
  rw [apply_eq_linearCombination p hp, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, hv, hw, Module.Basis.coord_apply, b.repr_self,
    Finsupp.single_apply]

end LinkPoly.UniversalConstruction
