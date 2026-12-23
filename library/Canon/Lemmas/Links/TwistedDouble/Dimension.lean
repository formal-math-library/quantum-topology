/-
Dimensions of modules over the twisted quantum double.
-/
import Canon.Lemmas.Links.TwistedDouble.InducedComponent

/-!
# Dimensions of modules over the twisted quantum double

The dimension of a module over `D^ω G` is the sum of the dimensions of its components
(`Published.TwistedDouble.finrank_eq_sum_component`), and components of conjugate degrees have the
same dimension (`Published.TwistedDouble.finrank_component_conj`). The dimension of an induced module
is `|K| dim V`, with `K` the conjugacy class of the degree of `V`
(`Published.TwistedDouble.finrank_inducedModule`).
-/

universe u v

open FurtherTheory.TwistedDouble groupCohomology RepresentationTheory TwistedQuantumDouble

namespace Published.TwistedDouble

section Module

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : G × G × G → kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)}

/-- The dimension of a module is the sum of the dimensions of its components. -/
theorem finrank_eq_sum_component (X : RepObj ω hω) :
    Module.finrank k X = ∑ g, Module.finrank k (component X g) := by
  rw [← Module.finrank_pi_fintype k]
  refine LinearEquiv.finrank_eq
    { toFun := fun v g => (⟨X.proj g v, v, rfl⟩ : component X g)
      map_add' := fun v w => funext fun g => Subtype.ext (map_add _ v w)
      map_smul' := fun c v => funext fun g => Subtype.ext (map_smul _ c v)
      invFun := fun f => ∑ g, (f g).1
      left_inv := X.sum_proj
      right_inv := fun f => funext fun g => Subtype.ext ?_ }
  change X.proj g (∑ h, (f h).1) = (f g).1
  rw [map_sum, Finset.sum_eq_single g]
  · exact mem_component.1 (f g).2
  · intro h _ hh
    rw [← mem_component.1 (f h).2, RepObj.proj_proj, if_neg (Ne.symm hh)]
  · simp

/-- The components of conjugate degrees of a module have the same dimension. -/
theorem finrank_component_conj (X : RepObj ω hω) (g x : G) :
    Module.finrank k (component X (x * g * x⁻¹)) = Module.finrank k (component X g) := by
  have hx : x⁻¹ * (x * g * x⁻¹) * x⁻¹⁻¹ = g := by group
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap
    ((((theta ω g x⁻¹ x)⁻¹ : kˣ) : k) •
      (X.op g x⁻¹).restrict fun v _ => (⟨_, X.proj_op _ _ _⟩ : _ ∈ component X g))
    ((X.op (x * g * x⁻¹) x).restrict fun v _ => (⟨_, X.proj_op _ _ _⟩ : _ ∈ component X _))
    (LinearMap.ext fun v => Subtype.ext ?_) (LinearMap.ext fun v => Subtype.ext ?_))
  · change (((theta ω g x⁻¹ x)⁻¹ : kˣ) : k) • X.op g x⁻¹ (X.op (x * g * x⁻¹) x v.1) = v.1
    rw [RepObj.op_op, if_pos hx.symm, inv_mul_cancel, smul_smul, Units.inv_mul, one_smul]
    exact mem_component.1 v.2
  · change X.op (x * g * x⁻¹) x ((((theta ω g x⁻¹ x)⁻¹ : kˣ) : k) • X.op g x⁻¹ v.1) = v.1
    have hθ := theta_inv_comm hω (x * g * x⁻¹) x
    rw [show x⁻¹ * (x * g * x⁻¹) * x = g by group] at hθ
    rw [map_smul, RepObj.op_op, if_pos rfl, mul_inv_cancel, hθ, smul_smul, Units.inv_mul, one_smul]
    exact mem_component.1 v.2

end Module

/-- The dimension of the module induced from `V` is the number of conjugates of `g` times the
dimension of `V`. -/
theorem finrank_inducedModule {k G : Type u} [Field k] [Group G] [Fintype G] [DecidableEq G]
    {ω : G × G × G → kˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) (g : G)
    (V : TwistedFDRep.Obj.{u, u, u} k (Subgroup.centralizer {g}) (stabilizerCocycle ω g)) :
    Module.finrank k (inducedModule g V hω) =
      Nat.card (conjugatesOf g) * Module.finrank k V.V := by
  classical
  rw [finrank_eq_sum_component, ← (valueOne hω g V).finrank_eq, Nat.card_eq_fintype_card,
    ← Set.toFinset_card, ← smul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_subset (Finset.subset_univ (conjugatesOf g).toFinset)]
  · refine Finset.sum_congr rfl fun h hh => ?_
    obtain ⟨x, rfl⟩ := isConj_iff.1 (Set.mem_toFinset.1 hh : h ∈ conjugatesOf g)
    exact finrank_component_conj _ g x
  · intro h _ hh
    have h0 : component (inducedModule g V hω) h = ⊥ := by
      by_contra h0
      exact hh (Set.mem_toFinset.2 (isConj_of_component_ne_bot h0))
    rw [h0, finrank_bot]

end Published.TwistedDouble
