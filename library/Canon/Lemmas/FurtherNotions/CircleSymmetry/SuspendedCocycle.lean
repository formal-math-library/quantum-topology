import Canon.Lemmas.RelativeCohomology.CofibreSequence
import Canon.Lemmas.RelativeCohomology.TrivialLineCup
import Canon.Lemmas.Topology.CofibredCube

/-!
# The suspension of a singular cocycle

Let `X` be a space with a cofibred base point and `c : [0, 1] × X → Y` a map that collapses the two
ends and the segment over the base point. Then every cocycle of `X` relative to the base point has a
suspension: a cocycle of `Y` that pulls back to the coboundary of a cochain of the cylinder which is
zero at the beginning and the given cocycle at the end.

## Main results

* `FurtherNotions.CircleSymmetry.exists_suspended_cocycle`
-/

open unitInterval Topology AlgebraicTopology Set

noncomputable section

namespace FurtherNotions.CircleSymmetry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Type} [AddCommGroup A]

/-- The part of the cylinder that becomes the base point of the suspension. -/
def cylinderBase (x₀ : X) : Set (I × X) :=
  univ ×ˢ {x₀} ∪ {0, 1} ×ˢ univ

/-- The projection of this part to `X` that is the identity at the end and constant elsewhere. -/
def cylinderBaseProj (x₀ : X) (s : cylinderBase x₀) : X :=
  open Classical in if s.1.1 = 1 then s.1.2 else x₀

theorem continuous_cylinderBaseProj {x₀ : X} (hx : IsClosed ({x₀} : Set X)) :
    Continuous (cylinderBaseProj x₀) := by
  have h₁ : Continuous fun s : cylinderBase x₀ => s.1.1 := by fun_prop
  have h₂ : Continuous fun s : cylinderBase x₀ => s.1.2 := by fun_prop
  have e : ({s | s.1.1 = 1} ∪ ({s | s.1.1 = 0} ∪ {s | s.1.2 = x₀}) : Set (cylinderBase x₀)) =
      univ := eq_univ_of_forall fun s => by
    rcases s.2 with ⟨-, h⟩ | ⟨h | h, -⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
    · exact .inl h
  rw [← continuousOn_univ, ← e]
  refine ContinuousOn.union_of_isClosed (h₂.continuousOn.congr fun s hs => if_pos hs)
    (continuousOn_const (c := x₀) |>.congr fun s hs => ?_) (isClosed_singleton.preimage h₁)
    ((isClosed_singleton.preimage h₁).union (hx.preimage h₂))
  by_cases h : s.1.1 = 1
  · rcases hs with hs | hs
    · exact absurd (hs.symm.trans h) zero_ne_one
    · exact (if_pos h).trans hs
  · exact if_neg h

/-- **The suspension of a cocycle.** -/
theorem exists_suspended_cocycle {x₀ : X} (hx : Cofibred ({x₀} : Set X)) (c : C(I × X, Y))
    (hc : IsCollapse (cylinderBase x₀) c) {n : ℕ} {φ : singularCochain X A n}
    (hφ : φ ∈ relativeCocycles ℤ X A {x₀} n) :
    ∃ ψ ∈ relativeCocycles ℤ Y A {c (0, x₀)} (n + 1), ∃ η : singularCochain (I × X) A n,
      singularCoboundary ℤ _ A n η = singularCochainMap ℤ A (n + 1) c ψ ∧
      singularCochainMap ℤ A n (.prodMk (.const _ 0) (.id X)) η = 0 ∧
      singularCochainMap ℤ A n (.prodMk (.const _ 1) (.id X)) η = φ ∧
      singularCochainMap ℤ A n (.prodMk (.id I) (.const _ x₀)) η = 0 := by
  have hS : Cofibred (cylinderBase x₀) := cofibred_endpoints.prod hx
  let ι : C(cylinderBase x₀, I × X) := (ContinuousMap.id _).restrict _
  let p : C(cylinderBase x₀, X) := ⟨cylinderBaseProj x₀, continuous_cylinderBaseProj hx.isClosed⟩
  let θ : singularCochain (cylinderBase x₀) A n := singularCochainMap ℤ A n p φ
  have hθ : θ ∈ relativeCocycles ℤ (cylinderBase x₀) A ∅ n :=
    ⟨singularCochainMap_mem_relativeCochains_of_mapsTo ℤ A n p (mapsTo_empty _ _) hφ.1,
      (singularCochainMap_singularCoboundary ℤ A n p φ).symm.trans
        ((congrArg _ hφ.2).trans (map_zero _))⟩
  have hv := singularCoboundary_extend_mem_relativeCocycles ℤ A (cylinderBase x₀) ∅ n hθ
  obtain ⟨z, hz⟩ := (relativeCohomology.bijective_map_of_isCollapse ℤ A hS c hc
    (x₀ := (0, x₀)) (.inl ⟨trivial, rfl⟩) (n + 1)
      (mapsTo_singleton_of_isCollapse hc (.inl ⟨trivial, rfl⟩))).2 (Submodule.Quotient.mk ⟨_, hv⟩)
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at hz
  obtain ⟨e, he, hez⟩ := mem_relativeCoboundaries_succ_iff.1 hz
  have key {Z : Type} [TopologicalSpace Z] (g : C(Z, I × X)) (g' : C(Z, cylinderBase x₀))
      (hg : ∀ z, g z = (g' z).1) :
      singularCochainMap ℤ A n g (singularCochainExtend ℤ A n ι θ + e) =
        singularCochainMap ℤ A n (p.comp g') φ := by
    obtain rfl : g = ι.comp g' := ContinuousMap.ext hg
    rw [map_add, singularCochainMap_comp, singularCochainMap_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply,
      singularCochainMap_singularCochainExtend n ι (restrict_id_injective _),
      mem_relativeCochains_iff_restrict_eq_zero.1 he, map_zero, add_zero]
  refine ⟨ψ, ψ.2, singularCochainExtend ℤ A n ι θ + e, ?_, ?_, ?_, ?_⟩
  · rw [map_add, hez]
    exact add_sub_cancel _ _
  · refine (key _ ⟨fun x => ⟨(0, x), .inr ⟨.inl rfl, trivial⟩⟩, by fun_prop⟩ fun _ => rfl).trans
      (singularCochainMap_eq_zero_of_mem_relativeCochains _ (fun x => ?_) hφ.1)
    exact if_neg zero_ne_one
  · refine (key _ ⟨fun x => ⟨(1, x), .inr ⟨.inr rfl, trivial⟩⟩, by fun_prop⟩ fun _ => rfl).trans ?_
    have h : p.comp ⟨fun x => ⟨(1, x), .inr ⟨.inr rfl, trivial⟩⟩, by fun_prop⟩ =
        ContinuousMap.id X := ContinuousMap.ext fun x => if_pos rfl
    rw [h, singularCochainMap_id, LinearMap.id_apply]
  · refine (key _ ⟨fun t => ⟨(t, x₀), .inl ⟨trivial, rfl⟩⟩, by fun_prop⟩ fun _ => rfl).trans
      (singularCochainMap_eq_zero_of_mem_relativeCochains _ (fun t => ?_) hφ.1)
    exact ite_self _

end FurtherNotions.CircleSymmetry
