/-
Chain maps that are equal in every homological degree have one map on homology.
-/
import Canon.Lemmas.FloerLinks.FoamKom

/-!
# Chain maps of two declared degrees

A chain map that shifts the quantum degree by two different numbers vanishes on homogeneous
chains.  So chain maps that are equal in every homological degree have one map on homology,
whatever the degrees declared.

## Main results

* `FloerLinks.FlatMap.homologyMap_eq_of_toFun_eq`: they have one map on homology.
-/

noncomputable section

open GlFoam FoamCat
open scoped TensorProduct

namespace FloerLinks.FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {D D' : DrawnDiagram} {d d' : ℤ}

set_option maxHeartbeats 1000000 in
/-- **Chain maps with the same components have one map on homology.** -/
theorem homologyMap_eq_of_toFun_eq {f : GradedChainMap N D D' d} {g : GradedChainMap N D D' d'}
    (h : ∀ i, f.toFun i = g.toFun i) : f.homologyMap k = g.homologyMap k := by
  by_cases hd : d = d'
  · exact FoamKom.homologyMap_eq_of_isHomotopic (FoamKom.isHomotopic_of_eq hd h)
  refine KhR.ext_mk fun i j y => ?_
  have zero : ∀ {x}, x ∈ D.chainPart N ℤ i j → f.toFun i x = 0 := fun {x} hx =>
    Submodule.disjoint_def.1
      ((D'.iSupIndep_chainPart N ℤ i).pairwiseDisjoint (fun e => hd (add_left_cancel e))) _
      (f.shifts i j x hx) (h i ▸ g.shifts i j x hx)
  have van : ∀ {e : ℤ} (u : GradedChainMap N D D' e), (∀ x ∈ D.chainPart N ℤ i j, u.toFun i x = 0) →
      ∀ w ∈ D.specialPart N ℤ k i j, u.specialMap k i w = 0 := fun u hu w hy => by
    unfold DrawnDiagram.specialPart at hy
    rw [Submodule.baseChange_eq_span] at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
      show u.specialMap k i (1 ⊗ₜ[ℤ] Submodule.Quotient.mk z) = 0
      rw [GradedChainMap.specialMap_tmul_mk, hu z hz, Submodule.Quotient.mk_zero,
        TensorProduct.tmul_zero]
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  rw [GradedChainMap.homologyMap_class, GradedChainMap.homologyMap_class]
  rw [show f.cycleMap k i j y = 0 from Subtype.ext (van f (fun x hx => zero hx) _ y.2.1),
    show g.cycleMap k i j y = 0 from Subtype.ext (van g (fun x hx => h i ▸ zero hx) _ y.2.1),
    Submodule.Quotient.mk_zero, Submodule.Quotient.mk_zero]
  exact (LinearMap.map_zero _).trans (LinearMap.map_zero _).symm

end FloerLinks.FlatMap

end
