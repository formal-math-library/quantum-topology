/-
Composition of oriented bordisms: the composite of the proofs and the official gluing.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Bordism.Glue

/-!
# Composition of oriented bordisms

The composite `Canon.Bordism.comp W W'` and the official `BordismB.glue` are the same operation, in
every dimension, along the bijection `Published2.Links.Bordism.officialEquiv` of the two types of
bordisms.

## Main results

* `Published2.Links.Bordism.isGluing_official_comp`: the composite is an official gluing of the two
  bordisms, by the inclusions of the two pieces.
* `Published2.Links.Bordism.official_comp_equiv_glue`: it is equivalent to the official glue.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Published2.Links.Bordism

variable {m : ℕ} {X Y Z : Canon.ClosedOrientedManifold m}

/-- A point lies off the outgoing boundary exactly when it does so in the official bordism. -/
theorem notMem_outSeam_official_iff (W : Canon.Bordism X Y) (w : W.carrier) :
    officialPoint W w ∉ (official W).outCollar '' {p | p.1.1 0 = 0} ↔
      w ∉ range fun y => W.outCollar (y, 0) := by
  rw [BordismB.IsGluing.mem_outSeam_iff]
  simp only [mem_range, BordismB.halfLineMk_zero]
  exact not_congr (exists_congr fun _ =>
    ⟨fun h => ((officialPoint W).injective h).symm, fun h => congrArg (officialPoint W) h.symm⟩)

/-- A point lies off the incoming boundary exactly when it does so in the official bordism. -/
theorem notMem_inSeam_official_iff (W : Canon.Bordism X Y) (w : W.carrier) :
    officialPoint W w ∉ (official W).inCollar '' {p | p.1.1 0 = 0} ↔
      w ∉ range fun x => W.inCollar (x, 0) := by
  rw [BordismB.IsGluing.mem_inSeam_iff]
  simp only [mem_range, BordismB.halfLineMk_zero]
  exact not_congr (exists_congr fun _ =>
    ⟨fun h => ((officialPoint W).injective h).symm, fun h => congrArg (officialPoint W) h.symm⟩)

variable (W : Canon.Bordism X Y) (W' : Canon.Bordism Y Z)

/-- The inclusion of the first of two bordisms in their composite, between the official bordisms. -/
def officialInl : (official W).carrier → (official (W.comp W')).carrier :=
  officialPoint (W.comp W') ∘ (W.gluing W').inl ∘ (officialPoint W).symm

/-- The inclusion of the second of two bordisms in their composite, between the official
bordisms. -/
def officialInr : (official W').carrier → (official (W.comp W')).carrier :=
  officialPoint (W.comp W') ∘ (W.gluing W').inr ∘ (officialPoint W').symm

/-- The bicollar of the common boundary is the seam of the composite. -/
theorem bicollar_official_comp :
    BordismB.bicollar (official W) (official W') (officialInl W W') (officialInr W W') =
      officialPoint (W.comp W') ∘ (W.gluing W').seam ∘ Prod.swap := by
  funext q
  show _ = officialPoint (W.comp W') ((W.gluing W').seam q.swap)
  unfold BordismB.bicollar Canon.Manifold.CollarGluing.seam
  rw [BordismB.halfLineMk_eq, BordismB.halfLineMk_eq]
  by_cases hq : q.1 ≤ 0
  · rw [if_pos hq, if_pos (show q.swap.2 ≤ 0 from hq)]
    rfl
  · rw [if_neg hq, if_neg (show ¬q.swap.2 ≤ 0 from hq)]
    rfl

/-- **Composition of bordisms.**  The composite of two bordisms of the proofs is a gluing of them in
the official sense, by the inclusions of the two pieces. -/
theorem isGluing_official_comp :
    BordismB.IsGluing (official W) (official W') (official (W.comp W')) (officialInl W W')
      (officialInr W W') := by
  have hp {A B : Canon.ClosedOrientedManifold m} (V : Canon.Bordism A B) :
      Continuous (officialPoint V) := (officialDiffeomorph V).continuous
  have hs {A B : Canon.ClosedOrientedManifold m} (V : Canon.Bordism A B) :
      Continuous (officialPoint V).symm := (officialDiffeomorph V).symm.continuous
  refine BordismB.IsGluing.mk ((hp _).comp ((W.gluing W').continuous_inl.comp (hs W)))
    ((hp _).comp ((W.gluing W').continuous_inr.comp (hs W')))
    ((officialPoint _).injective.comp
      ((W.gluing W').inl_injective.comp (officialPoint W).symm.injective))
    ((officialPoint _).injective.comp
      ((W.gluing W').inr_injective.comp (officialPoint W').symm.injective))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨1, one_pos, fun p _ => rfl⟩ ⟨1, one_pos, fun p _ => rfl⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨x, rfl⟩ := (officialPoint (W.comp W')).surjective x
    obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := (W.gluing W').exists_inl_or_inr x
    exacts [.inl ⟨officialPoint W w, rfl⟩, .inr ⟨officialPoint W' w, rfl⟩]
  · intro w₁ w₂
    obtain ⟨w₁, rfl⟩ := (officialPoint W).surjective w₁
    obtain ⟨w₂, rfl⟩ := (officialPoint W').surjective w₂
    refine (officialPoint (W.comp W')).injective.eq_iff.trans
      ((W.gluing W').inl_eq_inr_iff.trans (exists_congr fun y => ?_))
    rw [BordismB.halfLineMk_zero]
    exact and_congr ⟨fun h => congrArg (officialPoint W) h, fun h => (officialPoint W).injective h⟩
      ⟨fun h => congrArg (officialPoint W') h, fun h => (officialPoint W').injective h⟩
  · intro w hw
    obtain ⟨w, rfl⟩ := (officialPoint W).surjective w
    exact isLocalDiffeomorphAt_officialPoint (V := W.comp W')
      ((W.gluing W').isLocalDiffeomorphAt_inl ((notMem_outSeam_official_iff W w).1 hw))
  · intro w hw
    obtain ⟨w, rfl⟩ := (officialPoint W).surjective w
    have hw' := (notMem_outSeam_official_iff W w).1 hw
    exact (preservesAt_officialPoint_iff (V := W.comp W')
      (((W.gluing W').isLocalDiffeomorphAt_inl hw').mdifferentiableAt (by simp))).2
      ((W.gluing W').preservesOrientationAt_inl (hc₁ := W.isOrientationPreserving_gluing₁ W')
        (hc₂ := W.isOrientationReversing_gluing₂ W') hw')
  · intro w hw
    obtain ⟨w, rfl⟩ := (officialPoint W').surjective w
    exact isLocalDiffeomorphAt_officialPoint (V := W.comp W')
      ((W.gluing W').isLocalDiffeomorphAt_inr ((notMem_inSeam_official_iff W' w).1 hw))
  · intro w hw
    obtain ⟨w, rfl⟩ := (officialPoint W').surjective w
    have hw' := (notMem_inSeam_official_iff W' w).1 hw
    exact (preservesAt_officialPoint_iff (V := W.comp W')
      (((W.gluing W').isLocalDiffeomorphAt_inr hw').mdifferentiableAt (by simp))).2
      ((W.gluing W').preservesOrientationAt_inr (hc₁ := W.isOrientationPreserving_gluing₁ W')
        (hc₂ := W.isOrientationReversing_gluing₂ W') hw')
  · intro y
    rw [bicollar_official_comp]
    exact (((Diffeomorph.prodComm 𝓘(ℝ) (𝓡 m) ℝ Y.carrier ∞).isLocalDiffeomorph _).comp _ _
      ((W.gluing W').isLocalDiffeomorph_seam _)).comp _ _
        ((officialDiffeomorph (W.comp W')).isLocalDiffeomorph _)

/-- The composite of two bordisms of the proofs is equivalent to the official glue of the two, for
bordisms of every dimension. -/
theorem official_comp_equiv_glue :
    (official (W.comp W')).Equiv ((official W).glue (official W')) :=
  (isGluing_official_comp W W').equiv (BordismB.isGluing_glue _ _)

end Published2.Links.Bordism

end
