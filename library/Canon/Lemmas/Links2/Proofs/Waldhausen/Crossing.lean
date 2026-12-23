import Canon.Bridge.Proofs.Export.Waldhausen.PinchedCrossingOlder
import Canon.Lemmas.Links2.LocalTransversality

/-!
# Crossing surfaces

In a crossing `Canon.Crossing` of the proofs the coordinates run through the interval `(-1, 1)`,
and in one of the published definition, `Export.SurfaceCrossing`, through the line. The sets of the
former need not be surfaces. For surfaces without boundary, the two kinds of crossings correspond
one to one.

## Main results

* `Published2.Links.Waldhausen.bijective_ofOther`
* `Published2.Links.Waldhausen.isLocallyTransverse`
-/

open Set TopManifold Export Export.SurfaceCrossing

namespace Published2.Links.Waldhausen

variable {X : Type*} [TopologicalSpace X] {S T O : Set X}

/-- **The crossings of two surfaces without boundary are those of the published definition**, by
the increasing odd map of the line onto `(-1, 1)` in each coordinate. -/
theorem bijective_ofOther (hS : IsTopologicalManifold 2 (S ∩ O : Set X))
    (hS₀ : boundary 2 (S ∩ O : Set X) = ∅) (hT : IsTopologicalManifold 2 (T ∩ O : Set X))
    (hT₀ : boundary 2 (T ∩ O : Set X) = ∅) :
    Function.Bijective fun C : Canon.Crossing S T O => ofOther C hS hS₀ hT hT₀ := by
  have h₀ : squeeze.symm ⟨0, by simp⟩ = 0 := by rw [← Export.squeeze_zero, squeeze.symm_apply_apply]
  constructor
  · intro C C' h
    have hl : C.left = C'.left := funext fun ⟨x, t⟩ => by
      obtain ⟨t, rfl⟩ := squeeze.surjective t
      exact DFunLike.congr_fun (congrArg (fun D => D.left.toFun) h) (x, t)
    have hr : C.right = C'.right := funext fun ⟨x, t⟩ => by
      obtain ⟨t, rfl⟩ := squeeze.surjective t
      exact DFunLike.congr_fun (congrArg (fun D => D.right.toFun) h) (x, t)
    have ht : C.tube = C'.tube := funext fun ⟨p, a, b⟩ => by
      obtain ⟨a, rfl⟩ := squeeze.surjective a
      obtain ⟨b, rfl⟩ := squeeze.surjective b
      exact congrFun (congrArg (fun D => D.tube) h) (p, a, b)
    cases C
    cases C'
    simp only at hl hr ht
    subst hl hr ht
    rfl
  · intro D
    refine ⟨{
      left := fun q => D.left.toFun (q.1, squeeze.symm q.2)
      right := fun q => D.right.toFun (q.1, squeeze.symm q.2)
      tube := fun q => D.tube (q.1, squeeze.symm q.2.1, squeeze.symm q.2.2)
      isCompact_inter := D.isCompact_inter
      isOpenEmbedding_left := D.left.isOpenEmbedding.comp
        ((Homeomorph.refl _).prodCongr squeeze.symm).isOpenEmbedding
      isOpenEmbedding_right := D.right.isOpenEmbedding.comp
        ((Homeomorph.refl _).prodCongr squeeze.symm).isOpenEmbedding
      isOpenEmbedding_tube := D.isOpenEmbedding_tube.comp
        ((Homeomorph.refl _).prodCongr (squeeze.symm.prodCongr squeeze.symm)).isOpenEmbedding
      left_zero := fun x => by rw [h₀]; exact D.left.zero x
      right_zero := fun x => by rw [h₀]; exact D.right.zero x
      tube_zero := fun p => by rw [h₀]; exact D.tube_zero p
      range_left := range_subset_iff.2 fun q => D.range_left (mem_range_self _)
      range_right := range_subset_iff.2 fun q => D.range_right (mem_range_self _)
      left_tube := fun p a b => by simp only [h₀]; exact D.left_tube p _ _
      right_tube := fun p a b => by simp only [h₀]; exact D.right_tube p _ _ }, ?_⟩
    obtain ⟨_, _, _, _, ⟨l, _, _⟩, ⟨r, _, _⟩, t, _, _, _, _, _, _, _⟩ := D
    simp only [ofOther, squeeze.symm_apply_apply]
    rfl

/-- **Two sets that cross are locally transverse**, of codimension one, when their common part is
locally Euclidean. -/
theorem isLocallyTransverse (C : Canon.Crossing S T O) {m : ℕ}
    (h : ∀ p : (S ∩ T ∩ O : Set X),
      ∃ ψ : OpenPartialHomeomorph (S ∩ T ∩ O : Set X) (EuclideanSpace ℝ (Fin m)), p ∈ ψ.source) :
    IsLocallyTransverse 1 1 (S ∩ O) (T ∩ O) := by
  refine isLocallyTransverse_one_one_iff.2 fun p hp => ?_
  obtain ⟨ψ, hψ⟩ := h ⟨p, ⟨hp.1.1, hp.2.1⟩, hp.1.2⟩
  obtain ⟨φ, hφ, h⟩ := exists_chart_of_product (S := S ∩ O) (T := T ∩ O)
    (e := fun q : (S ∩ T ∩ O : Set X) × ℝ × ℝ => C.tube (q.1, squeeze q.2.1, squeeze q.2.2))
    (C.isOpenEmbedding_tube.comp
      ((Homeomorph.refl _).prodCongr (squeeze.prodCongr squeeze)).isOpenEmbedding)
    (fun w a b => by
      have h : ∀ t, (squeeze t : ℝ) = 0 ↔ t = 0 := fun t => by
        rw [← squeeze.injective.eq_iff (a := t), Export.squeeze_zero, Subtype.ext_iff]
      rw [mem_inter_iff, mem_inter_iff, C.tube_mem_left, C.tube_mem_right, h, h,
        and_iff_left (C.tube_mem _), and_iff_left (C.tube_mem _)]
      exact ⟨Iff.rfl, Iff.rfl⟩) ψ hψ
  refine ⟨m, φ, ?_, h⟩
  simpa only [Export.squeeze_zero, C.tube_zero] using hφ

end Published2.Links.Waldhausen
