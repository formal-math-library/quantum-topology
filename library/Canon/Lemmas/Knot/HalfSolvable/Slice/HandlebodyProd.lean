/-
The product of the standard solid with the circle as an oriented four-manifold.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.Pieces
import Canon.Lemmas.TopManifold.EuclideanEmbedding

/-!
# The standard solid times a circle

The interior of the product of the solid handlebody with the circle, the piece
`Knot.HalfSolvable.solidPiece g`, embeds openly in four-space, so the product is orientable.

## Main results

* `Surface.StandardSolid.exists_isOpenEmbedding_interior_prodCircle`,
  `nonempty_orientation_prodCircle`.
-/

open Set Metric Topology TopManifold

noncomputable section

namespace Surface.StandardSolid

/-- A point of the product is interior exactly when its first coordinate is interior in space. -/
theorem mem_interior_prodCircle_iff {g : ℕ} (x : Manifold3.smoothHandlebody g × Circle) :
    x ∈ manifoldInterior 4 (Manifold3.smoothHandlebody g × Circle) ↔
      (x.1 : EuclideanSpace ℝ (Fin 3)) ∈ interior (Manifold3.smoothHandlebody g) := by
  have hF : frontier (Manifold3.smoothHandlebody g) = standard g :=
    Manifold3.frontier_smoothHandlebody g
  have key : (x.1 : EuclideanSpace ℝ (Fin 3)) ∈ interior (Manifold3.smoothHandlebody g) ↔
      (x.1 : EuclideanSpace ℝ (Fin 3)) ∉ standard g := by
    rw [← hF, (Manifold3.isClosed_smoothHandlebody g).frontier_eq, mem_sdiff, not_and, not_not]
    exact ⟨fun h _ => h, fun h => h x.1.2⟩
  exact ⟨fun h => key.2 fun hc => h (Knot.HalfSolvable.mem_boundarySet_solidPiece.2 hc),
    fun h {_} hc => key.1 h (Knot.HalfSolvable.mem_boundarySet_solidPiece.1 hc)⟩

/-- **The interior of the product embeds openly in four-space.** -/
theorem exists_isOpenEmbedding_interior_prodCircle (g : ℕ) :
    ∃ f : ↥(manifoldInterior 4 (Manifold3.smoothHandlebody g × Circle)) →
      EuclideanSpace ℝ (Fin 4), IsOpenEmbedding f := by
  obtain ⟨p⟩ : Nonempty (Circle × ℝ ≃ₜ ({0}ᶜ : Set ℂ)) :=
    ⟨((Homeomorph.refl Circle).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd ℂ).symm⟩
  obtain ⟨e₃⟩ : Nonempty (EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])⟩
  obtain ⟨e₄⟩ : Nonempty ((ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])⟩
  have hp : IsOpenEmbedding fun u : Circle × ℝ => (p u : ℂ) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp p.isOpenEmbedding
  have hval : IsOpenEmbedding fun x : ↥(manifoldInterior 4
      (Manifold3.smoothHandlebody g × Circle)) =>
      (x.1.2, (x.1.1 : EuclideanSpace ℝ (Fin 3))) := by
    refine ⟨((IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp
      (Homeomorph.prodComm _ _).isEmbedding).comp IsEmbedding.subtypeVal, ?_⟩
    convert isOpen_univ.prod (isOpen_interior (s := Manifold3.smoothHandlebody g))
    ext ⟨θ, q⟩
    refine ⟨fun ⟨x, hx⟩ => ⟨trivial, ?_⟩, fun h => ?_⟩
    · rw [show q = (x.1.1 : EuclideanSpace ℝ (Fin 3)) from (congrArg Prod.snd hx).symm]
      exact (mem_interior_prodCircle_iff x.1).1 x.2
    · exact ⟨⟨(⟨q, interior_subset h.2⟩, θ), (mem_interior_prodCircle_iff _).2 h.2⟩, rfl⟩
  have hsplit : IsOpenEmbedding fun y : Circle × EuclideanSpace ℝ (Fin 3) =>
      ((y.1, (e₃ y.2).1), (e₃ y.2).2) :=
    ((Homeomorph.refl Circle).prodCongr e₃.toHomeomorph |>.trans
      (Homeomorph.prodAssoc Circle ℝ ℂ).symm).isOpenEmbedding
  exact ⟨_, e₄.toHomeomorph.isOpenEmbedding.comp
    ((hp.prodMap IsOpenEmbedding.id).comp (hsplit.comp hval))⟩

/-- **The solid times the circle is orientable.** -/
theorem nonempty_orientation_prodCircle (g : ℕ) :
    Nonempty (Orientation 4 (Manifold3.smoothHandlebody g × Circle)) := by
  obtain ⟨f, hf⟩ := exists_isOpenEmbedding_interior_prodCircle g
  exact nonempty_orientation_of_isOpenEmbedding_euclidean f hf

end Surface.StandardSolid
