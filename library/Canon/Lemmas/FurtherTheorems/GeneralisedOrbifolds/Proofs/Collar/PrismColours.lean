/-
Straight colours of a triangulated cylinder in columns.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Prism
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Straight
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.ColouredSystem

/-!
# Straight colours of a columnar cylinder

When the tetrahedra of a triangulated cylinder stand in columns over the triangles of its ends, the
first and the last face of each lie over the whole triangle and the other two over an edge.  So for
colours of the triangles every tetrahedron can be straight with the colour of the triangle under it.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsStraight d x Y`: a straight tetrahedron of coloured data.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsColumnar.image_face`,
  `FurtherTheorems.GeneralisedOrbifolds.IsColumnar.card_image_face_lt`: what lies under the faces.
* `FurtherTheorems.GeneralisedOrbifolds.IsColumnar.exists_isStraight`: the straight colours.
-/

open Set Function CategoryTheory MonoidalCategory DefectTQFT FieldTheoryResults.Orbifold DGGPR
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Faces

variable {M : BordismB.ClosedOrientedManifold 2} {τ : OrderedTriangulation M}
  {K : BordismTriangulation (BordismB.cylinder M) τ τ}
  {π : Fin K.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices} (h : IsColumnar K π)

include h

/-- The first and the last face of a tetrahedron lie over the whole triangle. -/
theorem IsColumnar.image_face (σ : K.toTriangulation.Simplex 3) {i : Fin 4} (hi : i = 0 ∨ i = 3) :
    (σ.face i).1.image π = σ.1.image π := by
  refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _)) fun u hu => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
  by_cases e : v = σ.vertex i
  · have hne : σ.vertex i.rev ≠ σ.vertex i := fun e => by
      rcases hi with rfl | rfl <;> exact absurd (σ.vertex.injective e) (by decide)
    refine Finset.mem_image.2 ⟨σ.vertex i.rev, Finset.mem_erase.2
      ⟨hne, Finset.orderEmbOfFin_mem _ _ _⟩, ?_⟩
    rcases hi with rfl | rfl
    exacts [(h.map_eq σ).symm.trans (congrArg π e).symm, (h.map_eq σ).trans (congrArg π e).symm]
  · exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨e, hv⟩)

/-- The other faces of a tetrahedron lie over an edge. -/
theorem IsColumnar.card_image_face_lt (σ : K.toTriangulation.Simplex 3) {i : Fin 4} (h₀ : i ≠ 0)
    (h₃ : i ≠ 3) : ((σ.face i).1.image π).card < 3 := by
  have hmem : ∀ j, i ≠ j → σ.vertex j ∈ (σ.face i).1 := fun j hj =>
    Finset.mem_erase.2 ⟨fun e => hj (σ.vertex.injective e).symm, Finset.orderEmbOfFin_mem _ _ _⟩
  refine lt_of_le_of_ne (Finset.card_image_le.trans_eq (σ.face i).2.2) fun e => ?_
  have hinj := Finset.card_image_iff.1 (e.trans (σ.face i).2.2.symm)
  exact absurd (σ.vertex.injective (hinj (hmem 0 h₀) (hmem 3 h₃) (h.map_eq σ))) (by decide)

end Faces

/-- A tetrahedron of a coloured system is **straight** with the strand `Y`. -/
def IsStraight {C : Type u} [Category.{v} C] [MonoidalCategory C] {W : Type} [TopologicalSpace W]
    {B : Set W} {T : TetraSystem W B} (d : T.DualData C) (x : Fin T.card) (Y : C) : Prop :=
  (fun j => d.obj (x, j)) = straightColours Y ∧ Arrow.mk (d.coupon x) = straightCoupon Y

/-- **The straight colours of a columnar cylinder** for colours of the triangles of its ends. -/
theorem IsColumnar.exists_isStraight {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {S : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
    {K : BordismTriangulation (BordismB.cylinder S.surface) τ τ}
    {π : Fin K.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
    (h : IsColumnar K π) (Y : τ.toTriangulation.Simplex 2 → C) :
    ∃ d : (orbifoldSystem K).DualData C,
      HasSmoothEnds (S := halfMarked S τ Y) (S' := halfMarked S τ Y)
        (V := BordismB.cylinder S.surface) d ∧
      ∀ x r, (orbifoldTet K x).1.image π = r.1 → IsStraight d x (Y r) := by
  let under : Fin (orbifoldSystem K).card → τ.toTriangulation.Simplex 2 := fun x =>
    ⟨(orbifoldTet K x).1.image π, h.image_mem _, h.card_image _⟩
  have hfloor : ∀ (Z : C) {j : Fin 4}, j.rev = 0 ∨ j.rev = 3 → straightColours Z j = Z :=
    fun Z j hj => by
      fin_cases j
      exacts [rfl, absurd hj (by decide), absurd hj (by decide), rfl]
  have hwall : ∀ (Z : C) {j : Fin 4}, ¬(j.rev = 0 ∨ j.rev = 3) → straightColours Z j = 𝟙_ C :=
    fun Z j hj => by
      fin_cases j
      exacts [absurd (by decide) hj, rfl, rfl, absurd (by decide) hj]
  -- a face over a whole triangle has its colour
  have hobj : ∀ (a : Fin (orbifoldSystem K).card × Fin 4) (r : τ.toTriangulation.Simplex 2),
      ((orbifoldTet K a.1).face a.2.rev).1.image π = r.1 →
        straightColours (Y (under a.1)) a.2 = Y r := fun a r hr => by
    by_cases ha : a.2.rev = 0 ∨ a.2.rev = 3
    · exact (hfloor _ ha).trans (congrArg Y (Subtype.ext ((h.image_face _ ha).symm.trans hr)))
    · obtain ⟨h₀, h₃⟩ := not_or.1 ha
      exact absurd (h.card_image_face_lt _ h₀ h₃) (by rw [hr, r.2.2]; decide)
  have hport : ∀ (Z : C) (x : Fin (orbifoldSystem K).card) (top : Bool),
      straightColours Z ((orbifoldSystem K).port x top 0) ⊗
        straightColours Z ((orbifoldSystem K).port x top 1) = 𝟙_ C ⊗ Z := fun Z x top => by
    unfold TetraSystem.port
    split_ifs <;> rfl
  have harrow : ∀ {P Q R : C} (e : P = Q) (_ : P = R), Arrow.mk (eqToHom e) = Arrow.mk (𝟙 R) := by
    rintro P _ _ rfl rfl
    rfl
  let d : (orbifoldSystem K).DualData C :=
    { obj := fun a => straightColours (Y (under a.1)) a.2
      obj_mate := fun a b hab => by
        have hf := ((mate_orbifoldSystem K a b).1 hab).2
        by_cases ha : a.2.rev = 0 ∨ a.2.rev = 3
        · exact (hfloor _ ha).trans (hobj b _ (by rw [hf, h.image_face _ ha])).symm
        · refine (hwall _ ha).trans (hwall _ fun hb => ?_).symm
          obtain ⟨h₀, h₃⟩ := not_or.1 ha
          exact absurd (h.card_image_face_lt _ h₀ h₃)
            (by rw [← hf, h.image_face _ hb, h.card_image]; decide)
      coupon := fun x => eqToHom ((hport _ x false).trans (hport _ x true).symm) }
  refine ⟨d, hasSmoothEnds_halfMarked K (fun a r hr => hobj a r ?_) fun a r hr => hobj a r ?_,
    fun x r hr => ?_⟩
  · rw [hr, Finset.image_image, show π ∘ K.inVertex = id from funext h.map_inVertex,
      Finset.image_id]
  · rw [hr, Finset.image_image, show π ∘ K.outVertex = id from funext h.map_outVertex,
      Finset.image_id]
  · obtain rfl : under x = r := Subtype.ext hr
    exact ⟨rfl, harrow ((hport _ x false).trans (hport _ x true).symm) (hport _ x false)⟩

end FurtherTheorems.GeneralisedOrbifolds

end
