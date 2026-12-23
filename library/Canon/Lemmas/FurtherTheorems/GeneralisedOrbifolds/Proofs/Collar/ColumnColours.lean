/-
The colours of the columns of a cylinder in a glued triangulated bordism.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.PrismColours
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.GluedPairs

/-!
# The colours of the columns

When the tetrahedra of a columnar cylinder in a glued triangulated bordism are straight, their
colours are those of the triangles of the in-end under them.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsColumnar.obj_eq_of_isStraight`: the colours.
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

omit h in
/-- The vertices of a face. -/
theorem vertex_mem_face (σ : K.toTriangulation.Simplex 3) {i j : Fin 4} (hij : i ≠ j) :
    σ.vertex j ∈ (σ.face i).1 :=
  Finset.mem_erase.2 ⟨fun e => hij (σ.vertex.injective e).symm, Finset.orderEmbOfFin_mem _ _ _⟩

omit h in
/-- The vertices of the face opposite the last vertex come before this one. -/
theorem lt_of_mem_face_last (σ : K.toTriangulation.Simplex 3)
    {v : Fin K.toTriangulation.numVertices} (hv : v ∈ (σ.face 3).1) : v < σ.vertex 3 := by
  obtain ⟨hne, hv⟩ := Finset.mem_erase.1 hv
  obtain ⟨j, rfl⟩ := (Set.ext_iff.1 (Finset.range_orderEmbOfFin σ.1 σ.2.2) v).2 hv
  exact lt_of_le_of_ne (σ.vertex.monotone (Fin.le_last j)) hne

/-- **Under a tetrahedron** there is the in-end, or a tetrahedron of the same column with a smaller
last vertex. -/
theorem IsColumnar.exists_under (σ : K.toTriangulation.Simplex 3) :
    (∃ e : Finset _, (σ.face 3).1 = e.image K.inVertex) ∨
      ∃ σ' : K.toTriangulation.Simplex 3, σ'.face 0 = σ.face 3 ∧ σ'.vertex 3 < σ.vertex 3 := by
  obtain ⟨x, rfl⟩ := (orbifoldTet K).surjective σ
  rcases hm : (orbifoldSystem K).mate (x, 0) with _ | b
  · rcases (mate_orbifoldSystem_eq_none_iff K (x, 0)).1 hm with ⟨e, -, hx⟩ | ⟨e, -, hx⟩
    · exact Or.inl ⟨e, hx.symm⟩
    · exfalso
      have h₀ := vertex_mem_face (orbifoldTet K x) (i := 3) (j := 0) (by decide)
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (hx.symm ▸ h₀)
      obtain ⟨u', hu'⟩ : (orbifoldTet K x).vertex 3 ∈ range K.outVertex := by
        by_contra hn
        exact absurd (h.lt_outVertex _ u hn) (hu.trans_lt (lt_of_mem_face_last _ h₀)).not_gt
      obtain rfl : u = u' := by
        rw [← h.map_outVertex u, hu, h.map_eq, ← hu', h.map_outVertex]
      exact (lt_of_mem_face_last _ h₀).ne (hu.symm.trans hu')
  · obtain ⟨hne, hf⟩ := (mate_orbifoldSystem K _ _).1 hm
    change (orbifoldTet K b.1).face b.2.rev = (orbifoldTet K x).face 3 at hf
    by_cases hb : b.2.rev = 0 ∨ b.2.rev = 3
    · rcases hb with hb | hb <;> rw [hb] at hf
      · exact Or.inr ⟨_, hf, lt_of_mem_face_last _ (hf ▸ vertex_mem_face _ (by decide))⟩
      · have h₀ : ∀ {σ σ' : K.toTriangulation.Simplex 3}, σ'.face 3 = σ.face 3 →
            σ.vertex 0 ≤ σ'.vertex 0 := fun {σ σ'} e => by
          obtain ⟨j, hj⟩ := (Set.ext_iff.1 (Finset.range_orderEmbOfFin σ.1 σ.2.2) _).2
            (Finset.mem_of_mem_erase (e ▸ vertex_mem_face σ' (i := 3) (j := 0) (by decide)))
          exact (σ.vertex.monotone (Fin.zero_le j)).trans_eq hj
        have h₃ := (h.vertex_eq_iff _ _).2 ((h₀ hf.symm).antisymm (h₀ hf))
        exact absurd (Subtype.ext ((Finset.insert_erase (Finset.orderEmbOfFin_mem _ _ 3)).symm.trans
          ((congrArg₂ insert h₃ (congrArg Subtype.val hf)).trans
            (Finset.insert_erase (Finset.orderEmbOfFin_mem _ _ 3))))) hne
    · obtain ⟨h₀, h₃⟩ := not_or.1 hb
      exact absurd (h.card_image_face_lt _ h₀ h₃)
        (by rw [hf, h.image_face _ (Or.inr rfl), h.card_image]; decide)

end Faces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S S' : BordismB.ExtendedSurface}
  {W₂ W : BordismB S.surface S'.surface} {τ : OrderedTriangulation S.surface}
  {τ' : OrderedTriangulation S'.surface}
  {K : BordismTriangulation (BordismB.cylinder S.surface) τ τ}
  {π : Fin K.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {t₂ : BordismTriangulation W₂ τ τ'} {t : BordismTriangulation W τ τ'}
  {j₁ : (BordismB.cylinder S.surface).carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  {g₁ : Fin K.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {d : (orbifoldSystem t).DualData C} {M₀ : τ.toTriangulation.Simplex 2 → C}
  {M₁ : τ'.toTriangulation.Simplex 2 → C}

/-- **The colours of straight columns** are those of the in-end. -/
theorem IsColumnar.obj_eq_of_isStraight (hK : IsColumnar K π)
    (h : IsGluedTriangulation j₁ j₂ K t₂ t g₁ g₂)
    (hd : HasSmoothEnds (S := halfMarked S τ M₀) (S' := halfMarked S' τ' M₁) (V := W) d)
    (hs : ∀ x, IsStraight d (h.tetEquiv (.inl x)) (d.obj (h.tetEquiv (.inl x), 0)))
    (x : Fin (orbifoldSystem K).card) {r : τ.toTriangulation.Simplex 2}
    (hr : (orbifoldTet K x).1.image π = r.1) : d.obj (h.tetEquiv (.inl x), 0) = M₀ r := by
  have hface : ∀ {x} {e : Finset (Fin K.toTriangulation.numVertices)} {i : Fin 4},
      ((orbifoldTet K x).face i).1 = e →
        ((orbifoldTet t (h.tetEquiv (.inl x))).face i).1 = e.image g₁ := fun he =>
    (face_tetEquiv_inl h _ _).trans (congrArg _ he)
  obtain ⟨v, hv⟩ : ∃ v, (orbifoldTet K x).vertex 3 = v := ⟨_, rfl⟩
  induction v using WellFoundedLT.induction generalizing x with
  | ind v ih =>
    rcases hK.exists_under (orbifoldTet K x) with ⟨e, hx⟩ | ⟨σ', hσ, hlt⟩
    · obtain rfl : e = r.1 := by
        rw [← hr, ← hK.image_face _ (Or.inr rfl), hx, Finset.image_image,
          show π ∘ K.inVertex = id from funext hK.map_inVertex, Finset.image_id]
      exact (obj_eq_of_hasSmoothEnds hd).1 _ r
        ((hface hx).trans (by rw [Finset.image_image, h.inVertex_eq]))
    · obtain ⟨y, rfl⟩ := (orbifoldTet K).surjective σ'
      refine (obj_eq_of_face_eq (d := d) (a := (h.tetEquiv (.inl x), 0))
        (b := (h.tetEquiv (.inl y), 3)) (Subtype.ext ?_)).trans ((congrFun (hs y).1 3).trans
          (ih _ (hv ▸ hlt) y ((hK.image_face _ (Or.inl rfl)).symm.trans
            ((congrArg (fun f => f.1.image π) hσ).trans
              ((hK.image_face _ (Or.inr rfl)).trans hr))) rfl))
      exact (hface (congrArg Subtype.val hσ.symm)).trans (hface rfl).symm

end FurtherTheorems.GeneralisedOrbifolds

end
