/-
The columns of a triangulated cylinder in a glued bordism.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.ColumnColours

/-!
# Columns in a glued bordism

Let a cylinder whose tetrahedra stand in columns be glued to the in-end of a bordism.  The face `3`
of each of its tetrahedra is glued, to the next tetrahedron of the column or to one of the bordism.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsColumnar.exists_over`: the next tetrahedron.
-/

open Set DefectTQFT FieldTheoryResults.Orbifold
open scoped Manifold

namespace FurtherTheorems.GeneralisedOrbifolds

variable {M N : BordismB.ClosedOrientedManifold 2} {τ : OrderedTriangulation M}
  {K : BordismTriangulation (BordismB.cylinder M) τ τ}
  {π : Fin K.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices} (hK : IsColumnar K π)

include hK

/-- The last vertex of a tetrahedron is not at the in-end. -/
theorem IsColumnar.vertex_notMem (σ : K.toTriangulation.Simplex 3) :
    σ.vertex 3 ∉ range K.inVertex := by
  rintro ⟨v, hv⟩
  have hlt : σ.vertex 0 < σ.vertex 3 := σ.vertex.strictMono (by decide)
  obtain ⟨w, hw⟩ : σ.vertex 0 ∈ range K.inVertex := by
    by_contra hn
    exact (hK.inVertex_lt _ v hn).not_gt (hv ▸ hlt)
  have := hK.map_eq σ
  rw [← hv, ← hw, hK.map_inVertex, hK.map_inVertex] at this
  exact hlt.ne (hw.symm.trans ((congrArg _ this).trans hv))

/-- The tetrahedron over another one has a larger last vertex. -/
theorem IsColumnar.lt_of_mate {x : Fin (orbifoldSystem K).card}
    {b : Fin (orbifoldSystem K).card × Fin 4} (hb : (orbifoldSystem K).mate (x, 3) = some b) :
    b.2 = 0 ∧ (orbifoldTet K x).vertex 3 < (orbifoldTet K b.1).vertex 3 := by
  obtain ⟨hne, hf⟩ := (mate_orbifoldSystem K _ _).1 hb
  change (orbifoldTet K b.1).face b.2.rev = (orbifoldTet K x).face 0 at hf
  by_cases hj : b.2.rev = 0 ∨ b.2.rev = 3
  · rcases hj with hj | hj <;> rw [hj] at hf
    · have h₃ : ∀ {σ σ' : K.toTriangulation.Simplex 3}, σ'.face 0 = σ.face 0 →
          σ'.vertex 3 ≤ σ.vertex 3 := fun {σ σ'} e => by
        obtain ⟨j, hj⟩ := (Set.ext_iff.1 (Finset.range_orderEmbOfFin σ.1 σ.2.2) _).2
          (Finset.mem_of_mem_erase (e ▸ vertex_mem_face σ' (i := 0) (j := 3) (by decide)))
        exact hj.symm.trans_le (σ.vertex.monotone (Fin.le_last j))
      have h₀ := (hK.vertex_eq_iff _ _).1 ((h₃ hf).antisymm (h₃ hf.symm))
      exact absurd (Subtype.ext ((Finset.insert_erase (Finset.orderEmbOfFin_mem _ _ 0)).symm.trans
        ((congrArg₂ insert h₀ (congrArg Subtype.val hf)).trans
          (Finset.insert_erase (Finset.orderEmbOfFin_mem _ _ 0))))) hne
    · exact ⟨Fin.rev_injective hj, lt_of_mem_face_last _ (hf ▸ vertex_mem_face _ (by decide))⟩
  · obtain ⟨h₀, h₃⟩ := not_or.1 hj
    exact absurd (hK.card_image_face_lt _ h₀ h₃)
      (by rw [hf, hK.image_face _ (Or.inl rfl), hK.card_image]; decide)

variable {V W : BordismB M N} {τ' : OrderedTriangulation N} {t₂ : BordismTriangulation V τ τ'}
  {t : BordismTriangulation W τ τ'} {j₁ : (BordismB.cylinder M).carrier → W.carrier}
  {j₂ : V.carrier → W.carrier}
  {g₁ : Fin K.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}

/-- **Over a tetrahedron of a column** there is another tetrahedron of the whole bordism; if it is
one of the column, its last vertex is larger. -/
theorem IsColumnar.exists_over (h : IsGluedTriangulation j₁ j₂ K t₂ t g₁ g₂)
    (x : Fin (orbifoldSystem K).card) :
    ∃ b, (orbifoldSystem t).mate (h.tetEquiv (.inl x), 3) = some b ∧ h.tetEquiv (.inl x) ≠ b.1 ∧
      ∀ y, b.1 = h.tetEquiv (.inl y) →
        b.2 = 0 ∧ (orbifoldTet K x).vertex 3 < (orbifoldTet K y).vertex 3 := by
  rcases hm : (orbifoldSystem t).mate (h.tetEquiv (.inl x), 3) with _ | ⟨b, j⟩
  · exfalso
    have hv : g₁ ((orbifoldTet K x).vertex 3) ∈
        ((orbifoldTet t (h.tetEquiv (.inl x))).face (3 : Fin 4).rev).1 := by
      rw [face_tetEquiv_inl]
      exact Finset.mem_image_of_mem g₁ (vertex_mem_face _ (by decide))
    rcases (mate_orbifoldSystem_eq_none_iff t _).1 hm with ⟨e, -, hx⟩ | ⟨e, -, hx⟩ <;>
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (hx.symm ▸ hv)
    · rw [h.inVertex_eq] at hu
      exact hK.vertex_notMem _ ⟨u, h.isAmalgam.strictMono₀.injective hu⟩
    · rw [h.outVertex_eq] at hu
      obtain ⟨w, -, hw⟩ := h.isAmalgam.inter _ _ hu.symm
      exact h.isFull_right.ne _ _ hw
  · refine ⟨_, rfl, fun e => ?_, ?_⟩
    · exact ((mate_orbifoldSystem t _ _).1 hm).1 (congrArg _ e.symm)
    · rintro y rfl
      exact hK.lt_of_mate ((mate_left h (x, 3) (y, j)).1 hm)

end FurtherTheorems.GeneralisedOrbifolds
