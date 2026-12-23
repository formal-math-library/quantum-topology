/-
Two gluings of a single tetrahedron.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Two gluings of one tetrahedron

The faces `0` and `2` of a tetrahedron can be glued to the faces `1` and `3` by the rotation of its
four corners, so that all corners become one vertex, or by folding along the edges `23` and `01`, so
that two vertices remain.
-/

namespace Published3

/-- The gluing of the faces `0` and `2` of one tetrahedron to its faces `1` and `3` by the map
`i ↦ i + 1` of the corners. -/
def rotationGluing : TetrahedralGluing Unit where
  partner f := ((), if f.2 = 0 ∨ f.2 = 2 then f.2 + 1 else f.2 - 1)
  vertexMap f := if f.2 = 0 ∨ f.2 = 2 then Equiv.addRight 1 else (Equiv.addRight 1)⁻¹
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The gluing of the faces `0` and `1` of one tetrahedron to each other by folding along their
common edge, and of its faces `2` and `3` likewise. -/
def foldedGluing : TetrahedralGluing Unit where
  partner f := ((), if f.2 = 0 ∨ f.2 = 2 then f.2 + 1 else f.2 - 1)
  vertexMap f := if f.2 = 0 ∨ f.2 = 1 then Equiv.swap 0 1 else Equiv.swap 2 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- Corners that are glued together give the same vertex. -/
theorem vertex_partner {τ : Type*} (g : TetrahedralGluing τ) (f : τ × Fin 4) {i : Fin 4}
    (hi : i ≠ f.2) : g.vertex (g.partner f).1 (g.vertexMap f i) = g.vertex f.1 i := by
  refine (Quot.sound ⟨f.2, ?_, rfl, fun k => ?_⟩).symm
  · simp [hi.symm]
  · simp [Pi.single_apply]

/-- The centre of a tetrahedron is not a vertex of the glued space. -/
theorem exists_ne_vertex {τ : Type*} [Nonempty τ] (g : TetrahedralGluing τ) :
    ∃ p : g.space, ∀ t i, g.vertex t i ≠ p := by
  let P (x : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Prop := ∃ i, (x.2 : Fin 4 → ℝ) i = 1
  have hP (x y) (hxy : g.Glued x y) : P x = P y := by
    obtain ⟨a, -, -, h⟩ := hxy
    exact propext ((exists_congr fun i => by rw [← h i]).trans
      ((g.vertexMap (x.1, a)).exists_congr_right (q := fun k => (y.2 : Fin 4 → ℝ) k = 1)))
  have h4 : (fun _ => 1 / 4 : Fin 4 → ℝ) ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_four]⟩
  refine ⟨Quot.mk _ ⟨Classical.arbitrary τ, _, h4⟩, fun t i h => ?_⟩
  have h' : P _ = P _ := congr_arg (Quot.lift P hP) h
  obtain ⟨j, hj⟩ := h'.mp ⟨i, by simp⟩
  exact absurd (show (1 / 4 : ℝ) = 1 from hj) (by norm_num)

end Published3
