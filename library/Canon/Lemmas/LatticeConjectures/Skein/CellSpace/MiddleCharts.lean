import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.CentreCharts
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.VertexChart

/-!
# Charts at the edges and the two-cells

If one of three changes of flags commutes with the other two, the triangles of each class under
the three glue to a sphere, a suspension: its corners are too many for a positive genus. So the
star of a middle of an edge and that of a centre of a two-cell are open three-spaces on any
plaquette curves, and with the charts at the vertices and at the centres of the three-cells the
space of a cellulation is locally Euclidean.

## Main results

* `LatticeConjectures.SimplexGluing.nonempty_link_sphere_of_commute`: the suspension.
* `LatticeConjectures.PlaquetteCurves.exists_middleChart`: charts where the coordinate of the
  edge or of the two-cell is positive.
* `LatticeConjectures.PlaquetteCurves.exists_chart`: every point of a cellulation has a chart.
-/

namespace LatticeConjectures.SimplexGluing

open Function Topology

variable {Φ : Type*} [Finite Φ] {c : Fin 4 → Φ → Φ} {ε : Φ → Bool}

/-- The link is a sphere when the third change commutes with the first and the second. -/
theorem nonempty_link_sphere_of_commute (hinv : ∀ i, Involutive (c i))
    (hε : ∀ i f, ε (c i f) = !ε f) (h₀ : ∀ f, c 0 (c 2 f) = c 2 (c 0 f))
    (h₁ : ∀ f, c 1 (c 2 f) = c 2 (c 1 f)) (K : Quotient (changeSetoid c {i | i ≠ 3})) :
    Nonempty (Link c K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let d := classChange c {i | i ≠ 3} K Fin.castSucc castSucc_ne_three
  obtain ⟨f₀, hf₀⟩ := Quotient.exists_rep K
  have : Nonempty (ClassFlag c {i | i ≠ 3} K) := ⟨⟨f₀, hf₀⟩⟩
  have hinv' : ∀ i, Involutive (d i) := fun i f => Subtype.ext (hinv _ f.1)
  have hε' : ∀ i (f : ClassFlag c {i | i ≠ 3} K), ε (d i f).1 = !ε f.1 := fun i f => hε _ f.1
  have himage : Fin.castSucc '' (Set.univ : Set (Fin 3)) = {i : Fin 4 | i ≠ 3} :=
    PlaquetteCurves.image_castSucc_ne.2.2.2
  have hconn : ∀ f g, changeSetoid d Set.univ f g := fun f g => by
    rw [changeSetoid_classChange_iff, himage]
    exact Quotient.exact (f.2.trans g.2.symm)
  refine FlagSurface.nonempty_homeomorph_sphere (ε := fun f : ClassFlag c {i | i ≠ 3} K => ε f.1)
    hinv' hε' hconn ?_
  obtain ⟨g, -, hg⟩ := FlagSurface.exists_isOfType_side
    (ε := fun f : ClassFlag c {i | i ≠ 3} K => ε f.1) hinv' hε' hconn
  have h12 := card_le_four_mul_classes d 1 2 (hinv' 1) (hinv' 2) fun f => Subtype.ext (h₁ f.1)
  have h02 := card_le_four_mul_classes d 0 2 (hinv' 0) (hinv' 2) fun f => Subtype.ext (h₀ f.1)
  have h01 : 0 < Nat.card (Quotient (changeSetoid d {j | j ≠ 2})) :=
    Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ ⟨f₀, hf₀⟩⟩, inferInstance⟩
  have e₀ : ({1, 2} : Set (Fin 3)) = {j | j ≠ 0} := by ext i; fin_cases i <;> simp
  have e₁ : ({0, 2} : Set (Fin 3)) = {j | j ≠ 1} := by ext i; fin_cases i <;> simp
  rw [e₀] at h12
  rw [e₁] at h02
  rw [Nat.card_sigma, Fin.sum_univ_three] at hg ⊢
  simp only [d] at *
  omega

/-- Where the coordinate of one entry is positive, the glued space is an open three-space if one
of the other three changes commutes with the remaining two. -/
theorem exists_starChart (hinv : ∀ i, Involutive (c i)) (hε : ∀ i f, ε (c i f) = !ε f)
    (σ : Fin 4 ≃ Fin 4) (h₀ : ∀ f, c (σ 0) (c (σ 2) f) = c (σ 2) (c (σ 0) f))
    (h₁ : ∀ f, c (σ 1) (c (σ 2) f) = c (σ 2) (c (σ 1) f)) (f : Φ) (t : stdSimplex ℝ (Fin 4))
    (ht : 0 < (t : Fin 4 → ℝ) (σ 3)) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → Space c, IsOpenEmbedding b ∧ mk c f t ∈ Set.range b := by
  let c' : Fin 4 → Φ → Φ := fun i => c (σ i)
  obtain ⟨e₁⟩ := nonempty_link_sphere_of_commute (c := c') (fun i => hinv _) (fun i => hε _) h₀ h₁
    (Quotient.mk _ f)
  obtain ⟨b, hb, hrange, -⟩ := exists_coneChart e₁
  obtain ⟨e, he⟩ := exists_homeomorph_reindex (c := c') (d := c) (Equiv.refl Φ) σ fun i g => rfl
  refine ⟨fun x => e (b x), e.isOpenEmbedding.comp hb, ?_⟩
  let u : stdSimplex ℝ (Fin 4) :=
    ⟨fun i => t.1 (σ i), fun i => t.2.1 _, (Equiv.sum_comp σ t.1).trans t.2.2⟩
  obtain ⟨x, hx⟩ : mk c' f u ∈ Set.range b := hrange ▸ ⟨f, u, rfl, ht, rfl⟩
  exact ⟨x, (congrArg e hx).trans (he f u t fun i => rfl)⟩

end LatticeConjectures.SimplexGluing

namespace LatticeConjectures.PlaquetteCurves

open SimplexGluing Topology

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)

/-- The changes of vertex and three-cell commute. -/
theorem change_zero_three (f : L.Flag) :
    L.change 0 (L.change 3 f) = L.change 3 (L.change 0 f) := by
  change L.otherEnd (f.1, !f.2) = ((L.otherEnd f).1, !(L.otherEnd f).2)
  rw [L.otherEnd_eq, L.otherEnd_eq]

/-- Where the coordinate of the edge or that of the two-cell is positive, the space of any
plaquette curves is an open three-space. -/
theorem exists_middleChart (f : L.Flag) (t : stdSimplex ℝ (Fin 4))
    (ht : 0 < (t : Fin 4 → ℝ) 1 ∨ 0 < (t : Fin 4 → ℝ) 2) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → L.cellulatedSpace,
      IsOpenEmbedding b ∧ L.toCellulatedSpace f t ∈ Set.range b := by
  rcases ht with ht | ht
  · exact exists_starChart L.involutive_change L.flagSign_change (Equiv.addRight 2)
      (fun g => (L.change_zero_two g).symm) (fun g => (L.change_zero_three g).symm) f t ht
  · exact exists_starChart L.involutive_change L.flagSign_change (Equiv.swap 2 3)
      (fun g => L.change_zero_three g) (fun g => L.change_one_three g) f t ht

/-- The space of a cellulation is locally Euclidean: every point lies in an open three-space. -/
theorem exists_chart [Finite V] [Fintype E] (hL : L.IsCellulation) (y : L.cellulatedSpace) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → L.cellulatedSpace,
      IsOpenEmbedding b ∧ y ∈ Set.range b := by
  obtain ⟨f, t, rfl⟩ := SimplexGluing.exists_mk_eq L.change y
  by_cases h3 : 0 < (t : Fin 4 → ℝ) 3
  · obtain ⟨b, hb, -, -, hmem⟩ := L.exists_centreCharts hL
    exact ⟨_, hb _, hmem f t h3⟩
  by_cases h0 : 0 < (t : Fin 4 → ℝ) 0
  · exact L.exists_vertexChart hL.1 f t h0
  refine L.exists_middleChart f t ?_
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  have hs : ∑ i, (t : Fin 4 → ℝ) i = 1 := t.2.2
  rw [Fin.sum_univ_four] at hs
  linarith

end LatticeConjectures.PlaquetteCurves
