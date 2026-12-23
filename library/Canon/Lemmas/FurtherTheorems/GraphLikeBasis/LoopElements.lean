/-
The elements of the loops of a lollipop tree commute.
-/
import Canon.Lemmas.FurtherTheory.GraphLike.Link
import Canon.Lemmas.Skein.CurveLink
import Canon.Skein.StripGraph

/-!
# The loops of a banded graph

A loop coloured one, the other edges coloured zero, has its states in the strip of the loop and the
disc of its vertex.  As the vertices have valence at most three, the states of two loops lie in
disjoint parts of the surface, and their elements commute in the skein algebra.

## Main results

* `FurtherTheorems.GraphLikeBasis.commute_of_isColouredSkein_single`.
-/

open scoped Manifold ContDiff
open Set Function Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE}

/-- The states of a loop coloured one lie in its strip and the disc of its vertex. -/
theorem subset_of_isState_single {e : Fin nE} {v : Fin nV} (hv : ∀ b, G.ends e b = v)
    {D : ∀ e', TemperleyLiebB.Diagram ((Pi.single e 1 : Fin nE → ℕ) e')
      ((Pi.single e 1 : Fin nE → ℕ) e')} {Z : Set F} (hZ : G.IsState (Pi.single e 1) D Z) :
    Z ⊆ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ G.disc v := by
  have key : ∀ e', Fin ((Pi.single e 1 : Fin nE → ℕ) e') → e' = e := fun e' k => by
    by_contra h
    exact (Fin.cast (Pi.single_eq_of_ne h 1) k).elim0
  intro x hx
  rcases hZ.1 hx with h | h
  · obtain ⟨w, hw⟩ := mem_iUnion.1 h
    obtain ⟨h, hh, -, -, -, k, -⟩ := hZ.2.2.2 w x ⟨hx, hw⟩
    obtain rfl : G.ends h.1 h.2 = w := (Finset.mem_filter.1 hh).2
    rw [key _ k, hv] at hw
    exact Or.inr hw
  · obtain ⟨e', he'⟩ := mem_iUnion.1 h
    obtain ⟨a | a, -⟩ := hZ.2.2.1 e' x ⟨hx, he'⟩ <;> exact Or.inl (key _ a ▸ he')

/-- The vertex of a loop is not univalent. -/
theorem card_halfEdges_ne_one {e : Fin nE} {v : Fin nV} (hv : ∀ b, G.ends e b = v) :
    (G.halfEdges v).card ≠ 1 := fun h1 => by
  have h : ({(e, false), (e, true)} : Finset (Fin nE × Bool)) ⊆ G.halfEdges v := by
    simp [Finset.insert_subset_iff, StripGraph.halfEdges, hv]
  have := Finset.card_le_card h
  simp [h1] at this

/-- Two loops have different vertices. -/
theorem ne_of_loops {e e' : Fin nE} (he : e ≠ e') {v w : Fin nV} (hv : ∀ b, G.ends e b = v)
    (hw : ∀ b, G.ends e' b = w) : v ≠ w := by
  rintro rfl
  have h : ({(e, false), (e, true), (e', false), (e', true)} : Finset (Fin nE × Bool)) ⊆
      Finset.univ.filter fun h : Fin nE × Bool => G.ends h.1 h.2 = v := by
    simp [Finset.insert_subset_iff, hv, hw]
  have := (Finset.card_le_card h).trans (G.valence_le v)
  simp [he] at this

/-- Two loops lie in disjoint parts of the surface. -/
theorem disjoint_of_loops {e e' : Fin nE} (he : e ≠ e') {v w : Fin nV} (hv : ∀ b, G.ends e b = v)
    (hw : ∀ b, G.ends e' b = w) : Disjoint (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ G.disc v)
      (G.strip e' '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ G.disc w) := by
  have hvw := ne_of_loops he hv hw
  have hstrip : ∀ e v w, (∀ b, G.ends e b = v) → v ≠ w → ∀ x,
      x ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) → x ∉ G.disc w := fun e v w hv hvw x hx hx' => by
    obtain ⟨b, hb, -⟩ := (G.strip_inter_disc e w).subset ⟨hx, hx'⟩
    exact hvw ((hv b).symm.trans hb)
  refine disjoint_left.2 fun x hx hx' => ?_
  rcases hx with hx | hx <;> rcases hx' with hx' | hx'
  · obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨q', hq', h⟩ := hx'
    exact he (G.strip_injective e e' q hq q' hq' h.symm).1
  · exact hstrip e v w hv hvw x hx hx'
  · exact hstrip e' w v hw hvw.symm x hx' hx
  · exact disjoint_left.1 (G.disjoint_disc v w hvw) hx hx'

/-- The states of two loops are disjoint. -/
theorem disjoint_of_isState_single {e e' : Fin nE} (he : e ≠ e') {v w : Fin nV}
    (hv : ∀ b, G.ends e b = v) (hw : ∀ b, G.ends e' b = w)
    {D : ∀ i, TemperleyLiebB.Diagram ((Pi.single e 1 : Fin nE → ℕ) i)
      ((Pi.single e 1 : Fin nE → ℕ) i)} {Z : Set F} (hZ : G.IsState (Pi.single e 1) D Z)
    {D' : ∀ i, TemperleyLiebB.Diagram ((Pi.single e' 1 : Fin nE → ℕ) i)
      ((Pi.single e' 1 : Fin nE → ℕ) i)} {Z' : Set F} (hZ' : G.IsState (Pi.single e' 1) D' Z') :
    Disjoint Z Z' :=
  (disjoint_of_loops he hv hw).mono (subset_of_isState_single hv hZ)
    (subset_of_isState_single hw hZ')

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {A : ℂˣ}

/-- The element of an edge coloured one is the class of a state. -/
theorem exists_isState_of_isColouredSkein_single {e : Fin nE} {x : SkeinAlgebra o ℂ A}
    (hx : G.IsColouredSkein o A (Pi.single e 1) x) : ∃ D Z, G.IsState (Pi.single e 1) D Z ∧
      ∃ W : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (W : Set (F × ℝ)) = Z ×ˢ Icc (-1) 1 ∧
        x = SkeinModule.mk (thickenedOrientation o) ℂ A W := by
  have hle : ∀ e', (Pi.single e 1 : Fin nE → ℕ) e' ≤ 1 := fun e' => by
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have := fun e' => FurtherTheory.subsingleton_diagram (hle e')
  obtain ⟨L, hL, rfl⟩ := hx
  let D : ∀ e', TemperleyLiebB.Diagram ((Pi.single e 1 : Fin nE → ℕ) e')
    ((Pi.single e 1 : Fin nE → ℕ) e') := fun e' => TemperleyLiebB.Diagram.id _
  obtain ⟨Z, hZ, hLZ⟩ := hL D
  refine ⟨D, Z, hZ, L D, hLZ, ?_⟩
  rw [Fintype.sum_subsingleton _ D,
    Finset.prod_eq_one fun e' _ => FurtherTheory.repr_jonesWenzl_le_one _ (hle e') (D e'), one_smul]

/-- **The elements of two loops commute.** -/
theorem commute_of_isColouredSkein_single {e e' : Fin nE} (he : e ≠ e')
    (hv : G.ends e false = G.ends e true) (hw : G.ends e' false = G.ends e' true)
    {x y : SkeinAlgebra o ℂ A} (hx : G.IsColouredSkein o A (Pi.single e 1) x)
    (hy : G.IsColouredSkein o A (Pi.single e' 1) y) : Commute x y := by
  obtain ⟨D, Z, hZ, W, hW, rfl⟩ := exists_isState_of_isColouredSkein_single hx
  obtain ⟨D', Z', hZ', W', hW', rfl⟩ := exists_isState_of_isColouredSkein_single hy
  refine SkeinAlgebra.commute_mk_of_disjoint o ℂ A ?_
  rw [hW, hW']
  exact (disjoint_of_isState_single he (Bool.forall_bool.2 ⟨rfl, hv.symm⟩)
    (Bool.forall_bool.2 ⟨rfl, hw.symm⟩) hZ hZ').mono (fst_image_prod_subset _ _)
      (fst_image_prod_subset _ _)

end FurtherTheorems.GraphLikeBasis
