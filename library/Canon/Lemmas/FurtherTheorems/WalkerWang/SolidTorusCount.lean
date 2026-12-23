/-
Cellulations of the solid torus.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.OneTorus
import Canon.Lemmas.FurtherTheorems.WalkerWang.SolidTorusModel
import Canon.FurtherNotions.BoundaryStrings.Region

/-!
# Cellulations of the solid torus

The vertices and the two-cells of a lattice with smooth boundary in a solid torus are one less than
its edges and the pieces of the cut surface.

## Main results

* `FurtherTheorems.WalkerWang.finite_cells`: a lattice has finitely many two-cells.
* `FurtherTheorems.WalkerWang.card_add_sum_genus_eq`: the count for any plaquette curves.
* `FurtherTheorems.WalkerWang.card_add_one_eq`: the count for the solid torus.
-/

open CombinatorialMapB Function LatticeConjectures LatticeConjectures.PlaquetteCurves
  LatticeConjectures.SimplexGluing FurtherNotions.BoundaryStrings Set Topology

namespace FurtherTheorems.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

include L in
/-- A lattice has finitely many two-cells. -/
theorem finite_cells : Finite P :=
  Finite.of_injective L.start fun p q hpq => by
    obtain ⟨r, -, hr⟩ := L.cover (L.start p)
    rw [hr p ⟨0, Or.inl rfl⟩, hr q ⟨0, Or.inl hpq.symm⟩]

/-- **The count of genera.**  The surfaces of triangles round the centres of the three-cells are
closed surfaces, whose genera add up to `E + C - V - P`. -/
theorem card_add_sum_genus_eq (h : ∀ d, L.HasPassage d)
    [Fintype (Quotient (changeSetoid L.change {i | i ≠ 3}))] :
    ∃ g : Quotient (changeSetoid L.change {i | i ≠ 3}) → ℕ,
      (∀ K, Surface.IsOfType (Link L.change K) (g K) 0 0) ∧
      Nat.card V + Nat.card P + ∑ K, g K = Nat.card E + Nat.card (Quot L.AreAdjacent) := by
  classical
  have : Finite V := Finite.of_surjective Γ.vert Γ.vert_surjective
  have := Fintype.ofSurjective Γ.edge Γ.edge_surjective
  have := finite_cells L
  have hlink := L.hasConnectedLinks h
  have hmid := L.mid_ne_zero_of_hasPassage h
  obtain ⟨h12, h02, h01, huniv⟩ := image_castSucc_ne
  have hK : ∀ K : Quotient (changeSetoid L.change {i | i ≠ 3}), ∃ g : ℕ,
      Surface.IsOfType (Link L.change K) g 0 0 ∧
      4 * g + 2 * Nat.card (Σ i : Fin 3, Quotient (changeSetoid
        (classChange L.change {i | i ≠ 3} K Fin.castSucc castSucc_ne_three) {j | j ≠ i})) =
        Nat.card (ClassFlag L.change {i | i ≠ 3} K) + 4 := fun K => by
    have : Nonempty (ClassFlag L.change {i | i ≠ 3} K) := ⟨⟨K.out, K.out_eq⟩⟩
    exact Checks.CellulationBalls.exists_isOfType_space
      (ε := fun f : ClassFlag L.change {i | i ≠ 3} K => L.flagSign f.1)
      (fun i f => Subtype.ext (L.involutive_change i.castSucc f.1))
      (fun i f => L.flagSign_change i.castSucc f.1)
      (FlagSurface.changeSetoid_classChange_univ Fin.castSucc huniv K)
  choose g hg hcount using hK
  refine ⟨g, hg, ?_⟩
  have hsum := Finset.sum_congr rfl fun K (_ : K ∈ Finset.univ) => hcount K
  simp only [Nat.card_sigma, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hsum
  rw [Finset.sum_comm] at hsum
  simp only [← card_quotient_eq_sum L.change {i | i ≠ 3} Fin.castSucc castSucc_ne_three] at hsum
  rw [Fin.sum_univ_three, h12, h02, h01, ← Nat.card_eq_fintype_card, ← Nat.card_sigma,
    Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (changeSetoid L.change {i | i ≠ 3})))]
    at hsum
  have hV := (bijective_classPiece hlink hmid).2
  have hE := Checks.CellulationBalls.four_mul_card_edges_le L
  have hE' := card_le_four_mul_classes L.change 0 2 (L.involutive_change 0)
    (L.involutive_change 2) L.change_zero_two
  have hP := Checks.CellulationBalls.card_curveSides_le L
  have hP' := L.card_le_curveSides
  have hC := Checks.CellulationBalls.card_pieces_le L hmid
  obtain ⟨e, he, -⟩ := exists_piece_map hlink hmid
  have hC' := Nat.card_le_card_of_surjective e he
  have h3 := card_darts_eq_three_mul (Γ := Γ) L.trivalent
  have h2 := card_darts_eq_two_mul_edges Γ
  omega

/-- The piece of the cut surface next to a flag depends only on its three-cell. -/
theorem piece_change {i : Fin 4} (hi : i ≠ 3) (f : L.Flag) :
    Quot.mk L.AreAdjacent (L.sidedGap ((L.change i f).1.1, (L.change i f).2)) =
      Quot.mk L.AreAdjacent (L.sidedGap (f.1.1, f.2)) := by
  fin_cases i
  · have h : L.sidedGap ((L.otherEnd f).1.1, (L.otherEnd f).2) =
        L.joinGap (L.sidedGap (f.1.1, f.2)) := by
      rw [L.otherEnd_eq]
      obtain ⟨⟨x, hx⟩, s⟩ := f
      cases s
      · simp [sidedGap, joinGap_gapBefore, hx]
      · simp [sidedGap, joinGap_gapAfter, hx]
    refine (congrArg (Quot.mk L.AreAdjacent) h).trans (Eq.symm ?_)
    exact Quot.sound (Or.inl rfl)
  · exact Checks.CellulationBalls.mk_eq_of_vertexPiece_eq L (L.flagPiece_otherEdge f)
  · exact Checks.CellulationBalls.mk_eq_of_vertexPiece_eq L (L.flagPiece_otherCell f)
  · exact absurd rfl hi

/-- **The count for the solid torus.**  The vertices and the two-cells of a lattice in a solid torus
are one less than the edges and the pieces of the cut surface. -/
theorem card_add_one_eq {X : Type*} [TopologicalSpace X] (S : LatticeIn L X)
    (e : X ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle) :
    Nat.card V + Nat.card P + 1 = Nat.card E + Nat.card (Quot L.AreAdjacent) := by
  classical
  have hregion : region L S.outside =
      keptPart L.change {f | Quot.mk _ (L.sidedGap (f.1.1, f.2)) ∈ S.outside} := by
    have h : ∀ f : L.Flag, flagCell L f = Quot.mk _ (L.sidedGap (f.1.1, f.2)) := by
      rintro ⟨f, _ | _⟩ <;> rfl
    ext y
    simp only [region, keptPart, h]
    rfl
  have h := S.hasPassage
  obtain ⟨e'⟩ := S.fills
  have : Finite V := Finite.of_surjective Γ.vert Γ.vert_surjective
  have := Fintype.ofFinite (Quotient (changeSetoid L.change {i | i ≠ 3}))
  obtain ⟨A, ⟨a⟩, hA, hcl, ⟨T⟩⟩ := exists_solidTorus
  obtain ⟨g, hg, hcount⟩ := card_add_sum_genus_eq L h
  rw [← hcount, sum_genus_eq_one (c := L.change) (by simp)
    (((Homeomorph.setCongr hregion.symm).trans (e'.symm.trans e)).trans a) (fun i hi f => ?_)
    hA.isClosed (fun f t ht => ?_) L.involutive_change hcl T hg]
  · simp only [mem_ofPred_eq, piece_change L hi]
  · by_cases h0 : 0 < t.1 0
    · exact L.exists_vertexChart h f t h0
    refine L.exists_middleChart f t ?_
    by_contra hn
    obtain ⟨h1, h2⟩ := not_or.1 hn
    have hs : ∑ i, (t : Fin 4 → ℝ) i = 1 := t.2.2
    rw [Fin.sum_univ_four] at hs
    change ¬ 0 < (t : Fin 4 → ℝ) 0 at h0
    change (t : Fin 4 → ℝ) 3 < 1 at ht
    linarith

end FurtherTheorems.WalkerWang
