/-
The fibre of the angle of a knot is visible.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.FirstContext
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Balls
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.DoubleStep
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Pairs

/-!
# Visible fibres

A property of fibres that passes from the doubles of contexts to the manifold holds in every
context with copies of a taut piece, by induction over a hierarchy of the piece.  So it holds of the
angle of a Seifert surface of least positive genus in the closed manifold of a knot.

## Main definitions and results

* `FurtherProofs.PropertyP.HoldsOver`, `FurtherProofs.PropertyP.PassesOver`
* `FurtherProofs.PropertyP.IsInductive`, `FurtherProofs.PropertyP.IsVisibility.isInductive`
* `FurtherProofs.PropertyP.IsInductive.holdsOver`
* `FurtherProofs.PropertyP.IsInductive.closedAngle`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured FarFloer.FibredDetection
open GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {V : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
  (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop} {S A : Set PlacedPiece}

/-- The property holds of all maps that turn outside a side with copies of pieces in the class. -/
def HoldsOver (V : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
    (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop) (S : Set PlacedPiece) : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (_ : Manifold.Orientation (𝓡 3) N) (h : N → ℝ) (a b E : N → ℂ), IsContext h a b E →
    HasCopiesOf S h E → V N a b E

/-- The piece has sutures, on every component of its edge, and the property still holds when copies
of it are admitted besides those of other such pieces. -/
structure PassesOver (V : ∀ (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N], (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop)
    (P : PlacedPiece) : Prop where
  hasEdgeSutures : P.piece.HasEdgeSutures
  nonempty : P.piece.sutures.Nonempty
  holdsOver_insert : ∀ S : Set PlacedPiece,
    (∀ Q ∈ S, Q.piece.HasEdgeSutures ∧ Q.piece.sutures.Nonempty) → HoldsOver V S →
      HoldsOver V (insert P S)

/-- A property of fibres that passes from the contexts on the doubles to the manifold. -/
structure IsInductive (V : ∀ (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N], (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop) : Prop
    extends IsFibreProperty V where
  of_hasDoubles : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (_ : Manifold.Orientation (𝓡 3) N) {a b E : N → ℂ} {C : Set PlacedPiece},
    IsOddFibre a b E → HasDoubles C ∅ a b E → HoldsOver V C → V N a b E

/-- The components of a side are copies of finitely many pieces. -/
theorem HasCopiesOf.exists_finset {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ} {E : N → ℂ}
    (hh : Chartwise.IsCompactSide h) (hc : HasCopiesOf (S ∪ A) h E) :
    ∃ B : Finset PlacedPiece, ↑B ⊆ A ∧ HasCopiesOf (S ∪ ↑B) h E := by
  classical
  choose P hP W j a hj hy using hc
  obtain ⟨t, htc⟩ := hh.isCompact.elim_nhds_subcover' (fun y hy => range (j y hy)) fun y hy' =>
    (hj y hy').isOpen_range.mem_nhds (hy y hy')
  refine ⟨(t.image fun y : {x | 0 ≤ h x} => P y y.2).filter (· ∈ A),
    fun Q hQ => (Finset.mem_filter.1 hQ).2, ?_⟩
  intro y hy0
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (htc (show y ∈ {x | 0 ≤ h x} from hy0))
  refine ⟨P z z.2, ?_, W z z.2, j z z.2, a z z.2, hj z z.2, hyz⟩
  exact (hP z z.2).imp id fun h1 => Finset.mem_coe.2
    (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨z, hz, rfl⟩, h1⟩)

/-- The property passes over a class of pieces. -/
theorem HoldsOver.union (hS : ∀ Q ∈ S, Q.piece.HasEdgeSutures ∧ Q.piece.sutures.Nonempty)
    (h : HoldsOver V S) (hA : ∀ Q ∈ A, PassesOver V Q) : HoldsOver V (S ∪ A) := by
  classical
  have key : ∀ B : Finset PlacedPiece, ↑B ⊆ A →
      HoldsOver V (S ∪ ↑B) := fun B => by
    induction B using Finset.induction_on with
    | empty => exact fun _ => by simpa using h
    | insert Q B hQ ih =>
      intro hB
      rw [Finset.coe_insert, insert_subset_iff] at hB
      rw [Finset.coe_insert, union_insert]
      refine (hA Q hB.1).holdsOver_insert _ (fun Q' hQ' => ?_) (ih hB.2)
      exact hQ'.elim (hS Q') fun h1 => ⟨(hA Q' (hB.2 h1)).1, (hA Q' (hB.2 h1)).2⟩
  intro N _ _ _ _ _ _ o h a b E H hc
  obtain ⟨B, hB, hcB⟩ := hc.exists_finset H.isCompactSide
  exact key B hB N o h a b E H hcB

/-- With no side left the map has no critical point. -/
theorem IsFibreProperty.holdsOver_empty (hV : IsFibreProperty V) : HoldsOver V ∅ := by
  intro N _ _ _ _ _ _ o h a b E H hc
  refine hV.of_mfderiv_ne_zero o H.toIsOddFibre fun x => H.toTurnsOutside.mfderiv_ne_zero
    (not_lt.1 fun h1 => ?_)
  obtain ⟨P, hP, -⟩ := hc x h1.le
  exact hP

/-- A connected edge with a suture has sutures on every component. -/
private theorem hasEdgeSutures_of_isConnected {P : Piece SphereThree} (he : IsConnected P.edge)
    (hs : P.sutures.Nonempty) : P.HasEdgeSutures := fun x hx => by
  rw [he.isPreconnected.connectedComponentIn hx]
  exact hs.mono fun w hw => ⟨hw.1, hw⟩

/-- The property passes over balls with one suture. -/
theorem IsFibreProperty.passesOver_ball (hV : IsFibreProperty V) {P : Piece SphereThree}
    (hP : P.IsTaut) (he : Nonempty (P.edge ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs : IsConnected P.sutures) : PassesOver V ⟨SphereThree, P⟩ := by
  obtain ⟨e⟩ := he
  have he' : IsConnected P.edge := by
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0
        zero_le_one)
    exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
  refine ⟨hasEdgeSutures_of_isConnected he' hs.nonempty, hs.nonempty, fun S _ h => ?_⟩
  intro N _ _ _ _ _ _ o h a b E H hc
  obtain ⟨h', E', H', hc', h1, h2⟩ := H.exists_remove_balls hP ⟨e⟩ hs hc
  exact hV.congr o H.toIsOddFibre H'.toIsOddFibre h1 h2 (‹HoldsOver V S› N o h' a b E' H' hc')

/-- What is visible on the doubles is visible. -/
theorem IsVisibility.of_hasDoubles (hV : IsVisibility V) {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] (o : Manifold.Orientation (𝓡 3) N) {a b E : N → ℂ} {C : Set PlacedPiece}
    {B : Set N} (hE : IsOddFibre a b E) (hD : HasDoubles C B a b E) (hC : HoldsOver V C) :
    V N a b E := by
  obtain ⟨R, _, _, _, _, _, _, J, ρ, r, g, g', F, Φ, hJ, hg, hg', hr, hconn, -, -, K, hK⟩ := hD
  obtain ⟨K', hK'⟩ := hV.of_double o hE hJ hg hg' F hr
  obtain ⟨h, G, u, hG, hcG, hG1, hG2, -⟩ := hK (max K K') (le_max_left _ _)
  obtain ⟨o', -⟩ := F.regularZero.exists_orientation o
  exact hK' _ (le_max_right _ _) G hG.toIsOddFibre hG1 hG2 (hC _ o' _ _ _ _ hG hcG)

/-- Visible fibres are inductive. -/
theorem IsVisibility.isInductive (hV : IsVisibility V) : IsInductive V where
  toIsFibreProperty := hV.toIsFibreProperty
  of_hasDoubles o _ _ _ _ := hV.of_hasDoubles o

/-- **Induction over a hierarchy.**  The property passes over taut pieces of the three-sphere with
connected edge, a suture and nothing to fill. -/
theorem IsInductive.passesOver (hV : IsInductive V) {P : Piece SphereThree} (hP : P.IsTaut)
    (he : IsConnected P.edge) (hs : P.sutures.Nonempty) (hf : P.filled = ∅) :
    PassesOver V ⟨SphereThree, P⟩ := by
  refine property_of_hierarchy_pairs (C := fun P => PassesOver V ⟨SphereThree, P⟩) hP he hs hf
    (fun P φ ψ w w' hP he hs hf hφ hψ hrφ hrψ _ _ hn hw hw' hC hC' =>
      ⟨hasEdgeSutures_of_isConnected he hs, hs, fun S hS hV' => ?_⟩)
    fun P hP _ he hs => hV.passesOver_ball hP he hs
  intro N _ _ _ _ _ _ o h a b E H hc
  have hC'' : ∀ Q ∈ PlacedPiece.children ⟨SphereThree, P⟩ φ w ∪
      PlacedPiece.children ⟨SphereThree, P⟩ ψ w', PassesOver V Q := by
    rintro _ (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩)
    exacts [hC Q hQ, hC' Q hQ]
  have hD := H.hasDoubles o hc (by
      rintro Q (rfl | hQ)
      exacts [⟨hasEdgeSutures_of_isConnected he hs, hs⟩, hS Q hQ]) ⟨hφ.1, hrφ⟩ ⟨hψ.1, hrψ⟩
    P.isCompactSide.isCompact.isClosed (fun x hx => Eq.ge hx) hn (B := ∅) (.inl subset_rfl) hw hw'
    fun Q hQ => (hC'' Q hQ).1
  rw [union_assoc] at hD
  exact hV.of_hasDoubles o H.toIsOddFibre hD (hV'.union hS hC'')

/-- The property holds of all maps that turn outside copies of such a piece. -/
theorem IsInductive.holdsOver (hV : IsInductive V) {P : Piece SphereThree} (hP : P.IsTaut)
    (he : IsConnected P.edge) (hs : P.sutures.Nonempty) (hf : P.filled = ∅) :
    HoldsOver V {⟨SphereThree, P⟩} := by
  simpa using (hV.passesOver hP he hs hf).holdsOver_insert ∅ (by simp) hV.holdsOver_empty

/-- **The property holds of the angle of a knot.** -/
theorem IsInductive.closedAngle (hV : IsInductive V) {K : Canon.Knot} {F : SeifertSurface K.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
    {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)
    (o : Manifold.Orientation (𝓡 3) (Closed T)) (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {g : ℕ} (hg : K.1.HasSeifertGenus g) (hF : F.HasGenus g) (hpos : 0 < g) :
    ∃ c : ℝ, V (Closed T) (narrowDual T c) (waistDual T) (PropertyP.closedAngle T φ) := by
  obtain ⟨P, c, h, G, ⟨hP, he, hs, hf⟩, hc, H, H', h1, h2⟩ :=
    exists_isContext_closed T hX hT hg hF hpos
  have := connectedSpace_closed T hX hT
  exact ⟨c, hV.congr o H' H.toIsOddFibre h1 h2 (hV.holdsOver hP he hs hf _ o _ _ _ _ H hc)⟩

end FurtherProofs.PropertyP

end
