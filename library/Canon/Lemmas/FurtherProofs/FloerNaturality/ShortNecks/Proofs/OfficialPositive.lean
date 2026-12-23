/-
The regular path of an official connected sum has discs of positive index.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.CarriedTransversality
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.TransverseClass
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.PlainCount
import Canon.Lemmas.FloerTheory.Naturality.StabilisationPlacement
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandMaps
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.PositiveLimits
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShortNeck
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# Official connected sums over the surface of the model

The connected sum of a stabilisation is a marked surface of the surface of the model of a short
neck.  If the discs of low index between the generators of a `Spin^c` structure are cut out
transversally, the path of the connected sum is one whose non-constant discs have positive index.

## Main results

* `FurtherProofs.FloerNaturality.isPositivePath_of_hasRegularLowDiscs`.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FloerTheory.NaturalityStabilisation FloerAnalysis.SymFamily HeegaardFloer.ModuliTransport
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {n : AnalyticDiagram X.orientation}
  {hd : 0 < n.genus + 1 - 1} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The circles of the model on another surface. -/
theorem range_comp_modelCircles {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
    {R : Type*} {h : ModelSurface c → R} {e : D.Surface → R} {γ : Fin D.d → Circle → D.Surface}
    (hγ : ∀ k, ∀ q ∈ range (γ k), h (oldMap c q) = e q) {δ : Circle → AngleTorus} {A : Set R}
    (hδ : (h ∘ newMap c) '' range δ = A) (i : Fin (D.d + 1)) :
    range (h ∘ modelCircles D c γ δ i) = (finSuccEquivLast i).elim A fun k => e '' range (γ k) := by
  refine i.lastCases ?_ fun k => ?_
  · simp [modelCircles, ← hδ, range_comp, image_image]
  · simpa [modelCircles, range_comp, image_image] using image_congr (hγ k)

/-- The crossing of the coordinate circles is carried to that of the new circles. -/
theorem apply_newMap_crossing {J : n.StructurePath} {M : StabilisationDatum n J}
    {ε : Ioo (0 : ℝ) (1 / 4)} {c : BoundaryCoordinates n.Surface 1}
    {h : ModelSurface c → M.ConnectedSum ε}
    (hlower : (h ∘ newMap c) '' range torusLower = M.newPart ε '' range M.lowerCircle)
    (hupper : (h ∘ newMap c) '' range torusUpper = M.newPart ε '' range M.upperCircle) :
    h (newMap c (AngleTorus.mk 1 1)) = M.newPart ε M.crossing := by
  obtain ⟨a, ha, hac⟩ := hlower.subset (mem_image_of_mem _ ⟨1, rfl⟩)
  obtain ⟨b, hb, hbc⟩ := hupper.subset (mem_image_of_mem _ ⟨1, rfl⟩)
  obtain rfl : a = b := (M.newPart ε).injOn (mem_newPart_source (Or.inl ha))
    (mem_newPart_source (Or.inr hb)) (hac.trans hbc.symm)
  exact hac.symm.trans (congrArg _ (M.inter_eq.subset ⟨ha, hb⟩))

/-- **The path of a connected sum whose discs of low index are cut out transversally has discs of
positive index**, read over the surface of the model. -/
theorem isPositivePath_of_hasRegularLowDiscs {J : n.StructurePath} (M : StabilisationDatum n J)
    (N : NeckPlace (AnalyticBridge.pointed n hd))
    {S : Set (AnalyticBridge.pointed n hd).Generator}
    (hS : ∀ x, x ∈ S ↔ ∃ y : n.spinGenerators s, y.1.1 = x.1) {l : ℝ}
    {c : BoundaryCoordinates n.Surface 1} (hc : IsShrunkCoordinate c N.coord l)
    {ε : Ioo (0 : ℝ) (1 / 4)}
    (hreg : HasRegularLowDiscs (M.lowerCurves ε) (M.upperCurves ε)
      {x' | ∃ x ∈ n.spinGenerators s, M.AppendsCrossing ε id x.1 x'} (M.path ε))
    {h : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.ConnectedSum ε}
    (ho : IsOrientationPreservingOn h univ)
    (hold : ∀ x ∉ (N.coord.coord 0).source, h (oldMap c x) = M.oldPart ε x)
    (hlower : (h ∘ newMap c) '' range torusLower = M.newPart ε '' range M.lowerCircle)
    (hupper : (h ∘ newMap c) '' range torusUpper = M.newPart ε '' range M.upperCircle)
    {A : AnalyticData (N.model hc)}
    (hA : (markedData (D := N.model hc) ⟨M.ConnectedSum ε, h, ho⟩ A).IsPath (M.path ε)) :
    IsPositivePath (D := markedDiagram (N.model hc) ⟨M.ConnectedSum ε, h, ho⟩)
      (markedGenerator (N.model hc) ⟨M.ConnectedSum ε, h, ho⟩ '' N.generators hc S)
      (M.path ε) := by
  obtain rfl : S = (n.spinGenerators s : Set (AnalyticBridge.pointed n hd).Generator) :=
    ext fun x => (hS x).trans
      ⟨fun ⟨y, hy⟩ => (Subtype.ext hy : y.1 = x) ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hoff : ∀ q ∈ Manifold3.circleSet (AnalyticBridge.pointed n hd).lower ∪
      Manifold3.circleSet (AnalyticBridge.pointed n hd).upper,
      h (oldMap c q) = M.oldPart ε q := fun q hq =>
    hold q fun h' => disjoint_left.1 N.disjoint h' (Or.inl hq)
  have hcross := apply_newMap_crossing hlower hupper
  have happ : ∀ x : (AnalyticBridge.pointed n hd).Generator, M.AppendsCrossing ε id x.1
      (markedGenerator (N.model hc) ⟨M.ConnectedSum ε, h, ho⟩
        (modelGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint) x)).1 := fun x => by
    obtain ⟨t, ht, he⟩ := x.2.1
    refine ⟨t, finSuccEquiv _, he, ?_⟩
    refine Eq.trans ?_ (congrArg (symmetricHomeomorph h)
      (congrArg (fun q => gluePoint (oldMap c) (q, newMap c (AngleTorus.mk 1 1))) he))
    refine Eq.trans (congrArg SymmetricProductSpace.mk (funext fun i => ?_))
      ((congrArg (symmetricHomeomorph h) (gluePoint_mk _ _)).trans (symmetricMap_mk h _)).symm
    refine i.cases ?_ fun k => ?_
    · exact hcross.symm
    · exact (hoff _ (Or.inl (mem_iUnion.2 ⟨k, ht k⟩))).symm
  -- the circles of the model are those of the sum in another order
  let π : Fin (n.genus + 1) ≃ Fin (n.genus + 1) := finSuccEquivLast.trans (finSuccEquiv _).symm
  have hπ : ∀ (A : Set (M.ConnectedSum ε)) (B : Fin n.genus → Set (M.ConnectedSum ε)) i,
      (finSuccEquivLast i).elim A B = Homeomorph.refl (M.ConnectedSum ε) ''
        Fin.cons (α := fun _ => Set (M.ConnectedSum ε)) A B (π i) := fun A B i => by
    refine Eq.trans ?_ (image_id _).symm
    refine i.lastCases ?_ fun k => ?_ <;> simp [π]
  have hlow : IsLowRegular (D := markedDiagram (N.model hc) ⟨M.ConnectedSum ε, h, ho⟩) 3
      (markedGenerator (N.model hc) ⟨M.ConnectedSum ε, h, ho⟩ ''
        N.generators hc (n.spinGenerators s : Set (AnalyticBridge.pointed n hd).Generator))
      (M.path ε) :=
    isLowRegular_of_hasRegularLowDiscs _ hA (by norm_num) ENNReal.ofNat_ne_top
      (hasRegularLowDiscs_of_intertwinesPaths (h := Homeomorph.refl (M.ConnectedSum ε)) rfl
        mdifferentiable_id mdifferentiable_id (intertwinesPaths_id _) (M.isJoinedPath ε).1 (π := π)
        (ρ := π) (fun i => (range_comp_modelCircles (D := AnalyticBridge.pointed n hd)
          (fun k q hq => hoff q (Or.inl (mem_iUnion.2 ⟨k, hq⟩))) hlower i).trans (hπ _ _ _))
        (fun i => (range_comp_modelCircles (D := AnalyticBridge.pointed n hd)
          (fun k q hq => hoff q (Or.inr (mem_iUnion.2 ⟨k, hq⟩))) hupper i).trans (hπ _ _ _))
        (by
          rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          exact ⟨_, ⟨x, hx, happ x⟩, (carries_id_iff _ _).2 rfl⟩) hreg)
  exact ⟨isClassClosed_marked _ (mem_image_modelGenerator
      fun x hx y hxy => ((isClassClosed_spinGenerators' hd s) x y hxy).1 hx),
    fun x hx y hy φ μ hμ u hu hne =>
      hlow.one_le (by norm_num) ENNReal.ofNat_ne_top hA hx hy hμ hu hne⟩

end FurtherProofs.FloerNaturality

end
