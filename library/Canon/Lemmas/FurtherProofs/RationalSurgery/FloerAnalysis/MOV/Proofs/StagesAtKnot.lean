/-
Stages placed for a knot, and their moves through stages with a given property.
-/
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSide.Bend
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesJoined
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.BendStabilises
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.PlacedExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.PointSystems

/-!
# Stages placed for a knot

A knot fixes the marks of a placed diagram.  A property of stages which has partners and is kept
by carrying along and by stabilising in bends follows the moves of the sides of the knot: a stage
with the property which is placed for the knot is joined to one at the moved side and to one at
the bent side, and two at one node are joined, all by moves which keep the knot.

## Main definitions

* `FloerAnalysis.MOV.IsKnotPlaced.stage`: the stage of a placed diagram.
* `FloerAnalysis.MOV.Stage.IsInvariant P`: the assumption on the property.
* `FloerAnalysis.MOV.Stage.IsAtKnot K U X`: the stage is placed for the knot at the side.

## Main results

* `FloerAnalysis.MOV.Stage.IsInvariant.exists_moved`,
  `FloerAnalysis.MOV.Stage.IsInvariant.exists_bent`,
  `FloerAnalysis.MOV.Stage.IsInvariant.areJoined_of_isKnotSide_same`.
-/

noncomputable section

open Set Function Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open FurtherProofs.RationalSurgery
open HeegaardFloer.CurveFamily

variable {M : Canon.ClosedOrientedManifold 3} {K : Circle → M.carrier} {U V : Set M.carrier}
  {D : PointedDiagram} {z : Set D.Surface} {e : D.Surface → M.carrier}

/-- A diagram placed off a set is placed off a smaller one. -/
theorem IsPlaced.mono {L L' : Set M.carrier} (h : IsPlaced D L U e) (hL : L' ⊆ L) :
    IsPlaced D L' U e where
  isEmbedding := h.isEmbedding
  contMDiff := h.contMDiff
  injective_mfderiv := h.injective_mfderiv
  range_eq := h.range_eq
  oriented := h.oriented
  lower_null := fun i =>
    let ⟨F, hF, hFe⟩ := h.lower_null i
    ⟨F, fun _ hx => ⟨(hF hx).1, fun h' => (hF hx).2 (hL h')⟩, hFe⟩
  upper_null := fun i =>
    let ⟨F, hF, hFe⟩ := h.upper_null i
    ⟨F, fun _ hx => ⟨(hF hx).1, fun h' => (hF hx).2 (hL h')⟩, hFe⟩

/-- A side relative to a knot is open. -/
theorem IsKnotSide.isOpen (hU : IsKnotSide K U) : IsOpen U := by
  refine disjoint_frontier_iff_isOpen.1 (disjoint_left.2 fun x hx hxU => ?_)
  obtain ⟨c, -, hxc, hc0, hside⟩ := hU.isFlatSide.1.2 x hx
  exact absurd ((hside x hxc).1 hxU) (by simp [hc0])

/-- The stage of a diagram placed for a knot. -/
def IsKnotPlaced.stage (h : IsKnotPlaced D z K U e) (hU : IsOpen U) : Stage M where
  diagram := D
  k_eq_one := h.k_eq_one
  side := U
  isOpen_side := hU
  map := e
  placed := h.toIsPlaced.mono (empty_subset _)

namespace Stage

open _root_.FloerAnalysis.MOV.Stage

/-- The stage is placed for the knot at the side. -/
def IsAtKnot (K : Circle → M.carrier) (U : Set M.carrier) (X : Stage M) : Prop :=
  X.side = U ∧ ∃ z, IsKnotPlaced X.diagram z K U X.map

/-- A property of stages has partners and is kept by carrying along and by stabilising in a
bend. -/
structure IsInvariant (P : Stage M → Prop) : Prop where
  /-- It has partners. -/
  partners : HasPartners P
  /-- It follows relabellings and flows. -/
  carried : ∀ {A B : Stage M}, IsCarried A B → P A → P B
  /-- It follows bends. -/
  bend : ∀ {A B : Stage M}, IsBendStep A B → P A → P B

variable {P : Stage M → Prop} {A B : Stage M}

/-- One move of circles away from a stage placed for a knot there is one with the property. -/
theorem HasPartners.exists_atKnot (hP : HasPartners P) (hU : IsSide U) (h : A.IsAtKnot K U) :
    ∃ B, P B ∧ B.IsAtKnot K U ∧ IsCircleStep A B := by
  obtain ⟨rfl, z, h⟩ := h
  obtain ⟨b, hiso, g, -, hPg, -⟩ := hP.upper A hU A.diagram.lower A.diagram.lower A.diagram.upper
    h.subsingleton.finite rfl (isSystem_lower h.k_eq_one fun i => (h.disjoint i).1)
    (isSystem_lower h.k_eq_one fun i => (h.disjoint i).1)
    (isSystem_upper h.k_eq_one fun i => (h.disjoint i).2)
    A.boundsIn_lower A.boundsIn_lower A.boundsIn_upper
  have hb : A.BoundsIn (A.sideᶜ \ range K) A.diagram.upper := fun i => by
    obtain ⟨F, hF, hFe⟩ := h.upper_null i
    exact .of_disc (e := A.map ∘ A.diagram.upper i) (A.placed.isEmbedding.comp
      (A.diagram.upper_isSmoothEmbedding i).isEmbedding) (range_comp _ _) F.continuous
      (fun w => hF (mem_range_self w)) hFe
  have hoff : ∀ x ∉ range A.diagram.w ∪ z, A.map x ∈ A.sideᶜ \ range K := fun x hx =>
    ⟨(A.map_mem x).2, fun hxK => hx (by
      obtain ⟨x', hx', hxx⟩ := h.inter_eq.le ⟨hxK, h.range_eq ▸ mem_range_self x⟩
      exact h.isEmbedding.injective hxx ▸ hx')⟩
  have hb' := hb.of_isotopy hoff hiso
  refine ⟨g.stage, hPg, ⟨rfl, z, ?_⟩, rfl, sameSurface A.diagram, rfl,
    image_id _, .inl ⟨(isSystemPair_self A).lower.isSmoothCircleIsotopy rfl,
      Isotopy.isSmoothCircleIsotopy_mono hiso subset_union_left⟩⟩
  exact
    { isEmbedding := h.isEmbedding
      contMDiff := h.contMDiff
      injective_mfderiv := h.injective_mfderiv
      range_eq := h.range_eq
      oriented := h.oriented
      lower_null := h.lower_null
      upper_null := fun i => by
        obtain ⟨F, hF, hFT, hFe⟩ := hb' i (A.map ∘ b i)
          (A.placed.isEmbedding.comp (g.upper.isSmoothEmbedding i).isEmbedding) (range_comp _ _)
        exact ⟨⟨F, hF⟩, range_subset_iff.2 hFT, hFe⟩
      k_eq_one := h.k_eq_one
      subsingleton := h.subsingleton
      crossesOut := h.crossesOut
      crossesIn := h.crossesIn
      inter_eq := h.inter_eq }

/-- A stage with the property follows the flows which keep the knot. -/
theorem IsInvariant.exists_moved (hP : IsInvariant P) (hK : Topology.IsEmbedding K)
    (hA : A.IsAtKnot K U) (hPA : P A) (hm : IsFlowMovableKeeping (range K) U V) :
    ∃ B, P B ∧ B.IsAtKnot K V ∧ AreJoinedBy (IsStepKeeping (range K)) P A B := by
  induction hm with
  | refl => exact ⟨A, hPA, hA, .refl hPA⟩
  | @tail V₀ V₁ _ hs ih =>
    obtain ⟨B, hPB, ⟨hside, y, hB⟩, hj⟩ := ih
    obtain ⟨ψ, Y, hY, hψ, hkeep, rfl⟩ := hs
    have himg := hB.image hψ hK hkeep
    have hopen : IsOpen (ψ 1 '' V₀) :=
      (hψ.timeDiffeo 1).toHomeomorph.isOpenMap _ (hside ▸ B.isOpen_side)
    have hc : IsCarriedKeeping (range K) B (himg.stage hopen) :=
      ⟨hψ.timeDiffeo, Diffeomorph.refl 𝓘(ℝ, ℂ) B.diagram.Surface ∞, hψ.contMDiff, hψ.map_zero,
        hkeep, ⟨isOrientationPreservingOn_refl B.diagram, rfl, rfl, image_id _⟩,
        congrArg (ψ 1 '' ·) hside, rfl⟩
    exact ⟨himg.stage hopen, hP.carried hc.isCarried hPB, ⟨rfl, y, himg⟩,
      hj.trans (.of_step (.inl (.inl hc)) hPB (hP.carried hc.isCarried hPB))⟩

/-- Two stages with the property at the low side of a node which carries the knot are joined. -/
theorem IsInvariant.areJoined_lowSide (hP : IsInvariant P) (hsame : HasJoinedSystems)
    (N : SplittingNode M) (hK : N.flow.toLinearZeroFlow.CarriesKnot K)
    (hA : A.IsAtKnot K N.middle.lowSide) (hB : B.IsAtKnot K N.middle.lowSide) (hPA : P A)
    (hPB : P B) : AreJoinedBy (IsStepKeeping (range K)) P A B := by
  obtain ⟨hAs, z, hA⟩ := hA
  obtain ⟨hBs, z', hB⟩ := hB
  obtain ⟨φ, hφ, hφe⟩ := exists_diffeomorph_of_isPlaced N hA.toIsPlaced hB.toIsPlaced
  obtain ⟨hw, hz⟩ := hA.image_eq hK.injective hB hφe φ.surjective
  have hd : A.diagram.d = B.diagram.d := d_eq_of_equiv φ.toHomeomorph hw
  obtain ⟨hlj, huj⟩ := systemsJoined_of_isKnotPlaced_lowSide hsame N hK hA hB φ hφe hd
  set a : Fin B.diagram.d → Circle → B.diagram.Surface :=
    fun i => φ ∘ A.diagram.lower (Fin.cast hd.symm i)
  set b : Fin B.diagram.d → Circle → B.diagram.Surface :=
    fun i => φ ∘ A.diagram.upper (Fin.cast hd.symm i)
  have himg : ∀ γ : Circle → A.diagram.Surface, B.map '' range (φ ∘ γ) = A.map '' range γ := by
    intro γ
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext fun u => hφe (γ u))
  have g : B.IsSystemPair a b :=
    { card_eq := rfl
      lower := hw ▸ (((isSystemPair_self A).lower.map φ).reindex (finCongr hd.symm))
      upper := hw ▸ (((isSystemPair_self A).upper.map φ).reindex (finCongr hd.symm))
      crosses := fun i j => crosses_comp φ (fun i =>
        (A.diagram.lower_isSmoothEmbedding i).contMDiff)
        (fun i => (A.diagram.upper_isSmoothEmbedding i).contMDiff) A.diagram.transverse _ _
      lower_bounds := fun i => by
        rw [himg, hBs, ← hAs]
        exact A.boundsIn_lower _
      upper_bounds := fun i => by
        rw [himg, hBs, ← hAs]
        exact A.boundsIn_upper _ }
  have hc : IsCarriedKeeping (range K) A g.stage :=
    ⟨fun _ => Diffeomorph.refl (𝓡 3) M.carrier ∞, φ, contMDiff_snd, fun _ => rfl,
      fun _ => image_id _,
      ⟨hφ, ((finCongr hd.symm).surjective.range_comp fun i => range (φ ∘ A.diagram.lower i)).symm,
        ((finCongr hd.symm).surjective.range_comp fun i => range (φ ∘ A.diagram.upper i)).symm,
        hw⟩, (image_id _).trans (hAs.trans hBs.symm), funext hφe⟩
  exact (AreJoinedBy.of_step (.inl (.inl hc)) hPA (hP.carried hc.isCarried hPA)).trans
    (g.areJoined hP.partners (hBs ▸ isSide_lowSide N) (isSystemPair_self B)
      (hP.carried hc.isCarried hPA) hPB
      (hlj.mono subset_union_left) (huj.mono subset_union_left))

/-- Two stages with the property placed for the knot at one side of it are joined. -/
theorem IsInvariant.areJoined_of_isKnotSide_same (hP : IsInvariant P) (hsame : HasJoinedSystems)
    (hK : Topology.IsEmbedding K) (hU : IsKnotSide K U) (hA : A.IsAtKnot K U)
    (hB : B.IsAtKnot K U) (hPA : P A) (hPB : P B) :
    AreJoinedBy (IsStepKeeping (range K)) P A B := by
  obtain ⟨N, hc, hN⟩ := hU
  obtain ⟨A', hPA', hA', hj⟩ := hP.exists_moved hK hA hPA hN.symm
  obtain ⟨B', hPB', hB', hj'⟩ := hP.exists_moved hK hB hPB hN.symm
  exact hj.trans ((hP.areJoined_lowSide hsame N hc hA' hB' hPA' hPB').trans
    (hj'.symm fun _ _ => IsStepKeeping.symm))

/-- A stage with the property is joined to one at the bent side. -/
theorem IsInvariant.exists_bent [ConnectedSpace M.carrier] (hP : IsInvariant P)
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (hU : IsKnotSide K U)
    (hb : IsBendOff (range K) U V) (hA : A.IsAtKnot K U) (hPA : P A) :
    ∃ B, P B ∧ B.IsAtKnot K V ∧ AreJoinedBy (IsStepKeeping (range K)) P A B := by
  obtain ⟨rfl, y, hA⟩ := hA
  obtain ⟨V', ψ, hψ, hl, hu, hm, x, l, hx, hxR⟩ := exists_clearBend hK.isEmbedding hU hb hA
  have hwy : Disjoint ψ.source (A.map '' (range A.diagram.w ∪ y)) := by
    rw [← hA.inter_eq]
    exact hψ.2.2.2.2.mono_right inter_subset_left
  have hw : Disjoint ψ.source (A.map '' range A.diagram.w) :=
    hwy.mono_right (image_mono subset_union_left)
  have hU' := hU.of_isBendOff hK (isBendOff_iff_exists_isBendChart.2 ⟨ψ, hψ⟩)
  obtain ⟨N, -, hN⟩ := hU
  obtain ⟨Q, e', q, φ, hq, hk, hQ, hst, hmap, hQw, hfix, hoval⟩ :=
    exists_stabilisation hN.isFlowMovable hψ hA.toIsPlaced hl hu (z := ∅)
      (by rwa [union_empty])
  have hplaced := hA.of_isBendChart hK.isEmbedding.continuous hψ hk hQ hQw fun x hx =>
    (hfix x fun hs => absurd hs hx).2
  rw [image_empty] at hst
  have hs : IsBendStep A (hplaced.stage hU'.isOpen) :=
    ⟨ψ, q, φ, ⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1, disjoint_empty _⟩, hq, hl, hu,
      by rwa [range_comp], ⟨l, hA.isEmbedding.injective (hx.trans hq.symm) ▸ hxR⟩, hst,
      hmap, hQw, hfix, hoval⟩
  obtain ⟨B, hPB, hB, hj⟩ := hP.exists_moved hK.isEmbedding
    (A := hplaced.stage hU'.isOpen) ⟨rfl, _, hplaced⟩ (hP.bend hs hPA) hm
  exact ⟨B, hPB, hB,
    (AreJoinedBy.of_step (.inl (.inr (.inr hs))) hPA (hP.bend hs hPA)).trans hj⟩

/-- At a bend of a side of the knot there is a stage with the property. -/
theorem IsInvariant.exists_atKnot_of_isBendOff [ConnectedSpace M.carrier] (hP : IsInvariant P)
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (hU : IsKnotSide K U)
    (hb : IsBendOff (range K) U V) : ∃ B, P B ∧ B.IsAtKnot K V := by
  have hV := hU.of_isBendOff hK hb
  obtain ⟨Q, y, e, he, -⟩ := exists_isKnotPlaced_of_isBendOff hK.isEmbedding hU hV hb
  obtain ⟨B, hB, hBK, -⟩ := hP.partners.exists_atKnot hV.isSide
    (A := he.stage hV.isOpen) ⟨rfl, y, he⟩
  exact ⟨B, hB, hBK⟩

end Stage

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
