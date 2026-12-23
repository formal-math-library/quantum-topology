/-
The cup product with a class carried by the middle disc of the handle, on a box.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.BordismPresentation.Signature.Wall.Value
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.BoxMap
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.Cylinder
import Canon.Lemmas.Manifold.Orientation.SmoothSign
import Canon.Lemmas.Manifold.SupportedCocycle
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# The cup product on a box of the handle

If a cocycle `w₂` vanishes off the middle disc `0 × D²` of the handle and a cocycle `x` vanishes
near the boundary, the fundamental cycle may be replaced by the box of the handle, and the cup
product has there the product of the value of `w₂` on a triangle round the origin of the first disc
and of the value of `x` on the two triangles of a square in the second one.

## Main results

* `FloerTheory.NegativeDefinite.TraceSquare.linearCombination_cochainCup_handle`.
-/

open Set Metric Filter Topology Module AlgebraicTopology
open SingularSimplex (affine affineSimplex)
open Manifold.FlatTorus (cubeVertex cubeCentre)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite.TraceSquare

variable {r : ℝ} {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

/-- The box in the trace. -/
def traceBox (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hr : r ∈ Ioo (3 / 4 : ℝ) 1) : C(EuclideanSpace ℝ (Fin 4), W.carrier) :=
  (fullHandleMap hS).comp (boxMap hr)

/-- The box represents the orientation at the image of its centre. -/
theorem isLocalCycleAt_boxChain
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hr : r ∈ Ioo (3 / 4 : ℝ) 1) :
    Manifold.IsLocalCycleAt W.orientation (boxChain (traceBox hS hr))
      (traceBox hS hr (cubeCentre 4)) := by
  have hU : IsOpen (planes ⁻¹' (ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1)) :=
    (isOpen_ball.prod isOpen_ball).preimage planes.continuous
  have hc : ContinuousOn (fun x => h (planes x))
      (planes ⁻¹' (ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1)) :=
    (hS.2.1.mono (prod_mono ball_subset_closedBall ball_subset_closedBall)).comp
      planes.continuous.continuousOn fun x hx => hx
  have key := isLocalCycleAt_boxChain_boxMap (o := W.orientation) (e := fullHandleMap hS) hr
    (fun a b e => Subtype.ext (hS.2.2.1 a.2 b.2 e)) (G := fun x => h (planes x))
    (fun q => congrArg h (planes.apply_symm_apply q)) (s := 1) fun x hx =>
      Manifold.Orientation.hasLocalSign_of_preservesAt (preservesAt_handle hS hx).2
        (preservesAt_handle hS hx).1 (eventually_of_mem (hU.mem_nhds hx) fun y hy =>
          hc.continuousAt (hU.mem_nhds hy))
  rwa [one_smul] at key

/-! ### Near the boundary -/

/-- A neighbourhood of the boundary contains the outer part of the handle. -/
theorem exists_radius (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) {O : Set W.carrier} (hO : IsOpen O)
    (hbO : (𝓡∂ 4).boundary W.carrier ⊆ O) :
    ∃ r ∈ Ioo (3 / 4 : ℝ) 1, ∀ q ∈ fullHandle, r ≤ ‖q.2‖ → h q ∈ O := by
  have : CompactSpace ↥fullHandle := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  set Bad : Set ↥fullHandle := (fullHandleMap hS) ⁻¹' Oᶜ
  have hBad : IsCompact Bad := (hO.isClosed_compl.preimage (map_continuous _)).isCompact
  have hlt : ∀ q ∈ Bad, ‖(q : Plane × Plane).2‖ < 1 := fun q hq =>
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.2.2) fun h1 => hq (hbO (by
      obtain ⟨y, hy⟩ := handle_mem_range_outEnd hS q.2.1 (mem_sphere_zero_iff_norm.2 h1)
      show h q ∈ _
      rw [show ((q : Plane × Plane)) = ((q : Plane × Plane).1, (q : Plane × Plane).2) from rfl, ← hy]
      exact W.isBoundaryPoint_outEnd y))
  rcases Bad.eq_empty_or_nonempty with he | hne
  · exact ⟨4 / 5, by norm_num, fun q hq _ =>
      not_not.1 fun hn => (he ▸ notMem_empty (⟨q, hq⟩ : ↥fullHandle)) hn⟩
  · obtain ⟨q₀, hq₀, hmax⟩ := hBad.exists_isMaxOn hne
      (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
    set m := ‖(q₀ : Plane × Plane).2‖
    have hm := hlt q₀ hq₀
    obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt (show (3 / 4 : ℝ) < 1 by norm_num) hm)
    refine ⟨r, ⟨(le_max_left _ _).trans_lt hr1, hr2⟩, fun q hq hrq => not_not.1 fun hn => ?_⟩
    have hq' : (⟨q, hq⟩ : ↥fullHandle) ∈ Bad := hn
    have h3 : ‖q.2‖ ≤ m := isMaxOn_iff.1 hmax ⟨q, hq⟩ hq'
    linarith [le_max_right (3 / 4 : ℝ) m]

/-! ### The value -/

/-- The value on the fundamental cycle of a cocycle which vanishes on the complement of the
middle disc and near the boundary is its value on the box, whose sides lie in these two sets. -/
theorem linearCombination_eq_boxChain
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    {z : singularChain W.carrier (2 + 2)} (hz : Manifold.IsFundamentalCycle W.orientation z)
    {O : Set W.carrier} (hO : IsOpen O) (hbO : (𝓡∂ 4).boundary W.carrier ⊆ O)
    (hr : r ∈ Ioo (3 / 4 : ℝ) 1) (hrO : ∀ q ∈ fullHandle, r ≤ ‖q.2‖ → h q ∈ O) :
    singularChainBoundary W.carrier 4 (boxChain (traceBox hS hr)) ∈
        singularChainsIn W.carrier (middleCompl h) 3 ⊔ singularChainsIn W.carrier O 3 ∧
      ∀ χ ∈ relativeCocycles ℚ W.carrier ℚ (middleCompl h ∪ O) 4,
        Finsupp.linearCombination ℤ χ z =
          Finsupp.linearCombination ℤ χ (boxChain (traceBox hS hr)) := by
  set Z := middleCompl h
  have hZ : IsOpen Z := isOpen_middleCompl hS
  obtain ⟨Ω, hΩ, hΩc, hΩh, hcentre, hmid, hbd⟩ := exists_boxRegion hr (e := fullHandleMap hS)
    (fun a b e => Subtype.ext (hS.2.2.1 a.2 b.2 e)) (Z := Z) (O := O) (fun U hU hUsub => by
      have e : fullHandleMap hS '' (Subtype.val ⁻¹' U) = handleMap hS '' (Subtype.val ⁻¹' U) := by
        ext w
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨⟨q, (hUsub hq).1, ball_subset_closedBall (hUsub hq).2⟩, hq, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨⟨q, openHandle_subset q.2⟩, hq, rfl⟩
      rw [e]
      exact (isOpenEmbedding_handle hS).isOpenMap _ (hU.preimage continuous_subtype_val))
    (fun q hq => handle_mem_middleCompl hS q.2 hq) fun q hq => hrO q q.2 hq
  have hΩi : ∀ w ∈ Ω, (𝓡∂ 4).IsInteriorPoint w := fun w hw => by
    obtain ⟨q, hq, rfl⟩ := hΩh hw
    exact isInteriorPoint_handle hS hq
  have hbdΩ : singularChainBoundary W.carrier 4 (boxChain (traceBox hS hr)) ∈
      singularChainsIn W.carrier Ωᶜ 3 :=
    sup_le (singularChainsIn_mono inter_subset_right _) (singularChainsIn_mono inter_subset_right _)
      hbd
  refine ⟨sup_le_sup (singularChainsIn_mono inter_subset_left _)
    (singularChainsIn_mono inter_subset_left _) hbd, fun χ hχ => ?_⟩
  obtain ⟨hχV, hχd⟩ := hχ
  set K : Set W.carrier := (Z ∪ O)ᶜ
  have hKi : ∀ w ∈ K, (𝓡∂ 4).IsInteriorPoint w := fun w hw' =>
    ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint w).resolve_right fun hb => hw' (Or.inr (hbO hb))
  have hKΩ : K ⊆ Ω := fun w hw' => by
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ : w ∈ h '' ({0} ×ˢ closedBall (0 : Plane) 1) :=
      not_not.1 fun hn => hw' (Or.inl hn)
    have hq : q ∈ fullHandle := ⟨(mem_singleton_iff.1 hq1).symm ▸ mem_closedBall_self zero_le_one, hq2⟩
    exact hmid ⟨q, hq⟩ (mem_singleton_iff.1 hq1)
      (not_le.1 fun hle => hw' (Or.inr (hrO q hq hle)))
  exact Manifold.linearCombination_eq_of_forall_isLocalCycleAt (R := ℚ) (o := W.orientation)
    finrank_euclideanSpace_fin (hZ.union hO).isClosed_compl.isCompact hKi
    (singularChainsIn_mono (fun w hw' hn => hn (Or.inr (hbO hw'))) _ hz.2.1)
    (singularChainsIn_mono (compl_subset_compl.2 hKΩ) _ hbdΩ)
    (fun w hw' => hz.2.2 w (hKi w hw'))
    (fun w hw' => Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin hΩ hΩc hΩi
      hbdΩ hcentre (hKΩ hw') (isLocalCycleAt_boxChain hS hr)) hχd (by
    rw [compl_compl]
    exact mem_relativeCochains_iff_isVanishingOn.1 hχV)

/-- **The cup product of a class on the middle disc with one supported away from the boundary**
is, on a fundamental cycle, the product of the values on the two factors of the box. -/
theorem linearCombination_cochainCup_handle
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    {z : singularChain W.carrier (2 + 2)} (hz : Manifold.IsFundamentalCycle W.orientation z)
    {O : Set W.carrier} (hO : IsOpen O) (hbO : (𝓡∂ 4).boundary W.carrier ⊆ O)
    (hr : r ∈ Ioo (3 / 4 : ℝ) 1) (hrO : ∀ q ∈ fullHandle, r ≤ ‖q.2‖ → h q ∈ O)
    {w₂ x : singularCochain W.carrier ℚ 2}
    (hw : singularCoboundary ℚ W.carrier ℚ 2 w₂ = 0) (hwZ : IsVanishingOn w₂ (middleCompl h))
    (hx : singularCoboundary ℚ W.carrier ℚ 2 x = 0) (hxO : IsVanishingOn x O) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 w₂ x) z =
      w₂ (affineSimplex ((fullHandleMap hS).comp (frontMap hr))
          ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) *
        (x (affineSimplex ((fullHandleMap hS).comp (backMap hr))
            ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) -
          x (affineSimplex ((fullHandleMap hS).comp (backMap hr))
            ![!₂[0, 0], !₂[0, 1], !₂[1, 1]])) := by
  set Z := middleCompl h
  have hZ : IsOpen Z := isOpen_middleCompl hS
  obtain ⟨χ, hχmem, -, hχ⟩ := exists_relativeCocycles_union_linearCombination_eq
    (LinearMap.mul ℚ ℚ) (isOpen_preimage_val_of_isOpen hZ (Z ∪ O))
    (isOpen_preimage_val_of_isOpen hO (Z ∪ O))
    (mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2 hwZ, hw⟩)
    (mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2 hxO, hx⟩)
  obtain ⟨hbd', hrep⟩ := linearCombination_eq_boxChain hS hz hO hbO hr hrO
  rw [← hχ z (Submodule.mem_sup_right (singularChainsIn_mono hbO _ hz.2.1)),
    hrep χ hχmem, hχ _ hbd']
  exact linearCombination_cochainCup_boxMap hr _ (fun q hq => handle_mem_middleCompl hS q.2 hq) hwZ

end FloerTheory.NegativeDefinite.TraceSquare

end
