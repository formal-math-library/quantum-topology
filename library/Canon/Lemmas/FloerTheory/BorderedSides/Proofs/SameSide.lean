/-
Diagrams placed exactly at one side have the same bodies.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Matches
import Canon.Lemmas.FloerTheory.BorderedMoves.Proofs.BetaSystems
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.Carrying
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.Planar
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Chain
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Proofs.Joined

/-!
# Diagrams placed at one side

Two bordered diagrams placed exactly at one locally flat side, with ends in the same directions,
have one surface, and a match carries the α-curves of the first to a system with the lower body
of the second, while the β-circles kill each other off the puncture.

## Main results

* `FloerTheory.BorderedSides.IsPlaced.exists_sameLower`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function BorderedFloer BorderedFloer.Gluing FloerAnalysis FloerTheory.BorderedMoves
  FloerTheory.BorderedUniqueness IsLocalCocycle

noncomputable section

namespace FloerTheory.BorderedSides

open Sutured.Slides

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- A run that a match carries to the ray `q` leaves by the ray `q`. -/
private theorem leavesBy_of_match (m : SurfaceMatch H H') {q : Fin (4 * k)} {s : ℝ}
    (hs : |s| = 1) (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ u ∈ Ioo (0 : ℝ) 1,
      m.map (arcTurn H q s t) = chartPolar H' u (H'.angle q)) : LeavesBy H q s := by
  obtain ⟨hp, hp0, ht, -, -⟩ := H'.endChart_spec
  set N : ℝ → ℝ := fun t => ‖H'.endChart (m.map (arcTurn H q s t))‖
  have hN0 : Tendsto N (𝓝 0) (𝓝 0) := by
    have h0 : m.map (arcTurn H q s 0) = H'.puncture := by
      simp [arcTurn, (H.arc_spec.1 _).2.1, m.map_puncture]
    have hc : ContinuousAt N 0 := by
      refine ((H'.endChart.continuousAt (h0.symm ▸ hp)).comp
        (f := fun t => m.map (arcTurn H q s t)) ?_).norm
      exact (m.map.continuous.comp ((H.arc_spec.1 _).1.continuous.comp (by fun_prop))).continuousAt
    simpa [N, h0, hp0] using hc.tendsto
  have hN : ∀ᶠ t in 𝓝[>] (0 : ℝ), N t ∈ Ioi (0 : ℝ) ∧
      m.map (arcTurn H q s t) = chartPolar H' (N t) (H'.angle q) := by
    filter_upwards [h] with t ⟨u, hu, he⟩
    have hNu : N t = u := by
      show ‖H'.endChart (m.map (arcTurn H q s t))‖ = u
      rw [he, chartPolar, H'.endChart.right_inv (by
        rw [ht, mem_ball_zero_iff, norm_polar hu.1.le]; exact hu.2), norm_polar hu.1.le]
    exact hNu ▸ ⟨hu.1, he⟩
  refine ⟨hs, ?_⟩
  filter_upwards [hN, (tendsto_nhdsWithin_iff.2 ⟨hN0.mono_left nhdsWithin_le_nhds,
    hN.mono fun _ h => h.1⟩).eventually (m.symm.map_end q)] with t ht' ⟨r, hr, he⟩
  refine ⟨r, hr, (m.map.symm_apply_apply _).symm.trans ?_⟩
  rw [ht'.2]
  exact he

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {ψ : Z.Surface → Y}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] {ι : P → Y}
  {U : Set P} {e : H.Surface → P} {e' : H'.Surface → P}

/-- **Diagrams placed exactly at one side** have, after a match, the same lower body, and their
β-circles kill each other off the puncture. -/
theorem IsPlaced.exists_sameLower (hι : Sutured.EndFlow.IsInteriorModel (n := 3) ι)
    (hU : Bridge.Stable.IsLocallyFlat U) (h : IsPlaced H o ψ ι U e) (hx : IsExact H ι U e)
    (h' : IsPlaced H' o ψ ι U e') (hx' : IsExact H' ι U e') (hang : H.angle = H'.angle) :
    ∃ (m : SurfaceMatch H H') (A : AlphaSystem H'),
      (∃ f : Fin H.alphaCount ≃ Fin H'.alphaCount,
        ∀ i, m.map '' range (H.alpha i) = range (A.2.alpha (f i))) ∧
      (∀ i, m.map '' range (H.arc i) = range (A.2.arc i)) ∧
      HaveSameLower A (AlphaSystem.mk' ⟨one_pos, le_rfl⟩ (AlphaCurves.self H')) ∧
      (∀ j, IsKilledBy (fun i => (Subtype.val ⁻¹' range (H'.beta i) : Set (punctured H')))
        (Subtype.val ⁻¹' (m.map '' range (H.beta j)))) ∧
      ∀ i, IsKilledBy
        (fun j => (Subtype.val ⁻¹' (m.map '' range (H.beta j)) : Set (punctured H')))
        (Subtype.val ⁻¹' range (H'.beta i)) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H'.Surface
  obtain ⟨g, M, K, hg, hK0, hK1, hpos, hMp, hbody, hval⟩ := h.exists_carrying hι hU hx h' hx'
  -- the ends, away from the circles
  set T := (⋃ j, range (H'.alpha j)) ∪ ⋃ i, M '' range (H.alpha i)
  have hT : IsClosed T := (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (H'.circle_spec.2.1 j).1.isEmbedding.continuous).isClosed).union
    (isClosed_iUnion_of_finite fun i =>
      ((isCompact_range (H.circle_spec.2.1 i).1.isEmbedding.continuous).image
        M.continuous).isClosed)
  have hpT : H'.puncture ∉ T := fun hm => hm.elim
    (fun hm => let ⟨j, hj⟩ := mem_iUnion.1 hm; hbody.notMem_right j hj)
    fun hm => let ⟨i, hi⟩ := mem_iUnion.1 hm; hbody.notMem_left i hi
  obtain ⟨m, S, hSp, hm⟩ :=
    exists_surfaceMatch_of_diffeomorph hang M hpos hMp (hT.isOpen_compl.mem_nhds hpT)
  have hmα : ∀ i, m.map '' range (H.alpha i) = M '' range (H.alpha i) := fun i => by
    rw [show (m.map : H.Surface → H'.Surface) = S.map 1 ∘ M from funext hm, image_comp]
    exact (image_congr fun x hx => S.map_eq_self 1 x fun hc =>
      hc (Or.inr (mem_iUnion.2 ⟨i, hx⟩))).trans (image_id _)
  have hn := alphaCount_eq_of_surfaceMatch m
  obtain ⟨r, hr, A, hA, hA'⟩ := m.exists_alphaCurves hn
  have hAα : ∀ i, range (A.alpha i) = M '' range (H.alpha (Fin.cast hn.symm i)) := fun i => by
    rw [hA, range_comp, hmα]
  -- the match is homotopic to the identification
  let K' : C(I × H.Surface, H'.Surface) :=
    ⟨fun z => S.map (z.1 : ℝ) (K z), S.contMDiff_map.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk K.continuous)⟩
  have hK'0 : ∀ x, K' (0, x) = g x := fun x => by simp [K', hK0, S.map_zero]
  have hK'1 : ∀ x, K' (1, x) = m.map x := fun x => by
    show S.map ((1 : I) : ℝ) (K (1, x)) = _
    rw [hK1, Icc.coe_one, hm]
  have hkill : ∀ j, IsKilledBy (fun i => range (H'.beta i)) (m.map '' range (H.beta j)) := by
    intro j
    obtain ⟨F, hF, hFb⟩ := h.beta_null j
    have hgj : IsKilledBy (fun i => range (H'.beta i)) (range (g ∘ H.beta j)) :=
      hx'.beta_extends.isKilledBy ((H.circle_spec.1 j).1.diffeomorph_comp g).isEmbedding F hF
        fun ζ u hu => (hFb ζ u hu).trans (hg _).symm
    intro G _ φ hφ hA
    have hmj := Killed.of_homotopy hφ
      (K := fun z : I × Circle => K' (z.1, H.beta j z.2))
      (K'.continuous.comp (continuous_fst.prodMk
        ((H.circle_spec.1 j).1.isEmbedding.continuous.comp continuous_snd)))
      (by simpa [hK'1, comp_def] using ((H.circle_spec.1 j).1.diffeomorph_comp m.map).isEmbedding)
      (by simpa [hK'0, comp_def] using hgj G φ hφ hA)
    simp only [hK'1] at hmj
    rw [← range_comp]
    exact hmj
  have hkill' : ∀ i, IsKilledBy (fun j => m.map '' range (H.beta j)) (range (H'.beta i)) := by
    intro i
    obtain ⟨F, hF, hFb⟩ := h'.beta_null i
    have hki : IsKilledBy (fun j => range (H.beta j)) (range (g.symm ∘ H'.beta i)) :=
      hx.beta_extends.isKilledBy ((H'.circle_spec.1 i).1.diffeomorph_comp g.symm).isEmbedding F hF
        fun ζ u hu => (hFb ζ u hu).trans (by rw [comp_apply, ← hg]; simp)
    intro G _ φ hφ hA
    have hgj : ∀ j, Killed φ (g '' range (H.beta j)) := fun j => by
      have hj := Killed.of_homotopy hφ
        (K := fun z : I × Circle => K' (unitInterval.symm z.1, H.beta j z.2))
        (K'.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          ((H.circle_spec.1 j).1.isEmbedding.continuous.comp continuous_snd)))
        (by simpa [hK'0, comp_def] using ((H.circle_spec.1 j).1.diffeomorph_comp g).isEmbedding)
        (by simpa [hK'1, comp_def, ← range_comp] using hA j)
      simp only [unitInterval.symm_one, hK'0] at hj
      rw [← range_comp]
      exact hj
    have h' := Killed.map_homeomorph g.toHomeomorph
      (hki G _ (isLocalCocycle_comap hφ g.continuous) fun j => Killed.comap g.continuous (hgj j))
    rwa [← range_comp,
      show g.toHomeomorph ∘ g.symm ∘ H'.beta i = H'.beta i from funext fun u => by
        exact g.apply_symm_apply _] at h'
  refine ⟨m, AlphaSystem.mk' hr A, ⟨finCongr hn, fun i => ?_⟩, fun i => ?_,
    ⟨fun i => ?_, fun j => ?_, ?_⟩, fun j => isKilledBy_punctured_self (hkill j),
    fun i => isKilledBy_punctured m (hkill' i)⟩
  · show _ = range (A.alpha (finCongr hn i))
    rw [hA, range_comp]
    rfl
  · show _ = range (A.arc i)
    rw [hA', range_comp]
  · show IsKilledBy _ (Subtype.val ⁻¹' range (A.alpha i))
    rw [hAα]
    exact hbody.killed_left _
  · intro G _ φ hφ hk
    refine hbody.killed_right j G φ hφ fun i => ?_
    obtain ⟨i, rfl⟩ := (Fin.castOrderIso hn.symm).surjective i
    have hki := hk i
    simp only [show (AlphaSystem.mk' hr A).2.alpha = A.alpha from rfl, hAα] at hki
    exact hki
  intro G _ φ hφ hk hk' q s s' hs hs' ν ν' hν hν'
  change StartsBy _ q s at hs
  have hl : LeavesBy H q s := leavesBy_of_match m hs.1 <| hs.2.mono fun t ⟨u, hu, he⟩ =>
    ⟨u, hu, (congrFun (hA' _) _).symm.trans he⟩
  have hl' : LeavesBy H' q s' := hs'
  let a : Path (M H.puncture) (M H.puncture) := (arcLoop H q s hl.1).map M.continuous
  let b : Path (m.map H.puncture) (m.map H.puncture) :=
    (arcLoop H q s hl.1).map m.map.continuous
  -- the isotopy of the ends moves the loop along a constant track
  have hconst : hφ.holonomy (m.map H.puncture) (Path.Homotopic.Quotient.mk b) =
      hφ.holonomy (M H.puncture) (Path.Homotopic.Quotient.mk a) := by
    let τ : Path (M H.puncture) (m.map H.puncture) :=
      { toFun := fun r => S.map (r : ℝ) (M H.puncture)
        continuous_toFun := S.contMDiff_map.continuous.comp
          (continuous_subtype_val.prodMk continuous_const)
        source' := S.map_zero _
        target' := by rw [hm, Icc.coe_one] }
    have hτ : ∀ r, τ r = H'.puncture := fun r => by
      show S.map (r : ℝ) (M H.puncture) = _
      rw [hMp, hSp]
    have h1 : Follows φ τ fun _ => (1 : G) := fun r => Eventually.of_forall fun r' => by
      simp [hτ, hφ.self]
    simpa using hφ.holonomy_eq_conj_of_homotopy (τ := τ) (a := a) (b := b)
      ⟨fun z => S.map (z.2 : ℝ) (a z.1), S.contMDiff_map.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk (a.continuous.comp continuous_fst))⟩
      (fun t => S.map_zero _) (fun t => (hm _).symm)
      (fun r => congrArg (S.map (r : ℝ)) a.source)
      (fun r => congrArg (S.map (r : ℝ)) a.target) h1
  have hb : hφ.holonomy (m.map H.puncture) (Path.Homotopic.Quotient.mk b) = ν 1 * (ν 0)⁻¹ := by
    rw [hφ.holonomy_eq_of_follows (ν := ν ∘ Subtype.val)
      (show Follows φ b (ν ∘ Subtype.val) from ?_)]
    · simp
    · have hb' : (b : I → H'.Surface) = arcRun (AlphaSystem.mk' hr A) q s ∘ Subtype.val :=
        funext fun t => (congrFun (hA' _) _).symm
      rw [hb']
      exact hν.comp continuous_subtype_val
  have hb' : hφ.holonomy H'.puncture (Path.Homotopic.Quotient.mk (arcLoop H' q s' hl'.1)) =
      ν' 1 * (ν' 0)⁻¹ := by
    rw [hφ.holonomy_eq_of_follows (ν := ν' ∘ Subtype.val) (hν'.comp continuous_subtype_val)]
    simp
  rw [← hb, ← hb', hconst]
  exact hval G φ hφ hk' q s s' hl hl'

end FloerTheory.BorderedSides

end
