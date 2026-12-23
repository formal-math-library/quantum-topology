/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRays
import Canon.Lemmas.Skein.SLnCut.FoldFrames
import Canon.Lemmas.Skein.SLnCut.StraightPatch
import Canon.Lemmas.Skein.SLnWebs.Parametrisation

/-!
# A crossing of a web with a wall made straight

Near a transversal crossing with a wall a web is moved, keeping the crossing, until in a given wall
chart it is there a straight strand across the wall with upward framing.

## Main results

* `FurtherTheorems.SLnInjective.exists_isotopic_straight`: one crossing made straight.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein Skein.KRel Skein.SLnCut Skein.Fibred

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The straight strand through `r` across the planes `x₀ = c`, directed by `b`. -/
def crossLine (b : Bool) (r : Space) : Set (TangentPair (𝓡 3) Space) :=
  ⋃ t : ℝ, upRay !₂[t, r 1, r 2] (dirSign b • !₂[1, 0, 0])

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Space → S × ℝ}

/-- A wall chart is injective on pairs of tangent vectors. -/
theorem injective_tangentPairMap (hψ : IsWallChart o A ch ψ) :
    Injective (tangentPairMap (J := 𝓡 3) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ) := by
  rintro ⟨p, v, w⟩ ⟨p', v', w'⟩ h
  obtain rfl : p = p' := hψ.isFibreChart.injective (congrArg Sigma.fst h)
  refine tangentPairMap_injective ?_ h
  exact Function.LeftInverse.injective (g := fun v => fibreCoord ψ (ψ p) v)
    (fibreCoord_mfderiv hψ.isFibreChart p)

/-- The oriented framed points of a curve given in coordinates. -/
theorem framedPoints_coordFrame (hψ : IsWallChart o A ch ψ) {Γ Φ : ℝ → Space} {s : Set ℝ}
    (hs : IsOpen s) (hΓ : ContDiffOn ℝ ∞ Γ s) :
    framedPoints (fun t => coordFrame (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (Γ t) (Φ t)) s =
      tangentPairMap (J := 𝓡 3) ψ '' {z | ∃ t ∈ s, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
        z = ⟨Γ t, a • deriv Γ t, b • Φ t + c • deriv Γ t⟩} := by
  have key : ∀ t ∈ s, ∀ a b c : ℝ,
      (⟨(coordFrame (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (Γ t) (Φ t)).proj,
        a • curveVelocity (fun t => coordFrame (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (Γ t) (Φ t)) s t,
        b • (coordFrame (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (Γ t) (Φ t)).2 +
          c • curveVelocity (fun t => coordFrame (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (Γ t) (Φ t)) s t⟩ :
        TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) =
      tangentPairMap (J := 𝓡 3) ψ ⟨Γ t, a • deriv Γ t, b • Φ t + c • deriv Γ t⟩ := by
    intro t ht a b c
    have hv := curveVelocity_coordFrame (φ := Φ) hψ.isFibreChart hs ht hΓ
    set L : Space →L[ℝ] WebPicture.ModelVec := mfderiv 𝓘(ℝ, Space) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (Γ t)
    refine tangentPair_ext rfl ?_ ?_
    · exact (congrArg (a • · : WebPicture.ModelVec → WebPicture.ModelVec) hv).trans
        (map_smul L a (deriv Γ t)).symm
    · refine (congrArg (fun w : WebPicture.ModelVec => b • L (Φ t) + c • w) hv).trans ?_
      exact ((map_add L _ _).trans
        (congrArg₂ (· + ·) (map_smul L b _) (map_smul L c _))).symm
  ext x
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    exact ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, (key t ht a b c).symm⟩
  · rintro ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩
    exact ⟨t, ht, a, b, c, ha, hb, (key t ht a b c).symm⟩

/-- A wall chart lies over the interior. -/
theorem fst_mem_interior (hψ : IsWallChart o A ch ψ) (q : Space) :
    (ψ q).1 ∈ (𝓡∂ 2).interior S := by
  have h : ψ q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior (S × ℝ) := hψ.isFibreChart.isInteriorPoint q
  rw [ModelWithCorners.interior_prod] at h
  exact h.1

/-- In a wall chart the wall is the plane `x₀ = 0`. -/
theorem fst_mem_iff (hψ : IsWallChart o A ch ψ) (q : Space) : (ψ q).1 ∈ A ↔ q 0 = 0 := by
  rw [hψ.mem_wall_iff _ (hψ.isFibreChart.proj_mem_source q), hψ.isFibreChart.chart_proj]
  rfl

/-- **A crossing made straight.**  A web is moved near a transversal crossing with a wall, keeping
the crossings, until it is near this crossing a straight strand with upward framing. -/
theorem exists_isotopic_straight [T2Space S] (hψ : IsWallChart o A ch ψ) (hA : IsClosed A)
    (W : FramedWeb (𝓡∂ 2) S n) {r : Space} (hr : r 0 = 0) (hrW : ψ r ∈ W.carrier)
    (hrv : ψ r ∉ W.vertices)
    (hd : ∀ x ∈ W.frames, x.1 = ψ r → fibreCoord ψ x.1 x.2.1 0 ≠ 0) {O : Set (S × ℝ)}
    (hO : IsOpen O) (hrO : ψ r ∈ O) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (b : Bool), W.Isotopic W' ∧ W'.vertices = W.vertices ∧
      FramedWeb.AgreeOutside O W W' ∧ (∀ p ∈ W'.carrier, p.1 ∈ A → p ∈ W.carrier) ∧
      (∀ x ∈ W.frames, x.1 = ψ r → 0 < dirSign b * fibreCoord ψ x.1 x.2.1 0) ∧
      ∀ᶠ q in 𝓝 r, ∀ z : TangentPair (𝓡 3) Space, z.1 = q →
        (tangentPairMap ψ z ∈ W'.frames ↔ z ∈ crossLine b r) := by
  have hF := hψ.isFibreChart
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs⟩ := W.exists_param
  have hw : IsSweepWindow o A ch ψ (fun _ => 0) ∅ ∅ :=
    ⟨hψ, contDiff_const, .zero, isOpen_empty, fun q hq => hq.elim, isCompact_empty,
      fun p hp => hp.elim, hA⟩
  -- the strand
  obtain ⟨κ, t₀, ht₀, hκr⟩ : ∃ (κ : Fin nC ⊕ Fin nE) (t₀ : ℝ),
      (∀ j, κ = Sum.inr j → t₀ ∈ Ioo (0 : ℝ) 1) ∧ (strandCurve c e κ t₀).proj = ψ r := by
    rcases mem_fst_webFrames_iff.1 (show ψ r ∈ Sigma.fst '' webFrames c e from hf ▸ hrW) with
      ⟨i, t, ht⟩ | ⟨j, t, ht, hjt⟩
    · exact ⟨Sum.inl i, t, fun j h => absurd h Sum.inl_ne_inr, ht⟩
    · refine ⟨Sum.inr j, t, fun j' _ => ?_, hjt⟩
      by_contra hcon
      obtain ⟨b, rfl⟩ : ∃ b, t = endTime b := by
        rcases eq_or_lt_of_le ht.1 with h0 | h0
        · exact ⟨false, h0.symm⟩
        · exact ⟨true, le_antisymm ht.2 (not_lt.1 fun h1 => hcon ⟨h0, h1⟩)⟩
      exact hrv (hv ▸ ⟨fst_mem_interior hψ r, (j, b), hjt⟩)
  have hJ : strandTimes κ ∈ 𝓝 t₀ := by
    rcases κ with i | j
    exacts [univ_mem, Icc_mem_nhds (ht₀ j rfl).1 (ht₀ j rfl).2]
  have hfr : IsFramedCurve (strandCurve c e κ) (strandTimes κ) := by
    rcases κ with i | j
    exacts [(hp.1 i).1, (hp.2.1 j).1]
  have hd₀ : deriv (coordX ψ (strandCurve c e κ)) t₀ ≠ 0 := by
    rw [hw.deriv_coordX hfr hJ (hκr ▸ mem_range_self r)]
    refine hd ⟨(strandCurve c e κ t₀).proj,
      curveVelocity (strandCurve c e κ) (strandTimes κ) t₀, (strandCurve c e κ t₀).2⟩ ?_ hκr
    rw [hf]
    exact mem_webFrames_iff_exists_strand.2 ⟨κ, self_mem_framedPoints _ (mem_of_mem_nhds hJ)⟩
  obtain ⟨ρ, R, r₀, k, N, Γ, Φ, hr₀, hr₀R, hk, hN, hNO, hrN, hW, hpatch, hΓ, hΦ, hk0, hΓ0, hstrand,
      hΓ1⟩ := hw.exists_straightPatch hp ht₀ hκr hd₀ hO hrO
  have hR : 0 < R := hr₀.trans hr₀R
  have hρ : 0 < ρ := hR.trans (hpatch 0).lt
  have hρ0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hρ, hρ⟩
  have hslice : ∀ u : ℝ, ContDiffOn ℝ ∞ (fun s => Γ (u, s)) (Ioo (-ρ) ρ) := fun u =>
    hΓ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨trivial, hs⟩
  have hm : ∀ u : ℝ, StrictMonoOn (fun z => k * Γ (u, z) 0) (Ioo (-ρ) ρ) := fun u => by
    have hd' : ∀ z ∈ Ioo (-ρ) ρ, HasDerivAt (fun z => k * Γ (u, z) 0)
        (k * deriv (fun z => Γ (u, z)) z 0) z := fun z hz =>
      ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt z
        (((hslice u).differentiableOn (by simp)).differentiableAt
          (Ioo_mem_nhds hz.1 hz.2)).hasDerivAt).const_mul _
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun z hz => (hd' z hz).continuousAt.continuousWithinAt) fun z hz => ?_
    rw [interior_Ioo] at hz
    rw [(hd' z hz).deriv]
    exact hk0 u z hz
  have honly : ∀ u : ℝ, ∀ s ∈ Ioo (-ρ) ρ, Γ (u, s) 0 = 0 → s = 0 := fun u s hs h0 =>
    (hm u).injOn hs hρ0 (by
      show k * Γ (u, s) 0 = k * Γ (u, 0) 0
      rw [hΓ0, h0, hr])
  -- the family of webs
  set G : ℝ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun u s =>
    coordFrame ψ (Γ (u, s)) (Φ (u, s)) with hG
  obtain ⟨hc0, he0⟩ := (hpatch 0).splice_eq_self hp fun s hs =>
    hstrand s (abs_lt.1 (hs.trans (hpatch 0).lt))
  have hsmooth := contMDiffOn_spliceCurve hp hW hpatch
    (hF.contMDiff.comp_contMDiffOn hΓ.contMDiffOn) (continuousOn_coordFrame hF hΓ.continuousOn hΦ)
  have hend : ∀ u x, endFrame (spliceEdges e κ t₀ R (G u)) x = endFrame e x := fun u x =>
    ((hpatch u).endFrame_splice hW x).self_of_nhds
  have hvert : ∀ u, webVertices (spliceEdges e κ t₀ R (G u)) = webVertices e := fun u => by
    simp only [webVertices, hend]
  have hstat : ∀ u, webStates (spliceEdges e κ t₀ R (G u)) s = webStates e s := fun u => by
    funext l
    simp only [webStates, hend]
  let W' : FramedWeb (𝓡∂ 2) S n := ⟨_, _, _, nC, nE, spliceCircles c κ t₀ R (G 1),
    spliceEdges e κ t₀ R (G 1), s, (hpatch 1).isWebParam hW hp, rfl, rfl, rfl⟩
  have hold : W.frames = outerFrames c e κ t₀ ρ ∪ framedPoints (G 0) (Ioo (-ρ) ρ) := by
    have h := (hpatch 0).webFrames_splice hW hp
    rw [hc0, he0] at h
    exact hf.trans h
  have hnew : W'.frames = outerFrames c e κ t₀ ρ ∪ framedPoints (G 1) (Ioo (-ρ) ρ) :=
    (hpatch 1).webFrames_splice hW hp
  -- the changed part is in the set
  have hout : ∀ u u' : ℝ, ∀ x ∈ framedPoints (G u) (Ioo (-ρ) ρ), x.1 ∉ O →
      x ∈ framedPoints (G u') (Ioo (-ρ) ρ) := by
    rintro u u' _ ⟨t, ht, a, b, d, ha, hb, rfl⟩ hx
    have hRt : R ≤ |t| := not_lt.1 fun h => hx (hNO ((hpatch u).mem t h))
    have heq : ∀ z, R ≤ |z| → |z| < ρ → G u z = G u' z := fun z h1 h2 =>
      ((hpatch u).eq_of_le z h1 h2).trans ((hpatch u').eq_of_le z h1 h2).symm
    have hdiff : ∀ u, MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun t => (G u t).proj) (Ioo (-ρ) ρ) t := fun u =>
      ((hpatch u).isFramedCurve.1 t ht).mdifferentiableWithinAt (by simp)
    have hv : @Eq WebPicture.ModelVec (curveVelocity (G u) (Ioo (-ρ) ρ) t)
        (curveVelocity (G u') (Ioo (-ρ) ρ) t) := by
      rcases le_abs.1 hRt with h | h
      · exact curveVelocity_eq_of_eqOn (K := Ico R ρ) (hdiff u) (hdiff u')
          (fun z hz => ⟨by linarith [hz.1], hz.2⟩) (fun z hz => ⟨by linarith [hz.1], hz.2⟩)
          (fun z hz => heq z (hz.1.trans (le_abs_self z))
            (abs_lt.2 ⟨by linarith [hz.1], hz.2⟩)) ⟨h, ht.2⟩
          (uniqueDiffOn_Ico R ρ t ⟨h, ht.2⟩).uniqueMDiffWithinAt
      · exact curveVelocity_eq_of_eqOn (K := Ioc (-ρ) (-R)) (hdiff u) (hdiff u')
          (fun z hz => ⟨hz.1, by linarith [hz.2]⟩) (fun z hz => ⟨hz.1, by linarith [hz.2]⟩)
          (fun z hz => heq z (by linarith [hz.2, neg_le_abs z])
            (abs_lt.2 ⟨hz.1, by linarith [hz.2]⟩)) ⟨ht.1, by linarith⟩
          (uniqueDiffOn_Ioc (-ρ) (-R) t ⟨ht.1, by linarith⟩).uniqueMDiffWithinAt
    have h0 := heq t hRt (abs_lt.2 ht)
    refine ⟨t, ht, a, b, d, ha, hb, tangentPair_ext (congrArg Bundle.TotalSpace.proj h0) ?_ ?_⟩
    · exact congrArg (a • · : WebPicture.ModelVec → WebPicture.ModelVec) hv
    · exact congrArg₂ (fun x y : WebPicture.ModelVec => b • x + d • y)
        (congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
          (z.2 : WebPicture.ModelVec)) h0) hv
  refine ⟨W', decide (0 < k), .rel _ _ ⟨nC, nE, fun u => spliceCircles c κ t₀ R (G u),
    fun u => spliceEdges e κ t₀ R (G u), s, fun i => ?_, fun j => hsmooth (.inr j),
    fun u _ => (hpatch u).isWebParam hW hp, ?_, ?_, ?_, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hsmooth (.inl i)
    simp only [strandTimes, Sum.elim_inl, univ_prod_univ, contMDiffOn_univ,
      continuousOn_univ] at h1
    exact h1
  · exact hf.trans (congrArg₂ webFrames hc0.symm he0.symm)
  · exact hv.trans (hvert 0).symm
  · exact hs.trans (hstat 0).symm
  · exact (hvert 1).trans hv.symm
  · refine ⟨?_, by rw [show W'.vertices = W.vertices from (hvert 1).trans hv.symm], fun l => by
      rw [show W'.states = W.states from (hstat 1).trans hs.symm]⟩
    rw [hold, hnew]
    ext x
    constructor
    · rintro ⟨hx | hx, hxO⟩
      exacts [⟨.inl hx, hxO⟩, ⟨.inr (hout 0 1 x hx hxO), hxO⟩]
    · rintro ⟨hx | hx, hxO⟩
      exacts [⟨.inl hx, hxO⟩, ⟨.inr (hout 1 0 x hx hxO), hxO⟩]
  · rintro _ ⟨x, hx, rfl⟩ hxA
    rw [hnew] at hx
    rcases hx with hx | ⟨t, ht, a, b, d, ha, hb, rfl⟩
    · exact ⟨x, hold ▸ .inl hx, rfl⟩
    · have h0 : Γ (1, t) 0 = 0 := (fst_mem_iff hψ _).1 hxA
      obtain rfl := honly 1 t ht h0
      show ψ (Γ (1, 0)) ∈ W.carrier
      rwa [hΓ0]
  · intro x hx hxr
    rw [hold] at hx
    rcases hx with hx | hx
    · exact absurd (hxr ▸ hrN) (fst_notMem_of_mem_outerFrames hW hx)
    · rw [hG, framedPoints_coordFrame hψ isOpen_Ioo (hslice 0)] at hx
      obtain ⟨_, ⟨t, ht, a, b, d, ha, hb, rfl⟩, rfl⟩ := hx
      have h0 : Γ (0, t) = r := hF.injective hxr
      obtain rfl := honly 0 t ht (by rw [h0, hr])
      have h1 := fibreCoord_mfderiv hF (Γ (0, 0)) (a • deriv (fun z => Γ (0, z)) 0)
      have h2 : fibreCoord ψ (tangentPairMap (J := 𝓡 3) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ
          ⟨Γ (0, 0), a • deriv (fun z => Γ (0, z)) 0, b • Φ (0, 0) +
            d • deriv (fun z => Γ (0, z)) 0⟩).1 (tangentPairMap (J := 𝓡 3)
              (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ ⟨Γ (0, 0), a • deriv (fun z => Γ (0, z)) 0, b • Φ (0, 0)
                + d • deriv (fun z => Γ (0, z)) 0⟩).2.1 = a • deriv (fun z => Γ (0, z)) 0 := h1
      rw [h2]
      have h3 := hk0 0 0 hρ0
      show 0 < dirSign (decide (0 < k)) * (a * deriv (fun z => Γ (0, z)) 0 0)
      by_cases hk' : 0 < k
      · simp only [hk', decide_true, dirSign, cond_true, one_mul]
        exact mul_pos ha (pos_of_mul_pos_right h3 hk'.le)
      · simp only [hk', decide_false, dirSign, cond_false]
        nlinarith [lt_of_le_of_ne (not_lt.1 hk') hk]
  · -- the rays of the straight part
    have hray : ∀ t, |t| < r₀ → Φ (1, t) = upVector ∧
        upRay (Γ (1, t)) (deriv (fun z => Γ (1, z)) t) =
        upRay !₂[t * k, r 1, r 2] (dirSign (decide (0 < k)) • !₂[1, 0, 0]) := by
      intro t ht
      have h1 := hΓ1 t ht.le
      have h2 : HasDerivAt (fun z => Γ (1, z)) (k • EuclideanSpace.single 0 1) t := by
        have h3 : HasDerivAt (fun z : ℝ => r + (z * k) • (EuclideanSpace.single 0 1 : Space))
            ((1 * k) • EuclideanSpace.single 0 1) t :=
          (((hasDerivAt_id t).mul_const k).smul_const _).const_add r
        rw [one_mul] at h3
        refine h3.congr_of_eventuallyEq ?_
        filter_upwards [continuous_abs.continuousAt.eventually_lt_const ht] with z hz
        exact (hΓ1 z hz.le).1
      refine ⟨h1.2, ?_⟩
      rw [h2.deriv, h1.1, ← upRay_smul _ (dirSign (decide (0 < k)) • !₂[1, 0, 0]) (abs_pos.2 hk)]
      congr 1
      · ext i
        fin_cases i <;> simp [hr]
      · by_cases hk' : 0 < k
        · simp only [hk', decide_true, dirSign, cond_true, one_smul, abs_of_pos hk']
          ext i
          fin_cases i <;> simp
        · simp only [hk', decide_false, dirSign, cond_false, neg_smul, one_smul,
            abs_of_nonpos (not_lt.1 hk')]
          ext i
          fin_cases i <;> simp
    have hr₀ρ : r₀ < ρ := hr₀R.trans (hpatch 0).lt
    have hnear : ∀ t ∈ Ioo (-ρ) ρ, |Γ (1, t) 0| < |k| * r₀ → |t| < r₀ := by
      intro t ht h
      by_contra hcon
      have h1 : |k * Γ (1, t) 0| < k * k * r₀ := by
        rw [abs_mul, ← abs_mul_abs_self k, mul_assoc]
        exact mul_lt_mul_of_pos_left h (abs_pos.2 hk)
      have h2 : ∀ z, |z| = r₀ → k * Γ (1, z) 0 = k * k * z := fun z hz => by
        rw [(hΓ1 z hz.le).1]
        simp [hr]
        ring
      rcases le_abs.1 (not_lt.1 hcon) with h3 | h3
      · have h4 := (hm 1).monotoneOn ⟨by linarith, hr₀ρ⟩ ht h3
        simp only [h2 r₀ (abs_of_pos hr₀)] at h4
        linarith [le_abs_self (k * Γ (1, t) 0)]
      · have h4 := (hm 1).monotoneOn ht ⟨by linarith, by linarith⟩ (show t ≤ -r₀ by linarith)
        simp only [h2 (-r₀) (by rw [abs_neg, abs_of_pos hr₀])] at h4
        linarith [neg_le_abs (k * Γ (1, t) 0)]
    filter_upwards [(hN.preimage hF.contMDiff.continuous).mem_nhds hrN,
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).abs.continuousAt.eventually_lt_const
        (show |r 0| < |k| * r₀ by rw [hr, abs_zero]; exact mul_pos (abs_pos.2 hk) hr₀)]
      with q hqN hq0 z hz
    rw [hnew, hG, framedPoints_coordFrame hψ isOpen_Ioo (hslice 1)]
    constructor
    · rintro (h | ⟨_, ⟨t, ht, a, b, d, ha, hb, rfl⟩, h⟩)
      · exact absurd (show ψ z.1 ∈ N from hz ▸ hqN) (fst_notMem_of_mem_outerFrames hW h)
      · obtain rfl := injective_tangentPairMap hψ h
        obtain rfl : Γ (1, t) = q := hz
        obtain ⟨h1, h2⟩ := hray t (hnear t ht hq0)
        refine mem_iUnion.2 ⟨t * k, h2 ▸ ⟨a, b, d, ha, hb, ?_⟩⟩
        rw [h1]
    · intro h
      obtain ⟨t', h⟩ := mem_iUnion.1 h
      have hq : !₂[t', r 1, r 2] = q := (fst_of_mem_upRay h).symm.trans hz
      have ht' : |t'| < |k| * r₀ := by
        rw [← hq] at hq0
        exact hq0
      have ht : |t' / k| < r₀ := by
        rw [abs_div, div_lt_iff₀ (abs_pos.2 hk), mul_comm]
        exact ht'
      obtain ⟨h1, h2⟩ := hray (t' / k) ht
      rw [div_mul_cancel₀ _ hk] at h2
      rw [← h2] at h
      obtain ⟨a, b, d, ha, hb, rfl⟩ := h
      refine .inr ⟨_, ⟨t' / k, abs_lt.1 (ht.trans hr₀ρ), a, b, d, ha, hb, ?_⟩,
        rfl⟩
      rw [h1]

end FurtherTheorems.SLnInjective
