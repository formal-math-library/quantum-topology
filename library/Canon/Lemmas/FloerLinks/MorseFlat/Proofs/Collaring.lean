/-
A cobordism made a cylinder near its ends.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.Part
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarRest
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Agreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RegularTimes
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.MorsePosition
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.TracedSlices
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.LinkFamilyNearby

/-!
# Collars at the ends

Near an end the slices of a cobordism are one moving link.  An isotopy
that runs back along it makes them stand still near the end and changes nothing else but the
times of the slices there.  So a cobordism isotopic relative to the boundary to a collared one
is, up to an isotopy fixed near the ends, unchanged away from the ends.

## Main results

* `FloerLinks.MorseFlat.exists_endCollar`: one end.
* `FloerLinks.MorseFlat.exists_relCollars`: both.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

open Canon Canon.LinkCobordism

variable {L₀ L₁ : Canon.Link}

/-- Near an end an isotopy relative to the boundary makes the slices stand still next to the
end, those nearby being slices of other times near the end. -/
theorem exists_endCollar (T : Canon.LinkCobordism L₀ L₁) {e : ℝ} (he : e = 0 ∨ e = 1) {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ (G : Canon.LinkCobordism L₀ L₁) (d : ℝ), 0 < d ∧ d ≤ δ ∧ T.IsIsotopicRelBoundary G ∧
      (∀ p u v, δ ≤ |p.2 - e| → (G.IsPositiveFrame p u v ↔ T.IsPositiveFrame p u v)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, |τ - e| ≤ δ → ∃ τ' ∈ Icc (0 : ℝ) 1, |τ' - e| ≤ δ ∧
        (|τ - e| ≤ d → τ' = e) ∧ ∀ L, T.IsSliceAt τ' L → G.IsSliceAt τ L := by
  classical
  have heI : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  -- the ends are slices, so no point on them is critical
  have hreg : ∀ p ∈ T.carrier, p.2 = e → ¬ T.IsCriticalPoint p := fun p hp hpe hc => by
    have key : ∀ M, T.IsSliceAt e M → False := fun M hM => by
      obtain ⟨i, s, hs⟩ := M.exists_eq_curve
        (hM.1.subset (show (p.1, e) ∈ T.carrier by rw [← hpe]; exact hp))
      obtain ⟨w, hw, hpos⟩ := hM.2 i s
      rw [hs, ← hpe] at hpos
      exact hw.ne' (hc.2 w (mem_tangentSpan_of_isPositiveFrame T hpos).1)
    rcases he with rfl | rfl
    exacts [key _ T.slice_zero, key _ T.slice_one]
  -- no critical points near the end
  obtain ⟨η, hη, hηreg⟩ : ∃ η > 0, ∀ p ∈ T.carrier, |p.2 - e| ≤ η → ¬ T.IsCriticalPoint p := by
    have hout : e ∉ Prod.snd '' {p | T.IsCriticalPoint p} := by
      rintro ⟨p, hp, rfl⟩
      exact hreg p hp.1 rfl hp
    have hcl : IsCompact {p | T.IsCriticalPoint p} :=
      T.isCompact.of_isClosed_subset T.isClosed_setOf_isCriticalPoint fun p hp => hp.1
    obtain ⟨η, hη, hball⟩ :=
      Metric.mem_nhds_iff.1 ((hcl.image continuous_snd).isClosed.isOpen_compl.mem_nhds hout)
    refine ⟨η / 2, half_pos hη, fun p hp hpe hc => hball ?_ ⟨p, hc, rfl⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  set I : Set ℝ := Icc (e - η) (e + η) ∩ Icc 0 1 with hIdef
  obtain ⟨V, hV, hVs⟩ := T.exists_levelField_of_regular (isClosed_Icc.inter isClosed_Icc)
    (I := I) inter_subset_right fun p hp hpI =>
      hηreg p hp (abs_le.2 ⟨by linarith [hpI.1.1], by linarith [hpI.1.2]⟩)
  have heI' : e ∈ I := ⟨⟨by linarith, by linarith⟩, heI⟩
  obtain ⟨L, hL⟩ := hV.exists_levelLink T.isCompact heI'
  obtain ⟨ε, hε, H, hH, hper, hH0, hlink⟩ := hV.exists_levelFamily T.isCompact heI' hL
  have hHd : ∀ i u, Differentiable ℝ (H i u) := fun i u =>
    ((hH i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  -- the family is one of links near the end, inside the slab or not
  have hlinks : ∀ᶠ u in 𝓝 e,
      (∀ i j s t, H i u s = H j u t → i = j ∧ ∃ k : ℤ, t = s + k) ∧
      ∀ i s, deriv (H i u) s ≠ 0 := by
    refine (L.eventually_eq_imp_of_family hH hper hH0).and ?_
    have : ∀ᶠ u in 𝓝 e, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, deriv (H i u) s ≠ 0 := by
      refine eventually_all.2 fun i =>
        isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
      refine (continuous_deriv_family (hH i)).continuousAt.eventually
        (isOpen_ne.mem_nhds ?_)
      simpa [hH0] using L.deriv_ne_zero i s
    filter_upwards [this] with u hu i s
    rw [← periodic_one_fract (periodic_one_deriv (hper i u))]
    exact hu i _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  obtain ⟨a, ha, hgood⟩ := Metric.eventually_nhds_iff.1 hlinks
  obtain ⟨d, hd, hdδ, hdη, hdε, hda⟩ :
      ∃ d > 0, 3 * d ≤ δ ∧ 2 * d ≤ η ∧ 2 * d < ε ∧ 3 * d ≤ a := by
    refine ⟨min (min (δ / 3) (η / 2)) (min (ε / 3) (a / 3)), by positivity, ?_, ?_, ?_, ?_⟩
    all_goals
      linarith [min_le_left (min (δ / 3) (η / 2)) (min (ε / 3) (a / 3)),
        min_le_right (min (δ / 3) (η / 2)) (min (ε / 3) (a / 3)), min_le_left (δ / 3) (η / 2),
        min_le_right (δ / 3) (η / 2), min_le_left (ε / 3) (a / 3), min_le_right (ε / 3) (a / 3)]
  obtain ⟨c, hc, -, hcid, hcb⟩ :=
    SmoothReparam.exists_clamp (a := 2 * d) (b := 3 * d) (by linarith) (by linarith)
  let bump : ContDiffBump e := ⟨d, 2 * d, hd, by linarith⟩
  let K : Fin L.numComponents → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun i z =>
    H i (e + c ((z.1.2 - e) * (1 - z.1.1))) z.2
  have hKd : ∀ p : ℝ × ℝ, dist (e + c ((p.2 - e) * (1 - p.1))) e < a := fun p => by
    rw [Real.dist_eq, add_sub_cancel_left]
    exact (hcb _).trans_le hda
  obtain ⟨F, hF, hF', hF0, hsnd, hfix, hcar⟩ := exists_levelMotion
    (H := K) (fun i => (hH i).comp (((contDiff_const.add (hc.comp
      ((contDiff_fst.snd.sub contDiff_const).mul (contDiff_const.sub contDiff_fst.fst))))).prodMk
        contDiff_snd))
    (fun i p => hper i (e + c ((p.2 - e) * (1 - p.1)))) (fun i p t => (hgood (hKd p)).2 i t)
    (fun i j p t t' h => (hgood (hKd p)).1 i j t t' h)
    (lam := bump) bump.contDiff fun τ => ⟨bump.nonneg, bump.le_one⟩
  have hstill : ∀ s x τ, (τ = e ∨ 2 * d ≤ |τ - e|) → F s (x, τ) = (x, τ) := fun s x τ hτ => by
    refine hfix s x τ (hτ.elim (fun h => .inr fun i t u => by simp [K, h]) fun h => .inl ?_)
    exact bump.zero_of_le_dist (by rwa [Real.dist_eq])
  have hends : ∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1) := fun s x => by
    rcases he with rfl | rfl
    · exact ⟨hstill s x 0 (.inl rfl), hstill s x 1 (.inr (by norm_num; linarith))⟩
    · exact ⟨hstill s x 0 (.inr (by norm_num; linarith)), hstill s x 1 (.inl rfl)⟩
  have hslab : ∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun s p => by rw [hsnd]
  have hd₁ := (contDiff_apply_one hF).differentiable (by simp)
  have hd₂ := (contDiff_symm_apply_one hF').differentiable (by simp)
  set G := T.map (F 1) (contDiff_apply_one hF) (contDiff_symm_apply_one hF') (hends 1) (hslab 1)
  -- away from the end nothing happens
  have hsame : ∀ p u v, 2 * d < |p.2 - e| →
      (G.IsPositiveFrame p u v ↔ T.IsPositiveFrame p u v) := fun p u v hp => by
    have hid : (F 1).symm =ᶠ[𝓝 p] id := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_abs.comp (continuous_snd.sub continuous_const))).mem_nhds hp] with q hq
      exact (F 1).symm_apply_eq.2 (hstill 1 q.1 q.2 (.inr (le_of_lt hq))).symm
    show T.IsPositiveFrame ((F 1).symm p) _ _ ↔ _
    rw [hid.self_of_nhds, hid.fderiv_eq, fderiv_id]
    rfl
  have hlev : ∀ u ∈ Icc (0 : ℝ) 1, |u - e| ≤ 2 * d →
      {x | (x, u) ∈ T.carrier} = ⋃ i, range (H i u) ∧
      ∀ i s, ∃ w : SpaceTime, 0 < w.2 ∧ T.IsPositiveFrame (H i u s, u) w (deriv (H i u) s, 0) := by
    intro u hu hue
    have huI : u ∈ I := ⟨⟨by linarith [(abs_le.1 (hue.trans hdη)).1],
      by linarith [(abs_le.1 (hue.trans hdη)).2]⟩, hu⟩
    obtain ⟨L', σ, hσ, hL'⟩ := hlink u huI (by rw [Real.dist_eq]; linarith)
    obtain ⟨himg, hpos⟩ := hVs u L' huI hL'
    refine ⟨himg.trans ?_, fun i s => by simpa [hσ] using hpos (σ i) s⟩
    refine (σ.surjective.iUnion_comp fun j => range (L'.curve j)).symm.trans ?_
    simp only [hσ]
  refine ⟨G, d, hd, by linarith, T.isIsotopicRelBoundary_map F hF hF' hF0 hends hslab,
    fun p u v hp => hsame p u v (by linarith), fun τ hτ hτe => ?_⟩
  by_cases hτd : |τ - e| ≤ 2 * d
  swap
  · refine ⟨τ, hτ, hτe, fun h => absurd h (by linarith), fun M hM => ?_⟩
    exact (isSliceAt_congr (a := τ) (b := τ)
      (fun p u v hp => (hsame p u v (by
        rw [show p.2 = τ from le_antisymm hp.2 hp.1]; linarith)).symm) (left_mem_Icc.2 le_rfl)).1 hM
  set τ' := e + (τ - e) * (1 - bump τ) with hτ'
  have hb0 : 0 ≤ 1 - bump τ := sub_nonneg.2 bump.le_one
  have hb1 : 1 - bump τ ≤ 1 := sub_le_self _ bump.nonneg
  have hτ'e : |τ' - e| ≤ |τ - e| := by
    rw [hτ', add_sub_cancel_left, abs_mul, abs_of_nonneg hb0]
    exact mul_le_of_le_one_right (abs_nonneg _) hb1
  have hτ'I : τ' ∈ Icc (0 : ℝ) 1 := by
    have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem heI hτ ⟨hb0, hb1⟩
    rwa [smul_eq_mul, mul_comm] at this
  refine ⟨τ', hτ'I, hτ'e.trans hτe, fun h => ?_, fun M hM => ?_⟩
  · rw [hτ', bump.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq]), sub_self,
      mul_zero, add_zero]
  have hK₀ : ∀ i, (fun s => K i ((0, τ), s)) = H i τ := fun i => funext fun s => by
    show H i (e + c ((τ - e) * (1 - 0))) s = _
    rw [sub_zero, mul_one, hcid _ hτd, add_sub_cancel]
  have hK₁ : ∀ i s, K i ((bump τ, τ), s) = H i τ' s := fun i s => by
    show H i (e + c ((τ - e) * (1 - bump τ))) s = _
    rw [hcid]
    rw [abs_mul, abs_of_nonneg hb0]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb1).trans hτd
  have hmoved : ∀ i, (fun s => (F 1 (H i τ s, τ)).1) = H i τ' := fun i => funext fun s => by
    rw [← hK₀ i, hcar i τ hτ s, hK₁]
  obtain ⟨himg, hpos⟩ := isTracedSlice_image T hd₁ hd₂ (hsnd 1)
    (fun i => hHd i τ) (hlev τ hτ hτd)
  simp only [fun i s => congrFun (hmoved i) s] at himg hpos
  obtain ⟨himg', hpos'⟩ := hlev τ' hτ'I (hτ'e.trans hτd)
  let M' : Canon.Link :=
    { numComponents := L.numComponents
      curve := fun i => H i τ'
      smooth := fun i => (hH i).comp (contDiff_const.prodMk contDiff_id)
      periodic := fun i => hper i τ'
      deriv_ne_zero := fun i s => (hgood (by rw [Real.dist_eq]; linarith)).2 i s
      eq_imp := (hgood (show dist τ' e < a by rw [Real.dist_eq]; linarith)).1 }
  exact IsSliceAt.transfer
    (show T.IsSliceAt τ' M' from ⟨himg', hpos'⟩) hM
    (show G.IsSliceAt τ M' from ⟨himg, hpos⟩)

/-- **A cobordism isotopic relative to the boundary to a collared one** is, away from the ends,
one isotopic to it by an isotopy fixed near the ends, whose slices near the ends are slices of it
near the ends. -/
theorem exists_relCollars {S T : Canon.LinkCobordism L₀ L₁} (hS : S.IsCollared)
    (hST : S.IsIsotopicRelBoundary T) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ G : Canon.LinkCobordism L₀ L₁, S.IsIsotopicRelCollars G ∧
      (∀ p u v, p.2 ∈ Icc δ (1 - δ) → (G.IsPositiveFrame p u v ↔ T.IsPositiveFrame p u v)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ Ioo δ (1 - δ) → ∃ τ' ∈ Icc (0 : ℝ) 1, τ' ∉ Ioo δ (1 - δ) ∧
        ∀ L, T.IsSliceAt τ' L → G.IsSliceAt τ L := by
  obtain ⟨G₀, d₀, hd₀, hd₀δ, hiso₀, hfar₀, hnear₀⟩ :=
    exists_endCollar T (.inl rfl) hδ (by linarith)
  obtain ⟨G, d₁, hd₁, hd₁δ, hiso₁, hfar₁, hnear₁⟩ :=
    exists_endCollar G₀ (.inr rfl) hδ (by linarith)
  -- near the first end as after the first isotopy, near the last as before it
  have hlow : ∀ τ ≤ δ, ∀ L, G₀.IsSliceAt τ L → G.IsSliceAt τ L := fun τ hτ L hL =>
    (isSliceAt_congr (a := τ) (b := τ) (fun p u v hp => (hfar₁ p u v (by
      rw [abs_of_nonpos (by linarith [hp.2])]; linarith [hp.2])).symm) (left_mem_Icc.2 le_rfl)).1 hL
  have hhigh : ∀ τ, 1 - δ ≤ τ → ∀ L, T.IsSliceAt τ L → G₀.IsSliceAt τ L := fun τ hτ L hL =>
    (isSliceAt_congr (a := τ) (b := τ) (fun p u v hp => (hfar₀ p u v (by
      rw [sub_zero, abs_of_nonneg (by linarith [hp.1])]; linarith [hp.1])).symm)
      (left_mem_Icc.2 le_rfl)).1 hL
  have hcol : G.IsCollared := by
    refine ⟨min d₀ d₁, lt_min hd₀ hd₁, fun x t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · have ht0 : t ≤ d₀ := ht.2.trans (min_le_left _ _)
      obtain ⟨τ', -, -, he, hsl⟩ := hnear₀ t ⟨ht.1, by linarith⟩ (by
        rw [sub_zero, abs_of_nonneg ht.1]; linarith)
      have hτ' : τ' = 0 := he (by rwa [sub_zero, abs_of_nonneg ht.1])
      exact Set.ext_iff.1 (hlow t (by linarith) _ (hsl _ (hτ' ▸ T.slice_zero))).1 x
    · have ht1 : 1 - t ≤ d₁ := by linarith [ht.1, min_le_right d₀ d₁]
      obtain ⟨τ', -, -, he, hsl⟩ := hnear₁ t ⟨by linarith, ht.2⟩ (by
        rw [abs_of_nonpos (by linarith [ht.2])]; linarith)
      have hτ' : τ' = 1 := he (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith)
      exact Set.ext_iff.1 (hsl _ (hτ' ▸ G₀.slice_one)).1 x
  refine ⟨G, ((hST.trans hiso₀).trans hiso₁).isIsotopicRelCollars hS hcol, fun p u v hp => ?_,
    fun τ hτ hτm => ?_⟩
  · exact (hfar₁ p u v (by rw [abs_of_nonpos (by linarith [hp.2])]; linarith [hp.2])).trans
      (hfar₀ p u v (by rw [sub_zero, abs_of_nonneg (by linarith [hp.1])]; exact hp.1))
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hτm
  rcases hτm with h | h
  · obtain ⟨τ', hτ', hτ'e, -, hsl⟩ := hnear₀ τ hτ (by rwa [sub_zero, abs_of_nonneg hτ.1])
    rw [sub_zero, abs_of_nonneg hτ'.1] at hτ'e
    exact ⟨τ', hτ', fun hm => hm.1.not_ge hτ'e, fun L hL => hlow τ h L (hsl L hL)⟩
  · obtain ⟨τ', hτ', hτ'e, -, hsl⟩ := hnear₁ τ hτ (by
      rw [abs_of_nonpos (by linarith [hτ.2])]; linarith)
    rw [abs_of_nonpos (by linarith [hτ'.2])] at hτ'e
    exact ⟨τ', hτ', fun hm => by linarith [hm.2],
      fun L hL => hsl L (hhigh τ' (by linarith) L hL)⟩

end FloerLinks.MorseFlat
