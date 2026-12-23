/-
Maps of a neighbourhood of the middle line of a box without twist are moves.
-/
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Exact.LineFrame

/-!
# Straightening along the middle line

A local diffeomorphism about the middle line of the box that keeps the line, is the identity near
its ends and whose differential does not twist the framing direction agrees near the line with the
last map of an isotopy supported near the inner part of the line: the parameter is slid, the
differentials are reached by small linear steps, and what is left is small near the line.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.Exact.framingPart`: the part in the cross-section of an image of the
  framing direction.

## Main results

* `FieldTheoryResults.SurgeryHQFT.Exact.exists_isMoveIn_eq`: the move.
-/

open Set Filter Function Metric IsotopyExtension
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.Exact

/-- The part in the cross-section of the image of the framing direction, the height as real
part. -/
def framingPart (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) : ℂ :=
  ⟨(L (0, 0, 1)).2.2, (L (0, 0, 1)).1⟩

/-- A smooth function that is constant outside `[δ, 1 - δ]` where it is given extends. -/
theorem exists_extend_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {I : Set ℝ} (hI : IsOpen I) {δ : ℝ} (hsub : Icc δ (1 - δ) ⊆ I) (hf : ContDiffOn ℝ ∞ f I) {c : E}
    (hc : ∀ t ∈ I, t ∉ Icc δ (1 - δ) → f t = c) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ (∀ t ∈ I, g t = f t) ∧ ∀ t ∉ Icc δ (1 - δ), g t = c := by
  classical
  let g : ℝ → E := fun t => if t ∈ Icc δ (1 - δ) then f t else c
  have hgI : ∀ t ∈ I, g t = f t := fun t ht => by
    by_cases h : t ∈ Icc δ (1 - δ)
    · exact if_pos h
    · simp only [g, if_neg h, hc t ht h]
  refine ⟨g, contDiff_iff_contDiffAt.2 fun t => ?_, hgI, fun t ht => if_neg ht⟩
  by_cases h : t ∈ Icc δ (1 - δ)
  · exact ((hf t (hsub h)).contDiffAt (hI.mem_nhds (hsub h))).congr_of_eventuallyEq
      (eventually_of_mem (hI.mem_nhds (hsub h)) hgI)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds h) fun x hx => if_neg hx)

/-- **Sliding the parameter.**  An increasing change of the parameter that is the identity outside
`[δ, 1 - δ]` is made by a move that keeps the places in the cross-sections. -/
theorem exists_isMoveIn_slide {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hd : ∀ t, 0 < deriv τ t) {δ : ℝ}
    (hτe : ∀ t ∉ Icc δ (1 - δ), τ t = t) {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hOl : ∀ t ∈ Icc δ (1 - δ), midLine t ∈ O) :
    ∃ Φ, IsMoveIn O Φ ∧ (∀ u q, sectionPos (Φ u q) = sectionPos q) ∧
      ∀ᶠ q in 𝓝ˢ (midLine '' Icc 0 1), Φ 1 q = (q.1, τ q.2.1, q.2.2) := by
  obtain ⟨r, hr, hrO⟩ := exists_lineTube_subset hO hOl
  obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Icc δ (1 - δ), ‖τ t - t‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn (hτ.continuous.sub continuous_id).continuousOn
  let k : ℝ × ℝ × ℝ → ℝ := fun p => Real.smoothTransition p.1 * lineCutoff r (p.2.1, 0, p.2.2)
  let f : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun x => x.2 + k x.1 * (τ x.2 - x.2)
  have hk : ∀ p, k p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) sectionBump.nonneg,
      mul_le_one₀ (Real.smoothTransition.le_one _) sectionBump.nonneg sectionBump.le_one⟩
  have hks : ContDiff ℝ ∞ k := (Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((contDiff_lineCutoff r).comp (by fun_prop))
  have hf : ContDiff ℝ ∞ f := contDiff_snd.add ((hks.comp contDiff_fst).mul
    ((hτ.comp contDiff_snd).sub contDiff_snd))
  have hτd : ∀ t, HasDerivAt τ (deriv τ t) t := fun t =>
    ((hτ.differentiable (by simp)) t).hasDerivAt
  have hfd : ∀ p t, 0 < deriv (fun t => f (p, t)) t := fun p t => by
    have h : HasDerivAt (fun t => f (p, t)) (1 + k p * (deriv τ t - 1)) t :=
      (hasDerivAt_id t).add (((hτd t).sub (hasDerivAt_id t)).const_mul (k p))
    rw [h.deriv]
    rcases eq_or_lt_of_le (hk p).1 with h0 | h0
    · rw [← h0]; simp
    · nlinarith [(hk p).2, mul_pos h0 (hd t)]
  have hbd : ∀ p t, |f (p, t) - t| ≤ max M 0 := fun p t => by
    simp only [f, add_sub_cancel_left, abs_mul, abs_of_nonneg (hk p).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hk p).2).trans ?_
    by_cases ht : t ∈ Icc δ (1 - δ)
    · exact (hM t ht).trans (le_max_left _ _)
    · simp [hτe t ht]
  have hsurj : ∀ p, Surjective fun t => f (p, t) := fun p y => by
    set m := max M 0
    have hm : 0 ≤ m := le_max_right _ _
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show y - m ≤ y + m by linarith)
      ((hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (f := fun t => f (p, t)))
      (show y ∈ Icc (f (p, y - m)) (f (p, y + m)) from
        ⟨by linarith [(abs_le.1 (hbd p (y - m))).2], by linarith [(abs_le.1 (hbd p (y + m))).1]⟩)
    exact ⟨t, ht⟩
  obtain ⟨G, hG, hGl, hGr⟩ := Real.exists_contDiff_fibrewise_inverse hf hfd hsurj
  refine ⟨fun u q => (q.1, f ((u, q.1, q.2.2), q.2.1), q.2.2), ⟨⟨?_, fun q => ?_,
    fun u => ⟨⟨fun q => (q.1, G ((u, q.1, q.2.2), q.2.1), q.2.2), ?_, fun q => ?_, fun q => ?_⟩,
      by simp, mapsTo_empty _ _, fun _ _ => notMem_empty _⟩⟩,
    lineTube r δ (1 - δ), isCompact_lineTube _ _ _, hrO, fun u q hq => ?_⟩, fun u q => rfl, ?_⟩
  · exact (contDiff_fst.comp contDiff_snd).prodMk
      ((hf.comp (by fun_prop)).prodMk (by fun_prop))
  · simp [f, k, Real.smoothTransition.zero]
  · exact contDiff_fst.prodMk ((hG.comp (by fun_prop)).prodMk (by fun_prop))
  · simp [hGl]
  · simp [hGr]
  · rcases not_and_or.1 hq with h | h
    · simp only [not_le] at h
      simp [f, k, (lineCutoff_spec hr (q.1, (0 : ℝ), q.2.2)).2 h.le]
    · simp [f, hτe _ h]
  · rw [eventually_nhdsSet_iff_forall]
    rintro _ ⟨t, -, rfl⟩
    have hopen : IsOpen {q : ℝ × ℝ × ℝ | ‖sectionPos q‖ < r / 2} :=
      isOpen_lt contDiff_sectionPos.continuous.norm continuous_const
    filter_upwards [hopen.mem_nhds (show ‖sectionPos (midLine t)‖ < r / 2 by
      simp [sectionPos, midLine]; positivity)] with q hq
    simp [f, k, Real.smoothTransition.one,
      (lineCutoff_spec hr (q.1, (0 : ℝ), q.2.2)).1 (le_of_lt (show ‖sectionPos q‖ < r / 2 from hq))]

/-- An injective map of cross-sections has a minor other than `0`. -/
theorem sectionMinor_ne_zero {w w' : ℂ} {b c : ℝ} (h : Injective (sectionMap w w' b c)) :
    sectionMinor w w' ≠ 0 := fun h0 => by
  have key : ∀ v : ℝ × ℝ × ℝ, v.1 * w'.im + v.2.2 * w.im = 0 → v.1 * w'.re + v.2.2 * w.re = 0 →
      v.1 = 0 ∧ v.2.2 = 0 := fun v h1 h2 => by
    have e : sectionMap w w' b c (v.1, -(v.1 * b + v.2.2 * c), v.2.2) = sectionMap w w' b c 0 := by
      rw [map_zero, sectionMap_apply, h1, h2]
      exact Prod.ext rfl (Prod.ext (by simp) rfl)
    have := h e
    simp only [Prod.mk_eq_zero] at this
    exact ⟨this.1, this.2.2⟩
  have hv := sectionMinor.eq_def w w'
  rw [h0] at hv
  obtain ⟨h1, h2⟩ := key (w.re, 0, -w'.re) (by dsimp only; linarith) (by ring)
  obtain ⟨h3, h4⟩ := key (w.im, 0, -w'.im) (by ring) (by dsimp only; linarith)
  simp only [neg_eq_zero] at h1 h2 h3 h4
  have := key (1, 0, 0) (by simp [h4]) (by simp [h2])
  simp at this

/-- A move that fixes the line, near it a step of linear maps. -/
theorem hasFDerivAt_step {D : ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} (hD : ContDiff ℝ ∞ D)
    (hDt : ∀ t, D t (0, 1, 0) = 0) (t : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ => D q.2.1 (q.1 - 1 / 2, 0, q.2.2)) (D t) (midLine t) := by
  set P : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) with hP
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => ((q.1 - 1 / 2, 0, q.2.2) : ℝ × ℝ × ℝ)) P
      (midLine t) := by
    have e : (fun q : ℝ × ℝ × ℝ => ((q.1 - 1 / 2, 0, q.2.2) : ℝ × ℝ × ℝ)) =
        fun q => P q - (1 / 2, 0, 0) := funext fun q => by simp [P]
    rw [e]
    exact P.hasFDerivAt.sub_const _
  have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => D q.2.1) (midLine t) :=
    ((hD.differentiable (by simp)) _).comp _ (by fun_prop)
  refine (h2.hasFDerivAt.clm_apply h1).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hv : (v.1, 0, v.2.2) + v.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) = v := by
    ext <;> simp
  have h0 : (((midLine t).1 - 1 / 2, 0, (midLine t).2.2) : ℝ × ℝ × ℝ) = 0 := by simp [midLine]
  simp only [ContinuousLinearMap.comp_apply, h0, map_zero, add_zero]
  conv_rhs => rw [← hv, map_add, map_smul, hDt, smul_zero, add_zero]
  rfl

/-- **Frames by moves.**  A path of maps of cross-sections without twist is the differential along
the line of a move that fixes the line. -/
theorem exists_isMoveIn_frames {w w' : ℝ → ℂ} {b c : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw' : ContDiff ℝ ∞ w') (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hpos : ∀ t, 0 < sectionMinor (w t) (w' t)) {δ : ℝ} (hδ : 0 < δ)
    (hend : ∀ t ∉ Icc δ (1 - δ), w t = 1 ∧ w' t = Complex.I ∧ b t = 0 ∧ c t = 0)
    (hm : IsTurnNumber w 0) {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hOl : ∀ t ∈ Icc δ (1 - δ), midLine t ∈ O) :
    ∃ Φ, IsMoveIn O Φ ∧ ∀ t ∈ Icc (0 : ℝ) 1, Φ 1 (midLine t) = midLine t ∧
      HasFDerivAt (Φ 1) (sectionMap (w t) (w' t) (b t) (c t)) (midLine t) := by
  obtain ⟨W, W', B, C, hS, hWc, hW'c, hBc, hCc, h0, h1⟩ :=
    exists_frameHomotopy hw hw' hb hc hpos hδ hend hm
  obtain ⟨η, hη, hpert⟩ := exists_isMoveIn_perturb
  let cl : ℝ → ℝ := fun u => (projIcc (0 : ℝ) 1 zero_le_one u : ℝ)
  have hcl : ∀ u, cl u ∈ Icc (0 : ℝ) 1 := fun u => Subtype.coe_prop _
  have hcl1 : ∀ u ∈ Icc (0 : ℝ) 1, cl u = u := fun u hu => by simp only [cl, projIcc_of_mem _ hu]
  have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  let M : ℝ → ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) := fun u t =>
    sectionMap (W u t) (W' u t) (B u t) (C u t)
  let N : ℝ → ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) := fun u t =>
    sectionInv (W u t) (W' u t) (B u t) (C u t)
  let D : ℝ → ℝ → ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) := fun u v t => (M v t - M u t).comp (N u t)
  have hDs : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ContDiff ℝ ∞ (D u v) := fun u hu v hv => by
    obtain ⟨hp, -, a1, a2, a3, a4⟩ := hS u hu
    obtain ⟨-, -, e1, e2, e3, e4⟩ := hS v hv
    exact ((contDiff_sectionMap e1 e2 e3 e4).sub (contDiff_sectionMap a1 a2 a3 a4)).clm_comp
      (contDiff_sectionInv a1 a2 a3 a4 fun t => (hp t).ne')
  have hDc : Continuous fun p : ℝ × ℝ × ℝ => D (cl p.1) (cl p.2.1) p.2.2 := by
    have hcont : ∀ {α : Type} [TopologicalSpace α] {F : ℝ → ℝ → α},
        (Continuous fun p : ℝ × ℝ => F p.1 p.2) → ∀ (g : ℝ × ℝ × ℝ → ℝ), Continuous g →
        Continuous fun p : ℝ × ℝ × ℝ => F (cl (g p)) p.2.2 := fun hF g hg =>
      hF.comp ((hclc.comp hg).prodMk (by fun_prop))
    have hmap : ∀ g : ℝ × ℝ × ℝ → ℝ, Continuous g → ContDiff ℝ 0 fun p : ℝ × ℝ × ℝ =>
        M (cl (g p)) p.2.2 := fun g hg =>
      contDiff_sectionMap (contDiff_zero.2 (hcont hWc g hg)) (contDiff_zero.2 (hcont hW'c g hg))
        (contDiff_zero.2 (hcont hBc g hg)) (contDiff_zero.2 (hcont hCc g hg))
    refine ((hmap (fun p => p.2.1) (by fun_prop)).continuous.sub
      (hmap (fun p => p.1) (by fun_prop)).continuous).clm_comp ?_
    have hg : Continuous fun p : ℝ × ℝ × ℝ => p.1 := by fun_prop
    exact (contDiff_sectionInv (contDiff_zero.2 (hcont hWc _ hg))
      (contDiff_zero.2 (hcont hW'c _ hg)) (contDiff_zero.2 (hcont hBc _ hg))
      (contDiff_zero.2 (hcont hCc _ hg)) fun p => ((hS _ (hcl _)).1 _).ne').continuous
  obtain ⟨ε, hε, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) hDc.continuousOn) η hη
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set m : ℕ := n + 1 with hm'
  have hm0 : (0 : ℝ) < m := by positivity
  have key : ∀ j : ℕ, j ≤ m → ∃ Φ, IsMoveIn O Φ ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      Φ 1 (midLine t) = midLine t ∧ HasFDerivAt (Φ 1) (M (j / m) t) (midLine t) := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨fun _ x => x, IsMoveIn.refl O, fun t _ => ⟨rfl, ?_⟩⟩
      simp only [Nat.cast_zero, zero_div, M, (h0 t).1, (h0 t).2.1, (h0 t).2.2.1, (h0 t).2.2.2,
        sectionMap_one]
      exact hasFDerivAt_id _
    | succ j ih =>
      intro hj
      obtain ⟨Φ, hΦ, hΦ'⟩ := ih (by omega)
      set a : ℝ := j / m with ha'
      set a' : ℝ := (j + 1 : ℕ) / m with ha''
      have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hm0).2 (by exact_mod_cast (by omega : j ≤ m))⟩
      have hb' : a' ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hm0).2 (by exact_mod_cast hj)⟩
      have hDt : ∀ t, D a a' t (0, 1, 0) = 0 := fun t => by
        simp [D, M, N, sectionInv, sectionMap_apply]
      have hDs' := hDs a ha a' hb'
      have hsmall : ∀ t ∈ Icc (0 : ℝ) 1, ‖D a a' t‖ ≤ η := fun t ht => by
        have h := hunif (a, a', t) ⟨ha, hb', ht⟩ (a, a, t) ⟨ha, ha, ht⟩ ?_
        · simp only [hcl1 a ha, hcl1 a' hb', dist_eq_norm] at h
          have hz : D a a t = 0 := by simp [D]
          rw [hz, sub_zero] at h
          exact h.le
        · rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_self,
            sub_self, abs_zero, show a' - a = 1 / m by simp only [ha', ha'']; push_cast; ring,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / m), max_eq_left (by positivity : (0 : ℝ) ≤ 1 / m),
            max_eq_right (by positivity : (0 : ℝ) ≤ 1 / m)]
          simpa [hm'] using hn
      have hz0 : ∀ t, D a a' t ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 := fun t => map_zero _
      have hfs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => D a a' q.2.1 (q.1 - 1 / 2, 0, q.2.2) :=
        (hDs'.comp (contDiff_fst.comp contDiff_snd)).clm_apply (by fun_prop)
      obtain ⟨Ψ, hΨ, hΨe⟩ := hpert _ univ O δ hδ isOpen_univ (fun _ _ => mem_univ _)
        hfs.contDiffOn (fun t ht => ⟨by simp [midLine, hz0],
          by rw [(hasFDerivAt_step hDs' hDt t).fderiv]; exact hsmall t ht⟩)
        (fun q _ hq => by
          obtain ⟨e1, e2, e3, e4⟩ := (hS a ha).2.1 _ hq
          obtain ⟨e5, e6, e7, e8⟩ := (hS a' hb').2.1 _ hq
          simp [D, M, e1, e2, e3, e4, e5, e6, e7, e8]) hO hOl
      refine ⟨fun u q => Ψ u (Φ u q), hΦ.comp hΨ, fun t ht => ?_⟩
      obtain ⟨hfix, hder⟩ := hΦ' t ht
      have hev : Ψ 1 =ᶠ[𝓝 (midLine t)] fun q => q + D a a' q.2.1 (q.1 - 1 / 2, 0, q.2.2) :=
        (eventually_nhdsSet_iff_forall.1 hΨe) _ (mem_image_of_mem _ ht)
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [hfix, hev.eq_of_nhds]
        simp [midLine, hz0]
      · have hd' : HasFDerivAt (Ψ 1) (ContinuousLinearMap.id ℝ _ + D a a' t) (Φ 1 (midLine t)) := by
          rw [hfix]
          exact ((hasFDerivAt_id _).add (hasFDerivAt_step hDs' hDt t)).congr_of_eventuallyEq hev
        refine (hd'.comp _ hder).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
        have e := (sectionMap_sectionInv ((hS a ha).1 t).ne' (B a t) (C a t) v).2
        simp only [ContinuousLinearMap.comp_apply, add_apply,
          ContinuousLinearMap.coe_id', id_eq, D, M, N, sub_apply, e]
        rw [← ha'] at *
        abel
  obtain ⟨Φ, hΦ, hΦ'⟩ := key m le_rfl
  refine ⟨Φ, hΦ, fun t ht => ?_⟩
  have := hΦ' t ht
  simpa [M, div_self hm0.ne', (h1 t).1, (h1 t).2.1, (h1 t).2.2.1, (h1 t).2.2.2] using this

/-- The middle line is smooth. -/
theorem contDiff_midLine : ContDiff ℝ ∞ midLine :=
  contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)

/-- The velocity of the middle line run with the parameter `τ`. -/
theorem hasDerivAt_midLine_comp {τ : ℝ → ℝ} {τ' t : ℝ} (h : HasDerivAt τ τ' t) :
    HasDerivAt (fun s => midLine (τ s)) (0, τ', 0) t :=
  (hasDerivAt_const t (1 / 2 : ℝ)).prodMk (h.prodMk (hasDerivAt_const t (0 : ℝ)))

/-- **The straightening.**  A map about the middle line that keeps the line up to its parameter,
is the identity near its ends, is regular along it and does not twist the framing direction is
near the line the last map of a move in any neighbourhood of the inner part of the line. -/
theorem exists_isMoveIn_eq {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N O : Set (ℝ × ℝ × ℝ)} {τ : ℝ → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hN : IsOpen N) (hNl : ∀ t ∈ Icc (0 : ℝ) 1, midLine t ∈ N)
    (hG : ContDiffOn ℝ ∞ G N) (hτ : ContDiff ℝ ∞ τ) (hd : ∀ t, 0 < deriv τ t)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, G (midLine t) = midLine (τ t))
    (hend : ∀ q ∈ N, q.2.1 ∉ Icc δ (1 - δ) → G q = q)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ G (midLine t)))
    (htw : IsTurnNumber (fun t => framingPart (fderiv ℝ G (midLine t))) 0)
    (hO : IsOpen O) (hOl : ∀ t ∈ Icc (δ / 4) (1 - δ / 4), midLine t ∈ O) :
    ∃ Φ, IsMoveIn O Φ ∧ ∀ᶠ q in 𝓝ˢ (midLine '' Icc 0 1), Φ 1 q = G q := by
  set I := midLine ⁻¹' N with hI'
  have hI : IsOpen I := hN.preimage continuous_midLine
  have hI01 : Icc (0 : ℝ) 1 ⊆ I := hNl
  have hsub : Icc δ (1 - δ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hδ.le (by linarith)
  -- the parameter, for all times
  obtain ⟨τ', hτ's, hτ'I, hτ'c⟩ := exists_extend_const (f := fun t => (G (midLine t)).2.1 - t) hI
    (hsub.trans hI01) (((contDiff_fst.comp contDiff_snd).comp_contDiffOn
      (hG.comp contDiff_midLine.contDiffOn fun t (ht : t ∈ I) => ht)).sub contDiffOn_id) (c := 0)
    fun t ht h => by rw [hend (midLine t) ht h]; exact sub_self t
  set σ : ℝ → ℝ := fun t => t + τ' t with hσ
  have hσI : ∀ t ∈ Icc (0 : ℝ) 1, G (midLine t) = midLine (σ t) := fun t ht => by
    simp only [hσ, hτ'I t (hI01 ht), hline t ht]
    simp [midLine]
  have hστ : ∀ t ∈ Icc (0 : ℝ) 1, σ t = τ t := fun t ht => by
    simpa [midLine] using (hσI t ht).symm.trans (hline t ht)
  have hσout : ∀ t ∉ Icc δ (1 - δ), σ t = t := fun t ht => by simp [hσ, hτ'c t ht]
  have hσs : ContDiff ℝ ∞ σ := contDiff_id.add hτ's
  have hσd : ∀ t, 0 < deriv σ t := fun t => by
    by_cases ht : t ∈ Icc δ (1 - δ)
    · have hev : σ =ᶠ[𝓝 t] τ := eventually_of_mem
        (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])) hστ
      rw [hev.deriv_eq]
      exact hd t
    · have hev : σ =ᶠ[𝓝 t] id :=
        eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) hσout
      rw [hev.deriv_eq, deriv_id]
      exact one_pos
  set δ₁ := δ / 2 with hδ₁
  set δ₂ := δ₁ / 2 with hδ₂
  let O₁ := O ∩ {q : ℝ × ℝ × ℝ | q.2.1 ∈ Ioo δ₁ (1 - δ₁)}
  let O₂ := O ∩ {q : ℝ × ℝ × ℝ | q.2.1 ∈ Ioo δ₂ (1 - δ₂)}
  obtain ⟨S, hS, hSpos, hS1⟩ := exists_isMoveIn_slide hσs hσd hσout
    (hO.inter (isOpen_Ioo.preimage (by fun_prop)) : IsOpen O₁) fun t ht =>
      ⟨hOl t ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp [midLine]; constructor <;>
        linarith [ht.1, ht.2]⟩
  obtain ⟨T, hT, hTS, hST⟩ := hS.exists_reverse
  set G₁ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => T 1 (G q) with hG₁
  have hG₁s : ContDiffOn ℝ ∞ G₁ N :=
    ((hT.1.1).comp (contDiff_prodMk_right 1)).comp_contDiffOn hG
  have hG₁end : ∀ q ∈ N, q.2.1 ∉ Icc δ₁ (1 - δ₁) → G₁ q = q := fun q hq h => by
    simp only [hG₁, hend q hq fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩]
    exact hT.eq_self (fun h' => h ⟨h'.2.1.le, h'.2.2.le⟩) 1
  have hG₁line : ∀ t ∈ Icc (0 : ℝ) 1, G₁ (midLine t) = midLine t := fun t ht => by
    have h := ((eventually_nhdsSet_iff_forall.1 hS1) _ (mem_image_of_mem _ ht)).self_of_nhds
    simp only [hG₁, hσI t ht]
    have e : S 1 (midLine t) = midLine (σ t) := h
    rw [← e, hTS]
  -- the differentials, for all times
  obtain ⟨L, hLs, hLI, hLc⟩ := exists_extend_const (f := fun t => fderiv ℝ G₁ (midLine t)) hI
    (δ := δ₁) ((Icc_subset_Icc (by positivity) (by linarith)).trans hI01)
    ((hG₁s.fderiv_of_isOpen hN (by simp)).comp contDiff_midLine.contDiffOn fun t (ht : t ∈ I) => ht)
    (c := ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) fun t ht h => by
      have hev : G₁ =ᶠ[𝓝 (midLine t)] id := eventually_of_mem
        ((hN.inter ((isClosed_Icc (a := δ₁) (b := 1 - δ₁)).isOpen_compl.preimage
          (f := fun q : ℝ × ℝ × ℝ => q.2.1) (by fun_prop))).mem_nhds ⟨ht, h⟩)
        fun q hq => hG₁end q hq.1 hq.2
      rw [hev.fderiv_eq, fderiv_id]
  have hLt : ∀ t, L t (0, 1, 0) = (0, 1, 0) := fun t => by
    by_cases ht : t ∈ Icc δ₁ (1 - δ₁)
    · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hti := hI01 (Ioo_subset_Icc_self ht')
      rw [hLI t hti]
      have hmid : HasDerivAt midLine (0, 1, 0) t :=
        hasDerivAt_midLine_comp (hasDerivAt_id t)
      have h := ((((hG₁s _ hti).contDiffAt (hN.mem_nhds hti)).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivAt t hmid
      have hev : G₁ ∘ midLine =ᶠ[𝓝 t] midLine :=
        eventually_of_mem (Icc_mem_nhds ht'.1 ht'.2) hG₁line
      exact (h.congr_of_eventuallyEq hev.symm).unique hmid
    · simp [hLc t ht]
  let w : ℝ → ℂ := fun t => ⟨(L t (0, 0, 1)).2.2, (L t (0, 0, 1)).1⟩
  let w' : ℝ → ℂ := fun t => ⟨(L t (1, 0, 0)).2.2, (L t (1, 0, 0)).1⟩
  let b : ℝ → ℝ := fun t => (L t (1, 0, 0)).2.1
  let c : ℝ → ℝ := fun t => (L t (0, 0, 1)).2.1
  have hLe : ∀ t, L t = sectionMap (w t) (w' t) (b t) (c t) := fun t => eq_sectionMap (hLt t)
  have hev' : ∀ v : ℝ × ℝ × ℝ, ContDiff ℝ ∞ fun t => L t v := fun v => hLs.clm_apply contDiff_const
  have hmk : ∀ v : ℝ × ℝ × ℝ, ContDiff ℝ ∞ fun t => (⟨(L t v).2.2, (L t v).1⟩ : ℂ) := fun v =>
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_snd.comp (contDiff_snd.comp (hev' v))).prodMk (contDiff_fst.comp (hev' v)))
  -- the part in the cross-section is that of the given map
  have hsec : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, (L t v).1 = (fderiv ℝ G (midLine t) v).1 ∧
      (L t v).2.2 = (fderiv ℝ G (midLine t) v).2.2 := fun t ht v => by
    have hti := hI01 ht
    have hTpos : ∀ x, sectionPos (T 1 x) = sectionPos x := fun x => by
      conv_rhs => rw [← hST x, hSpos]
    let P : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    have hPG : (fun q => P (G₁ q)) = fun q => P (G q) := funext fun q => by
      have h := hTpos (G q)
      simp only [sectionPos, Prod.mk.injEq] at h
      exact Prod.ext (by simpa [P, hG₁] using h.1) (by simpa [P, hG₁] using h.2)
    have hd₁ := P.hasFDerivAt.comp (midLine t)
      (((hG₁s _ hti).contDiffAt (hN.mem_nhds hti)).differentiableAt (by simp)).hasFDerivAt
    have hd₂ := P.hasFDerivAt.comp (midLine t)
      (((hG _ hti).contDiffAt (hN.mem_nhds hti)).differentiableAt (by simp)).hasFDerivAt
    rw [show P ∘ G₁ = P ∘ G from hPG] at hd₁
    have e := congrArg (fun A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ => A v) (hd₁.unique hd₂)
    simp only [ContinuousLinearMap.comp_apply, P, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk.injEq] at e
    rw [hLI t hti]
    exact e
  have hLinj : ∀ t, Injective (L t) := fun t => by
    by_cases ht : t ∈ Icc δ₁ (1 - δ₁)
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      -- only multiples of the middle direction lie over `0`
      obtain ⟨a, ha⟩ : ∃ a : ℝ, fderiv ℝ G (midLine t) v =
          fderiv ℝ G (midLine t) ((a : ℝ) • (0, 1, 0)) := by
        have hmid : HasDerivAt midLine (0, 1, 0) t :=
          hasDerivAt_midLine_comp (hasDerivAt_id t)
        have h := ((((hG _ (hI01 ht')).contDiffAt (hN.mem_nhds (hI01 ht'))).differentiableAt
          (by simp)).hasFDerivAt).comp_hasDerivAt t hmid
        have hev : G ∘ midLine =ᶠ[𝓝 t] fun s => midLine (τ s) := eventually_of_mem
          (Icc_mem_nhds (show (0 : ℝ) < t by linarith [ht.1]) (show t < 1 by linarith [ht.2])) hline
        have e : fderiv ℝ G (midLine t) (0, 1, 0) = (0, deriv τ t, 0) :=
          (h.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_midLine_comp ((hτ.differentiable (by simp)) t).hasDerivAt)
        refine ⟨(fderiv ℝ G (midLine t) v).2.1 / deriv τ t, ?_⟩
        obtain ⟨e1, e2⟩ := hsec t ht' v
        rw [hv] at e1 e2
        rw [map_smul, e]
        refine Prod.ext (by simpa using e1.symm) (Prod.ext ?_ (by simpa using e2.symm))
        simp [div_mul_cancel₀ _ (hd t).ne']
      obtain rfl := hinj t ht' ha
      rwa [map_smul, hLt] at hv
    · rw [hLc t ht]; exact fun x y h => h
  have hcont : Continuous fun t => sectionMinor (w t) (w' t) :=
    (((Complex.continuous_re.comp (hmk _).continuous).mul
      (Complex.continuous_im.comp (hmk _).continuous))).sub
      ((Complex.continuous_im.comp (hmk _).continuous).mul
        (Complex.continuous_re.comp (hmk _).continuous))
  have hpos : ∀ t, 0 < sectionMinor (w t) (w' t) := fun t => by
    have hne : ∀ t, sectionMinor (w t) (w' t) ≠ 0 := fun t =>
      sectionMinor_ne_zero (b := b t) (c := c t) (by rw [← hLe]; exact hLinj t)
    by_contra hle
    push Not at hle
    have h0 : sectionMinor (w (-1)) (w' (-1)) = 1 := by
      have hout : (-1 : ℝ) ∉ Icc δ₁ (1 - δ₁) := fun h => by linarith [h.1]
      simp [sectionMinor, w, w', hLc _ hout]
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := t) (b := -1) hcont.continuousOn
      (show (0 : ℝ) ∈ uIcc (sectionMinor (w t) (w' t)) (sectionMinor (w (-1)) (w' (-1))) from
        Icc_subset_uIcc ⟨hle, by rw [h0]; exact zero_le_one⟩)
    exact hne x hx
  have htw' : IsTurnNumber w 0 := htw.congr (fun _ _ => one_pos) fun t ht => by
    obtain ⟨e1, e2⟩ := hsec t ht (0, 0, 1)
    simp [w, framingPart, e1, e2]
  obtain ⟨F, hF, hF'⟩ := exists_isMoveIn_frames (w := w) (w' := w') (b := b) (c := c) (hmk _) (hmk _)
    (contDiff_fst.comp (contDiff_snd.comp (hev' _))) (contDiff_fst.comp (contDiff_snd.comp (hev' _)))
    hpos (δ := δ₁) (by positivity) (fun t ht => by simp [w, w', b, c, hLc t ht, Complex.ext_iff])
    htw' (hO.inter (isOpen_Ioo.preimage (by fun_prop)) : IsOpen O₂) fun t ht =>
      ⟨hOl t ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp [midLine]; constructor <;>
        linarith [ht.1, ht.2]⟩
  obtain ⟨F', hF'', hF'F, hFF'⟩ := hF.exists_reverse
  obtain ⟨η, hη, hpert⟩ := exists_isMoveIn_perturb
  have hF's : ContDiff ℝ ∞ (F' 1) := hF''.1.1.comp (contDiff_prodMk_right 1)
  obtain ⟨P, hP, hP1⟩ := hpert (fun q => F' 1 (G₁ q) - q) N O δ₂ (by positivity) hN hNl
    ((hF's.comp_contDiffOn hG₁s).sub contDiffOn_id)
    (fun t ht => by
      obtain ⟨hfix, hder⟩ := hF' t ht
      have e0 : F' 1 (midLine t) = midLine t := by
        have h := hF'F (midLine t)
        rwa [hfix] at h
      refine ⟨by simp [hG₁line t ht, e0], ?_⟩
      have hd₁ := (((hG₁s _ (hNl t ht)).contDiffAt (hN.mem_nhds (hNl t ht))).differentiableAt
        (by simp)).hasFDerivAt
      have hd₂ : HasFDerivAt (F' 1) (fderiv ℝ (F' 1) (midLine t)) (midLine t) :=
        ((hF's.differentiable (by simp)) _).hasFDerivAt
      have hd₂F : HasFDerivAt (F' 1) (fderiv ℝ (F' 1) (midLine t)) (F 1 (midLine t)) := by
        rw [hfix]; exact hd₂
      have hd₂G : HasFDerivAt (F' 1) (fderiv ℝ (F' 1) (midLine t)) (G₁ (midLine t)) := by
        rw [hG₁line t ht]; exact hd₂
      have hid : (fderiv ℝ (F' 1) (midLine t)).comp (sectionMap (w t) (w' t) (b t) (c t)) =
          ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
        ((hd₂F.comp _ hder).congr_of_eventuallyEq
          (Eventually.of_forall fun x => (hF'F x).symm)).unique (hasFDerivAt_id _)
      have hd₃ : HasFDerivAt (fun q => F' 1 (G₁ q) - q) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)
          (midLine t) := by
        refine ((hd₂G.comp _ hd₁).sub (hasFDerivAt_id _)).congr_fderiv ?_
        rw [← hLI t (hI01 ht), hLe t, hid, sub_self]
      rw [hd₃.fderiv, norm_zero]
      exact hη.le)
    (fun q hq h => by
      have h1 : q.2.1 ∉ Icc δ₁ (1 - δ₁) := fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩
      simp only [hG₁end q hq h1, hF''.eq_self (fun h' => h ⟨h'.2.1.le, h'.2.2.le⟩) 1, sub_self])
    hO fun t ht => hOl t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun u q => S u (F u (P u q)), (hP.comp (hF.mono inter_subset_left)).comp
    (hS.mono inter_subset_left), ?_⟩
  filter_upwards [hP1] with q hq
  simp only [hq, add_sub_cancel, hFF', hG₁, hST]

end FieldTheoryResults.SurgeryHQFT.Exact

end
