/-
A regular zero set has a tube on which the functions are the coordinates of the cube.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.Fields
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.RegularLevelTube.LevelSet

/-!
# Tubes of regular zero sets

Let `f 1, …, f j` cut out the manifold `K` in `M` and let the set where all `|f l| ≤ δ₀` be a
compact set of interior points.  For some `δ > 0` the set where all `|f l| < δ` is diffeomorphic
to the product of the open cube of half-width `δ` with `K`, the functions becoming the
coordinates of the cube.

The map is the composite of the flows of dual fields, one after the other, each moving one of
the functions at unit speed and keeping the others.

## Main results

* `Manifold.exists_flows_dual`: the flows.
* `Manifold.IsRegularZeroSet.exists_tube`: the tube.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Filter

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold
open FurtherProofs.RationalSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {j k : ℕ} {f : Fin j → M → ℝ}

/-- Flow along `Θ i` for the time `w i`, for each index `i` of the list, the head last. -/
def flowWord (Θ : Fin j → ℝ → M → M) (l : List (Fin j)) (w : Fin j → ℝ) (x : M) : M :=
  l.foldr (fun i y => Θ i (w i) y) x

omit [TopologicalSpace M] in
/-- Flowing the reversed word for the opposite times undoes the word. -/
theorem flowWord_reverse_flowWord {Θ : Fin j → ℝ → M → M} (h0 : ∀ i x, Θ i 0 x = x)
    (hadd : ∀ i s t x, Θ i (s + t) x = Θ i s (Θ i t x)) (w : Fin j → ℝ) :
    ∀ (l : List (Fin j)) (x : M), flowWord Θ l.reverse (-w) (flowWord Θ l w x) = x := by
  intro l
  induction l with
  | nil => exact fun x => rfl
  | cons i l ih =>
    intro x
    have hi : ∀ y, Θ i ((-w) i) (Θ i (w i) y) = y := fun y => by
      rw [← hadd, Pi.neg_apply, neg_add_cancel, h0]
    simp only [flowWord, List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil,
      hi]
    exact ih x

/-- A word of smooth flows is smooth jointly in the times and the point. -/
theorem contMDiff_flowWord {Θ : Fin j → ℝ → M → M}
    (hΘ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Θ i p.1 p.2) :
    ∀ l : List (Fin j), ContMDiff (𝓘(ℝ, Fin j → ℝ).prod I) I ∞
      fun p : (Fin j → ℝ) × M => flowWord Θ l p.1 p.2 := by
  intro l
  induction l with
  | nil => exact contMDiff_snd
  | cons i l ih =>
    exact (hΘ i).comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j => ℝ)
      i).contMDiff.comp contMDiff_fst).prodMk ih)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The common regular points of several functions form an open set. -/
theorem isOpen_setOf_surjective_mfderiv (hf : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f l)) :
    IsOpen {x | ∀ w : Fin j → ℝ,
      ∃ v : TangentSpace I x, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x v = w l} := by
  refine isOpen_iff_mem_nhds.2 fun x₀ hx₀ => ?_
  obtain ⟨U, hU, hZ⟩ := exists_local_fields_mfderiv_eq_single hf hx₀
  choose Z _ hZ1 using hZ
  filter_upwards [hU] with y hy w
  refine ⟨∑ i, w i • Z i y, fun l => ?_⟩
  have h1 : ∀ i, mfderiv I 𝓘(ℝ, ℝ) (f l) y (w i • Z i y) =
      w i * (Pi.single i 1 : Fin j → ℝ) l := fun i => by
    rw [map_smul, hZ1 i y hy l]
    rfl
  rw [map_sum]
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  refine (Finset.sum_eq_single l (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ l) h).trans
    (by simp only [Pi.single_eq_same]; exact mul_one (w l))
  simp only [Pi.single_eq_of_ne hi.symm]
  exact mul_zero (w i)

variable [T2Space M] [SigmaCompactSpace M]

/-- **The flows of dual fields**: `Θ i` moves `f i` at unit speed inside the cube of half-width
`δ` and keeps the other functions. -/
theorem exists_flows_dual (hf : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f l)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK : IsCompact {x | ∀ l, |f l x| ≤ δ₀})
    (hint : ∀ x, (∀ l, |f l x| ≤ δ₀) → I.IsInteriorPoint x)
    (hreg : ∀ x ∈ zeroSet f, ∀ w : Fin j → ℝ,
      ∃ v : TangentSpace I x, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x v = w l) :
    ∃ (δ : ℝ) (Θ : Fin j → ℝ → M → M), 0 < δ ∧ δ < δ₀ ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Θ i p.1 p.2) ∧
      (∀ i x, Θ i 0 x = x) ∧ (∀ i s t x, Θ i (s + t) x = Θ i s (Θ i t x)) ∧
      ∀ i s x, (∀ l, |f l x| < δ) → |f i x + s| < δ →
        ∀ l, f l (Θ i s x) = f l x + (Pi.single i s : Fin j → ℝ) l := by
  -- a cube over which all the points are regular
  set R : Set M := {x | ∀ w : Fin j → ℝ,
    ∃ v : TangentSpace I x, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x v = w l}
  obtain ⟨δ₁, hδ₁, hδ₁₀, hR⟩ : ∃ δ₁, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ ∀ x, (∀ l, |f l x| ≤ δ₁) → x ∈ R := by
    have hc : Continuous fun x => ‖fun l => f l x‖ :=
      (continuous_pi fun l => (hf l).continuous).norm
    have hle : ∀ {x} {r : ℝ}, 0 ≤ r → ((∀ l, |f l x| ≤ r) ↔ ‖fun l => f l x‖ ≤ r) :=
      fun {x r} hr => by simp only [pi_norm_le_iff_of_nonneg hr, Real.norm_eq_abs]
    have hZc : IsCompact ({x | ∀ l, |f l x| ≤ δ₀} ∩ Rᶜ) :=
      hK.inter_right (isOpen_setOf_surjective_mfderiv hf).isClosed_compl
    have hpos : ∀ x ∈ {x | ∀ l, |f l x| ≤ δ₀} ∩ Rᶜ, 0 < ‖fun l => f l x‖ := fun x hx => by
      refine norm_pos_iff.2 fun h0 => hx.2 (hreg x fun l => congrFun h0 l)
    rcases ({x | ∀ l, |f l x| ≤ δ₀} ∩ Rᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨δ₀, hδ₀, le_rfl, fun x hx => by_contra fun hxR => he.le ⟨hx, hxR⟩⟩
    · obtain ⟨z, hz, hmin⟩ := hZc.exists_isMinOn hne hc.continuousOn
      refine ⟨min δ₀ (‖fun l => f l z‖ / 2), lt_min hδ₀ (half_pos (hpos z hz)), min_le_left _ _,
        fun x hx => by_contra fun hxR => ?_⟩
      have hx' := (hle (le_min hδ₀.le (half_pos (hpos z hz)).le)).1 hx
      have h1 : ‖fun l => f l z‖ ≤ ‖fun l => f l x‖ :=
        hmin ⟨fun l => (hx l).trans (min_le_left _ _), hxR⟩
      linarith [hx'.trans (min_le_right _ _), hpos z hz]
  set K : Set M := {x | ∀ l, |f l x| ≤ δ₁}
  have hKcl : IsClosed K := by
    simp only [K, ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le (hf l).continuous.abs continuous_const
  have hKc : IsCompact K :=
    hK.of_isClosed_subset hKcl fun x hx l => (hx l).trans hδ₁₀
  choose X hXs hX using fun i => exists_fields_mfderiv_eq_single hf hKcl hR i
  -- the cut-off
  set δ := δ₁ / 2 with hδ
  have hδpos : 0 < δ := half_pos hδ₁
  set χ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t + δ₁) / δ) * Real.smoothTransition ((δ₁ - t) / δ) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const δ)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))
  have hχ0 : ∀ t, 0 ≤ χ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hχ1 : ∀ t, χ t ≤ 1 := fun t =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hχin : ∀ t, |t| ≤ δ → χ t = 1 := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    simp only [hχ, Real.smoothTransition.one_of_one_le
      (show (1 : ℝ) ≤ (t + δ₁) / δ by rw [le_div_iff₀ hδpos]; linarith [hδ]),
      Real.smoothTransition.one_of_one_le
        (show (1 : ℝ) ≤ (δ₁ - t) / δ by rw [le_div_iff₀ hδpos]; linarith [hδ]), mul_one]
  have hχout : ∀ t, ¬ |t| ≤ δ₁ → χ t = 0 := fun t ht => by
    rw [abs_le, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · simp only [hχ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (show t + δ₁ ≤ 0 by linarith) hδpos.le), zero_mul]
    · simp only [hχ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (show δ₁ - t ≤ 0 by linarith) hδpos.le), mul_zero]
  let cut : M → ℝ := fun x => ∏ l, χ (f l x)
  have hcut : ContMDiff I 𝓘(ℝ, ℝ) ∞ cut :=
    contMDiff_finsetProd fun l _ => hχs.contMDiff.comp (hf l)
  have hcut0 : ∀ x, x ∉ K → cut x = 0 := fun x hx => by
    obtain ⟨l, hl⟩ := not_forall.1 hx
    exact Finset.prod_eq_zero (Finset.mem_univ l) (hχout _ hl)
  let Y : Fin j → (x : M) → TangentSpace I x := fun i x => cut x • X i x
  have hY0 : ∀ i x, x ∉ K → Y i x = 0 := fun i x hx => by simp only [Y, hcut0 x hx, zero_smul]
  choose Θ hΘs hΘ0 hΘc hΘadd _ _ _ using fun i => exists_contMDiff_flow
    (ContMDiff.smul_section hcut (hXs i)) hKc (fun x hx => hint x fun l => (hx l).trans hδ₁₀)
    (hY0 i)
  refine ⟨δ, Θ, hδpos, by linarith [hδ], hΘs, hΘ0, hΘadd, ?_⟩
  intro i s x hx hxs
  -- the derivatives of the functions along the `i`-th flow
  have hu : ∀ l t, HasDerivAt (fun t => f l (Θ i t x))
      (cut (Θ i t x) * (Pi.single i 1 : Fin j → ℝ) l) t := by
    intro l t
    have h1 : HasDerivAt (fun t => f l (Θ i t x))
        (mfderiv I 𝓘(ℝ, ℝ) (f l) (Θ i t x) (Y i (Θ i t x))) t :=
      hasDerivAt_comp_of_hasMFDerivAt (f := f l)
        ((hf l _).mdifferentiableAt (by simp)) (hΘc i x t)
    suffices e : mfderiv I 𝓘(ℝ, ℝ) (f l) (Θ i t x) (Y i (Θ i t x)) =
        cut (Θ i t x) * (Pi.single i 1 : Fin j → ℝ) l by
      rw [e] at h1
      exact h1
    by_cases hz : Θ i t x ∈ K
    · simp only [Y]
      rw [map_smul, hX i _ hz l]
      rfl
    · rw [hY0 i _ hz, map_zero, hcut0 _ hz, zero_mul]
      rfl
  have hconst : ∀ l, l ≠ i → ∀ t, f l (Θ i t x) = f l x := fun l hl t => by
    have hu' : ∀ t, HasDerivAt (fun t => f l (Θ i t x)) 0 t := fun t => by
      simpa [hl] using hu l t
    have h2 : f l (Θ i t x) = f l (Θ i 0 x) := is_const_of_deriv_eq_zero
      (fun t => (hu' t).differentiableAt) (fun t => (hu' t).deriv) t 0
    rw [h2, hΘ0]
  -- along the flow the cut-off depends on `f i` alone
  have hcuti : ∀ t, cut (Θ i t x) = χ (f i (Θ i t x)) := fun t =>
    Finset.prod_eq_single i (fun l _ hl => by
      rw [hconst l hl t]
      exact hχin _ (hx l).le) fun h => absurd (Finset.mem_univ i) h
  have hmove : f i (Θ i s x) = f i x + s := by
    have h2 := eq_add_of_hasDerivAt_comp (u := fun t => f i (Θ i t x)) (χ := χ) (r := s)
      (c := -δ) (d := δ) (fun t => by simpa [hcuti t] using hu i t) hχ0 hχ1
      (fun y hy => hχin y (abs_le.2 ⟨hy.1, hy.2⟩))
      (by simp only [hΘ0]; exact abs_le.1 (hx i).le)
      (by simp only [hΘ0]; exact abs_le.1 hxs.le)
    simpa [hΘ0] using h2
  intro l
  rcases eq_or_ne l i with rfl | hl
  · rw [hmove, Pi.single_eq_same]
  · rw [hconst l hl s, Pi.single_eq_of_ne hl, add_zero]

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] in
/-- Inside the cube a word in distinct flows moves each of its functions by its time. -/
theorem apply_flowWord {Θ : Fin j → ℝ → M → M} {δ : ℝ}
    (hΘ : ∀ i s x, (∀ l, |f l x| < δ) → |f i x + s| < δ →
      ∀ l, f l (Θ i s x) = f l x + (Pi.single i s : Fin j → ℝ) l)
    {w : Fin j → ℝ} {x : M} (hx : ∀ l, |f l x| < δ) (hw : ∀ l, |f l x + w l| < δ) :
    ∀ (l : List (Fin j)), l.Nodup →
      ∀ i, f i (flowWord Θ l w x) = if i ∈ l then f i x + w i else f i x := by
  intro l
  induction l with
  | nil => simp [flowWord]
  | cons a l ih =>
    intro hnd i
    obtain ⟨hal, hnd'⟩ := List.nodup_cons.1 hnd
    have hstep := ih hnd'
    have h1 : ∀ i, |f i (flowWord Θ l w x)| < δ := fun i => by
      rw [hstep i]
      split
      exacts [hw i, hx i]
    have h2 : f a (flowWord Θ l w x) = f a x := by rw [hstep a, if_neg hal]
    show f i (Θ a (w a) (flowWord Θ l w x)) = _
    rw [hΘ a (w a) _ h1 (by rw [h2]; exact hw a) i, hstep i]
    rcases eq_or_ne i a with rfl | hia
    · simp [hal]
    · simp [hia]

namespace IsRegularZeroSet

/-- **The tube of a regular zero set.** -/
theorem exists_tube (h : IsRegularZeroSet I k f) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK : IsCompact {x | ∀ l, |f l x| ≤ δ₀})
    (hint : ∀ x, (∀ l, |f l x| ≤ δ₀) → I.IsInteriorPoint x) :
    letI := h.chartedSpace
    ∃ (δ : ℝ) (T : (Fin j → ℝ) × zeroSet f → M), 0 < δ ∧ δ < δ₀ ∧
      ContMDiff (𝓘(ℝ, Fin j → ℝ).prod (𝓡 k)) I ∞ T ∧
      (∀ z, T (0, z) = z) ∧
      (∀ q, (∀ l, |q.1 l| < δ) → IsLocalDiffeomorphAt (𝓘(ℝ, Fin j → ℝ).prod (𝓡 k)) I ∞ T q) ∧
      InjOn T {q | ∀ l, |q.1 l| < δ} ∧
      T '' {q | ∀ l, |q.1 l| < δ} = {x | ∀ l, |f l x| < δ} ∧
      ∀ q, (∀ l, |q.1 l| < δ) → ∀ l, f l (T q) = q.1 l := by
  let _ := h.chartedSpace
  have := h.isManifold
  obtain ⟨δ, Θ, hδ, hδ₀', hΘs, hΘ0, hΘadd, hΘ⟩ :=
    exists_flows_dual h.contMDiff hδ₀ hK hint h.surjective
  set L := List.finRange j
  let T : (Fin j → ℝ) × zeroSet f → M := fun q => flowWord Θ L q.1 q.2.1
  let back : M → M := fun x => flowWord Θ L.reverse (-fun l => f l x) x
  have hT : ContMDiff (𝓘(ℝ, Fin j → ℝ).prod (𝓡 k)) I ∞ T :=
    (contMDiff_flowWord hΘs L).comp (contMDiff_fst.prodMk (h.contMDiff_val.comp contMDiff_snd))
  have hback : ContMDiff I I ∞ back :=
    (contMDiff_flowWord hΘs L.reverse).comp
      ((contDiff_neg.contMDiff.comp (contMDiff_pi_space.2 h.contMDiff)).prodMk contMDiff_id)
  have hfT : ∀ q, (∀ l, |q.1 l| < δ) → ∀ l, f l (T q) = q.1 l := fun q hq l => by
    have hz := q.2.2
    rw [apply_flowWord hΘ (fun l => by rw [hz l, abs_zero]; exact hδ)
      (fun l => by rw [hz l, zero_add]; exact hq l) L (List.nodup_finRange j) l]
    simp [L, hz l]
  have hbackT : ∀ q, (∀ l, |q.1 l| < δ) → back (T q) = q.2.1 := fun q hq => by
    show flowWord Θ L.reverse (-fun l => f l (T q)) (T q) = _
    rw [funext (hfT q hq)]
    exact flowWord_reverse_flowWord hΘ0 hΘadd _ L _
  have hback0 : ∀ x, (∀ l, |f l x| < δ) → back x ∈ zeroSet f := fun x hx l => by
    rw [apply_flowWord hΘ hx (fun l => by simp [hδ]) _
      (List.nodup_reverse.2 (List.nodup_finRange j)) l]
    simp
  have hTback : ∀ x, (∀ l, |f l x| < δ) →
      flowWord Θ L (fun l => f l x) (back x) = x := fun x _ => by
    have := flowWord_reverse_flowWord hΘ0 hΘadd (-fun l => f l x) L.reverse x
    simpa [back] using this
  have hsrc : IsOpen {q : (Fin j → ℝ) × zeroSet f | ∀ l, |q.1 l| < δ} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun l =>
      isOpen_lt ((continuous_apply l).comp continuous_fst).abs continuous_const
  have htgt : IsOpen {x | ∀ l, |f l x| < δ} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_lt (h.contMDiff l).continuous.abs continuous_const
  refine ⟨δ, T, hδ, hδ₀', hT, fun z => ?_, fun q₀ hq₀ => ?_, fun q hq q' hq' e => ?_,
    subset_antisymm ?_ fun x hx => ?_, hfT⟩
  · show flowWord Θ L 0 z.1 = z.1
    induction L with
    | nil => rfl
    | cons a l ih =>
      show Θ a 0 (flowWord Θ l 0 z.1) = z.1
      rw [hΘ0]
      exact ih
  · classical
    let inv : M → (Fin j → ℝ) × zeroSet f := fun x => (fun l => f l x,
      if hx : ∀ l, |f l x| < δ then ⟨back x, hback0 x hx⟩ else q₀.2)
    have hinv : ContMDiffOn I (𝓘(ℝ, Fin j → ℝ).prod (𝓡 k)) ∞ inv {x | ∀ l, |f l x| < δ} :=
      (contMDiff_pi_space.2 h.contMDiff).contMDiffOn.prodMk (h.contMDiffOn_of_comp_val
        (hback.contMDiffOn.congr fun x (hx : ∀ l, |f l x| < δ) =>
          congrArg Subtype.val (dif_pos hx)))
    refine ⟨{ toFun := T
              invFun := inv
              source := {q | ∀ l, |q.1 l| < δ}
              target := {x | ∀ l, |f l x| < δ}
              map_source' := fun q hq l => by rw [hfT q hq l]; exact hq l
              map_target' := fun x hx => hx
              left_inv' := fun q hq => ?_
              right_inv' := fun x hx => ?_
              open_source := hsrc
              open_target := htgt
              contMDiffOn_toFun := hT.contMDiffOn
              contMDiffOn_invFun := hinv }, hq₀, fun x _ => rfl⟩
    · have hx : ∀ l, |f l (T q)| < δ := fun l => by rw [hfT q hq l]; exact hq l
      refine Prod.ext (funext (hfT q hq)) (Subtype.ext ?_)
      simp only [inv, dif_pos hx]
      exact hbackT q hq
    · simp only [T, inv, dif_pos (show ∀ l, |f l x| < δ from hx)]
      exact hTback x hx
  · exact Prod.ext (funext fun l => by rw [← hfT q hq l, e, hfT q' hq' l])
      (Subtype.ext (by rw [← hbackT q hq, e, hbackT q' hq']))
  · rintro _ ⟨q, hq, rfl⟩ l
    rw [hfT q hq l]
    exact hq l
  · exact ⟨(fun l => f l x, ⟨back x, hback0 x hx⟩), hx, hTback x hx⟩

end IsRegularZeroSet

end FurtherProofs.RationalSurgery.Manifold
