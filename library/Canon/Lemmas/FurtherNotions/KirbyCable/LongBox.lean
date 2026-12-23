/-
Boxes along curves with prescribed ends.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.RibbonGraph.Straighten

/-!
# Long boxes

Let a chart of space be given near a piece of its third axis, and let it run at both ends of this
piece along given charts, up to the speed in the third direction.  Then the speed may be changed so
that the chart agrees with the given charts near the ends.  This gives boxes round a curve whose
ends fit into given boxes.

## Main results

* `FurtherNotions.KirbyCable.exists_longBox`: such boxes exist.
-/

open Set Function Filter RibbonGraphB Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyCable

/-- A function which grows in the third direction is the third coordinate of a chart. -/
theorem exists_solution {L : ℝ × ℝ × ℝ → ℝ} {s : ℝ}
    (hL : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ), s), ContDiffAt ℝ ∞ L q)
    (h : 0 < fderiv ℝ L (0, 0, s) (0, 0, 1)) :
    ∃ S : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ S ∧ S (0, 0, L (0, 0, s)) = s ∧
      0 < fderiv ℝ S (0, 0, L (0, 0, s)) (0, 0, 1) ∧
      ∀ᶠ q in 𝓝 (0, 0, L (0, 0, s)), L (q.1, q.2.1, S q) = q.2.2 := by
  set L' := fderiv ℝ L (0, 0, s)
  have hd : HasFDerivAt L L' (0, 0, s) :=
    (hL.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  let A' : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod L')
  have hA' : Injective A' := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : v.1 = 0 := congrArg Prod.fst hv
    have h2 : v.2.1 = 0 := congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) hv
    have h3 : L' v = 0 := congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) hv
    have e : v = v.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
      ext <;> simp [h1, h2]
    rw [e, map_smul, smul_eq_mul] at h3
    rw [e, (mul_eq_zero.1 h3).resolve_right h.ne', zero_smul]
  have hA : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, L q)) (0, 0, s) :=
    Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (hL.mono fun q hq => contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hq))
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fst.prodMk hd))
      ⟨hA', (LinearMap.injective_iff_surjective (f := A'.toLinearMap)).1 hA'⟩
  have h0 := hA.localInverse_mem_source
  have hB : ∀ᶠ q in 𝓝 (0, 0, L (0, 0, s)), q ∈ hA.localInverse.source :=
    hA.localInverse_open_source.mem_nhds h0
  obtain ⟨S, hS, hSB⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (g := fun q => (hA.localInverse q).2.2) (p := (0, 0, L (0, 0, s)))
    (hB.mono fun q hq => contDiffAt_snd.snd.comp q (hA.contmdiffOn_localInverse.contMDiffAt
      (hA.localInverse_open_source.mem_nhds hq)).contDiffAt)
  have hS0 : S (0, 0, L (0, 0, s)) = s := by
    rw [hSB.eq_of_nhds]
    exact congrArg (fun w : ℝ × ℝ × ℝ => w.2.2)
      (hA.localInverse_left_inv hA.localInverse_mem_target)
  have hLS : ∀ᶠ q in 𝓝 (0, 0, L (0, 0, s)), L (q.1, q.2.1, S q) = q.2.2 := by
    filter_upwards [hB, hSB] with q h1 h2
    have h3 := hA.localInverse_right_inv h1
    simp only [Prod.ext_iff] at h3
    rw [h2, ← h3.1, ← h3.2.1]
    exact h3.2.2
  refine ⟨S, hS, hS0, ?_, hLS⟩
  have hline : HasDerivAt (fun z : ℝ => ((0 : ℝ), (0 : ℝ), z)) (0, 0, 1) (L (0, 0, s)) :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have h1 : HasDerivAt (fun z => S (0, 0, z)) _ (L (0, 0, s)) :=
    HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => ((0 : ℝ), (0 : ℝ), z)) _
      (hS.differentiable (by simp) _).hasFDerivAt hline
  have h2 : HasDerivAt (fun z => L (0, 0, S (0, 0, z))) _ (L (0, 0, s)) :=
    HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => ((0 : ℝ), (0 : ℝ), S (0, 0, z))) _
      (by rw [hS0]; exact hd) ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk h1))
  have hline0 := hline.continuousAt.eventually hLS
  have h3 := h2.unique ((hasDerivAt_id (L (0, 0, s))).congr_of_eventuallyEq hline0)
  set d := fderiv ℝ S (0, 0, L (0, 0, s)) (0, 0, 1)
  have h4 : ((0 : ℝ), (0 : ℝ), d) = d • ((0, 0, 1) : ℝ × ℝ × ℝ) := by simp
  rw [h4, map_smul, smul_eq_mul] at h3
  exact (pos_iff_pos_of_mul_pos (by rw [h3]; exact one_pos)).2 h

theorem hasDerivAt_axis (z : ℝ) :
    HasDerivAt (fun z : ℝ => ((0 : ℝ), (0 : ℝ), z)) (0, 0, 1) z :=
  (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))

/-- Two functions that grow in the third direction near two points of the third axis are continued
to one function that grows between these points. -/
theorem exists_glued {S : Bool → ℝ × ℝ × ℝ → ℝ} (hS : ∀ e, ContDiff ℝ ∞ (S e)) {z : Bool → ℝ}
    (hz : z false < z true) (hlt : S false (0, 0, z false) < S true (0, 0, z true))
    (h : ∀ e, 0 < fderiv ℝ (S e) (0, 0, z e) (0, 0, 1)) :
    ∃ T : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ T ∧ (∀ e, T =ᶠ[𝓝 (0, 0, z e)] S e) ∧
      ∀ x ∈ Icc (z false) (z true), 0 < fderiv ℝ T (0, 0, x) (0, 0, 1) := by
  let f : Bool → ℝ → ℝ := fun e x => S e (0, 0, x)
  have hf : ∀ e, ContDiff ℝ ∞ (f e) := fun e =>
    (hS e).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hd : ∀ {T : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ T → ∀ x, deriv (fun x => T (0, 0, x)) x =
      fderiv ℝ T (0, 0, x) (0, 0, 1) := fun hT x =>
    (HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => ((0 : ℝ), (0 : ℝ), z)) x
      (hT.differentiable (by simp) _).hasFDerivAt (hasDerivAt_axis x)).deriv
  have hpos : ∀ e, ∃ ε > 0, ∀ t, |t - z e| < ε → 0 < deriv (f e) t := fun e => by
    have h1 : ∀ᶠ t in 𝓝 (z e), 0 < deriv (f e) t :=
      ((hf e).continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds (by
        rw [hd (hS e)]
        exact h e))
    exact Metric.eventually_nhds_iff.1 h1
  choose ε hε hfε using hpos
  obtain ⟨η, hη, h1, h2, h3, h4⟩ : ∃ η > 0, 2 * η < ε false ∧ 2 * η < ε true ∧
      z false + η < z true - η ∧ f false (z false + η) < f true (z true - η) := by
    have h1 : ∀ {u v : ℝ → ℝ}, Continuous u → Continuous v → u 0 < v 0 →
        ∀ᶠ η in 𝓝[>] (0 : ℝ), u η < v η := fun hu hv h0 =>
      nhdsWithin_le_nhds (hu.continuousAt.eventually_lt hv.continuousAt h0)
    have h2 := hf false |>.continuous
    have h3 := hf true |>.continuous
    obtain ⟨η, h4, h5, h6, h7, h8⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((h1 (u := fun η => 2 * η) (v := fun _ => ε false) (by fun_prop) (by fun_prop)
        (by simpa using hε false)).and
      ((h1 (u := fun η => 2 * η) (v := fun _ => ε true) (by fun_prop) (by fun_prop)
        (by simpa using hε true)).and
      ((h1 (u := fun η => z false + η) (v := fun η => z true - η) (by fun_prop) (by fun_prop)
        (by simpa using hz)).and
      (h1 (u := fun η => f false (z false + η)) (v := fun η => f true (z true - η)) (by fun_prop)
        (by fun_prop) (by simpa [f] using hlt)))))).exists
    exact ⟨η, h4, h5, h6, h7, h8⟩
  obtain ⟨G, hG, hG', hG0, hG1⟩ := exists_smooth_glue_of_deriv_pos (hf false) (hf true)
    (a := z false + η) (a₀ := z false + 2 * η) (b₀ := z true - 2 * η) (b := z true - η)
    (by linarith) (by linarith) h3
    (fun t ht => hfε false t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    (fun t ht => hfε true t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)) h4
  have hσ : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition
      ((x - (z false + η)) / (z true - η - (z false + η))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hσ0 : ∀ x, x ≤ z false + η → Real.smoothTransition
      ((x - (z false + η)) / (z true - η - (z false + η))) = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have hσ1 : ∀ x, z true - η ≤ x → Real.smoothTransition
      ((x - (z false + η)) / (z true - η - (z false + η))) = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  set σ : ℝ → ℝ := fun x => Real.smoothTransition
    ((x - (z false + η)) / (z true - η - (z false + η)))
  have hz3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.snd
  have hT : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => G q.2.2 + ((1 - σ q.2.2) * (S false q -
      f false q.2.2) + σ q.2.2 * (S true q - f true q.2.2)) :=
    (hG.comp hz3).add (((contDiff_const.sub (hσ.comp hz3)).mul
      ((hS false).sub ((hf false).comp hz3))).add ((hσ.comp hz3).mul
        ((hS true).sub ((hf true).comp hz3))))
  refine ⟨_, hT, fun e => ?_, fun x hx => ?_⟩
  · have h5 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := hz3.continuous
    cases e
    · filter_upwards [h5.continuousAt.eventually (gt_mem_nhds
        (show z false < z false + η by linarith))] with q hq
      have hq : q.2.2 ≤ z false + η := le_of_lt hq
      simp only [σ, hσ0 _ hq, hG0 _ hq]
      ring
    · filter_upwards [h5.continuousAt.eventually (lt_mem_nhds
        (show z true - η < z true by linarith))] with q hq
      have hq : z true - η ≤ q.2.2 := le_of_lt hq
      simp only [σ, hσ1 _ hq, hG1 _ hq]
      ring
  · rw [← hd hT]
    have h5 : (fun x => G x + ((1 - σ x) * (S false (0, 0, x) - f false x) +
        σ x * (S true (0, 0, x) - f true x))) = G := by
      funext x
      simp [f]
    show 0 < deriv (fun x => G x + ((1 - σ x) * (S false (0, 0, x) - f false x) +
        σ x * (S true (0, 0, x) - f true x))) x
    rw [h5]
    rcases lt_or_ge x (z false + η) with h6 | h6
    · have h7 : G =ᶠ[𝓝 x] f false := (gt_mem_nhds h6).mono fun y hy => hG0 y (le_of_lt hy)
      rw [h7.deriv_eq]
      exact hfε false x (abs_lt.2 ⟨by linarith [hx.1], by linarith⟩)
    rcases lt_or_ge (z true - η) x with h7 | h7
    · have h8 : G =ᶠ[𝓝 x] f true := (lt_mem_nhds h7).mono fun y hy => hG1 y (le_of_lt hy)
      rw [h8.deriv_eq]
      exact hfε true x (abs_lt.2 ⟨by linarith, by linarith [hx.2]⟩)
    · exact hG' x ⟨h6, h7⟩

/-- A neighbourhood of a piece of the third axis contains a thin box. -/
theorem exists_box_subset {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ((0 : ℝ), (0 : ℝ), x) ∈ U) :
    ∃ η > 0, ∀ q : ℝ × ℝ × ℝ, |q.1| ≤ η → |q.2.1| ≤ η → q.2.2 ∈ Icc (a - η) (b + η) → q ∈ U := by
  have hK : IsCompact ((fun z : ℝ => ((0 : ℝ), (0 : ℝ), z)) '' Icc a b) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, h1⟩ := hK.exists_cthickening_subset_open hU (image_subset_iff.2 h)
  refine ⟨δ, hδ, fun q h2 h3 h4 => h1 ?_⟩
  obtain ⟨x, hx, hqx⟩ : ∃ x ∈ Icc a b, |q.2.2 - x| ≤ δ := by
    rcases le_total q.2.2 a with h5 | h5
    · exact ⟨a, left_mem_Icc.2 hab, abs_le.2 ⟨by linarith [h4.1], by linarith⟩⟩
    rcases le_total q.2.2 b with h6 | h6
    · exact ⟨q.2.2, ⟨h5, h6⟩, by simpa using hδ.le⟩
    · exact ⟨b, right_mem_Icc.2 hab, abs_le.2 ⟨by linarith, by linarith [h4.2]⟩⟩
  refine Metric.mem_cthickening_of_dist_le q (0, 0, x) δ _ ⟨x, hx, rfl⟩ ?_
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
  exact max_le h2 (max_le h3 hqx)

/-- **Long boxes.**  Let `P` be a chart of space near the piece from `s false` to `s true` of the
third axis, which near the ends of this piece is the chart `C e` with another third coordinate
`L e`.  Then there is a map `Φ` that agrees with `C e` near the end `e` and with `P` up to the third
coordinate, and it is a chart near the piece between the ends. -/
theorem exists_longBox {P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hP : ContDiffOn ℝ ∞ P O) (hinj : InjOn P O) (hdet : ∀ q ∈ O,
      0 < det3 (fderiv ℝ P q (1, 0, 0)) (fderiv ℝ P q (0, 1, 0)) (fderiv ℝ P q (0, 0, 1)))
    {s : Bool → ℝ} (hs : s false < s true)
    (hseg : ∀ x ∈ Icc (s false) (s true), ((0 : ℝ), (0 : ℝ), x) ∈ O)
    {L : Bool → ℝ × ℝ × ℝ → ℝ} {C : Bool → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hL : ∀ e, ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ), s e), ContDiffAt ℝ ∞ (L e) q)
    (hL' : ∀ e, 0 < fderiv ℝ (L e) (0, 0, s e) (0, 0, 1))
    (hlt : L false (0, 0, s false) < L true (0, 0, s true))
    (hC : ∀ e, ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ), s e), P q = C e (q.1, q.2.1, L e q)) :
    ∃ (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S : ℝ × ℝ × ℝ → ℝ) (η : ℝ), ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ S ∧ 0 < η ∧ (∀ e, S (0, 0, L e (0, 0, s e)) = s e) ∧
      (∀ e, ∀ᶠ q in 𝓝 (0, 0, L e (0, 0, s e)), Φ q = C e q) ∧
      let U : Set (ℝ × ℝ × ℝ) := {q | |q.1| ≤ η ∧ |q.2.1| ≤ η ∧
        q.2.2 ∈ Icc (L false (0, 0, s false) - η) (L true (0, 0, s true) + η)}
      InjOn Φ U ∧ ∀ q ∈ U, (q.1, q.2.1, S q) ∈ O ∧ Φ q = P (q.1, q.2.1, S q) ∧
        0 < fderiv ℝ S q (0, 0, 1) ∧ 0 < det3 (fderiv ℝ Φ q (1, 0, 0)) (fderiv ℝ Φ q (0, 1, 0))
          (fderiv ℝ Φ q (0, 0, 1)) := by
  choose R hR hR0 hR' hRL using fun e => exists_solution (hL e) (hL' e)
  set z : Bool → ℝ := fun e => L e (0, 0, s e)
  obtain ⟨S, hS, hSR, hS'⟩ := exists_glued hR (z := z) hlt (by rwa [hR0, hR0]) hR'
  have hSz : ∀ e, S (0, 0, z e) = s e := fun e => by rw [(hSR e).eq_of_nhds, hR0]
  -- the parameters along the axis
  have hd : ∀ q : ℝ × ℝ × ℝ, HasDerivAt (fun x => S (q.1, q.2.1, x))
      (fderiv ℝ S q (0, 0, 1)) q.2.2 := fun q =>
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (q.1, q.2.1, x)) q.2.2
      (hS.differentiable (by simp) _).hasFDerivAt
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
  have hmono : StrictMonoOn (fun x => S (0, 0, x)) (Icc (z false) (z true)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (hd (0, 0, x)).continuousAt.continuousWithinAt) fun x hx => by
      rw [(hd (0, 0, x)).deriv]
      exact hS' x (interior_subset hx)
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, S q) :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk hS)
  have hAO : IsOpen {q : ℝ × ℝ × ℝ | (q.1, q.2.1, S q) ∈ O ∧ 0 < fderiv ℝ S q (0, 0, 1)} :=
    (hO.preimage hA.continuous).inter (isOpen_lt continuous_const
      ((hS.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hz : z false ≤ z true := le_of_lt hlt
  obtain ⟨η, hη, hU⟩ := exists_box_subset hAO hz fun x hx => ⟨hseg _ ⟨by
    rw [← hSz false]
    exact hmono.monotoneOn (left_mem_Icc.2 hz) hx hx.1, by
    rw [← hSz true]
    exact hmono.monotoneOn hx (right_mem_Icc.2 hz) hx.2⟩, hS' x hx⟩
  set W := {q : ℝ × ℝ × ℝ | (q.1, q.2.1, S q) ∈ O ∧ 0 < fderiv ℝ S q (0, 0, 1)}
  set U : Set (ℝ × ℝ × ℝ) := {q | |q.1| ≤ η ∧ |q.2.1| ≤ η ∧ q.2.2 ∈ Icc (z false - η) (z true + η)}
  have hUc : IsCompact U := by
    have e : U = Icc (-η) η ×ˢ (Icc (-η) η ×ˢ Icc (z false - η) (z true + η)) := by
      ext q
      simp only [U, abs_le]
      rfl
    rw [e]
    exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨χ, hχ, -, hχ1, K, hK, hKW, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near hUc hAO fun q hq => hU q hq.1 hq.2.1 hq.2.2
  have hPA : ∀ q ∈ W, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => P (q.1, q.2.1, S q)) q := fun q hq =>
    ContDiffAt.comp q (hP.contDiffAt (hO.mem_nhds hq.1)) hA.contDiffAt
  have hΦ : ContDiff ℝ ∞ fun q => χ q • P (q.1, q.2.1, S q) := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ W
    · exact hχ.contDiffAt.smul (hPA q hq)
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hq (hKW h)] with y hy
      rw [hχ0 y hy, zero_smul]
  have hΦP : ∀ q ∈ U, (fun q => χ q • P (q.1, q.2.1, S q)) =ᶠ[𝓝 q]
      fun q => P (q.1, q.2.1, S q) := fun q hq =>
    (eventually_nhdsSet_iff_forall.1 hχ1 q hq).mono fun y hy => by
      show χ y • _ = _
      rw [hy, one_smul]
  have hzU : ∀ e, (0, 0, z e) ∈ U := fun e => by
    refine ⟨by simpa using hη.le, by simpa using hη.le, ?_⟩
    cases e
    exacts [⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩]
  refine ⟨_, S, η, hΦ, hS, hη, hSz, fun e => ?_, fun q hq q' hq' h => ?_, fun q hq => ?_⟩
  · have h1 : Tendsto (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, S q)) (𝓝 (0, 0, z e)) (𝓝 (0, 0, s e)) := by
      have := hA.continuous.tendsto (0, 0, z e)
      rwa [show S (0, 0, z e) = s e from hSz e] at this
    filter_upwards [hΦP _ (hzU e), h1.eventually (hC e), hSR e, hRL e] with q h2 h3 h4 h5
    rw [h2, h3]
    exact congrArg (fun x => C e (q.1, q.2.1, x)) (by rw [h4]; exact h5)
  · have h1 := hinj (hU q hq.1 hq.2.1 hq.2.2).1 (hU q' hq'.1 hq'.2.1 hq'.2.2).1
      ((hΦP q hq).eq_of_nhds.symm.trans (h.trans (hΦP q' hq').eq_of_nhds))
    simp only [Prod.mk.injEq] at h1
    obtain ⟨h2, h3, h4⟩ := h1
    replace h4 : S (q.1, q.2.1, q.2.2) = S (q.1, q.2.1, q'.2.2) := by
      rw [h4, h2, h3]
    have h5 : StrictMonoOn (fun x => S (q.1, q.2.1, x)) (Icc (z false - η) (z true + η)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun x _ => (hd (q.1, q.2.1, x)).continuousAt.continuousWithinAt) fun x hx => by
          rw [(hd (q.1, q.2.1, x)).deriv]
          exact (hU (q.1, q.2.1, x) hq.1 hq.2.1 (interior_subset hx)).2
    exact Prod.ext h2 (Prod.ext h3 (h5.injOn hq.2.2 hq'.2.2 h4))
  · have hqW := hU q hq.1 hq.2.1 hq.2.2
    refine ⟨hqW.1, (hΦP q hq).eq_of_nhds, hqW.2, ?_⟩
    set D := fderiv ℝ P (q.1, q.2.1, S q)
    have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => P (q.1, q.2.1, S q)) _ q :=
      HasFDerivAt.comp (g := P) q
        ((hP.contDiffAt (hO.mem_nhds hqW.1)).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fst.prodMk
          (hS.differentiable (by simp) q).hasFDerivAt))
    have h2 : ∀ v, fderiv ℝ (fun q => χ q • P (q.1, q.2.1, S q)) q v =
        D (v.1, v.2.1, 0) + fderiv ℝ S q v • D (0, 0, 1) := fun v => by
      rw [(hΦP q hq).fderiv_eq, h1.fderiv, ← map_smul, ← map_add]
      refine congrArg D (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
    have h3 := mul_pos hqW.2 (hdet _ hqW.1)
    rw [h2, h2, h2, show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero]
    have h4 : ∀ (u v w : ℝ × ℝ × ℝ) (a b c : ℝ),
        det3 (u + a • w) (v + b • w) (0 + c • w) = c * det3 u v w := fun u v w a b c => by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero]
      ring
    exact h3.trans_eq (h4 _ _ _ _ _ _).symm

end FurtherNotions.KirbyCable

end
