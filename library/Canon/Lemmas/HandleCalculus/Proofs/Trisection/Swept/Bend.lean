/-
A bend of the side of a sweep has a sweep.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.BendPush
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.BendSide
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Normalise

/-!
# Sweeps through bends

If a side of the boundary of the model has a sweep, some bend of it has one: in a small chart at a
point of the frontier, away from the boxes, the sweep is pushed by the sweep of a bend, whose box
is one more box, and the bend is a good side of the tubes and the tube of that box.

## Main results

* `HandleCalculus.Trisect.exists_hasSweep_bend`: the step.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open PieceSplitting Canon.BirthModel Bridge.Stable

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ}

/-- On the boundary the differential of a function is its differential along the inclusion. -/
theorem mfderiv_comp_incl {h : E4 → ℝ} (hh : ContDiff ℝ ∞ h) (y : (boundary k).carrier)
    (u : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (h ∘ incl) y u =
      fderiv ℝ h (incl y) (mfderiv (𝓡 3) (𝓡 4) incl y u) :=
  DFunLike.congr_fun (((hh.differentiable (by simp) (incl y)).hasFDerivAt.hasMFDerivAt.comp y
    (contMDiff_incl.mdifferentiableAt (by simp) (x := y)).hasMFDerivAt).mfderiv) u

/-- A function regular along the boundary at a point is regular there on the boundary. -/
theorem not_isCriticalPoint_comp_incl {h : E4 → ℝ} (hh : ContDiff ℝ ∞ h)
    (y : (boundary k).carrier) {v : E4} (hv : fderiv ℝ (Model.height k) (incl y) v = 0)
    (hv' : fderiv ℝ h (incl y) v ≠ 0) :
    ¬IsCriticalPoint (𝓡 3) (h ∘ incl) y := fun hc => by
  set D := fderiv ℝ (Model.height k) (incl y)
  let J : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E4 :=
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] E4 from mfderiv (𝓡 3) (𝓡 4) incl y).toLinearMap
  have hle : LinearMap.range J ≤ LinearMap.ker D.toLinearMap := by
    rintro _ ⟨u, rfl⟩
    have h0 : HasMFDerivAt (𝓡 3) 𝓘(ℝ) (Model.height k ∘ incl) y 0 := by
      rw [show Model.height k ∘ incl = fun _ => (0 : ℝ) from funext height_incl]
      exact hasMFDerivAt_const 0 y
    exact (mfderiv_comp_incl (Model.contDiff_height k) y u).symm.trans
      (DFunLike.congr_fun h0.mfderiv u)
  have hne : D.toLinearMap ≠ 0 := fun h => Model.fderiv_height_ne_zero (height_incl y)
    (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v)
  have heq : LinearMap.range J = LinearMap.ker D.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h1 := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, Module.finrank_self,
      show Module.finrank ℝ E4 = 4 from finrank_euclideanSpace_fin] at h1
    have h2 : Module.finrank ℝ (LinearMap.range J) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.finrank_range_of_inj (f := J) (injective_mfderiv_incl y)
    rw [h2, finrank_euclideanSpace_fin]
    exact (Nat.add_left_cancel (k := 3) h1).le
  obtain ⟨u, hu⟩ := heq.ge (show v ∈ LinearMap.ker D.toLinearMap from hv)
  refine hv' (Eq.trans ?_ ((mfderiv_comp_incl hh y u).symm.trans (DFunLike.congr_fun hc.2 u)))
  exact congrArg (fderiv ℝ h (incl y)) hu.symm

/-- A box may be shrunk around its compact part. -/
theorem IsSweepBox.mono {h : E4 → ℝ} {e : ℂ × ℂ → E4} {W W' K : Set (ℂ × ℂ)}
    (hb : IsSweepBox k h e W K) (hW' : IsOpen W') (hK : K ⊆ W') (hle : W' ⊆ W) {h' : E4 → ℝ}
    (heq : ∀ p ∈ W', h' (e p) = h (e p)) : IsSweepBox k h' e W' K where
  isOpen := hW'
  injOn := hb.injOn.mono hle
  isLocalDiffeomorphAt p hp := hb.isLocalDiffeomorphAt p (hle hp)
  eq_quadratic := by
    obtain ⟨a, b, ha, hb', hba, he⟩ := hb.eq_quadratic
    exact ⟨a, b, ha, hb', hba, fun p hp => (heq p hp).trans (he p (hle hp))⟩
  isCompact := hb.isCompact
  subset := hK
  boxDomain_subset := hb.boxDomain_subset
  height_neg := hb.height_neg
  exists_exit := hb.exists_exit
  crossing p hp := hb.crossing p (hle hp)

/-- **A sweep through a bend.** If a side which can be bent has a sweep, a bend of it has one. -/
theorem exists_hasSweep_bend {U : Set (boundary k).carrier} (hU : HasSweep k U)
    (hb : ∃ V, IsBend U V) : ∃ V, IsBend U V ∧ HasSweep k V := by
  obtain ⟨n, h, e, W, K, S, hs, hcl⟩ := hU
  obtain ⟨g, hg, f, hf, hfg, hfU, hNU⟩ := hs.exists_isGoodSide
  set k₀ : (boundary k).carrier → ℝ := h ∘ incl
  have hk₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k₀ := hs.contDiff.contMDiff.comp contMDiff_incl
  have hneg : {x | k₀ x < 0} = U := ext hs.neg_iff
  have hUo : IsOpen U := hneg ▸ isOpen_lt hk₀.continuous continuous_const
  have hreg₀ : ∀ x, k₀ x = 0 → ¬IsCriticalPoint (𝓡 3) k₀ x := fun x hx => by
    obtain ⟨v, hv, hv'⟩ := hs.regular (incl x) (range_incl ▸ mem_range_self x) hx
    exact not_isCriticalPoint_comp_incl hs.contDiff x hv hv'
  -- a good function which is the cut plus a large constant near the frontier
  have hD : IsClosed (tubeDomain S (3 / 4)) := by
    have hgd := hg.isGoodDomain hs.isTubes (by norm_num)
    exact hgd.eq_sublevel ▸ isClosed_le hgd.contMDiff.continuous continuous_const
  obtain ⟨d₀, hd₀⟩ := exists_isSplittingSet_eq_add hf hfU hk₀ hneg hreg₀ hD hNU
  obtain ⟨f', hf', hf'U, hf'D, hf'0⟩ := hd₀ (max d₀ 3) (le_max_left _ _)
  set c := max d₀ 3
  set Ω := interior {x | f' x = k₀ x + c}
  have hΩ : ∀ x, k₀ x = 0 → x ∈ Ω := fun x hx => mem_interior_iff_mem_nhds.2 (hf'0 x hx)
  -- a point of the frontier
  obtain ⟨p, hp⟩ : (frontier U).Nonempty := by
    obtain ⟨V, χ, -, hball, hUV, -⟩ := hb
    have hmem : ∀ x : Space, ‖x‖ ≤ 128 → (χ.symm x ∈ U ↔ flat 1 (-1) x < 0) := fun x hx => by
      have ht := hball (mem_closedBall_zero_iff.2 hx)
      rw [(hUV _ (χ.map_target ht)).1, χ.right_inv ht]
    refine nonempty_frontier_iff.2 ⟨⟨χ.symm (axisPoint (-1)), (hmem _ ?_).2 ?_⟩,
      fun e => ?_⟩
    · simp [axisPoint, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    · simp [flat, axisPoint]; norm_num
    · have := (hmem 0 (by simp)).1 (e ▸ mem_univ _)
      simp [flat] at this
  have hp0 : k₀ p = 0 := (hs.zero_iff p).2 hp
  have hpU : p ∉ U := fun h => (hUo.interior_eq ▸ hp.2) h
  -- compact parts of the charts of the boxes
  choose C hC hKC hCW using fun i =>
    exists_compact_between (hs.isSweepBox i).isCompact (hs.isSweepBox i).isOpen
      (hs.isSweepBox i).subset
  have hCc : ∀ i, IsClosed (e i '' C i) := fun i =>
    ((hC i).image_of_continuousOn fun q hq => ((hs.isSweepBox i).isLocalDiffeomorphAt q
      (hCW i hq)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hCU : ∀ i x, incl x ∈ e i '' C i → x ∈ U := fun i x hx =>
    hcl i (subset_closure (image_mono (hCW i) hx))
  -- a small chart
  set O : Set E4 := (⋃ i, e i '' C i)ᶜ ∩ (incl '' Ωᶜ)ᶜ
  have hO : O ∈ 𝓝 (incl p) := by
    refine ((isClosed_iUnion_of_finite hCc).isOpen_compl.inter
      (isClosedEmbedding_incl.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl
      ).mem_nhds ⟨?_, ?_⟩
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun i hi => hpU (hCU i p hi)
    · rintro ⟨x, hx, he⟩
      exact hx (incl_injective he ▸ hΩ p hp0)
  obtain ⟨δ, T, κ₀, hδ, hδ', hT, hκ₀, hblend⟩ := exists_bendConstants
  obtain ⟨ε₀, hε₀, hchart⟩ := exists_bendChart hs.contDiff hp0
    (hs.regular (incl p) (range_incl ▸ mem_range_self p) hp0) hO
  obtain ⟨ε, hε⟩ := exists_between (lt_min hε₀ hκ₀)
  obtain ⟨hεpos, hεlt⟩ := hε
  obtain ⟨Λ, ψ, hΛs, hΛc, hΛc', hΛO, hval, hψ, hψt, htop, hsrc⟩ :=
    hchart ε ⟨hεpos, hεlt.trans_le (min_le_left _ _)⟩
  have hψO : ∀ x ∈ ψ.source, incl x = Λ (ψ x, 0) ∧ (ψ x, (0 : ℝ)) ∈ bendSlab := fun x hx => by
    have hm : ψ x ∈ ball (0 : Space) 130 := hψt ▸ ψ.map_source hx
    exact ⟨by rw [← htop _ hm, ψ.left_inv hx], hm, by norm_num, by norm_num⟩
  have hψtgt : ∀ x ∈ ψ.source, incl x ∈ Λ.target := fun x hx =>
    (hψO x hx).1 ▸ Λ.map_source (hΛs ▸ (hψO x hx).2)
  have hkflat : ∀ x ∈ ψ.source, k₀ x = ε * flat 1 (-1) (ψ x) ∧ f' x = k₀ x + c := fun x hx =>
    ⟨(congrArg h (hψO x hx).1).trans (hval _ (hψO x hx).2).1, by
      have hxO := hΛO (hψtgt x hx)
      exact interior_subset (s := {y | f' y = k₀ y + c})
        (not_not.1 fun hn => hxO.2 ⟨x, hn, rfl⟩ : x ∈ Ω)⟩
  have holdO : ∀ i, ∀ q ∈ C i, e i q ∉ Λ.target := fun i q hq h =>
    (hΛO h).1 (mem_iUnion.2 ⟨i, q, hq, rfl⟩)
  -- the bend and its good side
  set k' : (boundary k).carrier → ℝ := fun x => k₀ x + ψ.source.indicator
    (fun x => ε * (height 1 (-1) 0 (ψ x) - flat 1 (-1) (ψ x))) x
  have hSmem : ∀ i q, ∃ r ∈ K i, incl (S i q) = e i r := fun i ⟨s, w⟩ => by
    obtain ⟨t, ht, hK, he⟩ := hs.exists_flow i s w
    exact ⟨_, hK t (left_mem_Icc.2 ht), he⟩
  have hSψ : ∀ i q, S i q ∉ ψ.source := fun i q hq => by
    obtain ⟨r, hr, he⟩ := hSmem i q
    exact holdO i r (interior_subset (hKC i hr)) (he ▸ hψtgt _ hq)
  obtain ⟨hS', g', hg', hgood⟩ := exists_isGoodSide_bend hT hblend (le_max_right _ _)
    ⟨hεpos, hεlt.trans_le (min_le_right _ _)⟩ hf' hk₀ (hneg.symm ▸ hf'U) hreg₀ hf'0 hψ
    ((closedBall_subset_ball (by norm_num)).trans hψt.ge) hkflat hs.isTubes hg
    (fun x hx => (hf'D x hx).trans (hfg x hx)) (hneg.symm ▸ hNU) hSψ
  set V : Set (boundary k).carrier := {x | k' x < 0}
  have hbend : IsBend U V := by
    refine ⟨ψ, hψ, (closedBall_subset_ball (by norm_num)).trans hψt.ge, fun x hx => ?_,
      fun x hx => ?_⟩
    · rw [← hneg]
      simp only [V, k', mem_ofPred_eq, indicator_of_mem hx, (hkflat x hx).1]
      constructor
      · rw [mul_neg_iff]; simp [hεpos, hεpos.not_gt]
      · rw [show ε * flat 1 (-1) (ψ x) + ε * (height 1 (-1) 0 (ψ x) - flat 1 (-1) (ψ x)) =
          ε * height 1 (-1) 0 (ψ x) by ring, mul_neg_iff]
        simp [hεpos, hεpos.not_gt]
    · rw [← hneg]
      simp [V, k', indicator_of_notMem hx]
  refine ⟨V, hbend, ?_⟩
  -- the pushed sweep
  obtain ⟨h', hh', hoff, hout, hin⟩ := exists_bendPush hs.contDiff hεpos.ne' hΛs hΛc hΛc'
    fun r hr => (hval r hr).1
  have hincl : ∀ x, h' (incl x) = k' x := fun x => by
    by_cases hx : x ∈ ψ.source
    · obtain ⟨he, hm⟩ := hψO x hx
      rw [he, (hin _ hm (by norm_num)).1, bendSweep_zero]
      simp only [k', indicator_of_mem hx, (hkflat x hx).1]
      ring
    · rw [hout _ fun hc => hx (hsrc x hc)]
      simp [k', indicator_of_notMem hx, k₀]
  have hcore : ∀ q ∈ Λ '' bendCore, q ∈ Trisection.model k →
      ∃ r ∈ bendSlab, Λ r = q ∧ -1 / 4 < r.2 := by
    rintro _ ⟨r, hr, rfl⟩ hq
    refine ⟨r, bendCore_spec.2 hr, rfl, ?_⟩
    have h0 := (Model.mem_model_iff).1 hq
    rw [(hval r (bendCore_spec.2 hr)).2] at h0
    nlinarith
  have hrate : ∀ r ∈ bendSlab, ∀ v,
      fderiv ℝ (Model.height k) (Λ r) (fderiv ℝ Λ r v) = -(ε * v.2) := fun r hr v => by
    rw [fderiv_apply_of_comp_eq hΛc (hΛs ▸ hr)
      ((Model.contDiff_height k).differentiable (by simp) _)
      (F := fun r => -(ε * r.2))
      (eventually_of_mem (isOpen_bendSlab.mem_nhds hr) fun r hr => (hval r hr).2) v,
      (show HasFDerivAt (fun r : Space × ℝ => -(ε * r.2)) _ r from
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := r)).const_mul ε).neg).fderiv]
    rfl
  -- rises along the boundary
  have hface : ∀ q ∈ frontier (Trisection.model k), ∀ hq : q ∈ Λ '' bendCore, ∃ x : Space,
      h' q = ε * height 1 (-1) 0 x ∧ ∀ u s, fderiv ℝ (Model.height k) q (fderiv ℝ Λ (x, 0) (u, s)) =
        -(ε * s) ∧ fderiv ℝ h' q (fderiv ℝ Λ (x, 0) (u, s)) =
          ε * fderiv ℝ bendSweep (x, 0) (u, s) := fun q hq ⟨r, hr, hrq⟩ => by
    rw [← range_incl] at hq
    obtain ⟨y, rfl⟩ := hq
    have h0 := (hval r (bendCore_spec.2 hr)).2
    rw [hrq, height_incl, eq_comm, neg_eq_zero, mul_eq_zero] at h0
    obtain ⟨x, z⟩ := r
    obtain rfl : z = 0 := h0.resolve_left hεpos.ne'
    have hm := bendCore_spec.2 hr
    obtain ⟨hv1, -, hv3⟩ := hin _ hm (by norm_num)
    exact ⟨x, by rw [← hrq, hv1, bendSweep_zero], fun u s =>
      ⟨hrq ▸ hrate _ hm (u, s), hrq ▸ hv3 (u, s)⟩⟩
  have hsame : ∀ q ∉ Λ '' bendCore, h' q = h q ∧ fderiv ℝ h' q = fderiv ℝ h q := fun q hq =>
    ⟨(hoff q hq).self_of_nhds, (hoff q hq).fderiv_eq⟩
  have hregular : ∀ q ∈ frontier (Trisection.model k), h' q = 0 →
      ∃ v, fderiv ℝ (Model.height k) q v = 0 ∧ fderiv ℝ h' q v ≠ 0 := fun q hq h0 => by
    by_cases hqc : q ∈ Λ '' bendCore
    · obtain ⟨x, hx, hd⟩ := hface q hq hqc
      obtain ⟨u, hu⟩ := exists_rise_bendSweep (x := x) (s := 0)
        (.inr ⟨rfl, (mul_eq_zero.1 (hx.symm.trans h0)).resolve_left hεpos.ne'⟩)
      exact ⟨_, (hd u 0).1.trans (by simp), by rw [(hd u 0).2]; positivity⟩
    · obtain ⟨e1, e2⟩ := hsame q hqc
      rw [e2]
      exact hs.regular q hq (e1 ▸ h0)
  have hk'reg : ∀ x, h' (incl x) = 0 → ¬IsCriticalPoint (𝓡 3) (h' ∘ incl) x := fun x hx => by
    obtain ⟨v, hv, hv'⟩ := hregular _ (range_incl ▸ mem_range_self x) hx
    exact not_isCriticalPoint_comp_incl hh' x hv hv'
  have hV : V = {x | (h' ∘ incl) x < 0} := ext fun x => by simp [V, hincl]
  have hzero : ∀ x, h' (incl x) = 0 ↔ x ∈ frontier V := fun x => by
    have hcont : Continuous (h' ∘ incl (k := k)) := hh'.continuous.comp continuous_incl
    refine ⟨fun hx => ⟨?_, fun hxi => ?_⟩, fun hx => ?_⟩
    · exact hV ▸ mem_closure_setOf_neg
        ((hh'.contMDiff.comp contMDiff_incl).mdifferentiableAt (by simp)) hx (hk'reg x hx)
    · have : (h' ∘ incl) x < 0 := hV.subset (interior_subset hxi)
      exact this.ne hx
    · rw [hV] at hx
      exact frontier_lt_subset_eq hcont continuous_const hx
  -- the new box
  obtain ⟨hKc, hKw, hWo, hKd, -⟩ := boxRegion_spec hδ hδ'
  obtain ⟨C', hC', hKC', hCW'⟩ := exists_compact_between hKc hWo hKw
  set eN : ℂ × ℂ → E4 := fun q => Λ (discInv (boxScale δ q))
  have hwin : ∀ q ∈ boxWindow δ, discInv (boxScale δ q) ∈ bendSlab ∧
      -1 / 4 < (discInv (boxScale δ q)).2 := fun q hq => by
    obtain ⟨hd, -, -, hz, -⟩ := discInv_spec (show 3 * δ / 10 ≤ 1 / 1000 by linarith) hq
    exact ⟨⟨mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 (by norm_num) (hd.1.trans (by norm_num))),
      by linarith, by linarith [hd.2.2]⟩, hz⟩
  have hboxN : IsSweepBox k h' eN (interior C') (boxRegion δ) :=
    isSweepBox_bend hδ hδ' hεpos hΛs hΛc hΛc' (fun r hr => (hval r hr).2)
      (fun r hr hz => (hin r hr hz).1) isOpen_interior hKC' (interior_subset.trans hCW')
  have hnewT : eN '' C' ⊆ Λ.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact Λ.map_source (hΛs ▸ (hwin q (hCW' hq)).1)
  have hboxO : ∀ i, IsSweepBox k h' (e i) (interior (C i)) (K i) := fun i =>
    (hs.isSweepBox i).mono isOpen_interior (hKC i) (interior_subset.trans (hCW i))
      fun q hq => hout _ (holdO i q (interior_subset hq))
  obtain ⟨z₀, hz₀, hw₀, huniq⟩ := exists_depth
  have hcentre : eN 0 = Λ ((0 : Space), z₀) := by
    simp [eN, boxScale, show discInv ((0 : ℂ), (0 : ℂ)) = _ from discInv_zero hz₀.2 hw₀]
  refine ⟨n + 1, h', Fin.snoc e eN, Fin.snoc (fun i => interior (C i)) (interior C'),
    Fin.snoc K (boxRegion δ), Fin.snoc S (ψ.symm ∘ T),
    ⟨hh', fun x => by rw [hincl]; rfl, hzero, hregular, fun q hq h0 => ?_, fun q hq h0 => ?_,
      Fin.forall_fin_succ'.2 ⟨fun i => by simpa using hboxO i, by simpa using hboxN⟩, ?_,
      fun q hq => ?_, hS', Fin.forall_fin_succ'.2 ⟨fun i s w => ?_, fun s w => ?_⟩,
      g', hg', hgood⟩, Fin.forall_fin_succ'.2 ⟨fun i => ?_, ?_⟩⟩
  · -- rises in
    by_cases hqc : q ∈ Λ '' bendCore
    · obtain ⟨x, hx, hd⟩ := hface q hq hqc
      obtain ⟨u, hu⟩ := exists_rise_bendSweep (x := x) (s := 1)
        (.inl (by rw [mul_one]; exact neg_of_mul_neg_right (hx ▸ h0) hεpos.le))
      exact ⟨_, (hd u 1).1.trans_lt (by linarith), by rw [(hd u 1).2]; positivity⟩
    · obtain ⟨e1, e2⟩ := hsame q hqc
      rw [e2]
      exact hs.rise_in q hq (e1 ▸ h0)
  · -- rises out
    by_cases hqc : q ∈ Λ '' bendCore
    · obtain ⟨x, hx, hd⟩ := hface q hq hqc
      obtain ⟨u, hu⟩ := exists_rise_bendSweep (x := x) (s := -1)
        (.inl (by nlinarith [(pos_iff_pos_of_mul_pos (hx ▸ h0 : 0 < ε * _)).1 hεpos]))
      exact ⟨_, lt_of_lt_of_eq (by linarith) (hd u (-1)).1.symm,
        by rw [(hd u (-1)).2]; positivity⟩
    · obtain ⟨e1, e2⟩ := hsame q hqc
      rw [e2]
      exact hs.rise_out q hq (e1 ▸ h0)
  · -- disjoint charts
    intro i j hij
    have hold : ∀ i, Disjoint (e i '' interior (C i)) (eN '' interior C') := fun i =>
      disjoint_left.2 fun y ⟨q, hq, hqy⟩ hy =>
        holdO i q (interior_subset hq) (hqy ▸ hnewT (image_mono interior_subset hy))
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl <;>
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    · exact (hs.disjoint fun h => hij (congrArg _ h)).mono
        (image_mono (interior_subset.trans (hCW i))) (image_mono (interior_subset.trans (hCW j)))
    · exact hold i
    · exact (hold j).symm
    · exact absurd rfl hij
  · -- the critical points
    rw [Fin.exists_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hold : ∀ i, e i 0 ∉ Λ.target := fun i => holdO i 0 (interior_subset (hKC i
      ((hs.isSweepBox i).boxDomain_subset (by simp [boxDomain]))))
    have hz0 : ((0 : Space), z₀) ∈ bendCore :=
      ⟨by simp, by linarith [hz₀.1], hz₀.2.le⟩
    by_cases hqc : q ∈ Λ '' bendCore
    · obtain ⟨r, hr, hrq, hz⟩ := hcore q hqc hq
      have hr' : r ∈ Λ.source := hΛs ▸ hr
      rw [← hrq, (hin r hr hz).2.1, fderiv_bendSweep_eq_zero_iff]
      refine ⟨fun ⟨h1, h2⟩ => .inr (hcentre.trans ?_), ?_⟩
      · rw [← huniq _ h2, ← h1]
      · rintro (⟨i, hi⟩ | hi)
        · exact absurd (hi ▸ Λ.map_source hr') (hold i)
        · rw [hcentre] at hi
          have := Λ.injOn (hΛs ▸ bendCore_spec.2 hz0) hr' hi
          subst this
          exact ⟨rfl, hw₀⟩
    · rw [(hsame q hqc).2, hs.critical_iff q hq]
      refine (or_iff_left fun hi => hqc ?_).symm
      exact hi ▸ hcentre.symm ▸ mem_image_of_mem _ hz0
  · simpa using hs.exists_flow i s w
  · obtain ⟨t, ht, hK, -, -, he⟩ := hT.exists_flow (s, w)
    refine ⟨t, ht, by simpa using hK, ?_⟩
    simp only [Fin.snoc_last, comp_apply, eN, he]
    exact htop _ (mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      ((hT.thin (s, w)).1.trans (by norm_num))))
  · -- the old charts meet the boundary in the new side
    simp only [Fin.snoc_castSucc]
    refine fun x hx => ?_
    have hxC : incl x ∈ e i '' C i :=
      (closure_minimal (preimage_mono (image_mono interior_subset))
        ((hCc i).preimage continuous_incl)) hx
    show k' x < 0
    obtain ⟨q, hq, hqx⟩ := hxC
    rw [← hincl, hout _ (hqx ▸ holdO i q hq)]
    exact (hs.neg_iff x).2 (hCU i x ⟨q, hq, hqx⟩)
  · simp only [Fin.snoc_last]
    refine fun x hx => ?_
    have hcl' : IsClosed (eN '' C') := (hC'.image_of_continuousOn fun q hq =>
      (hΛc.continuousOn.continuousAt (Λ.open_source.mem_nhds (hΛs ▸ (hwin q (hCW' hq)).1))).comp
        (((contDiffAt_discInv (show 3 * δ / 10 ≤ 1 / 1000 by linarith) (hCW' hq)).continuousAt).comp
          (contDiff_boxScale δ).continuous.continuousAt) |>.continuousWithinAt).isClosed
    obtain ⟨q, hq, hqx⟩ : incl x ∈ eN '' C' :=
      (closure_minimal (preimage_mono (image_mono interior_subset))
        (hcl'.preimage continuous_incl)) hx
    obtain ⟨hm, hz⟩ := hwin q (hCW' hq)
    show k' x < 0
    rw [← hincl, ← hqx, (hin _ hm hz).1]
    refine mul_neg_of_pos_of_neg hεpos (bendSweep_neg_of_share_eq hδ' (hCW' hq) ?_)
    obtain ⟨-, -, -, -, -, -, h0, -⟩ :=
      discInv_spec (show 3 * δ / 10 ≤ 1 / 1000 by linarith) (hCW' hq)
    have hH : Model.height k (eN q) = 0 := hqx ▸ height_incl x
    rw [show eN q = Λ _ from rfl, (hval _ hm).2, neg_eq_zero, mul_eq_zero] at hH
    exact h0.1 (hH.resolve_left hεpos.ne')

end HandleCalculus.Trisect

end
