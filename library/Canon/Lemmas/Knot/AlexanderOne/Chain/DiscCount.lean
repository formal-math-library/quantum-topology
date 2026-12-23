/-
The sheet counts of the common points of discs and small push-offs of chains.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Counting
import Canon.Lemmas.Knot.AlexanderOne.Chain.DiscSign
import Canon.Lemmas.Knot.AlexanderOne.Chain.Tube
import Canon.Lemmas.Manifold.IntersectionLabelled

/-!
# Counts of discs against push-offs

The common points of a disc with the core of a chain are the crossings of its movie with the
branches, with signs that add up on each branch to a linking number.  For small push-offs they
persist, so they count on each sheet a coefficient of the pairing of the walk with the curve of the
disc.

## Main results

* `Knot.AlexanderOne.Chain.WalkSteps.Movies.eventually_sheet_count_disc`
-/

open scoped Manifold Topology LaurentPolynomial ContDiff
open Set Real Function Filter Metric LaurentPolynomial Module

noncomputable section

namespace Knot.AlexanderOne.Chain

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace WalkSteps.Movies

variable {ι : Type*} {b n : Option ι → ℝ → EuclideanSpace ℝ (Fin 3)} {width : ℝ}
  {P : WalkSteps (Option ι)} (M : P.Movies b n width)
  {hinj : ∀ y s t, b y s = b y t → (s : Real.Angle) = t}
  {hoff : ∀ y y' t t' s s', |s| ≤ width → |s'| ≤ width →
    b y t + s • n y t = b y' t' + s' • n y' t' → s = s' ∧ b y t = b y' t'}
  {m A τ : ℝ} {hA : 0 < A} {hT : 0 ≤ τ}
  (W : Matrix ι ι ℤ) {L : ∀ i, Fin (P.length i + 1) → ℤ}
  {D : DiscMovie} {i₀ : Option ι} {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}

/-- **A disc against small push-offs of a chain.**  All common points have a sign, and on each
sheet the signs count minus the fixed sign times the pairing of the walk with the curve. -/
theorem eventually_sheet_count_disc
    (hlink : ∀ y y' s s', |s| ≤ width → |s'| ≤ width → s ≠ s' →
      curveLinkingNumber (fun t => b y t + s • n y t) (fun t => b y' t + s' • n y' t) =
        orderedEntry (dummyExtend W) s s' y y')
    (hL : ∀ i p, L i p.succ = L i p.castSucc + P.sign i p)
    (hAm : A < m) (hS : D.FitsSystem (M.system hinj hoff m hA hT))
    (hcurve : D.curve 0 = b i₀) (j : Fin P.count)
    {lab : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℤ}
    (hlab : ∀ (a : Fin (P.length j) × Bool) (c t : ℝ), |c| ≤ 3 / 4 →
      ∀ᶠ u in 𝓝 ((M.system hinj hoff m hA hT).branchPoint (⟨j, a.1⟩, a.2) c t),
        lab u = branchLabel (L j) a)
    (hreg : ∀ (B : (M.system hinj hoff m hA hT).Branch) (x : ℝ × ℝ × ℝ),
      x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
      D.movie x.1 x.2.1 = (M.system hinj hoff m hA hT).movie B x.1 x.2.2 →
      crossingDet D.movie ((M.system hinj hoff m hA hT).movie B) x ≠ 0)
    (hφ : ContDiff ℝ 1 φ)
    (hloc : ∀ B : (M.system hinj hoff m hA hT).Branch,
      ∀ x ∈ crossings D.movie ((M.system hinj hoff m hA hT).movie B) (-1 / 2) 0,
        φ =ᶠ[𝓝 (polarPoint (1 + D.slope * x.1) x.2.1)] fun p => depthPoint (D.map (p, 0)))
    (hmeet : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ u,
      φ p = ((M.system hinj hoff m hA hT).chain j).depthMap (u, 0) →
      ∃ B : (M.system hinj hoff m hA hT).Branch, B.1.1 = j ∧
        ∃ x ∈ crossings D.movie ((M.system hinj hoff m hA hT).movie B) (-1 / 2) 0,
          p = polarPoint (1 + D.slope * x.1) x.2.1 ∧
            (M.system hinj hoff m hA hT).branchPoint B x.1 x.2.2 = u) :
    ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
      (∀ q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ (OpenPartialHomeomorph.univUnitBall q.1) =
          ((M.system hinj hoff m hA hT).chain j).depthMap (q.2, v) →
        Manifold.intersectionSign (Manifold.Orientation.euclidean 2)
          (Manifold.sphereOrientation 2) (Manifold.Orientation.euclidean 4)
          (fun x => φ (OpenPartialHomeomorph.univUnitBall x))
          (fun u => ((M.system hinj hoff m hA hT).chain j).depthMap (u, v)) q.1 q.2 ≠ 0) ∧
      ∀ k : ℤ, (∑ᶠ q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        if lab q.2 = k then
          Manifold.intersectionSign (Manifold.Orientation.euclidean 2)
            (Manifold.sphereOrientation 2) (Manifold.Orientation.euclidean 4)
            (fun x => φ (OpenPartialHomeomorph.univUnitBall x))
            (fun u => ((M.system hinj hoff m hA hT).chain j).depthMap (u, v)) q.1 q.2
        else 0) =
        -depthSign * (∑ p, invert (stepTerm (P.sign j) (L j) p) *
          (T (-1) * C (dummyExtend W i₀ (P.label j p)) -
            C (dummyExtend W (P.label j p) i₀))).coeff (-k) := by
  classical
  set S := M.system hinj hoff m hA hT with hSdef
  set Q := S.chain j with hQ
  have hDA := D.slope_pos
  have hDlt := D.slope_lt_one
  have hub : ContDiff ℝ ∞
      (OpenPartialHomeomorph.univUnitBall : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    OpenPartialHomeomorph.contDiff_univUnitBall
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    fun x => φ (OpenPartialHomeomorph.univUnitBall x) with hf_def
  set G : EuclideanSpace ℝ (Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 4) := fun v u => Q.depthMap (u, v) with hG_def
  have hf : ContMDiff (𝓡 2) (𝓡 4) 1 f :=
    (hφ.comp (hub.of_le (WithTop.coe_le_coe.2 le_top))).contMDiff
  have hG : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 4) 1 (uncurry G) :=
    (Q.contMDiff_depthMap.of_le (WithTop.coe_le_coe.2 le_top)).comp
      (contMDiff_snd.prodMk contMDiff_fst)
  have hball : ∀ x : EuclideanSpace ℝ (Fin 2),
      OpenPartialHomeomorph.univUnitBall x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun x => ball_subset_closedBall
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x))
  -- the crossings with the branches of the chain
  set mov : Fin (P.length j) × Bool → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun a => S.movie (⟨j, a.1⟩, a.2) with hmov
  have hfinX : ∀ a, (crossings D.movie (mov a) (-1 / 2) 0).Finite := fun a =>
    DiscMovie.finite_crossings_chain hS _ (hreg _)
  let X := Finset.univ.sigma fun a => (hfinX a).toFinset
  let e : (Σ _ : Fin (P.length j) × Bool, ℝ × ℝ × ℝ) →
      EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z =>
    (OpenPartialHomeomorph.univUnitBall.symm (polarPoint (1 + D.slope * z.2.1) z.2.2.1),
      S.branchPoint (⟨j, z.1.1⟩, z.1.2) z.2.1 z.2.2.2)
  have hX : ∀ z ∈ X, z.2.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) ∧
      z.2 ∈ crossings D.movie (mov z.1) (-1 / 2) 0 ∧
      OpenPartialHomeomorph.univUnitBall (e z).1 = polarPoint (1 + D.slope * z.2.1) z.2.2.1 ∧
      |z.2.1| ≤ 3 / 4 := fun z hz => by
    have hx : z.2 ∈ crossings D.movie (mov z.1) (-1 / 2) 0 :=
      (Set.Finite.mem_toFinset _).1 (Finset.mem_sigma.1 hz).2
    have hm := (DiscMovie.map_eq_point_of_crossing hS hx).1
    refine ⟨hm, hx, OpenPartialHomeomorph.univUnitBall.right_inv ?_,
      abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
    rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff,
      norm_polarPoint (by nlinarith [hm.1])]
    nlinarith [hm.2]
  have hsol : ∀ q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      f q.1 = G 0 q.2 ↔ ∃ z ∈ X, e z = q := fun q => by
    constructor
    · intro h
      obtain ⟨⟨⟨i, p⟩, d⟩, hi, x, hx, hp, hu⟩ := hmeet _ (hball q.1) q.2 h
      obtain rfl : i = j := hi
      refine ⟨⟨(p, d), x⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
        (Set.Finite.mem_toFinset _).2 hx⟩, Prod.ext ?_ hu⟩
      simp only [e, ← hp]
      exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ q.1)
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hm, hx, hub', -⟩ := hX z hz
      show φ (OpenPartialHomeomorph.univUnitBall (e z).1) = Q.depthMap ((e z).2, 0)
      rw [hub', (hloc _ _ hx).eq_of_nhds]
      exact congrArg depthPoint (DiscMovie.map_eq_point_of_crossing hS hx).2
  have hsign : ∀ z ∈ X, Manifold.intersectionSign (Manifold.Orientation.euclidean 2)
      (Manifold.sphereOrientation 2) (Manifold.Orientation.euclidean 4) f (G 0) (e z).1 (e z).2 =
        depthSign * -(branchSign z.1.2 * crossingSign D.movie (mov z.1) z.2) := fun z hz => by
    obtain ⟨hm, hx, hub', -⟩ := hX z hz
    obtain ⟨y, hy, hs⟩ := DiscMovie.intersectionSign_crossing_chain hS
      (B := (⟨j, z.1.1⟩, z.1.2)) hAm hx (hreg _ _ hm hx.2.2.2) (hloc _ _ hx)
    obtain rfl : y = (e z).1 := OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
      (hy.trans hub'.symm)
    exact hs
  have hinje : InjOn e X := fun z hz w hw h => by
    obtain ⟨hm, hx, hu, habs⟩ := hX z hz
    obtain ⟨hm', hx', hu', habs'⟩ := hX w hw
    obtain ⟨hB, hc, ht⟩ := S.branchPoint_inj (B := (⟨j, z.1.1⟩, z.1.2))
      (B' := (⟨j, w.1.1⟩, w.1.2)) rfl habs habs' (congrArg Prod.snd h)
    have hp : polarPoint (1 + D.slope * z.2.1) z.2.2.1 =
        polarPoint (1 + D.slope * w.2.1) w.2.2.1 := by
      rw [← hu, ← hu', congrArg Prod.fst h]
    obtain ⟨⟨p, d⟩, c, s, t⟩ := z
    obtain ⟨⟨p', d'⟩, c', s', t'⟩ := w
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hB hc ht hp ⊢
    obtain ⟨hB, rfl⟩ := hB
    obtain rfl : p = p' := eq_of_heq (Sigma.mk.inj hB).2
    subst hc
    have h0 : 1 + D.slope * c ≠ 0 := by simp only at hm; nlinarith [hm.1]
    have hs : (s : Real.Angle) = s' := Real.Angle.cos_sin_inj
      (by simpa [polarPoint, h0] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hp)
      (by simpa [polarPoint, h0] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hp)
    exact ⟨⟨rfl, rfl⟩, rfl, eq_of_angle_eq_of_mem_Ico hx.2.1 hx'.2.1 hs,
      eq_of_angle_eq_of_mem_Ico hx.2.2.1 hx'.2.2.1 ht⟩
  have hlabe : ∀ z ∈ X, ∀ᶠ u in 𝓝 (e z).2, lab u = branchLabel (L j) z.1 := fun z hz =>
    hlab z.1 z.2.1 z.2.2.2 (hX z hz).2.2.2
  -- near zero the common points stay away from the circle
  set K := (OpenPartialHomeomorph.univUnitBall :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).symm ''
      closedBall 0 (1 - D.slope / 16) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    ((OpenPartialHomeomorph.univUnitBall.continuousOn_symm).mono
      ((closedBall_subset_ball (by linarith)).trans
        OpenPartialHomeomorph.univUnitBall_target.ge))
  have hin : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ∀ q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f q.1 = G v q.2 → q.1 ∈ K := by
    have hc : IsCompact ((closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
        {p | 1 - D.slope / 16 ≤ ‖p‖}) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)).prod
        isCompact_univ
    have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        ∀ w ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {p | 1 - D.slope / 16 ≤ ‖p‖}) ×ˢ
          (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)), φ w.1 ≠ G v w.2 := by
      refine hc.eventually_forall_of_forall_eventually fun w hw =>
        (isOpen_ne_fun (hφ.continuous.comp (continuous_fst.comp continuous_snd))
          (hG.continuous.comp
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mem_nhds fun h => ?_
      obtain ⟨B, -, x, hx, hp, -⟩ := hmeet w.1 hw.1.1 w.2 h
      obtain ⟨hm, -⟩ := DiscMovie.map_eq_point_of_crossing hS hx
      have h2 : 1 - D.slope / 16 ≤ ‖w.1‖ := hw.1.2
      rw [hp, norm_polarPoint (by nlinarith [hm.1])] at h2
      nlinarith [hm.2]
    filter_upwards [hev] with v hv q hq
    refine ⟨OpenPartialHomeomorph.univUnitBall q.1, mem_closedBall_zero_iff.2 ?_,
      OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ q.1)⟩
    by_contra hn
    exact hv (OpenPartialHomeomorph.univUnitBall q.1, q.2)
      ⟨⟨hball q.1, (not_le.1 hn).le⟩, mem_univ _⟩ hq
  have hev := Manifold.eventually_labelled_finsum_eq (oA := Manifold.Orientation.euclidean 2)
    (oB := Manifold.sphereOrientation 2) (oN := Manifold.Orientation.euclidean 4) (p₀ := 0) hf hG
    (by simp) hKc hin lab ((X.finite_toSet.image e).subset fun q hq => by
      obtain ⟨z, hz, rfl⟩ := (hsol q).1 hq
      exact mem_image_of_mem e hz)
    (fun q hq => by
      obtain ⟨z, hz, rfl⟩ := (hsol q).1 hq
      rw [(hlabe z hz).self_of_nhds]
      exact hlabe z hz)
    fun q hq => by
      obtain ⟨z, hz, rfl⟩ := (hsol q).1 hq
      rw [hsign z hz]
      refine mul_ne_zero depthSign_ne_zero (neg_ne_zero.2 (mul_ne_zero ?_ ?_))
      · unfold branchSign; split_ifs <;> simp
      · unfold crossingSign; split_ifs <;> simp
  filter_upwards [nhdsWithin_le_nhds hev] with v hv
  refine ⟨hv.1, fun k => (hv.2 k).trans ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := X.image e) _ fun q hq => ?_, Finset.sum_image hinje]
  swap
  · by_contra hn
    refine hq ?_
    show (if _ then _ else (0 : ℤ)) = 0
    split_ifs
    · exact Manifold.intersectionSign_of_ne fun h =>
        hn (Finset.mem_coe.2 (Finset.mem_image.2 ((hsol q).1 h)))
    · rfl
  rw [Finset.sum_congr rfl fun z hz => by rw [hsign z hz, (hlabe z hz).self_of_nhds],
    Finset.sum_sigma]
  -- each branch counts its linking number with the curve
  have hone : ∀ a : Fin (P.length j) × Bool,
      ∑ x ∈ (hfinX a).toFinset, crossingSign D.movie (mov a) x =
        orderedEntry (dummyExtend W) 0
          (branchShift (P.sign j) (fun p => M.shift ⟨j, p⟩ / 2) a) i₀ (P.label j a.1) := by
    intro a
    refine (DiscMovie.sum_crossings_chain hS _ (hreg _)).trans ?_
    have hs := M.abs_branchShift ⟨j, a.1⟩ a.2
    have h0 := M.shift_pos ⟨j, a.1⟩
    have h1 := M.shift_lt ⟨j, a.1⟩
    rw [hcurve, show S.movie (⟨j, a.1⟩, a.2) 0 = _ from
      funext fun t => M.movie_zero_eq ⟨j, a.1⟩ a.2 t]
    have h := hlink i₀ (P.label j a.1) 0 (branchShift (P.sign j) (fun p => M.shift ⟨j, p⟩ / 2) a)
      (by simpa using (M.shift_pos ⟨j, a.1⟩).le.trans h1.le) (hs.trans_le (by linarith))
      fun h => by
        rw [show ((a.1, a.2) : Fin (P.length j) × Bool) = a from rfl, ← h, abs_zero] at hs
        linarith
    simpa using h
  rw [neg_mul, ← mul_neg, ← sum_branch_single_sheet W (P.sign_eq j) (hL j)
    (ε := fun p => M.shift ⟨j, p⟩ / 2) (fun p => half_pos (M.shift_pos _)) i₀ (-k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hk : branchLabel (L j) a = k
  · rw [if_pos (neg_inj.2 hk), ← hone a, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [if_pos hk]
    ring
  · rw [if_neg fun h => hk (neg_inj.1 h), mul_zero]
    exact Finset.sum_eq_zero fun x _ => if_neg hk

end WalkSteps.Movies

end Knot.AlexanderOne.Chain
