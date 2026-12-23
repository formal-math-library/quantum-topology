/-
Bounds on fields over a rectangle that are static in its ends.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedPieces
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAugmentation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndCoord
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFrameGauge

/-!
# Bounds on static fields

A smooth field of a point of the rectangle and of a value in a closed ball that depends, deep in
each end, only on the abscissa and the value is bounded with its derivative, the derivative in the
point against the scale, and both are Lipschitz in the value: away from the ends this is
compactness and in an end the derivative is that at a fixed depth after the derivative of the
coordinate of the end.

## Main definitions

* `FloerTheory.RectangleSigns.IsBoundedField`: the bounds.

## Main results

* `FloerTheory.RectangleSigns.exists_isBoundedField`: static fields have them.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open Complex (equivRealProdCLM)
open scoped Real ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h r : ℝ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative of a field on the rectangle times the `r`-ball, at the scaled vector of the
point and the vector of the value. -/
def fieldDeriv (h r : ℝ) (F : (ℝ × ℝ) × (Fin d → ℂ) → G) (x : ℝ × ℝ) (w : Fin d → ℂ)
    (e : ℝ × ℝ) (u : Fin d → ℂ) : G :=
  fderivWithin ℝ F (rectangleStrip h ×ˢ closedBall 0 r) (x, w)
    (Punctured.scale ({0, h} : Finset ℝ) x • e, u)

/-- The field `F` is bounded by `L` with its scaled derivative, and both are `L`-Lipschitz in the
value. -/
structure IsBoundedField (h r : ℝ) (F : (ℝ × ℝ) × (Fin d → ℂ) → G) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  value : ∀ x ∈ openStrip, ∀ w ∈ closedBall (0 : Fin d → ℂ) r, ‖F (x, w)‖ ≤ L
  lip : ∀ x ∈ openStrip, ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
    ∀ w' ∈ closedBall (0 : Fin d → ℂ) r, ‖F (x, w) - F (x, w')‖ ≤ L * ‖w - w'‖
  deriv : ∀ x ∈ openStrip, ∀ w ∈ closedBall (0 : Fin d → ℂ) r, ∀ e u,
    ‖fieldDeriv h r F x w e u‖ ≤ L * (‖e‖ + ‖u‖)
  deriv_lip : ∀ x ∈ openStrip, ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
    ∀ w' ∈ closedBall (0 : Fin d → ℂ) r, ∀ e u,
      ‖fieldDeriv h r F x w e u - fieldDeriv h r F x w' e u‖ ≤ L * ‖w - w'‖ * (‖e‖ + ‖u‖)

/-- Along a map into the ball the derivative of the composite. -/
theorem hasFDerivAt_field {F : (ℝ × ℝ) × (Fin d → ℂ) → G}
    (hF : ContDiffOn ℝ ∞ F (rectangleStrip h ×ˢ closedBall 0 r)) {f : ℝ × ℝ → Fin d → ℂ}
    {x : ℝ × ℝ} (hx : x ∈ openStrip) (hle : ∀ y, ‖f y‖ ≤ r) (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (fun y => F (y, f y))
      ((fderivWithin ℝ F (rectangleStrip h ×ˢ closedBall 0 r) (x, f x)).comp
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ f x))) x := by
  have hn : rectangleStrip h ∈ 𝓝 x := mem_of_superset (isOpen_openStrip.mem_nhds hx)
    (openStrip_subset_rectangleStrip h)
  exact ((((hF _ ⟨openStrip_subset_rectangleStrip h hx,
    mem_closedBall_zero_iff.2 (hle x)⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp x
      ((hasFDerivAt_id x).prodMk hf.hasFDerivAt).hasFDerivWithinAt
      fun y hy => ⟨hy, mem_closedBall_zero_iff.2 (hle y)⟩)).hasFDerivAt hn

/-- A bound on the derivative of a smooth map bounds its differences in the second variable. -/
theorem norm_slice_sub_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : (ℝ × ℝ) × (Fin d → ℂ) → H}
    (hg : ContDiffOn ℝ ∞ g (rectangleStrip h ×ˢ closedBall 0 r)) {K : Set (ℝ × ℝ)} {A : ℝ}
    (hA : ∀ q ∈ K ×ˢ closedBall (0 : Fin d → ℂ) r,
      ‖fderivWithin ℝ g (rectangleStrip h ×ˢ closedBall 0 r) q‖ ≤ A)
    (hKs : K ⊆ rectangleStrip h) :
    ∀ x ∈ K, ∀ w ∈ closedBall (0 : Fin d → ℂ) r, ∀ w' ∈ closedBall (0 : Fin d → ℂ) r,
      ‖g (x, w) - g (x, w')‖ ≤ A * ‖w - w'‖ := by
  intro x hx w hw w' hw'
  set L := fderivWithin ℝ g (rectangleStrip h ×ˢ closedBall 0 r)
  set ι := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)
  refine (convex_closedBall (0 : Fin d → ℂ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun u => g (x, u)) (f' := fun u => (L (x, u)).comp ι)
    (fun u hu => ?_) (fun u hu => ?_) hw' hw
  · exact ((hg (x, u) ⟨hKs hx, hu⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp u
      (hasFDerivAt_prodMk_right x u).hasFDerivWithinAt fun v hv => ⟨hKs hx, hv⟩
  · have hL := hA (x, u) ⟨hx, hu⟩
    refine ((L (x, u)).comp ι).opNorm_le_bound ((norm_nonneg _).trans hL) fun v => ?_
    rw [ContinuousLinearMap.comp_apply]
    refine ((L (x, u)).le_opNorm _).trans (mul_le_mul hL ?_ (norm_nonneg _)
      ((norm_nonneg _).trans hL))
    simp [ι]

/-- Over a compact set of points a smooth field has the bounds and Lipschitz bounds, with those of
its derivative. -/
theorem exists_bounds_compact (hr : 0 < r) {F : (ℝ × ℝ) × (Fin d → ℂ) → G}
    (hF : ContDiffOn ℝ ∞ F (rectangleStrip h ×ˢ closedBall 0 r)) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKs : K ⊆ rectangleStrip h) :
    ∃ M, ∀ x ∈ K, ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      ‖F (x, w)‖ ≤ M ∧ ‖fderivWithin ℝ F (rectangleStrip h ×ˢ closedBall 0 r) (x, w)‖ ≤ M ∧
      ∀ w' ∈ closedBall (0 : Fin d → ℂ) r, ‖F (x, w) - F (x, w')‖ ≤ M * ‖w - w'‖ ∧
        ‖fderivWithin ℝ F (rectangleStrip h ×ˢ closedBall 0 r) (x, w) -
          fderivWithin ℝ F (rectangleStrip h ×ˢ closedBall 0 r) (x, w')‖ ≤ M * ‖w - w'‖ := by
  set S := rectangleStrip h ×ˢ closedBall (0 : Fin d → ℂ) r with hS
  have hu : UniqueDiffOn ℝ S := (rectangleStrip_eq h ▸ Punctured.uniqueDiffOn_puncturedStrip _ :
    UniqueDiffOn ℝ (rectangleStrip h)).prod
      (uniqueDiffOn_convex (convex_closedBall _ _) (by
        rw [interior_closedBall _ hr.ne']
        exact nonempty_ball.2 hr))
  set D := fderivWithin ℝ F S with hD
  have hDs : ContDiffOn ℝ ∞ D S := hF.fderivWithin hu le_rfl
  have hKS : K ×ˢ closedBall (0 : Fin d → ℂ) r ⊆ S := prod_mono hKs subset_rfl
  have hKc := hK.prod (isCompact_closedBall (0 : Fin d → ℂ) r)
  obtain ⟨A₀, hA₀⟩ := hKc.exists_bound_of_continuousOn (hF.continuousOn.mono hKS)
  obtain ⟨A₁, hA₁⟩ := hKc.exists_bound_of_continuousOn (hDs.continuousOn.mono hKS)
  obtain ⟨A₂, hA₂⟩ := hKc.exists_bound_of_continuousOn
    ((hDs.continuousOn_fderivWithin hu (by simp)).mono hKS)
  have l₁ := norm_slice_sub_le hF hA₁ hKs
  have l₂ := norm_slice_sub_le (H := (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] G) hDs hA₂ hKs
  set M := max A₀ (max A₁ A₂) with hM
  have m₁ : A₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have m₂ : A₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, fun x hx w hw => ⟨?_, ?_, fun w' hw' => ⟨?_, ?_⟩⟩⟩
  · exact (hA₀ (x, w) ⟨hx, hw⟩).trans (le_max_left _ _)
  · exact (hA₁ (x, w) ⟨hx, hw⟩).trans m₁
  · exact (l₁ x hx w hw w' hw').trans (by gcongr)
  · exact (l₂ x hx w hw w' hw').trans (by gcongr)

/-- The derivative of the abscissa of the coordinate of an end is at most twice the weight. -/
theorem exists_fderiv_endCoord (j : Fin 4) {x : ℝ × ℝ} (hx : x ∈ openStrip) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (rectangleEndCoord h j) D x ∧
      Punctured.scale ({0, h} : Finset ℝ) x * ‖D‖ ≤ 2 := by
  obtain ⟨hs0, hs1, -⟩ := Punctured.scale_spec ({0, h} : Finset ℝ) x
  have hxi : x ∈ interior strip := Punctured.interior_strip_eq_openStrip ▸ hx
  have hone : ∀ {D : ℝ × ℝ →L[ℝ] ℝ × ℝ}, (∀ e, ‖D e‖ ≤ ‖e‖) →
      Punctured.scale ({0, h} : Finset ℝ) x * ‖D‖ ≤ 2 := fun {D} hD =>
    (mul_le_of_le_one_left (norm_nonneg D) hs1).trans
      ((D.opNorm_le_bound zero_le_one fun e => by simpa using hD e).trans one_le_two)
  have hcorner : ∀ c ∈ ({0, h} : Finset ℝ), ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (holoMap (cornerMap c)) D x ∧
        Punctured.scale ({0, h} : Finset ℝ) x * ‖D‖ ≤ 2 := fun c hc =>
    ⟨_, hasFDerivAt_holoMap (hasDerivAt_cornerMap (c := c) (mem_interior_strip_iff.1 hxi)), by
      have := mul_le_mul_of_nonneg_left
        (Punctured.norm_planeMul_le (cornerDeriv c (equivRealProdCLM.symm x))) hs0.le
      nlinarith [Punctured.scale_mul_norm_cornerDeriv_le hc x]⟩
  fin_cases j
  · exact ⟨_, hasFDerivAt_id x, hone fun e => le_rfl⟩
  · obtain ⟨D, hD, hn⟩ := hcorner 0 (by simp)
    exact ⟨D, hD.congr_of_eventuallyEq (Eventually.of_forall fun p => by
      simp [rectangleEndCoord, ← cornerCoordAt_eq, cornerCoordAt_zero]), hn⟩
  · obtain ⟨D, hD, hn⟩ := hcorner h (by simp)
    exact ⟨D, hD.congr_of_eventuallyEq (Eventually.of_forall fun p => by
      simp [rectangleEndCoord, ← cornerCoordAt_eq]), hn⟩
  · exact ⟨_, hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg, hone fun e => by
      simp [Prod.norm_def]⟩

/-- **Static fields are bounded.** -/
theorem exists_isBoundedField (hh : 1 / 5 ≤ h) (hr : 0 < r)
    {F : (ℝ × ℝ) × (Fin d → ℂ) → G}
    (hF : ContDiffOn ℝ ∞ F (rectangleStrip h ×ˢ closedBall 0 r)) {T : ℝ}
    (hT : ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r, F (p, w) = F (p', w)) :
    ∃ L, IsBoundedField h r F L := by
  classical
  have h0 : 0 < h := by linarith
  obtain ⟨R₀, hR₀, hpt, -, -⟩ := exists_rectangleEndPoint h0 zero_lt_one
  set T' := max T R₀ with hT'
  have hT₁ : T ≤ T' := le_max_left _ _
  have hT₂ : R₀ ≤ T' := le_max_right _ _
  set S := rectangleStrip h ×ˢ closedBall (0 : Fin d → ℂ) r with hS
  set D := fderivWithin ℝ F S with hD
  set K := Punctured.core ({0, h} : Finset ℝ) T' ∪
    ⋃ j, (fun s => rectangleEndPoint h j (s, -T')) '' Icc (0 : ℝ) 1
  have hγ : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun s => rectangleEndPoint h j (s, -T')) s :=
    fun j s hs => (hpt j s hs (-T') (by linarith)).2.2.comp s
      (contDiffAt_id.prodMk contDiffAt_const)
  have hKc : IsCompact K := (Punctured.isCompact_core _ _).union <| isCompact_iUnion fun j =>
    isCompact_Icc.image_of_continuousOn fun s hs => (hγ j s hs).continuousAt.continuousWithinAt
  have hKs : K ⊆ rectangleStrip h := by
    rintro p (hp | hp)
    · exact (rectangleStrip_eq h).symm ▸ Punctured.core_subset hp
    · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
      exact (hpt j s hs (-T') (by linarith)).1
  have hγK : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, rectangleEndPoint h j (s, -T') ∈ K := fun j s hs =>
    Or.inr (mem_iUnion.2 ⟨j, s, hs, rfl⟩)
  obtain ⟨M, hM⟩ := exists_bounds_compact hr hF hKc hKs
  obtain ⟨Γ, hΓ0, hΓ⟩ : ∃ Γ, 0 ≤ Γ ∧ ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖derivWithin (fun s => rectangleEndPoint h j (s, -T')) (Icc 0 1) s‖ ≤ Γ := by
    have hb : ∀ j : Fin 4, ∃ C, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖derivWithin (fun s => rectangleEndPoint h j (s, -T')) (Icc 0 1) s‖ ≤ C := fun j =>
      isCompact_Icc.exists_bound_of_continuousOn
        (ContDiffOn.continuousOn_derivWithin
          (show ContDiffOn ℝ ∞ (fun s => rectangleEndPoint h j (s, -T')) (Icc (0 : ℝ) 1) from
            fun s hs => (hγ j s hs).contDiffWithinAt) (uniqueDiffOn_Icc zero_lt_one) (by simp))
    choose C hC using hb
    exact ⟨∑ j, |C j|, by positivity, fun j s hs => (hC j s hs).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ j)))⟩
  -- the derivative at a point is that at a point of the compact set, after a bounded map
  have key : ∀ x ∈ openStrip, ∃ x' ∈ K, ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      Punctured.scale ({0, h} : Finset ℝ) x * ‖A‖ ≤ 2 * Γ + 1 ∧
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r, F (x, w) = F (x', w) ∧
        ∀ e u, D (x, w) (e, u) = D (x', w) (A e, u) := fun x hx => by
    obtain ⟨hs0, hs1, -⟩ := Punctured.scale_spec ({0, h} : Finset ℝ) x
    have hxr : x ∈ rectangleStrip h := openStrip_subset_rectangleStrip h hx
    by_cases hd : ∃ j, (rectangleEndCoord h j x).2 < -T'
    · obtain ⟨j, hj⟩ := hd
      set γ := fun s => rectangleEndPoint h j (s, -T')
      set c := fun p => (rectangleEndCoord h j p).1
      have hc : c x ∈ Icc (0 : ℝ) 1 := rectangleEndCoord_fst_mem hxr j
      obtain ⟨Dc, hDc, hDn⟩ := exists_fderiv_endCoord (h := h) j hx
      set γ' := derivWithin γ (Icc 0 1) (c x)
      set A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp Dc).smulRight γ' with hA
      refine ⟨γ (c x), hγK j _ hc, A, ?_, fun w hw => ?_⟩
      · have hA' : ‖A‖ ≤ ‖Dc‖ * Γ := by
          refine A.opNorm_le_bound (by positivity) fun e => ?_
          rw [hA, ContinuousLinearMap.smulRight_apply, norm_smul, ContinuousLinearMap.comp_apply]
          calc ‖(Dc e).1‖ * ‖γ'‖ ≤ (‖Dc‖ * ‖e‖) * Γ :=
                mul_le_mul ((norm_fst_le _).trans (Dc.le_opNorm e)) (hΓ j _ hc) (norm_nonneg _)
                  (by positivity)
            _ = ‖Dc‖ * Γ * ‖e‖ := by ring
        nlinarith [mul_le_mul_of_nonneg_left hA' hs0.le, mul_le_mul_of_nonneg_right hDn hΓ0]
      set O := {p | p ∈ openStrip ∧ (rectangleEndCoord h j p).2 < -T'}
      have hO : O ∈ 𝓝 x := inter_mem (isOpen_openStrip.mem_nhds hx)
        ((hDc.continuousAt.snd).eventually_lt_const hj)
      have hstat : ∀ p ∈ O, ∀ v ∈ closedBall (0 : Fin d → ℂ) r, F (p, v) = F (γ (c p), v) :=
        fun p hp v hv => by
          have hpr := openStrip_subset_rectangleStrip h hp.1
          obtain ⟨e1, e2, -⟩ := hpt j (c p) (rectangleEndCoord_fst_mem hpr j) (-T') (by linarith)
          refine hT p hpr _ e1 (rectangleEndEquiv_iff.2 ⟨j, by linarith [hp.2], ?_, ?_⟩) v hv
          · rw [e2]; show -T' ≤ -T; linarith
          · rw [e2]
      refine ⟨hstat x ⟨hx, hj⟩ w hw, fun e u => ?_⟩
      have hq : HasFDerivWithinAt (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (γ (c q.1), q.2))
          ((A.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin d → ℂ))).prod
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin d → ℂ))) S (x, w) := by
        refine HasFDerivWithinAt.prodMk ?_ hasFDerivWithinAt_snd
        have h1 : HasFDerivWithinAt (fun q : (ℝ × ℝ) × (Fin d → ℂ) => c q.1)
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp Dc).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin d → ℂ))) S (x, w) :=
          (HasFDerivAt.comp (g := c) (f := Prod.fst) (x, w)
            (hasFDerivAt_fst.comp x hDc :) hasFDerivAt_fst).hasFDerivWithinAt
        have h2 := ((hγ j _ hc).differentiableAt (by simp)).differentiableWithinAt
          (s := Icc 0 1) |>.hasDerivWithinAt.hasFDerivWithinAt.comp (x, w) h1
            fun q hq => rectangleEndCoord_fst_mem hq.1 j
        exact h2.congr_fderiv (ContinuousLinearMap.ext fun z => by simp [A, γ', γ])
      have hγs : (γ (c x), w) ∈ S := ⟨hKs (hγK j _ hc), hw⟩
      have h3 : HasFDerivWithinAt (fun q : (ℝ × ℝ) × (Fin d → ℂ) => F (γ (c q.1), q.2))
          ((D (γ (c x), w)).comp ((A.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin d → ℂ))).prod
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin d → ℂ)))) S (x, w) :=
        HasFDerivWithinAt.comp (t := S) (x, w)
          ((hF _ hγs).differentiableWithinAt (by simp)).hasFDerivWithinAt hq
          fun q hq => ⟨hKs (hγK j _ (rectangleEndCoord_fst_mem hq.1 j)), hq.2⟩
      have h4 : HasFDerivWithinAt F _ S (x, w) := h3.congr_of_eventuallyEq
        (by
          filter_upwards [nhdsWithin_le_nhds (continuousAt_fst.preimage_mem_nhds (x := (x, w)) hO),
            self_mem_nhdsWithin] with q hq hqS
          exact hstat q.1 hq q.2 hqS.2)
        (hstat x ⟨hx, hj⟩ w hw)
      have hu : UniqueDiffWithinAt ℝ S (x, w) := (rectangleStrip_eq h ▸
        Punctured.uniqueDiffOn_puncturedStrip _ : UniqueDiffOn ℝ (rectangleStrip h)).prod
          (uniqueDiffOn_convex (convex_closedBall _ _) (by
            rw [interior_closedBall _ hr.ne']
            exact nonempty_ball.2 hr)) _ ⟨hxr, hw⟩
      rw [hD, h4.fderivWithin hu]
      rfl
    · push Not at hd
      refine ⟨x, Or.inl ⟨⟨hxr.1.1, ?_, ?_⟩, fun c hc => ?_⟩, ContinuousLinearMap.id ℝ _, ?_,
        fun w _ => ⟨rfl, fun e u => rfl⟩⟩
      · simpa [rectangleEndCoord] using hd 0
      · simpa [rectangleEndCoord] using hd 3
      · have hk : -T' ≤ (holoMap (cornerMap c) x).2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · simpa [rectangleEndCoord, ← cornerCoordAt_eq, cornerCoordAt_zero] using hd 1
          · simpa [rectangleEndCoord, ← cornerCoordAt_eq] using hd 2
        rw [← Punctured.exp_holoMap_cornerMap (c := c)
          (Punctured.interior_strip_eq_openStrip ▸ hx : x ∈ interior strip)]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      · exact (mul_le_mul hs1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans
          (by linarith)
  have hA2 : ∀ {x : ℝ × ℝ} {A : ℝ × ℝ →L[ℝ] ℝ × ℝ},
      Punctured.scale ({0, h} : Finset ℝ) x * ‖A‖ ≤ 2 * Γ + 1 → ∀ e (u : Fin d → ℂ),
      ‖(A (Punctured.scale ({0, h} : Finset ℝ) x • e), u)‖ ≤ (2 * Γ + 1) * (‖e‖ + ‖u‖) := by
    intro x A hA e u
    have h1 : ‖A (Punctured.scale ({0, h} : Finset ℝ) x • e)‖ ≤ (2 * Γ + 1) * ‖e‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Punctured.scale_spec _ _).1]
      exact (mul_le_mul_of_nonneg_left (A.le_opNorm e) (Punctured.scale_spec _ _).1.le).trans
        ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
    rw [Prod.norm_mk, max_le_iff]
    constructor <;> nlinarith [norm_nonneg u, norm_nonneg e]
  refine ⟨|M| * (2 * Γ + 1), by positivity, fun x hx w hw => ?_, fun x hx w hw w' hw' => ?_,
    fun x hx w hw e u => ?_, fun x hx w hw w' hw' e u => ?_⟩ <;>
      obtain ⟨x', hx', A, hA, hval⟩ := key x hx <;> obtain ⟨hv, hD'⟩ := hval w hw <;>
      obtain ⟨b₀, b₁, b₂⟩ := hM x' hx' w hw
  · rw [hv]
    nlinarith [le_abs_self M, abs_nonneg M]
  · rw [hv, (hval w' hw').1]
    nlinarith [(b₂ w' hw').1, le_abs_self M, abs_nonneg M, norm_nonneg (w - w'),
      mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg (w - w')),
      mul_nonneg (mul_nonneg (abs_nonneg M) hΓ0) (norm_nonneg (w - w'))]
  · rw [fieldDeriv, ← hD, hD']
    exact ((D (x', w)).le_opNorm _).trans ((mul_le_mul (b₁.trans (le_abs_self M)) (hA2 hA e u)
      (norm_nonneg _) (abs_nonneg M)).trans_eq (by ring))
  · rw [fieldDeriv, fieldDeriv, ← hD, hD', (hval w' hw').2, ← sub_apply]
    exact ((D (x', w) - D (x', w')).le_opNorm _).trans ((mul_le_mul ((b₂ w' hw').2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _))) (hA2 hA e u) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))

end FloerTheory.RectangleSigns

end
