/-
Leg flows of open books with an explicit page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Proofs.LegField

/-!
# Leg flows exist

An open book with an explicit page has a leg flow.  Its field is the contact field of the imaginary
part of the book function, made radial in the tubes.  So in the half tubes the legs move little
along the binding.

## Main results

* `FurtherProofs.ContactClass.exists_isLegFlow_of_pos`: leg flows with little drift.
* `FurtherProofs.ContactClass.exists_isLegFlow`: the leg flow.
-/

open Set Function ContactClass Manifold3 GaugeAnalysis.ContactExistence FarFloer.Contact
open scoped Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- On the page of angle `π` the book function is real and negative. -/
theorem angle_eq_neg_one_iff (h : IsBookPage o π T H j B lam φ) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) :
    π x = -1 ↔ (bookFunction π T x).im = 0 ∧ (bookFunction π T x).re < 0 := by
  obtain ⟨h1, h2⟩ :=
    bookFunction_eq_norm_mul (fun x hx => (h.isOpenBook.1 x hx).2.1) h.angle_tube hx
  constructor
  · intro h3
    rw [h1, h3]
    simpa using h2
  · rintro ⟨h3, h4⟩
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h2)) (h1.symm.trans ?_)
    rw [← Complex.abs_re_eq_norm.2 h3, abs_of_neg h4]
    exact Complex.ext (by simp) (by simpa using h3)

/-- Where the book function is `-1` the coordinates are smooth. -/
theorem mdifferentiableAt_pageCoord [T2Space M] [Nonempty P] (h : IsBookPage o π T H j B lam φ)
    {x : M} (hx : bookFunction π T x = -1) : x ∉ (⋃ i, range (L i)) ∧ π x = -1 ∧
      MDifferentiableAt (𝓡 3) (𝓡 2) (pageCoord π H j φ (-Complex.I)) x := by
  obtain ⟨-, h1, h2⟩ := h.notMem_of_norm_eq_one (x := x) (by rw [hx]; simp)
  refine ⟨h1, h2.symm.trans hx, (h.contMDiffAt_pageCoord (by simp) h1 ?_).mdifferentiableAt
    (by simp)⟩
  rw [← h2, hx]
  simp [Complex.mem_slitPlane_iff]

/-- The coordinates of the points of the page. -/
theorem pageCoord_apply_page [Nonempty P] (h : IsBookPage o π T H j B lam φ) {p : P}
    (hp : π (j p) = -1) : pageCoord π H j φ (-Complex.I) (j p) = φ p := by
  refine h.pageCoord_eq ?_
  rw [hp, seamAngle, neg_mul_neg, mul_one, neg_neg, sub_self, neg_zero, h.turn_zero]

/-- **Leg flows with little drift.**  In the half tubes the legs move little along the binding. -/
theorem exists_isLegFlow_of_pos [T2Space M] [CompactSpace M] [Nonempty P]
    (h : IsBookPage o π T H j B lam φ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ V Φ N r c, IsLegFlow π T j B lam φ V Φ N r c ∧ ∀ i (t ρ s : ℝ), 0 < ρ → ρ ≤ 1 / 2 → 0 ≤ s →
      ∃ t' ρ' : ℝ, |t' - t| < τ ∧ 0 < ρ' ∧ ρ' ≤ 1 / 2 ∧
        Φ s (T i (t, -(ρ : ℂ))) = T i (t', -(ρ' : ℂ)) := by
  -- the construction takes place in the thinner tube
  obtain ⟨S, hS, hTS, hST⟩ : ∃ S : Knot.Tube L, IsBookPage o π S H j B lam φ ∧
      (∀ i (t : ℝ) (w : ℂ), T i (t, w) = S i (t, 2 * w)) ∧
      (T.scale (1 / 2) (by norm_num)).closedTube = S.closedTube :=
    ⟨_, h.scale one_half_pos one_half_lt_one.le, fun i t w => by
      rw [Knot.Tube.scale_apply, ← mul_assoc]
      norm_num, rfl⟩
  obtain ⟨V, μ, c, K, N, hV, hμ, hc, him, hre, hVT, hVπ, hL⟩ := exists_legField hS (half_pos hτ)
  obtain ⟨Φ, hΦ, hΦ0, hΦc, hΦadd, -, -, hΦu⟩ := Manifold.exists_contMDiff_flow hV isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hF := ContactClass.contMDiff_bookFunction (fun x hx => (hS.isOpenBook.1 x hx).1)
    hS.angle_tube
  -- the book function along the flow
  have hder : ∀ x t, HasDerivAt (fun t => bookFunction π S (Φ t x))
      (dC (bookFunction π S) (Φ t x) (V (Φ t x))) t := fun x t => by
    let A : Space3 →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (bookFunction π S) (Φ t x)
    let v : Space3 := V (Φ t x)
    have h1 : HasFDerivAt (fun t => bookFunction π S (Φ t x))
        (A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) t := hasMFDerivAt_iff_hasFDerivAt.1
      (HasMFDerivAt.comp (g := bookFunction π S) (f := fun t => Φ t x) t
        (hF.mdifferentiableAt (by simp)).hasMFDerivAt (hΦc x t))
    exact h1.hasDerivAt.congr_deriv (congrArg A (one_smul ℝ v))
  have hdre := fun x t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hder x t)
  have hdim := fun x t => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hder x t)
  -- the flow is radial near the binding
  have htube : ∀ s, 0 ≤ s → ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 / 8 →
      Φ s (S i (t, w)) = S i (t, Real.exp (-s) * w) := fun s hs i t w hw => by
    have h1 := hΦu (fun s => S i (t, Real.exp (-s) * w)) (-Real.log 2) (s + 1)
      ⟨by simpa using Real.log_pos one_lt_two, by linarith⟩ (fun u hu => by
        have h2 := hasMFDerivAt_radialCurve S i t w u
        rw [← hVT i (t, Real.exp (-u) * w) ?_] at h2
        · exact h2.hasMFDerivWithinAt
        · have h3 := Real.exp_le_exp.2 (neg_lt.1 hu.1).le
          rw [Real.exp_log two_pos] at h3
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          nlinarith [norm_nonneg w]) s ⟨by linarith [Real.log_pos one_lt_two], by linarith⟩
    rw [h1]
    simp
  -- the binding is kept
  have hfix : ∀ s, ∀ x ∈ ⋃ i, range (L i), Φ s x = x := fun s x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    have h1 : ∀ s, 0 ≤ s → Φ s (L i t) = L i t := fun s hs => by
      simpa [S.core] using htube s hs i t 0 (by simp)
    rcases le_total 0 s with hs | hs
    · exact h1 s hs
    · rw [← h1 (-s) (neg_nonneg.2 hs), ← hΦadd, add_neg_cancel, hΦ0, h1 (-s) (neg_nonneg.2 hs)]
  have hnot : ∀ s, ∀ x ∉ ⋃ i, range (L i), Φ s x ∉ ⋃ i, range (L i) := fun s x hx hm => hx (by
    have h1 := hfix (-s) _ hm
    rw [← hΦadd, neg_add_cancel, hΦ0] at h1
    exact h1 ▸ hm)
  -- the page is kept
  have hpage := fun x (hx : x ∉ ⋃ i, range (L i)) => angle_eq_neg_one_iff hS hx
  have hkeep : ∀ s, ∀ x ∉ ⋃ i, range (L i), π x = -1 → π (Φ s x) = -1 := fun s x hx hπ => by
    have h0 : ∀ t, (bookFunction π S (Φ t x)).im = 0 := fun t => by
      refine congrFun (ODE_solution_unique_univ (v := fun t y => μ (Φ t x) * y) (s := fun _ => univ)
        (K := K.toNNReal) (f := fun t => (bookFunction π S (Φ t x)).im) (g := fun _ => 0) (t₀ := 0)
        (fun t => LipschitzWith.lipschitzOnWith ?_) (fun t => ⟨(hdim x t).congr_deriv (him _),
          mem_univ _⟩) (fun t => ⟨?_, mem_univ _⟩) ?_) t
      · refine LipschitzWith.of_dist_le_mul fun y z => ?_
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hμ _).trans (Real.le_coe_toNNReal K))
          (abs_nonneg _)
      · exact (hasDerivAt_const t 0).congr_deriv (mul_zero _).symm
      · simpa [hΦ0] using ((hpage x hx).1 hπ).1
    refine (hpage _ (hnot s x hx)).2 ⟨h0 s, ?_⟩
    by_contra! h1
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge
      (f := fun t => (bookFunction π S (Φ t x)).re) (c := 0)
      (continuous_iff_continuousAt.2 fun t => (hdre x t).continuousAt)
      ⟨0, by simpa [hΦ0] using ((hpage x hx).1 hπ).2.le⟩ ⟨s, h1⟩
    exact (bookFunction_eq_norm_mul (fun x hx => (hS.isOpenBook.1 x hx).2.1) hS.angle_tube
      (hnot t x hx)).2 (Complex.ext ht (h0 t))
  -- on the page the absolute value falls
  have hle : ∀ x, -1 ≤ (bookFunction π S x).re := fun x => (abs_le.1
    ((Complex.abs_re_le_norm _).trans (norm_bookFunction_le hS.isOpenBook hS.angle_tube x))).1
  have hnn : ∀ x ∉ ⋃ i, range (L i), π x = -1 → 0 ≤ (dC (bookFunction π S) x (V x)).re :=
    fun x hx hπ => by
      obtain ⟨h1, h2⟩ := (hpage x hx).1 hπ
      by_cases h3 : bookFunction π S x = -1
      · have h4 := hdre x 0
        rw [hΦ0] at h4
        refine (IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_) h4).ge
        simpa [hΦ0, h3] using hle (Φ t x)
      · exact (hre x h3 h2).le
  have hmono : ∀ x ∉ ⋃ i, range (L i), π x = -1 →
      Monotone fun t => (bookFunction π S (Φ t x)).re := fun x hx hπ =>
    monotone_of_hasDerivAt_nonneg (hdre x) fun t => hnn _ (hnot t x hx) (hkeep t x hx hπ)
  -- the trajectories in the coordinates of the page
  have htraj : ∀ p, j p ∉ (⋃ i, range (L i)) → π (j p) = -1 → ∃ β : ℝ → P,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ β ∧ (∀ t, j (β t) = Φ t (j p)) ∧
      ∀ t, bookFunction π S (Φ t (j p)) = -1 → ∀ w : TangentSpace (𝓡 2) (φ (β t)),
        Manifold.extDeriv (𝓡 2) lam (φ (β t)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ β) t (1 : ℝ), w] =
          c * lam (φ (β t)) ![w] := fun p hp hπ => by
    have h1 : ∀ t, Φ t (j p) ∈ range j := fun t => hS.range_page ▸ Or.inr (hkeep t _ hp hπ)
    choose β hβ using h1
    refine ⟨β, contMDiffOn_univ.1 (hS.lift_page ((hΦ.comp
      (contMDiff_id.prodMk contMDiff_const)).contMDiffOn.congr fun t _ => hβ t)), hβ,
      fun t ht w => ?_⟩
    obtain ⟨-, -, h2⟩ := mdifferentiableAt_pageCoord hS ht
    have h3 := HasMFDerivAt.comp (f := fun t => Φ t (j p)) t h2.hasMFDerivAt (hΦc (j p) t)
    have key : ∀ γ : ℝ → Y, γ = pageCoord π H j φ (-Complex.I) ∘ (fun t => Φ t (j p)) →
        ∀ w : TangentSpace (𝓡 2) (γ t), Manifold.extDeriv (𝓡 2) lam (γ t)
          ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ), w] = c * lam (γ t) ![w] := by
      rintro _ rfl w
      rw [h3.mfderiv]
      refine Eq.trans ?_ (hL _ ht w)
      exact congrArg (fun z => Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ (-Complex.I)
        (Φ t (j p))) ![mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-Complex.I)) (Φ t (j p)) z, w])
        (one_smul ℝ (V (Φ t (j p))))
    refine key (φ ∘ β) (funext fun t => ?_) w
    rw [comp_apply, comp_apply, ← hβ,
      pageCoord_apply_page hS (by rw [hβ]; exact hkeep t _ hp hπ)]
  have hdbl : ∀ w : ℂ, ‖w‖ ≤ 1 / 16 → ‖2 * w‖ ≤ 1 / 8 := fun w hw => by
    rw [norm_mul, Complex.norm_two]
    linarith
  refine ⟨V, Φ, {x | bookFunction π S x = -1}, 1 / 16, c, ⟨hΦ, hΦ0, hΦadd, hΦc,
    fun s x hx hπ => ⟨hnot s x hx, hkeep s x hx hπ⟩, by norm_num, by norm_num,
    fun s hs i t w hw => ?_, fun x hx hπ => ?_, fun i p hp => ?_, fun s hs x hx hπ hN => ?_, hc,
    fun p hp => ?_, fun p hp => ?_⟩, fun i t ρ s h0 h1 hs => ?_⟩
  · rw [hTS, htube s hs i t _ (hdbl w hw), hTS, mul_left_comm]
  · exact (bookFunction_of_notMem hS.angle_tube (hST ▸ hx)).trans hπ
  · by_contra! hpr
    have h1 := hdbl _ hpr
    have h2 : radialMap (2 * p.2) = -1 :=
      (bookFunction_apply i (p.1, 2 * p.2)).symm.trans ((hTS i p.1 p.2) ▸ hp)
    rw [← radialMap_of_le (h1.trans (by norm_num)), h2] at h1
    norm_num at h1
  · have h1 := hmono x hx hπ hs
    simp only [hΦ0, show bookFunction π S (Φ s x) = -1 from hN, Complex.neg_re,
      Complex.one_re] at h1
    exact Complex.ext (h1.antisymm (hle x)) (by simpa using ((hpage x hx).1 hπ).1)
  · obtain ⟨hpL, hpπ, -⟩ := mdifferentiableAt_pageCoord hS hp
    obtain ⟨β, hβs, hβ, hβL⟩ := htraj p hpL hpπ
    obtain rfl : β 0 = p := hS.injective_page (by rw [hβ, hΦ0])
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) β 0 (1 : ℝ), ?_, fun w => ?_⟩
    · have h2 := mfderiv_comp_apply 0 (hS.contMDiff_page.mdifferentiableAt (by simp))
        (hβs.mdifferentiableAt (by simp)) (1 : ℝ)
      rw [show j ∘ β = fun t => Φ t (j (β 0)) from funext hβ, (hΦc _ 0).mfderiv] at h2
      exact h2.symm.trans ((one_smul ℝ _).trans (congrArg (fun y => (V y : Space3)) (hΦ0 _)))
    · have h2 := hβL 0 (by rw [hΦ0]; exact hp) (mfderiv (𝓡∂ 2) (𝓡 2) φ (β 0) w)
      rwa [mfderiv_comp_apply 0 (hS.contMDiff_coord.mdifferentiableAt (by simp))
        (hβs.mdifferentiableAt (by simp)) (1 : ℝ)] at h2
  · suffices hq : ∃ s, 0 ≤ s ∧ ∃ i t w, ‖w‖ ≤ 1 / 8 ∧ Φ s (j p) = S i (t, w) by
      obtain ⟨s, hs, i, t, w, hw, h1⟩ := hq
      refine ⟨s, hs, i, t, w / 2, ?_, ?_⟩
      · rw [norm_div, Complex.norm_two]
        linarith
      · rw [h1, hTS, mul_div_cancel₀ w two_ne_zero]
    by_contra! hcon
    have hpL : j p ∉ ⋃ i, range (L i) := fun hb => by
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hb
      exact hcon 0 le_rfl i t 0 (by simp) (by rw [hΦ0, S.core, ht])
    have hpπ : π (j p) = -1 := (hS.range_page.subset (mem_range_self p)).resolve_left hpL
    obtain ⟨β, hβs, hβ, hβL⟩ := htraj p hpL hpπ
    have hβ0 : β 0 = p := hS.injective_page (by rw [hβ, hΦ0])
    have hbig : ∀ s, 0 ≤ s → (bookFunction π S (Φ s (j p))).re ≤ -(1 / 8) := fun s hs => by
      obtain ⟨h1, h2⟩ := (hpage _ (hnot s _ hpL)).1 (hkeep s _ hpL hpπ)
      by_contra! h3
      have h4 : ‖bookFunction π S (Φ s (j p))‖ < 1 / 8 := by
        rw [← Complex.abs_re_eq_norm.2 h1, abs_of_neg h2]
        linarith
      obtain ⟨i, q, hq, hqs⟩ := exists_tube_eq_of_norm_lt hS one_half_pos (h4.trans (by
        rw [radialWeight_of_le le_rfl]
        norm_num))
      refine hcon s hs i q.1 q.2 ?_ hqs.symm
      rw [← hqs, bookFunction_apply, radialMap_of_le hq.le] at h4
      exact h4.le
    by_cases hst : ∀ s, 0 ≤ s → bookFunction π S (Φ s (j p)) = -1
    · have h1 := hS.isLiouville.mem_skeleton hc (y := φ ∘ β)
        (fun s _ => hS.range_coord.subset (mem_range_self _))
        (fun s _ => (hS.contMDiff_coord.comp hβs).mdifferentiableAt (by simp))
        fun s hs w => hβL s (hst s hs) w
      rw [comp_apply, hβ0] at h1
      exact hp h1
    · push Not at hst
      obtain ⟨s₀, hs₀, h1⟩ := hst
      have hg : Continuous fun y => (dC (bookFunction π S) y (V y)).re :=
        continuous_iff_continuousAt.2 fun y => (Manifold.contMDiffAt_mfderiv_apply
          (contMDiff_re hF y) (hV y)).continuousAt.congr (Filter.Eventually.of_forall fun z =>
            (Manifold.differential_apply ((contMDiff_re hF).mdifferentiable (by simp) z)
              (V z)).symm.trans (differential_re_apply hF z (V z)))
      have hK : IsCompact {y | (bookFunction π S y).im = 0 ∧
          (bookFunction π S (Φ s₀ (j p))).re ≤ (bookFunction π S y).re ∧
          (bookFunction π S y).re ≤ -(1 / 8)} :=
        ((isClosed_eq (contMDiff_im hF).continuous continuous_const).inter
          ((isClosed_le continuous_const (contMDiff_re hF).continuous).inter
            (isClosed_le (contMDiff_re hF).continuous continuous_const))).isCompact
      have him0 : ∀ s, (bookFunction π S (Φ s (j p))).im = 0 := fun s =>
        ((hpage _ (hnot s _ hpL)).1 (hkeep s _ hpL hpπ)).1
      obtain ⟨ε, hε, hεK⟩ := hK.exists_forall_le' (a := 0) hg.continuousOn fun y hy => by
        refine hre y (fun h2 => h1 (Complex.ext (le_antisymm ?_ (hle _)) ?_)) (by linarith [hy.2.2])
        · simpa [h2] using hy.2.1
        · simpa using him0 s₀
      have h2 := (convex_Ici s₀).mul_sub_le_image_sub_of_le_deriv (C := ε)
        (f := fun t => (bookFunction π S (Φ t (j p))).re)
        (fun t _ => (hdre _ t).continuousAt.continuousWithinAt)
        (fun t _ => (hdre _ t).differentiableAt.differentiableWithinAt) (fun t ht => by
          have ht' : s₀ ≤ t := interior_subset ht
          refine (hεK (Φ t (j p)) ⟨him0 t, hmono _ hpL hpπ ht', hbig t (hs₀.trans ht')⟩).trans_eq ?_
          exact (hdre _ t).deriv.symm) s₀ self_mem_Ici (s₀ + ε⁻¹)
        (by simpa using hε.le) (by simpa using hε.le)
      rw [add_sub_cancel_left, mul_inv_cancel₀ hε.ne'] at h2
      linarith [hbig (s₀ + ε⁻¹) (by positivity), hle (Φ s₀ (j p))]
  · have hoff : ∀ {r : ℝ}, 0 < r → S i (t, -(r : ℂ)) ∉ (⋃ i, range (L i)) ∧
        π (S i (t, -(r : ℂ))) = -1 := fun {r} hr => by
      have h2 : -(r : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hr.ne')
      refine ⟨notMem_iUnion_range_of_ne_zero S i t h2, ?_⟩
      rw [hS.angle_tube i t _ h2, norm_neg, Complex.norm_of_nonneg hr.le, neg_div,
        div_self (neg_ne_zero.1 h2)]
    let E : Set M := (fun q : ℝ × ℝ => S i (q.1, -(q.2 : ℂ))) ''
      (Icc (t - τ / 2) (t + τ / 2) ×ˢ Icc 0 1)
    have hE : IsClosed E := ((isCompact_Icc.prod isCompact_Icc).image
      ((S.contMDiff_self i).continuous.comp (by fun_prop))).isClosed
    have h2 : MapsTo (fun r : ℝ => Φ s (S i (t, -(r : ℂ)))) (Ioo 0 1) E := fun r hr => by
      obtain ⟨h3, h4⟩ := hoff hr.1
      obtain ⟨t', r', h5, h6, h7⟩ := exists_apply_eq_of_drift S
        (γ := fun s => Φ s (S i (t, -(r : ℂ)))) (hΦc _) (half_pos hτ).le (hVπ i) (fun s p hp => by
          have h5 := hkeep s _ h3 h4
          have h6 := hnot s _ h3
          rw [show Φ s (S i (t, -(r : ℂ))) = S i (p.1, p.2) from hp] at h5 h6
          have h7 : p.2 ≠ 0 := fun h0 => h6 (mem_iUnion.2 ⟨i, p.1, by rw [h0, S.core]⟩)
          rw [hS.angle_tube i p.1 _ h7, div_eq_iff (Complex.ofReal_ne_zero.2
            (norm_ne_zero_iff.2 h7)), neg_one_mul] at h5
          exact ⟨‖p.2‖, norm_pos_iff.2 h7, h5⟩) (hΦ0 _) hr.2 hs
      have h8 := abs_le.1 h5
      exact ⟨(t', r'), ⟨⟨by linarith, by linarith⟩, h6⟩, h7.symm⟩
    have h3 := h2.closure ((hΦ.continuous.comp (continuous_const.prodMk continuous_id)).comp
      ((S.contMDiff_self i).continuous.comp (by fun_prop)))
    rw [closure_Ioo zero_ne_one, hE.closure_eq] at h3
    obtain ⟨⟨t', r'⟩, ⟨h4, h5⟩, h6⟩ := h3 (show 2 * ρ ∈ Icc 0 1 from ⟨by linarith, by linarith⟩)
    simp only at h6
    have h7 : r' ≠ 0 := fun h7 => hnot s _ (hoff (r := 2 * ρ) (by linarith)).1 (by
      rw [← h6, h7, Complex.ofReal_zero, neg_zero, S.core]
      exact mem_iUnion.2 ⟨i, t', rfl⟩)
    refine ⟨t', r' / 2, abs_lt.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩,
      half_pos (h5.1.lt_of_ne' h7), by linarith [h5.2], ?_⟩
    rw [hTS, hTS]
    push_cast at h6 ⊢
    rw [mul_neg, ← h6, mul_neg, mul_div_cancel₀ _ two_ne_zero]

/-- **Leg flows exist.** -/
theorem exists_isLegFlow [T2Space M] [CompactSpace M] [Nonempty P]
    (h : IsBookPage o π T H j B lam φ) : ∃ V Φ N r c, IsLegFlow π T j B lam φ V Φ N r c := by
  obtain ⟨V, Φ, N, r, c, h', -⟩ := exists_isLegFlow_of_pos h one_pos
  exact ⟨V, Φ, N, r, c, h'⟩

end FurtherProofs.ContactClass
