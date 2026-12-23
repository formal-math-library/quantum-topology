/-
Connections with small curvature are near flat ones: a subsequence with nearly constant changes
of frames, and frames of the limiting flat bundle.
-/
import Canon.Lemmas.Gauge.CylinderDecay.AxialGauge
import Canon.Lemmas.Gauge.CylinderDecay.Model
import Canon.Lemmas.Gauge.CylinderDecay.RotationProjection
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Compactness for connections with small curvature

In the frames of `Gauge.CylinderDecay.exists_axial_gauge` the changes of frames of connections
with small curvature are nearly constant on the boxes.  A subsequence of them converges to a
constant cocycle, and the projection of an averaged frame shows that this presents the bundle.

## Main results

* `Gauge.CylinderDecay.Model.exists_presents`: frames that nearly change by a constant cocycle
  give frames that change exactly by it.
* `Gauge.CylinderDecay.Model.exists_subseq_presents`: the subsequence and the flat bundle.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set ContinuousLinearMap Metric

noncomputable section

namespace Gauge.CylinderDecay.Model

variable {ι : Type*} [Fintype ι] (Y : Model ι)

/-- The closed inner box lies in the closed outer box. -/
theorem Icc_subset_Icc_outer (γ : ι) : Set.Icc (Y.lo γ) (Y.hi γ) ⊆ Set.Icc (Y.lo' γ) (Y.hi' γ) :=
  (Y.Icc_subset_outerBox γ).trans (openBox_subset_Icc _ _)

/-- A change of coordinates is undone by the opposite one. -/
theorem τ_left_inv {γ δ : ι} {x : Coord} (hx : x ∈ Y.O γ δ) : Y.τ δ γ (Y.τ γ δ x) = x :=
  ((Y.τ_trans γ δ γ x hx (Y.τ_mem γ δ hx)).2).symm.trans (Y.τ_self γ x (Y.O_subset γ δ hx))

/-- A change of trivialisation is undone by the opposite one. -/
theorem g_mul_g {γ δ : ι} {x : Coord} (hx : x ∈ Y.O γ δ) :
    Y.g γ δ x * Y.g δ γ (Y.τ γ δ x) = 1 :=
  (Y.g_trans γ δ γ x hx (Y.τ_mem γ δ hx)).symm.trans (Y.g_self γ x (Y.O_subset γ δ hx))

/-- The adjoint of a change of trivialisation is the opposite one. -/
theorem star_g {γ δ : ι} {x : Coord} (hx : x ∈ Y.O γ δ) :
    star (Y.g γ δ x) = Y.g δ γ (Y.τ γ δ x) := by
  rw [← mul_one (star (Y.g γ δ x)), ← Y.g_mul_g hx, ← mul_assoc,
    (Y.g_isRot γ δ x hx).star_mul_self, one_mul]

/-- Meeting is symmetric. -/
theorem Meets.symm {γ δ : ι} (h : Y.Meets γ δ) : Y.Meets δ γ := by
  obtain ⟨x, hx, hxO, hxδ⟩ := h
  exact ⟨Y.τ γ δ x, hxδ, Y.τ_mem γ δ hxO, (Y.τ_left_inv hxO).symm ▸ hx⟩

/-- A box that meets another one changes into the closed outer box of that one. -/
theorem mapsTo_outer {γ δ : ι} (h : Y.Meets γ δ) {x : Coord}
    (hx : x ∈ Set.Icc (Y.lo δ) (Y.hi δ)) :
    x ∈ Y.O δ γ ∧ Y.τ δ γ x ∈ Set.Icc (Y.lo' γ) (Y.hi' γ) :=
  ⟨(Y.near γ δ h).1 hx, openBox_subset_Icc _ _ ((Y.near γ δ h).2 hx)⟩

/-- The closed inner box contains the inner box. -/
theorem mem_Icc_of_mem_innerBox {γ : ι} {x : Coord} (hx : x ∈ Y.innerBox γ) :
    x ∈ Set.Icc (Y.lo γ) (Y.hi γ) :=
  openBox_subset_Icc _ _ hx

/-- A constant cocycle is the identity on each pair of equal systems. -/
theorem IsConstCocycle.self {c : ι → ι → (Fib →L[ℝ] Fib)} (hc : Y.IsConstCocycle c) {γ : ι}
    {x : Coord} (hx : x ∈ Y.innerBox γ) : c γ γ = 1 := by
  have hxO : x ∈ Y.O γ γ ∧ Y.τ γ γ x ∈ Y.innerBox γ := by
    rw [Y.O_self, Y.τ_self γ x (Y.innerBox_subset_Q γ hx)]
    exact ⟨Y.innerBox_subset_Q γ hx, hx⟩
  have h : c γ γ = c γ γ * c γ γ := hc.trans γ γ γ ⟨x, hx, hxO, hxO⟩
  have hr := hc.isRot γ γ ⟨x, hx, hxO⟩
  calc c γ γ = star (c γ γ) * (c γ γ * c γ γ) := by
        rw [← mul_assoc, hr.star_mul_self, one_mul]
    _ = 1 := by rw [← h, hr.star_mul_self]

/-- The functions of the partition of unity are those of the own system of each box. -/
theorem of_φ_ne_zero {γ ε : ι} {x : Coord} (hx : x ∈ Y.Q γ) (h : Y.φ γ ε x ≠ 0) :
    x ∈ Y.O γ ε ∧ Y.τ γ ε x ∈ Y.innerBox ε := by
  have hO : x ∈ Y.O γ ε := by_contra fun hO => h (Y.φ_eq_zero γ ε x hx hO)
  rw [Y.φ_trans γ ε ε x hO] at h
  exact ⟨hO, Y.φ_support ε (subset_tsupport _ (Function.mem_support.2 h))⟩

/-- The changes of frames of a connection move by at most a multiple of its components. -/
theorem exists_transition_lipschitz {γ δ : ι} (h : Y.Meets γ δ) :
    ∃ B : ℝ, ∀ (a : ι → Fin 3 → Coord → Fib) (k : ι → Coord → (Fib →L[ℝ] Fib))
      (a' : ι → Fin 3 → Coord → Fib), Y.IsConn a → (∀ γ, ContDiff ℝ ∞ (k γ)) →
      (∀ γ, ∀ x ∈ Set.Icc (Y.lo' γ) (Y.hi' γ), IsRot (k γ x) ∧ ∀ i v,
        pd i (k γ) x v + br (a γ i x) (k γ x v) = k γ x (br (a' γ i x) v)) →
      ∀ σ : ℝ, (∀ γ i, ∀ x ∈ Set.Icc (Y.lo' γ) (Y.hi' γ), ‖a' γ i x‖ ≤ σ) →
      ∀ x ∈ Set.Icc (Y.lo δ) (Y.hi δ),
        ‖star (k δ x) * (Y.g δ γ x * k γ (Y.τ δ γ x)) -
          star (k δ (Y.lo δ)) * (Y.g δ γ (Y.lo δ) * k γ (Y.τ δ γ (Y.lo δ)))‖ ≤ B * σ := by
  have hjac : ∀ i : Fin 3, ∃ B, ∀ x ∈ Set.Icc (Y.lo δ) (Y.hi δ),
      ‖pd i (Y.τ δ γ) x‖ ≤ B := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn
      ((contDiffOn_pd (Y.isOpen_O δ γ) (Y.τ_smooth δ γ) i).continuousOn.mono
        fun x hx => (Y.mapsTo_outer h hx).1)
  choose B hB using hjac
  set B₁ := ∑ i, |B i| with hB₁
  refine ⟨3 * (3 * B₁ + 1) * ‖Y.hi δ - Y.lo δ‖, fun a k a' ha hk hka σ hσ x hx => ?_⟩
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans
    (hσ δ 0 x (Y.Icc_subset_Icc_outer δ hx))
  set S : Coord → (Fib →L[ℝ] Fib) :=
    fun y => star (k δ y) * (Y.g δ γ y * k γ (Y.τ δ γ y)) with hS
  have hdiff : ∀ y ∈ Set.Icc (Y.lo δ) (Y.hi δ), DifferentiableAt ℝ (Y.τ δ γ) y ∧
      DifferentiableAt ℝ (Y.g δ γ) y ∧ DifferentiableAt ℝ (fun z => k γ (Y.τ δ γ z)) y ∧
      DifferentiableAt ℝ S y := fun y hy => by
    have hO := (Y.isOpen_O δ γ).mem_nhds (Y.mapsTo_outer h hy).1
    have h1 := ((Y.τ_smooth δ γ).contDiffAt hO).differentiableAt (by simp)
    have h2 := ((Y.g_smooth δ γ).contDiffAt hO).differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ (fun z => k γ (Y.τ δ γ z)) y :=
      ((hk γ).differentiable (by simp) _).comp y h1
    exact ⟨h1, h2, h3,
      (((starL' ℝ : (Fib →L[ℝ] Fib) ≃L[ℝ] _).differentiableAt).comp y
        ((hk δ).differentiable (by simp) y)).mul (h2.mul h3)⟩
  -- the partial derivatives
  have hpd : ∀ y ∈ Set.Icc (Y.lo δ) (Y.hi δ), ∀ i, ‖pd i S y‖ ≤ (3 * B₁ + 1) * σ := by
    intro y hy i
    obtain ⟨hdτ, hdg, hdk, hdS⟩ := hdiff y hy
    obtain ⟨hyO, hyγ⟩ := Y.mapsTo_outer h hy
    have hyδ := Y.Icc_subset_Icc_outer δ hy
    let a'' : Fin 3 → Coord → Fib := fun l z =>
      ∑ j, jac (Y.τ δ γ) z l j • a γ j (Y.τ δ γ z)
    let b : Fib := ∑ j, jac (Y.τ δ γ) y i j • a' γ j (Y.τ δ γ y)
    have hbnd : ‖b‖ ≤ 3 * B₁ * σ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B₁ * σ) fun j _ => ?_).trans
        (by simp [mul_assoc]))
      rw [norm_smul]
      refine mul_le_mul ?_ (hσ γ j _ hyγ) (norm_nonneg _) (by positivity)
      calc ‖jac (Y.τ δ γ) y i j‖ ≤ ‖pd i (Y.τ δ γ) y‖ := norm_le_pi_norm (pd i (Y.τ δ γ) y) j
        _ ≤ |B i| := (hB i y hy).trans (le_abs_self _)
        _ ≤ B₁ := Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    -- the frame of the system `γ`, read in the system `δ`
    have hτi : pd i (fun z => k γ (Y.τ δ γ z)) y =
        ∑ j, jac (Y.τ δ γ) y i j • pd j (k γ) (Y.τ δ γ y) := by
      show fderiv ℝ (k γ ∘ Y.τ δ γ) y _ = _
      rw [fderiv_comp y ((hk γ).differentiable (by simp) _) hdτ]
      exact fderiv_eq_sum_pd _ _ _
    have hM : covd (a δ) i (fun z => Y.g δ γ z (k γ (Y.τ δ γ z) u)) y =
        Y.g δ γ y (k γ (Y.τ δ γ y) (br b u)) := by
      rw [covd_frame (a' := a'') hdg (hdk.clm_apply (differentiableAt_const u)) i
        (ha.trans δ γ y hyO i)]
      congr 1
      have hku : pd i (fun z => k γ (Y.τ δ γ z) u) y = pd i (fun z => k γ (Y.τ δ γ z)) y u := by
        simp [pd, fderiv_clm_apply hdk (differentiableAt_const u)]
      show pd i _ y + br _ _ = _
      simp only [hku, hτi, a'', b, map_sum, map_smul, _root_.sum_apply, smul_apply,
        ← Finset.sum_add_distrib, ← smul_add, (hka γ _ hyγ).2]
    have heq : (fun z => Y.g δ γ z (k γ (Y.τ δ γ z) u)) =ᶠ[𝓝 y] fun z => k δ z (S z u) := by
      filter_upwards [(isOpen_openBox _ _).mem_nhds (Y.Icc_subset_outerBox δ hy)] with z hz
      simp [hS, (hka δ z (openBox_subset_Icc _ _ hz)).1.apply_star_apply]
    have hkey : k δ y (covd (a' δ) i (fun z => S z u) y) = k δ y (S y (br b u)) := by
      rw [← covd_frame (a := a δ) ((hk δ).differentiable (by simp) y)
        (hdS.clm_apply (differentiableAt_const u)) i ((hka δ y hyδ).2 i)]
      have : S y (br b u) = star (k δ y) (Y.g δ γ y (k γ (Y.τ δ γ y) (br b u))) := rfl
      rw [this, (hka δ y hyδ).1.apply_star_apply, ← hM]
      show pd i _ y + br _ _ = pd i _ y + br _ _
      rw [pd_congr heq]
      exact congrArg _ (congrArg _ heq.eq_of_nhds.symm)
    have hSu : pd i (fun z => S z u) y = pd i S y u := by
      simp [pd, fderiv_clm_apply hdS (differentiableAt_const u)]
    have h1 : pd i S y u = S y (br b u) - br (a' δ i y) (S y u) :=
      eq_sub_of_add_eq (hSu ▸ (hka δ y hyδ).1.injective hkey)
    have hSrot : IsRot (S y) :=
      (hka δ y hyδ).1.star_isRot.mul ((Y.g_isRot δ γ y hyO).mul (hka γ _ hyγ).1)
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [hSrot.norm_map]
    refine (add_le_add (norm_br_le _ _) (norm_br_le _ _)).trans ?_
    rw [hSrot.norm_map]
    nlinarith [mul_le_mul_of_nonneg_right hbnd (norm_nonneg u),
      mul_le_mul_of_nonneg_right (hσ δ i y hyδ) (norm_nonneg u)]
  -- the mean value inequality
  have hfd : ∀ y ∈ Set.Icc (Y.lo δ) (Y.hi δ), ‖fderiv ℝ S y‖ ≤ 3 * ((3 * B₁ + 1) * σ) := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_eq_sum_pd]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => ‖v‖ * ((3 * B₁ + 1) * σ)) fun j _ => ?_).trans (le_of_eq ?_))
    · rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm v j) (hpd y hy j) (norm_nonneg _) (norm_nonneg _)
    · simp
      ring
  refine ((convex_Icc _ _).norm_image_sub_le_of_norm_fderiv_le (f := S)
    (fun y hy => (hdiff y hy).2.2.2) hfd (left_mem_Icc.2 fun i => (Y.lo_lt_hi δ i).le) hx).trans ?_
  have hlen : ‖x - Y.lo δ‖ ≤ ‖Y.hi δ - Y.lo δ‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => le_trans ?_
      (norm_le_pi_norm (Y.hi δ - Y.lo δ) i)
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hx.1 i)),
      abs_of_nonneg (sub_nonneg.2 (Y.lo_lt_hi δ i).le)]
    linarith [hx.2 i]
  calc 3 * ((3 * B₁ + 1) * σ) * ‖x - Y.lo δ‖
      ≤ 3 * ((3 * B₁ + 1) * σ) * ‖Y.hi δ - Y.lo δ‖ :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = _ := by ring

/-- **Frames of a flat bundle from nearly flat frames.**  Frames that change on the boxes nearly
by the constants of a cocycle show that the cocycle presents the bundle. -/
theorem exists_presents :
    ∃ η > 0, ∀ (c : ι → ι → (Fib →L[ℝ] Fib)) (k : ι → Coord → (Fib →L[ℝ] Fib)),
      Y.IsConstCocycle c → (∀ γ, ContDiff ℝ ∞ (k γ)) →
      (∀ γ, ∀ x ∈ Set.Icc (Y.lo' γ) (Y.hi' γ), IsRot (k γ x)) →
      (∀ γ δ, Y.Meets γ δ → ∀ x ∈ Set.Icc (Y.lo δ) (Y.hi δ),
        ‖Y.g γ δ (Y.τ δ γ x) ∘L k δ x - k γ (Y.τ δ γ x) ∘L c γ δ‖ ≤ η) →
      ∃ h, Y.Presents c h := by
  obtain ⟨η₀, hη₀, r, hr⟩ := exists_rot_projection
  refine ⟨η₀ / 2, by positivity, fun c k hc hk hkr hclose => ?_⟩
  let avg : ι → Coord → (Fib →L[ℝ] Fib) := fun γ x =>
    ∑ ε, Y.φ γ ε x • (Y.g γ ε x * k ε (Y.τ γ ε x) * c ε γ)
  -- nearness to the frames
  have hnear : ∀ γ, ∀ x ∈ Y.innerBox γ, ‖avg γ x - k γ x‖ < η₀ := by
    intro γ x hx
    have hxQ := Y.innerBox_subset_Q γ hx
    have hle : ‖avg γ x - k γ x‖ ≤ η₀ / 2 := by
      calc ‖avg γ x - k γ x‖
          = ‖∑ ε, Y.φ γ ε x • (Y.g γ ε x * k ε (Y.τ γ ε x) * c ε γ - k γ x)‖ := by
            simp only [avg, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Y.φ_sum γ x hxQ,
              one_smul]
        _ ≤ ∑ ε, Y.φ γ ε x * (η₀ / 2) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ε _ => ?_)
            rw [norm_smul, Real.norm_of_nonneg (Y.φ_nonneg γ ε x)]
            by_cases hφ : Y.φ γ ε x = 0
            · simp [hφ]
            refine mul_le_mul_of_nonneg_left ?_ (Y.φ_nonneg γ ε x)
            obtain ⟨hO, hε⟩ := Y.of_φ_ne_zero hxQ hφ
            have hγε : Y.Meets γ ε := ⟨x, hx, hO, hε⟩
            have hone : c γ ε * c ε γ = 1 :=
              ((hc.trans γ ε γ ⟨x, hx, ⟨hO, hε⟩, by
                rw [Y.O_self, Y.τ_self γ x hxQ]; exact ⟨hxQ, hx⟩⟩).symm.trans (hc.self Y hx) : _)
            have e : Y.g γ ε x * k ε (Y.τ γ ε x) * c ε γ - k γ x =
                (Y.g γ ε x * k ε (Y.τ γ ε x) - k γ x * c γ ε) * c ε γ := by
              rw [sub_mul, mul_assoc (k γ x), hone, mul_one]
            have hb := hclose γ ε hγε (Y.τ γ ε x) (Y.mem_Icc_of_mem_innerBox hε)
            rw [Y.τ_left_inv hO] at hb
            rw [e, (hc.isRot ε γ (Meets.symm Y hγε)).mul_norm]
            exact hb
        _ = η₀ / 2 := by rw [← Finset.sum_mul, Y.φ_sum γ x hxQ, one_mul]
    linarith
  -- smoothness of the average
  have havg : ∀ γ, ContDiffOn ℝ ∞ (avg γ) (Y.innerBox γ) := by
    intro γ
    refine ContDiffOn.sum fun ε _ => ?_
    have hU : IsOpen (Y.innerBox γ) := isOpen_openBox _ _
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hO : x ∈ Y.O γ ε
    · have hn := (Y.isOpen_O γ ε).mem_nhds hO
      exact ((Y.φ_smoothOn γ ε).contDiffAt ((Y.isOpen_Q γ).mem_nhds (Y.O_subset γ ε hO))).smul
        ((((Y.g_smooth γ ε).contDiffAt hn).mul ((hk ε).contDiffAt.comp x
          ((Y.τ_smooth γ ε).contDiffAt hn))).mul contDiffAt_const)
    refine (contDiffAt_const (c := (0 : Fib →L[ℝ] Fib))).congr_of_eventuallyEq ?_
    by_cases hm : Y.Meets γ ε
    · -- the image of the box `ε` is closed and holds the support
      have hcl : IsClosed (Y.τ ε γ '' Set.Icc (Y.lo ε) (Y.hi ε)) :=
        (isCompact_Icc.image_of_continuousOn
          ((Y.τ_smooth ε γ).continuousOn.mono fun z hz => (Y.mapsTo_outer hm hz).1)).isClosed
      have hnot : x ∉ Y.τ ε γ '' Set.Icc (Y.lo ε) (Y.hi ε) := by
        rintro ⟨z, hz, rfl⟩
        exact hO (Y.τ_mem ε γ (Y.mapsTo_outer hm hz).1)
      filter_upwards [(hU.inter hcl.isOpen_compl).mem_nhds ⟨hx, hnot⟩] with z hz
      have hzero : Y.φ γ ε z = 0 := by_contra fun hφ => hz.2
        ⟨_, Y.mem_Icc_of_mem_innerBox (Y.of_φ_ne_zero (Y.innerBox_subset_Q γ hz.1) hφ).2,
          Y.τ_left_inv (Y.of_φ_ne_zero (Y.innerBox_subset_Q γ hz.1) hφ).1⟩
      ext1 v
      simp [hzero]
    · filter_upwards [hU.mem_nhds hx] with z hz
      have hzero : Y.φ γ ε z = 0 := by_contra fun hφ =>
        hm ⟨z, hz, Y.of_φ_ne_zero (Y.innerBox_subset_Q γ hz) hφ⟩
      ext1 v
      simp [hzero]
  have hproj : ∀ γ, ∀ x ∈ Y.innerBox γ, IsRot (r (avg γ x)) ∧ ContDiffAt ℝ ∞ r (avg γ x) ∧
      ∀ R₁ R₂, IsRot R₁ → IsRot R₂ → r (R₁ * avg γ x * R₂) = R₁ * r (avg γ x) * R₂ :=
    fun γ x hx => hr (k γ x) _
      (hkr γ x (Y.Icc_subset_Icc_outer γ (Y.mem_Icc_of_mem_innerBox hx))) (hnear γ x hx)
  refine ⟨fun γ x => r (avg γ x), fun γ x hx => ((hproj γ x hx).2.1.comp x
    ((havg γ).contDiffAt ((isOpen_openBox _ _).mem_nhds hx))).contDiffWithinAt,
    fun γ x hx => (hproj γ x hx).1, fun γ δ x hx hxO hxδ => ?_⟩
  have hxQ := Y.innerBox_subset_Q γ hx
  have hg := Y.g_isRot γ δ x hxO
  have hcr : IsRot (c γ δ) := hc.isRot γ δ ⟨x, hx, hxO, hxδ⟩
  have hchange : Y.g γ δ x * avg δ (Y.τ γ δ x) = avg γ x * c γ δ := by
    simp only [avg, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [← Y.φ_trans γ δ ε x hxO]
    by_cases hφ : Y.φ γ ε x = 0
    · ext1 v
      simp [hφ]
    obtain ⟨hO, hε⟩ := Y.of_φ_ne_zero hxQ hφ
    obtain ⟨hδε, hτ⟩ := Y.τ_trans δ γ ε (Y.τ γ δ x) (Y.τ_mem γ δ hxO)
      (by rwa [Y.τ_left_inv hxO])
    rw [Y.τ_left_inv hxO] at hτ
    obtain ⟨hεδ, hτε⟩ := Y.τ_trans ε γ δ (Y.τ γ ε x) (Y.τ_mem γ ε hO)
      (by rwa [Y.τ_left_inv hO])
    rw [Y.τ_left_inv hO] at hτε
    have hcc : c ε γ * c γ δ = c ε δ := (hc.trans ε γ δ ⟨Y.τ γ ε x, hε,
      ⟨Y.τ_mem γ ε hO, by rwa [Y.τ_left_inv hO]⟩, hεδ, by rwa [hτε]⟩).symm
    rw [hτ, Y.g_trans γ δ ε x hxO hδε, ← hcc]
    ext1 v
    simp
  have e : avg δ (Y.τ γ δ x) = star (Y.g γ δ x) * avg γ x * c γ δ := by
    rw [mul_assoc, ← hchange, ← mul_assoc, hg.star_mul_self, one_mul]
  show Y.g γ δ x * r (avg δ (Y.τ γ δ x)) = r (avg γ x) * c γ δ
  rw [e, (hproj γ x hx).2.2 _ _ hg.star_isRot hcr, ← mul_assoc, ← mul_assoc, hg.self_mul_star,
    one_mul]

/-- **Compactness.**  A sequence of connections whose curvature tends to zero on the boxes has a
subsequence that tends, in frames on the boxes, to a flat structure on the bundle. -/
theorem exists_subseq_presents (a : ℕ → ι → Fin 3 → Coord → Fib) (ha : ∀ n, Y.IsConn (a n))
    (hF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γ i, ∀ x ∈ Set.Icc (Y.lo' γ) (Y.hi' γ),
      ‖curv (a n γ) i x‖ ≤ ε) :
    ∃ (φ : ℕ → ℕ) (c : ι → ι → (Fib →L[ℝ] Fib)), StrictMono φ ∧ Y.IsConstCocycle c ∧
      (∃ h, Y.Presents c h) ∧
      ∃ (k : ℕ → ι → Coord → (Fib →L[ℝ] Fib)) (a' : ℕ → ι → Fin 3 → Coord → Fib),
        (∀ n γ, ContDiff ℝ ∞ (k n γ)) ∧ (∀ n γ i, ContDiff ℝ ∞ (a' n γ i)) ∧
        (∀ n γ, ∀ x ∈ Set.Icc (Y.lo' γ) (Y.hi' γ), IsRot (k n γ x) ∧ ∀ i v,
          pd i (k n γ) x v + br (a (φ n) γ i x) (k n γ x v) = k n γ x (br (a' n γ i x) v)) ∧
        ∀ ε > 0, ∀ᶠ n in atTop,
          (∀ γ i, ∀ x ∈ Set.Icc (Y.lo' γ) (Y.hi' γ), ‖a' n γ i x‖ ≤ ε) ∧
          ∀ γ δ, Y.Meets γ δ → ∀ x ∈ Set.Icc (Y.lo δ) (Y.hi δ),
            ‖Y.g γ δ (Y.τ δ γ x) ∘L k n δ x - k n γ (Y.τ δ γ x) ∘L c γ δ‖ ≤ ε := by
  classical
  have hbox : ∀ γ i, Y.lo' γ i < Y.hi' γ i := fun γ i =>
    ((Y.lo'_lt γ i).trans (Y.lo_lt_hi γ i)).trans (Y.hi_lt γ i)
  choose C hC using fun γ => exists_axial_gauge (hbox γ)
  choose k₀ a₀ hk₀ ha₀ hka₀ hbound using fun n γ =>
    hC γ (Y.Q γ) (Y.isOpen_Q γ) (Y.outer_subset γ) (a n γ) ((ha n).smooth γ)
  -- the components in the frames tend to zero
  have hsmall : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ γ i, ∀ x ∈ Set.Icc (Y.lo' γ) (Y.hi' γ), ‖a₀ n γ i x‖ ≤ ε := by
    intro ε hε
    have hpos : 0 < 1 + ∑ γ, |C γ| := by positivity
    filter_upwards [hF _ (div_pos hε hpos)] with n hn γ i x hx
    refine (hbound n γ _ (fun j y hy => hn γ j y hy) i x hx).trans ?_
    calc C γ * (ε / (1 + ∑ γ, |C γ|)) ≤ (1 + ∑ γ, |C γ|) * (ε / (1 + ∑ γ, |C γ|)) := by
          refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity)
          have := Finset.single_le_sum (f := fun γ => |C γ|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ γ)
          linarith
      _ = ε := by field_simp
  -- the changes of frames, at one point and at all
  let S : ℕ → ι → ι → Coord → (Fib →L[ℝ] Fib) := fun n γ δ x =>
    star (k₀ n δ x) * (Y.g δ γ x * k₀ n γ (Y.τ δ γ x))
  have hSrot : ∀ n γ δ, Y.Meets γ δ → ∀ x ∈ Set.Icc (Y.lo δ) (Y.hi δ),
      IsRot (S n γ δ x) := fun n γ δ hm x hx =>
    (hka₀ n δ x (Y.Icc_subset_Icc_outer δ hx)).1.star_isRot.mul
      ((Y.g_isRot δ γ x (Y.mapsTo_outer hm hx).1).mul
        (hka₀ n γ _ (Y.mapsTo_outer hm hx).2).1)
  let T : ℕ → ι → ι → (Fib →L[ℝ] Fib) := fun n γ δ =>
    if Y.Meets γ δ then star (S n γ δ (Y.lo δ)) else 1
  have hlo : ∀ δ, Y.lo δ ∈ Set.Icc (Y.lo δ) (Y.hi δ) := fun δ =>
    left_mem_Icc.2 fun i => (Y.lo_lt_hi δ i).le
  have hTrot : ∀ n γ δ, IsRot (T n γ δ) := fun n γ δ => by
    by_cases hm : Y.Meets γ δ
    · simp only [T, if_pos hm]
      exact (hSrot n γ δ hm _ (hlo δ)).star_isRot
    · simp only [T, if_neg hm]
      exact IsRot.id
  obtain ⟨c, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded
    (isBounded_closedBall (x := (0 : ι → ι → (Fib →L[ℝ] Fib))) (r := 1)) (x := T) fun n => by
      rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun γ =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun δ => (hTrot n γ δ).norm_le_one
  have hlim' : ∀ γ δ, Tendsto (fun n => T (φ n) γ δ) atTop (𝓝 (c γ δ)) := fun γ δ =>
    ((continuous_apply δ).tendsto _).comp (((continuous_apply γ).tendsto c).comp hlim)
  have hcrot : ∀ γ δ, IsRot (c γ δ) := fun γ δ =>
    isClosed_setOf_isRot.mem_of_tendsto (hlim' γ δ) (Eventually.of_forall fun n => hTrot _ γ δ)
  have hclose : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γ δ, Y.Meets γ δ →
      ∀ x ∈ Set.Icc (Y.lo δ) (Y.hi δ),
        ‖Y.g γ δ (Y.τ δ γ x) ∘L k₀ (φ n) δ x - k₀ (φ n) γ (Y.τ δ γ x) ∘L c γ δ‖ ≤ ε := by
    intro ε hε
    refine eventually_all.2 fun γ => eventually_all.2 fun δ => ?_
    by_cases hm : Y.Meets γ δ
    swap
    · exact Eventually.of_forall fun n h => absurd h hm
    obtain ⟨B, hB⟩ := Y.exists_transition_lipschitz hm
    have hB0 : 0 < |B| + 1 := by positivity
    have h1 : ∀ᶠ n in atTop, ‖T (φ n) γ δ - c γ δ‖ ≤ ε / 2 := by
      filter_upwards [Metric.tendsto_nhds.1 (hlim' γ δ) (ε / 2) (half_pos hε)] with n hn
      rw [dist_eq_norm] at hn
      exact hn.le
    filter_upwards [h1, hφ.tendsto_atTop.eventually (hsmall _ (div_pos (half_pos hε) hB0))]
      with n hn hs _ x hx
    obtain ⟨hxO, hxγ⟩ := Y.mapsTo_outer hm hx
    have hstar : ‖star (S (φ n) γ δ x) - star (S (φ n) γ δ (Y.lo δ))‖ ≤ ε / 2 := by
      refine (le_of_eq ((congrArg norm (map_sub (starL' ℝ : (Fib →L[ℝ] Fib) ≃L[ℝ] _)
        (S (φ n) γ δ x) (S (φ n) γ δ (Y.lo δ))).symm).trans (norm_star_eq _))).trans ?_
      refine (hB (a (φ n)) (k₀ (φ n)) (a₀ (φ n)) (ha _) (hk₀ _) (hka₀ _) _ hs x hx).trans ?_
      calc B * (ε / 2 / (|B| + 1)) ≤ (|B| + 1) * (ε / 2 / (|B| + 1)) :=
            mul_le_mul_of_nonneg_right ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
              (by positivity)
        _ = ε / 2 := by field_simp
    have e : Y.g γ δ (Y.τ δ γ x) * k₀ (φ n) δ x =
        k₀ (φ n) γ (Y.τ δ γ x) * star (S (φ n) γ δ x) := by
      simp only [S, star_mul, star_star]
      rw [Y.star_g hxO, ← mul_assoc, ← mul_assoc, (hka₀ (φ n) γ _ hxγ).1.self_mul_star, one_mul]
    show ‖Y.g γ δ (Y.τ δ γ x) * k₀ (φ n) δ x - k₀ (φ n) γ (Y.τ δ γ x) * c γ δ‖ ≤ ε
    rw [e, ← mul_sub, (hka₀ (φ n) γ _ hxγ).1.norm_mul]
    simp only [T, if_pos hm] at hn
    have := norm_sub_le_norm_sub_add_norm_sub (star (S (φ n) γ δ x))
      (star (S (φ n) γ δ (Y.lo δ))) (c γ δ)
    linarith
  have hcoc : Y.IsConstCocycle c := by
    refine ⟨fun γ δ _ => hcrot γ δ, fun γ δ ε htri => ?_⟩
    obtain ⟨x, hx, ⟨hxO, hxδ⟩, hxO', hxε⟩ := htri
    obtain ⟨hδε, hτ⟩ := Y.τ_trans δ γ ε (Y.τ γ δ x) (Y.τ_mem γ δ hxO)
      (by rwa [Y.τ_left_inv hxO])
    rw [Y.τ_left_inv hxO] at hτ
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun η hη => ?_))
    obtain ⟨n, hn⟩ := (hclose (η / 3) (by linarith)).exists
    have h1 := hn γ ε ⟨x, hx, hxO', hxε⟩ (Y.τ γ ε x) (Y.mem_Icc_of_mem_innerBox hxε)
    have h2 := hn γ δ ⟨x, hx, hxO, hxδ⟩ (Y.τ γ δ x) (Y.mem_Icc_of_mem_innerBox hxδ)
    have h3 := hn δ ε ⟨Y.τ γ δ x, hxδ, hδε, by rwa [hτ]⟩ (Y.τ γ ε x)
      (Y.mem_Icc_of_mem_innerBox hxε)
    rw [Y.τ_left_inv hxO'] at h1
    rw [Y.τ_left_inv hxO] at h2
    rw [← hτ, Y.τ_left_inv hδε, hτ] at h3
    set y := Y.τ γ δ x
    set z := Y.τ γ ε x
    set K := k₀ (φ n)
    have hK : IsRot (K γ x) :=
      (hka₀ _ γ x (Y.Icc_subset_Icc_outer γ (Y.mem_Icc_of_mem_innerBox hx))).1
    rw [← hK.norm_mul, show K γ x * (c γ ε - c γ δ ∘L c δ ε) =
      -(Y.g γ ε x * K ε z - K γ x * c γ ε) +
        Y.g γ δ x * (Y.g δ ε y * K ε z - K δ y * c δ ε) +
        (Y.g γ δ x * K δ y - K γ x * c γ δ) * c δ ε by
      rw [Y.g_trans γ δ ε x hxO hδε]
      simp only [← mul_def, mul_sub, sub_mul, mul_assoc]
      abel]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_neg, (Y.g_isRot γ δ x hxO).norm_mul, (hcrot δ ε).mul_norm]
    simp only [← mul_def] at h1 h2 h3
    linarith
  obtain ⟨η, hη, hpres⟩ := Y.exists_presents
  obtain ⟨n, hn⟩ := (hclose η hη).exists
  refine ⟨φ, c, hφ, hcoc,
    hpres c (k₀ (φ n)) hcoc (hk₀ _) (fun γ x hx => (hka₀ _ γ x hx).1) hn,
    fun n => k₀ (φ n), fun n => a₀ (φ n), fun n => hk₀ _, fun n => ha₀ _, fun n => hka₀ _,
    fun ε hε => (hφ.tendsto_atTop.eventually (hsmall ε hε)).and (hclose ε hε)⟩

end Gauge.CylinderDecay.Model

end
