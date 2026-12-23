/-
Structures over half annuli about points of the edges, carried along by a flow.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.BigonTime
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CarriedFamily

/-!
# Families of structures with necks

Over the product of the corner `1` with the bigon, the structures on the fibres of a suspension are
a function of the point of the strip.  In a half annulus about the point `0` or `1` of the edges,
they may be those of the strips between a subset and its image under a flow: at the angle `s` about
this point the member `s` of a path, carried along by the flow for a time that grows with the angle.
So the half annulus is a long strip, a neck.

## Main definitions

* `SeidelSmith.neckCutoff`, `SeidelSmith.neckPush`, `SeidelSmith.neckAngle`: the functions of a
  neck.
* `SeidelSmith.bigonFamily F χ K κ f g`: a family over the bigon, carried along by a flow.
* `SeidelSmith.edgeCoordinate b`: the coordinate about one of the two points.
* `SeidelSmith.NeckData`: the flow and the structures of a neck.
* `SeidelSmith.NeckData.fibres`: the structures over the half annulus.
* `SeidelSmith.neckedFamily J N a r`: the family `J` with necks at both points.

## Main results

* `SeidelSmith.neckedFamily_of_le`, `SeidelSmith.neckedFamily_of_mem`: the values of the family with
  necks.
* `SeidelSmith.isTamedFamily_neckedFamily`: it is tamed.
-/

open Set EmbeddedKahler HeegaardFloer HeegaardFloer.PathCoefficients Function FloerAnalysis Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-! ### The functions of a neck -/

/-- The function of the radius that is one between `a` and `r / 2` and zero up to `a / 2` and from
`r` on. -/
def neckCutoff (a r x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x / a - 1) * Real.smoothTransition (2 - 2 * x / r)

variable {a r x : ℝ} {β : ℂ}

theorem neckCutoff_mem : neckCutoff a r x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem neckCutoff_eq_one (ha : 0 < a) (hr : 0 < r) (h : a ≤ x) (h' : x ≤ r / 2) :
    neckCutoff a r x = 1 := by
  rw [neckCutoff, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · linarith [(div_le_one hr).2 (by linarith : 2 * x ≤ r)]
  · linarith [(le_div_iff₀ ha).2 (by linarith : 2 * a ≤ 2 * x)]

theorem neckCutoff_of_le (ha : 0 < a) (h : x ≤ a / 2) : neckCutoff a r x = 0 := by
  rw [neckCutoff, Real.smoothTransition.zero_of_nonpos, zero_mul]
  linarith [(div_le_one ha).2 (by linarith : 2 * x ≤ a)]

theorem neckCutoff_of_ge (hr : 0 < r) (h : r ≤ x) : neckCutoff a r x = 0 := by
  rw [neckCutoff, Real.smoothTransition.zero_of_nonpos (x := 2 - 2 * x / r), mul_zero]
  linarith [(le_div_iff₀ hr).2 (by linarith : 2 * r ≤ 2 * x)]

/-- A function that is smooth off the centre of a neck, cut off there. -/
theorem contDiffOn_neckCutoff_mul {S : Set ℂ} {g : ℂ → ℝ} (ha : 0 < a)
    (hg : ContDiffOn ℝ ∞ g (S \ {0})) :
    ContDiffOn ℝ ∞ (fun β => neckCutoff a r ‖β‖ * g β) S := fun β hβ => by
  by_cases h0 : β = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).contDiffWithinAt.congr_of_eventuallyEq
      (mem_nhdsWithin_of_mem_nhds ?_) ?_
    · filter_upwards [(continuous_norm.tendsto β).eventually_lt_const
        (by rw [h0, norm_zero]; exact half_pos ha : ‖β‖ < a / 2)] with z hz
      rw [neckCutoff_of_le ha hz.le, zero_mul]
    · rw [neckCutoff_of_le ha (by rw [h0, norm_zero]; exact (half_pos ha).le), zero_mul]
  · have h1 : ContDiffAt ℝ ∞ (fun β : ℂ => neckCutoff a r ‖β‖) β :=
      (Real.smoothTransition.contDiffAt.comp β
        (((contDiffAt_const.mul (contDiffAt_norm ℝ h0)).div_const a).sub contDiffAt_const)).mul
      (Real.smoothTransition.contDiffAt.comp β
        (contDiffAt_const.sub ((contDiffAt_const.mul (contDiffAt_norm ℝ h0)).div_const r)))
    exact h1.contDiffWithinAt.mul ((hg β ⟨hβ, h0⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (isOpen_compl_singleton.mem_nhds h0))))

/-- The part of the push that has been made at a point of a neck: it is made on the last third of
the half circles about the centre. -/
def neckPush (a r : ℝ) (β : ℂ) : ℝ :=
  neckCutoff a r ‖β‖ * Real.smoothTransition (4 * (β.im / ‖β‖) - 2)

theorem contDiff_neckPush (ha : 0 < a) : ContDiff ℝ ∞ (neckPush a r) := by
  refine contDiffOn_univ.1 (contDiffOn_neckCutoff_mul ha fun β hβ => ?_)
  exact (Real.smoothTransition.contDiffAt.comp β ((contDiffAt_const.mul
    (Complex.imCLM.contDiff.contDiffAt.div (contDiffAt_norm ℝ hβ.2) (norm_ne_zero_iff.2 hβ.2))).sub
      contDiffAt_const)).contDiffWithinAt

/-- The angle about the centre of a neck, between `-1 / 2` and `1 / 2`, cut off. -/
def neckAngle (a r : ℝ) (β : ℂ) : ℝ := neckCutoff (a / 2) (2 * r) ‖β‖ * (β.arg / Real.pi)

theorem contDiffOn_neckAngle (ha : 0 < a) : ContDiffOn ℝ ∞ (neckAngle a r) {β | 0 ≤ β.re} := by
  refine contDiffOn_neckCutoff_mul (half_pos ha) fun β hβ => ?_
  have h1 : β ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (by
    by_contra! h
    exact hβ.2 (Complex.ext (le_antisymm h.1 hβ.1) h.2))
  have h2 : ContDiffAt ℝ ∞ (fun β : ℂ => (Complex.log β).im) β :=
    Complex.imCLM.contDiff.contDiffAt.comp β ((Complex.contDiffAt_log h1).restrict_scalars ℝ)
  simp only [Complex.log_im] at h2
  exact (h2.div_const _).contDiffWithinAt

theorem abs_neckAngle_le (hβ : 0 ≤ β.re) : |neckAngle a r β| ≤ 1 / 2 := by
  rw [neckAngle, abs_mul, abs_of_nonneg neckCutoff_mem.1, abs_div, abs_of_pos Real.pi_pos]
  refine (mul_le_of_le_one_left (by positivity) neckCutoff_mem.2).trans ?_
  rw [div_le_iff₀ Real.pi_pos]
  linarith [Complex.abs_arg_le_pi_div_two_iff.2 hβ]

/-! ### Families over the bigon -/

/-- The function `k` of the strip is smooth, and zero except at short times. -/
structure IsShortFunction (k : ℂ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ k {z | z.re ∈ Icc (0 : ℝ) 1}
  eq_zero : ∀ z, z.re ∈ Icc (0 : ℝ) 1 → 1 / 4 ≤ |z.im| → k z = 0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E} {C : Set M}
  {F : ℝ → M → M} {χ : M → ℝ} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {κ f g : ℂ → ℝ}

/-- The family `K`, at the point `β` of the bigon with the parameters `f β` and `1 / 2 + g β`, and
carried along by the flow `F` for the time `κ β`, which is cut off by the function `χ`. -/
def bigonFamily (F : ℝ → M → M) (χ : M → ℝ) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)
    (κ f g : ℂ → ℝ) : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M :=
  carriedFamily F (fun q => bendFunction κ q.1 * χ q.2) fun t s =>
    K (bendFunction f (t, s)) (1 / 2 + bendFunction g (t, s))

/-- Where the time is zero nothing is carried. -/
theorem IsSymplecticFlow.bigonFamily_of_eq_zero (hF : IsSymplecticFlow (d := d) ι F) {t s : ℝ}
    (hκ : bendFunction κ (t, s) = 0) (x : M) : bigonFamily F χ K κ f g t s x =
      K (bendFunction f (t, s)) (1 / 2 + bendFunction g (t, s)) x :=
  hF.carriedFamily_of_eq_zero (mul_eq_zero_of_left hκ _)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The family is tamed. -/
theorem IsSymplecticFlow.isTamedFamily_bigonFamily (hF : IsSymplecticFlow (d := d) ι F)
    (hK : IsTamedFamily ι C K) (hκ : IsShortFunction κ) (hf : IsShortFunction f)
    (hg : IsShortFunction g) (hg' : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → |g z| ≤ 1 / 2)
    (hχ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχC : ∀ x ∉ C, χ x = 0) :
    IsTamedFamily ι C (bigonFamily F χ K κ f g) := by
  refine hF.isTamedFamily_carriedFamily (hK.reparam (f := bendFunction f)
    (g := fun q => 1 / 2 + bendFunction g q) (contDiffOn_bendFunction hf.1 hf.2)
    (contDiffOn_const.add (contDiffOn_bendFunction hg.1 hg.2)) fun q hq => ?_) ?_ fun q x hx => ?_
  · have h1 := abs_le.1 (show |bendFunction g q| ≤ 1 / 2 by
      rw [bendFunction]
      split_ifs
      · exact hg' _ (by simpa using hq.2)
      · norm_num)
    exact ⟨by linarith, by linarith⟩
  · have h2 := (contDiffOn_bendFunction hκ.1 hκ.2).contMDiffOn
    exact (h2.comp contMDiffOn_fst fun q hq => ⟨mem_univ _, hq.1.2⟩).mul
      (hχ.comp_contMDiffOn contMDiffOn_snd)
  · rw [hχC x hx, mul_zero]

/-! ### Necks at the edges -/

/-- The coordinate about the point `0` or, for `b`, about the point `1` of the edges of the strip,
with values in the right half plane. -/
def edgeCoordinate (b : Bool) (β : ℂ) : ℂ := if b then 1 - β else β

theorem re_edgeCoordinate_nonneg {b : Bool} {β : ℂ} (hβ : β.re ∈ Icc (0 : ℝ) 1) :
    0 ≤ (edgeCoordinate b β).re := by
  cases b
  · simpa [edgeCoordinate] using hβ.1
  · simpa [edgeCoordinate] using hβ.2

theorem abs_im_le_edgeCoordinate (b : Bool) (β : ℂ) : |β.im| ≤ ‖edgeCoordinate b β‖ := by
  refine le_of_eq_of_le ?_ (Complex.abs_im_le_norm _)
  cases b <;> simp [edgeCoordinate]

theorem contDiff_edgeCoordinate (b : Bool) : ContDiff ℝ ∞ (edgeCoordinate b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- Nothing is pushed off the half discs. -/
theorem neckPush_of_ge {b : Bool} (hr : 0 < r) (h : r ≤ ‖edgeCoordinate b β‖) :
    neckPush a r (edgeCoordinate b β) = 0 := by rw [neckPush, neckCutoff_of_ge hr h, zero_mul]

/-- So this happens at short times only. -/
theorem abs_im_le_of_neckPush_ne_zero {b : Bool} (hr : 0 < r)
    (h : neckPush a r (edgeCoordinate b β) ≠ 0) : |β.im| ≤ r :=
  (abs_im_le_edgeCoordinate b β).trans (not_le.1 fun h' => h (neckPush_of_ge hr h')).le

/-- Functions of the coordinate that vanish off the disc of radius `1 / 4`. -/
theorem isShortFunction_edgeCoordinate {k : ℂ → ℝ} (hk : ContDiffOn ℝ ∞ k {β | 0 ≤ β.re})
    (h0 : ∀ β, 1 / 4 ≤ ‖β‖ → k β = 0) (b : Bool) :
    IsShortFunction fun β => k (edgeCoordinate b β) where
  contDiffOn := hk.comp (contDiff_edgeCoordinate b).contDiffOn fun _ => re_edgeCoordinate_nonneg
  eq_zero β _ h := h0 _ (h.trans (abs_im_le_edgeCoordinate b β))

/-- Over the bigon the time of the strip is that of the point, while the motion is under way. -/
theorem stripTime_bend {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    (h : bend (rightCorner, stripForm planeBigon q) ∈ Ioo (0 : ℝ) 1) :
    stripTime (bend (rightCorner, stripForm planeBigon q)) = q.2 := by
  rw [bend_planeBigon hq] at h ⊢
  refine stripTime_smoothTransition (abs_lt.2 ⟨?_, ?_⟩)
  · by_contra! h'
    exact h.2.ne (Real.smoothTransition.one_of_one_le (by linarith))
  · by_contra! h'
    exact h.1.ne' (Real.smoothTransition.zero_of_nonpos (by linarith))

/-- Over the bigon the motion is under way at short times. -/
theorem bend_planeBigon_mem {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) (h : |q.2| ≤ 1 / 3) :
    bend (rightCorner, stripForm planeBigon q) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_tanh_lt_half h)
  rw [bend_planeBigon hq]
  exact ⟨Real.smoothTransition.pos_of_pos (by linarith),
    Real.smoothTransition.lt_one_of_lt_one (by linarith)⟩

/-- At short times of the strip the motion is halfway. -/
theorem mem_Icc_of_abs_stripTime_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : |stripTime t| ≤ 1 / 16) :
    t ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have h1 : |Real.tanh (Real.pi / 2 * stripTime t)| < 1 / 8 := by
    refine abs_tanh_lt ?_
    have h2 : 2 * |Real.pi / 2 * stripTime t| ≤ 1 / 5 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith [Real.pi_lt_d2, Real.pi_pos, abs_nonneg (stripTime t)]
    nlinarith [Real.exp_le_exp.2 h2, Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num)]
  have h5 {u v : ℝ} (hu : u ∈ Icc (3 / 8 : ℝ) (5 / 8)) (hv : v ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
      expNegInvGlue u ≤ 3 * expNegInvGlue v := by
    have hu0 : 0 < u := by linarith [hu.1]
    have hv0 : 0 < v := by linarith [hv.1]
    have h6 : Real.exp (16 / 15) ≤ 3 := by
      rw [show (16 / 15 : ℝ) = 1 + 1 / 15 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 15),
        Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 15) (by norm_num)]
    have h8 : v⁻¹ - u⁻¹ ≤ 16 / 15 := by
      have h9 := inv_anti₀ (by norm_num) hv.1
      have h10 := inv_anti₀ hu0 hu.2
      norm_num at h9 h10
      linarith
    simp only [expNegInvGlue, hu0.not_ge, hv0.not_ge, if_false]
    rw [← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub]
    exact (Real.exp_le_exp.2 (by linarith)).trans h6
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  set x := 1 / 2 - Real.tanh (Real.pi / 2 * stripTime t) with hx
  have hx1 : x ∈ Icc (3 / 8 : ℝ) (5 / 8) := ⟨by linarith, by linarith⟩
  have hx2 : 1 - x ∈ Icc (3 / 8 : ℝ) (5 / 8) := ⟨by linarith, by linarith⟩
  have h6 := smoothTransition_stripTime ht
  have h7 := Real.smoothTransition.pos_denom x
  rw [← hx, Real.smoothTransition, div_eq_iff h7.ne'] at h6
  exact ⟨by nlinarith [h5 hx2 hx1], by nlinarith [h5 hx1 hx2]⟩

/-- This holds for the times of the motion over the bigon. -/
theorem mem_Icc_of_abs_le {t : ℝ} (h : |t| ≤ 1 / 16) :
    Real.smoothTransition (1 / 2 - Real.tanh (Real.pi / 2 * t)) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have h1 := abs_tanh_lt_half (h.trans (by norm_num))
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  exact mem_Icc_of_abs_stripTime_le ⟨Real.smoothTransition.pos_of_pos (by linarith),
    Real.smoothTransition.lt_one_of_lt_one (by linarith)⟩ (by rwa [stripTime_smoothTransition h1])

variable (d M) in
/-- The data of a neck. -/
structure NeckData where
  /-- The flow that carries the structures along. -/
  flow : ℝ → M → M
  /-- The function that cuts the times of the flow off. -/
  cutoff : M → ℝ
  /-- The velocity of the fibres over the neck. -/
  velocity : M → Fin d → ℂ
  /-- The structures, from the complex one to those of the neck. -/
  family : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M
  /-- The time for which the flow pushes. -/
  push : ℝ

namespace NeckData

variable {b : Bool} {N : NeckData d M} {s t : ℝ}

/-- The time of the flow at the point `β` of the strip. -/
def time (N : NeckData d M) (a r : ℝ) (b : Bool) (β : ℂ) : ℝ :=
  N.push * neckPush a r (edgeCoordinate b β) ^ 2

/-- The structures over the half annulus about the point `0` or, for `b`, the point `1` of the
edges: those of the family, carried along by the flow. -/
def fibres (N : NeckData d M) (a r : ℝ) (b : Bool) : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M :=
  bigonFamily N.flow N.cutoff N.family (N.time a r b)
    (fun β => neckCutoff a r ‖edgeCoordinate b β‖) fun β => neckAngle a r (edgeCoordinate b β)

/-- The data are smooth, tamed by the Kähler form, and trivial off `C`. -/
structure IsTamed (ι : M → E) (C : Set M) (N : NeckData d M) : Prop where
  isSymplecticFlow : IsSymplecticFlow (d := d) ι N.flow
  contMDiff_cutoff : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ N.cutoff
  cutoff_eq_zero : ∀ x ∉ C, N.cutoff x = 0
  contMDiff_velocity : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
    fun x => (⟨x, N.velocity x⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M)
  velocity_eq_zero : ∀ x ∉ C, N.velocity x = 0
  isTamedFamily : IsTamedFamily ι C N.family
  family_zero : N.family 0 = complexStructurePath (d := d) M

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
theorem isShortFunction_time (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ 1 / 16) :
    IsShortFunction (N.time a r b) :=
  isShortFunction_edgeCoordinate (k := fun β => N.push * neckPush a r β ^ 2)
    (contDiff_const.mul ((contDiff_neckPush ha).pow 2)).contDiffOn (fun β hβ => by
      rw [neckPush, neckCutoff_of_ge hr (by linarith), zero_mul, zero_pow two_ne_zero, mul_zero]) b

theorem isShortFunction_cutoff (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ 1 / 16) :
    IsShortFunction fun β => neckCutoff a r ‖edgeCoordinate b β‖ :=
  isShortFunction_edgeCoordinate (k := fun β => neckCutoff a r ‖β‖)
    ((contDiffOn_neckCutoff_mul (g := fun _ => 1) ha contDiffOn_const).congr fun _ _ =>
      (mul_one _).symm) (fun β hβ => neckCutoff_of_ge hr (by linarith)) b

theorem isShortFunction_angle (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ 1 / 16) :
    IsShortFunction fun β => neckAngle a r (edgeCoordinate b β) :=
  isShortFunction_edgeCoordinate (k := neckAngle a r) (contDiffOn_neckAngle ha) (fun β hβ => by
    rw [neckAngle, neckCutoff_of_ge (by linarith) (by linarith), zero_mul]) b

/-- The structures over the half annulus are tamed. -/
theorem IsTamed.isTamedFamily_fibres (hN : N.IsTamed ι C) (ha : 0 < a) (hr : 0 < r)
    (hr' : r ≤ 1 / 16) (b : Bool) : IsTamedFamily ι C (N.fibres a r b) :=
  hN.isSymplecticFlow.isTamedFamily_bigonFamily hN.isTamedFamily (isShortFunction_time ha hr hr')
    (isShortFunction_cutoff ha hr hr') (isShortFunction_angle ha hr hr')
    (fun _ hβ => abs_neckAngle_le (re_edgeCoordinate_nonneg hβ)) hN.contMDiff_cutoff
    hN.cutoff_eq_zero

/-- Off the half disc of radius `r` the structures are complex. -/
theorem IsTamed.fibres_eq (hN : N.IsTamed ι C) (hr : 0 < r)
    (h : t ∈ Ioo (0 : ℝ) 1 → r ≤ ‖edgeCoordinate b (s + stripTime t * Complex.I)‖) (x : M) :
    N.fibres a r b t s x = complexStructurePath (d := d) M s x := by
  have h1 : bendFunction (fun β => neckCutoff a r ‖edgeCoordinate b β‖) (t, s) = 0 := by
    rw [bendFunction]
    split_ifs with ht
    · exact neckCutoff_of_ge hr (h ht)
    · rfl
  refine (hN.isSymplecticFlow.bigonFamily_of_eq_zero ?_ x).trans ?_
  · rw [bendFunction]
    split_ifs with ht
    · rw [time, neckPush_of_ge hr (h ht), zero_pow two_ne_zero, mul_zero]
    · rfl
  · rw [h1, hN.family_zero]
    rfl

end NeckData

/-- The family `J` with necks at the points `0` and `1` of the edges. -/
def neckedFamily (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (N : Bool → NeckData d M) (a r : ℝ) :
    ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M :=
  insertFamily (insertFamily J ((N false).fibres a r false)) ((N true).fibres a r true)

variable {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {N : Bool → NeckData d M} {s t : ℝ}

/-- A point is near one of the two points only. -/
theorem le_norm_edgeCoordinate_not {b : Bool} (hr : r ≤ 1 / 2) (h : ‖edgeCoordinate b β‖ ≤ r) :
    r ≤ ‖edgeCoordinate (!b) β‖ := by
  have h1 : edgeCoordinate b β + edgeCoordinate (!b) β = 1 := by cases b <;> simp [edgeCoordinate]
  have h2 := norm_add_le (edgeCoordinate b β) (edgeCoordinate (!b) β)
  rw [h1, norm_one] at h2
  linarith

/-- Near the two points the motion is halfway. -/
theorem mem_Icc_of_norm_edgeCoordinate_le {b : Bool} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : ‖edgeCoordinate b (s + stripTime t * Complex.I)‖ ≤ 1 / 16) :
    t ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
  mem_Icc_of_abs_stripTime_le ht
    ((by simp : |stripTime t| = |(s + stripTime t * Complex.I : ℂ).im|).le.trans
      ((abs_im_le_edgeCoordinate b _).trans h))

variable (hN : ∀ b, (N b).IsTamed ι C) (hr : 0 < r)

include hN hr in
/-- Off the half discs nothing changes. -/
theorem neckedFamily_of_le
    (h : ∀ b, t ∈ Ioo (0 : ℝ) 1 → r ≤ ‖edgeCoordinate b (s + stripTime t * Complex.I)‖) (x : M) :
    neckedFamily J N a r t s x = J t s x :=
  (insertFamily_of_right ((hN true).fibres_eq hr (h true) x)).trans
    (insertFamily_of_right ((hN false).fibres_eq hr (h false) x))

variable (hr' : r ≤ 1 / 16)

include hN hr hr' in
/-- The family with necks is the old one except halfway. -/
theorem neckedFamily_of_notMem (ht : t ∉ Icc (1 / 4 : ℝ) (3 / 4)) (x : M) :
    neckedFamily J N a r t s x = J t s x :=
  neckedFamily_of_le hN hr (fun _ ht' => le_of_not_gt fun h =>
    ht (mem_Icc_of_norm_edgeCoordinate_le ht' (h.le.trans hr'))) x

variable (hJ : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), J t = complexStructurePath (d := d) M)

include hN hr hr' hJ

/-- **The structures over the half discs.** -/
theorem neckedFamily_of_mem {b : Bool} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : ‖edgeCoordinate b (s + stripTime t * Complex.I)‖ ≤ 1 / 16) (x : M) :
    neckedFamily J N a r t s x = (N b).fibres a r b t s x := by
  have h1 : J t s x = complexStructurePath (d := d) M s x := by
    rw [hJ t (mem_Icc_of_norm_edgeCoordinate_le ht h)]
  have h2 := (hN !b).fibres_eq (a := a) (b := !b) hr (t := t) (s := s)
    (fun _ => hr'.trans (le_norm_edgeCoordinate_not (by norm_num) h)) x
  cases b
  · exact (insertFamily_of_right h2).trans (insertFamily_of_left h1)
  · exact insertFamily_of_left ((insertFamily_of_right h2).trans h1)

/-- **The family with necks is tamed.** -/
theorem isTamedFamily_neckedFamily (hι : IsKahlerEmbedding (d := d) ι) (hJC : IsTamedFamily ι C J)
    (ha : 0 < a) : IsTamedFamily ι C (neckedFamily J N a r) := by
  have h1 (b : Bool) (t s : ℝ) (x : M) : (J t s x = complexStructurePath (d := d) M s x ∧
      (N !b).fibres a r (!b) t s x = complexStructurePath (d := d) M s x) ∨
        (N b).fibres a r b t s x = complexStructurePath (d := d) M s x := by
    by_cases h : t ∈ Ioo (0 : ℝ) 1 ∧ ‖edgeCoordinate b (s + stripTime t * Complex.I)‖ ≤ r
    · exact Or.inl ⟨by rw [hJ t (mem_Icc_of_norm_edgeCoordinate_le h.1 (h.2.trans hr'))],
        (hN !b).fibres_eq hr (fun _ => le_norm_edgeCoordinate_not (by linarith) h.2) x⟩
    · exact Or.inr ((hN b).fibres_eq hr (fun ht => (not_le.1 fun h' => h ⟨ht, h'⟩).le) x)
  have h2 (b : Bool) := (hN b).isTamedFamily_fibres ha hr hr' b
  exact (hJC.insert hι (h2 false) fun t s _ x => (h1 false t s x).imp_left And.left).insert hι
    (h2 true) fun t s _ x => (h1 true t s x).imp_left fun h => (insertFamily_of_right h.2).trans h.1

end SeidelSmith
