/-
Sign cocycles off a flat set of codimension two, near one of its points.
-/
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.FundamentalGroup.PlaneSign
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.SimplyConnectedFour.Position.PlaneRemoval

/-!
# Sign cocycles near a flat set

Let `ψ` be an open embedding of `ℂ × E` in a space, and `C` a set that is the locus `z = 0` in
it.  The loops of the range off `C` are, up to conjugation, the powers of one circle round `C`.
So there is a cocycle with values `±1` on the range off `C` that takes the value `-1` on loops
arbitrarily near every point of `C`, and two cocycles which take the value `-1` near some points
of `C` agree on all loops.

## Main definitions

* `FurtherNotions.SpinSurface.TwistsAt C Φ x`: the function `Φ` on paths has the value `-1` on loops
  off `C` arbitrarily near `x`.

## Main results

* `FurtherNotions.SpinSurface.exists_twisted_chart`
* `FurtherNotions.SpinSurface.eq_of_twistsAt_chart`
* `FurtherNotions.SpinSurface.TwistsAt.apply_circleLoop`
-/

open Set Topology unitInterval VanKampen

namespace FurtherNotions.SpinSurface

variable {X : Type*} [TopologicalSpace X]

/-- The function `Φ` on paths has the value `-1` on loops off `C` arbitrarily near `x`. -/
def TwistsAt (C : Set X) (Φ : ∀ a b : X, Path a b → ℤˣ) (x : X) : Prop :=
  ∀ N ∈ 𝓝 x, ∃ (a : X) (p : Path a a), (∀ t, p t ∈ N \ C) ∧ Φ _ _ p = -1

/-- Whether a function twists at `x` depends only on its values on the loops near `x`. -/
theorem TwistsAt.congr {C U : Set X} {Φ Ψ : ∀ a b : X, Path a b → ℤˣ} {x : X}
    (h : TwistsAt C Φ x) (hU : U ∈ 𝓝 x)
    (hΦ : ∀ {a : X} (p : Path a a), (∀ t, p t ∈ U \ C) → Ψ _ _ p = Φ _ _ p) :
    TwistsAt C Ψ x := fun N hN => by
  obtain ⟨a, p, hp, h1⟩ := h (N ∩ U) (Filter.inter_mem hN hU)
  exact ⟨a, p, fun t => ⟨(hp t).1.1, (hp t).2⟩, (hΦ p fun t => ⟨(hp t).1.2, (hp t).2⟩).trans h1⟩

section Push

variable {Y : Type*} [TopologicalSpace Y] {H : Type*} [Group H]

/-- An open embedding carries a cocycle to a cocycle on the image. -/
theorem exists_isCocycleOn_image {ψ : Y → X} (hψ : IsEmbedding ψ) {s : Set Y}
    {μ : ∀ a b : Y, Path a b → H} (hμ : IsCocycleOn s μ) :
    ∃ Φ : ∀ a b : X, Path a b → H, IsCocycleOn (ψ '' s) Φ ∧
      ∀ {a b : Y} (p : Path a b), (∀ t, p t ∈ s) → Φ _ _ (p.map hψ.continuous) = μ _ _ p := by
  classical
  let e : Y ≃ₜ range ψ := hψ.toHomeomorph
  have he : ∀ (y : Y) (hy : ψ y ∈ range ψ), e.symm ⟨ψ y, hy⟩ = y := fun y hy =>
    e.symm_apply_eq.2 rfl
  have hsr : ψ '' s ⊆ range ψ := image_subset_range _ _
  let pull : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ range ψ),
      Path (e.symm ⟨a, by simpa using hp 0⟩) (e.symm ⟨b, by simpa using hp 1⟩) :=
    fun p hp => (p.subtypeMk hp).map e.symm.continuous
  have hmem : ∀ {x : X} (hx : x ∈ ψ '' s), e.symm ⟨x, hsr hx⟩ ∈ s := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [he]
  let Φ : ∀ a b : X, Path a b → H := fun _ _ p =>
    if hp : ∀ t, p t ∈ range ψ then μ _ _ (pull p hp) else 1
  have hΦ : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ ψ '' s),
      Φ _ _ p = μ _ _ (pull p fun t => hsr (hp t)) := fun p hp => dif_pos fun t => hsr (hp t)
  refine ⟨Φ, ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩, fun p hp => ?_⟩
  · rw [hΦ _ (Path.trans_mem hp hq), hΦ p hp, hΦ q hq,
      ← hμ.1 _ _ (fun t => hmem (hp t)) fun t => hmem (hq t)]
    refine congr_of_forall_eq μ _ _ fun t => ?_
    change e.symm ⟨(p.trans q) t, _⟩ = ((pull p _).trans (pull q _)) t
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  · rw [hΦ p hp, hΦ q hq]
    refine hμ.2 _ _ (fun t => hmem (hp t)) (fun t => hmem (hq t)) ?_
    let g : C(↥(ψ '' s), ↥s) := ⟨fun x => ⟨e.symm ⟨x.1, hsr x.2⟩, hmem x.2⟩, by fun_prop⟩
    exact Path.Homotopic.of_forall_eq (p' := (p.subtypeMk hp).map g.continuous)
      (q' := (q.subtypeMk hq).map g.continuous) (fun t => rfl) (fun t => rfl) (hpq.map g)
  · rw [hΦ _ fun t => ⟨p t, hp t, rfl⟩]
    exact congr_of_forall_eq μ _ _ fun t => he (p t) _

end Push

section Model

variable {E : Type*} [NormedAddCommGroup E]

/-- The circle of radius `r` at the height `e`, round the locus `z = 0` of `ℂ × E`. -/
noncomputable def circleLoop (r : ℝ) (e : E) : Path ((r : ℂ), e) ((r : ℂ), e) where
  toFun t := (r * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I), e)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-- The points of the circle. -/
theorem circleLoop_apply (r : ℝ) (e : E) (t : I) :
    circleLoop r e t = (r * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I), e) := rfl

/-- The loops of `ℂ × E` off the locus `z = 0`: a cocycle with values `±1` takes on a loop a power
of its value on the unit circle, with an exponent that depends on the loop alone. -/
theorem exists_zpow_circleLoop [NormedSpace ℝ E] {b : ℂ × E} (p : Path b b)
    (hp : ∀ t, (p t).1 ≠ 0) : ∃ k : ℤ, ∀ Φ : ∀ a b : ℂ × E, Path a b → ℤˣ,
      IsCocycleOn {q : ℂ × E | q.1 ≠ 0} Φ → Φ _ _ p = Φ _ _ (circleLoop 1 (0 : E)) ^ k := by
  have hS : {q : ℂ × E | q.1 = 0 → q.2 ∉ (univ : Set E)} = {q : ℂ × E | q.1 ≠ 0} := by
    ext q; simp
  have h10 : (((1 : ℝ) : ℂ), (0 : E)) ∈ {q : ℂ × E | q.1 = 0 → q.2 ∉ (univ : Set E)} := by
    simp
  obtain ⟨hconn, hgen⟩ := SimplyConnectedFour.PlaneChart.forall_mem_zpowers_model
    (isClosed_univ : IsClosed (univ : Set E)) ⟨_, h10⟩ (by simp)
  have hb : b ∈ {q : ℂ × E | q.1 = 0 → q.2 ∉ (univ : Set E)} := by
    rw [hS]; simpa using hp 0
  obtain ⟨η, hη⟩ := hconn.joinedIn _ h10 _ hb
  have hp' : ∀ t, p t ∈ {q : ℂ × E | q.1 = 0 → q.2 ∉ (univ : Set E)} := fun t => by
    rw [hS]; exact hp t
  have hl : ∀ t, (η.trans (p.trans η.symm)) t ∈
      {q : ℂ × E | q.1 = 0 → q.2 ∉ (univ : Set E)} :=
    Path.trans_mem hη (Path.trans_mem hp' (Path.symm_mem hη))
  have hc : ∀ t, circleLoop 1 (0 : E) t ∈ {q : ℂ × E | q.1 = 0 → q.2 ∉ (univ : Set E)} := by
    intro t
    rw [hS]
    exact mul_ne_zero (by simp) (Complex.exp_ne_zero _)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen ((circleLoop 1 (0 : E)).subtypeMk hc)
    (fun t => Prod.ext ((congrArg (· * _) Complex.ofReal_one).trans (one_mul _)) rfl)
    (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((η.trans (p.trans η.symm)).subtypeMk hl))))
  refine ⟨k, fun Φ hΦ => ?_⟩
  rw [← hS] at hΦ
  obtain ⟨F, hF, -⟩ := hΦ.exists_monoidHom_killsLoop ⟨_, h10⟩
  have h1 := congrArg F hk
  rw [map_zpow, hF, hF, Int.units_inv_eq_self, Int.units_inv_eq_self] at h1
  have h2 : Φ _ _ (((η.trans (p.trans η.symm)).subtypeMk hl).map continuous_subtype_val) =
      Φ _ _ p := by
    refine (congr_of_forall_eq Φ _ (η.trans (p.trans η.symm)) fun t => rfl).trans ?_
    rw [hΦ.1 _ _ hη (Path.trans_mem hp' (Path.symm_mem hη)), hΦ.1 _ _ hp' (Path.symm_mem hη),
      hΦ.symm η hη, mul_left_comm, mul_inv_cancel, mul_one]
  rw [← h2, ← h1]
  rfl

/-- The sign of the plane is `-1` on every circle round the locus `z = 0`. -/
theorem planeSign_circleLoop {r : ℝ} (hr : 0 < r) (e : E) :
    planeSign _ _ ((circleLoop r e).map continuous_fst) = -1 := by
  have harg : ∀ t : I, (2 * Real.pi * ((t : ℝ) : ℂ) * Complex.I : ℂ) =
      ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := fun t => by push_cast; ring
  have hre : ∀ t : I, (circleLoop r e t).1.re = r * Real.cos (2 * Real.pi * t) := fun t => by
    rw [circleLoop_apply, harg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : ∀ t : I, (circleLoop r e t).1.im = r * Real.sin (2 * Real.pi * t) := fun t => by
    rw [circleLoop_apply, harg, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  refine planeSign_map_loop_eq_neg_one continuous_fst _ ⟨1 / 2, by norm_num, by norm_num⟩
    (fun t => mul_ne_zero (by simpa using hr.ne') (Complex.exp_ne_zero _)) (fun t ht => ?_)
    (fun t ht => ?_) ?_
  · have ht' : (t : ℝ) ≤ 1 / 2 := ht
    rw [him]
    exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.two_pi_pos.le t.2.1) (by nlinarith [Real.pi_pos]))
  · have ht' : 1 / 2 ≤ (t : ℝ) := ht
    rw [him]
    refine mul_nonpos_of_nonneg_of_nonpos hr.le ?_
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * t - Real.pi)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, t.2.2])
    rw [Real.sin_sub_pi] at h
    linarith
  · rw [hre]
    have h : 2 * Real.pi * ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ) = Real.pi := by
      simp only
      ring
    rw [h, Real.cos_pi]
    simp only [Complex.ofReal_re]
    nlinarith

variable {ψ : ℂ × E → X} {C : Set X}

omit [TopologicalSpace X] [NormedAddCommGroup E] in
/-- The range of a chart off the flat set. -/
theorem range_diff_eq (hC : ∀ q, ψ q ∈ C ↔ q.1 = 0) :
    range ψ \ C = ψ '' {q | q.1 ≠ 0} := by
  ext x
  constructor
  · rintro ⟨⟨q, rfl⟩, h⟩
    exact ⟨q, fun h0 => h ((hC q).2 h0), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, rfl⟩, fun h => hq ((hC q).1 h)⟩

omit [TopologicalSpace X] in
/-- The circles round the locus `z = 0` avoid it. -/
theorem circleLoop_fst_ne_zero {r : ℝ} (hr : 0 < r) (e : E) (t : I) :
    (circleLoop r e t).1 ≠ 0 :=
  mul_ne_zero (by simpa using hr.ne') (Complex.exp_ne_zero _)

/-- **The sign cocycle of a chart.**  In a chart there is a cocycle on the paths off the flat set
that has the value `-1` on all circles round the flat set, so on loops arbitrarily near every point
of it. -/
theorem exists_twisted_chart (hψ : IsOpenEmbedding ψ) (hC : ∀ q, ψ q ∈ C ↔ q.1 = 0) :
    ∃ Φ : ∀ a b : X, Path a b → ℤˣ, IsCocycleOn (range ψ \ C) Φ ∧
      (∀ r : ℝ, 0 < r → ∀ e : E, Φ _ _ ((circleLoop r e).map hψ.continuous) = -1) ∧
      ∀ x ∈ range ψ ∩ C, TwistsAt C Φ x := by
  obtain ⟨Φ, hΦ, hΦψ⟩ := exists_isCocycleOn_image hψ.isEmbedding
    (isCocycleOn_planeSign.comap (continuous_fst : Continuous (Prod.fst : ℂ × E → ℂ)))
  have hval : ∀ r : ℝ, 0 < r → ∀ e : E, Φ _ _ ((circleLoop r e).map hψ.continuous) = -1 :=
    fun r hr e => (hΦψ _ (circleLoop_fst_ne_zero hr e)).trans (planeSign_circleLoop hr e)
  refine ⟨Φ, by rw [range_diff_eq hC]; exact hΦ, hval, ?_⟩
  rintro _ ⟨⟨⟨z, e⟩, rfl⟩, h0⟩ N hN
  obtain rfl : z = 0 := (hC _).1 h0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hψ.continuous.continuousAt.preimage_mem_nhds hN)
  refine ⟨_, (circleLoop (r / 2) e).map hψ.continuous, fun t => ⟨hball ?_, fun h =>
    circleLoop_fst_ne_zero (half_pos hr) e t ((hC _).1 h)⟩, hval _ (half_pos hr) e⟩
  rw [Metric.mem_ball, circleLoop_apply, Prod.dist_eq, dist_self, dist_zero_right, norm_mul,
    show (2 * Real.pi * ((t : ℝ) : ℂ) * Complex.I : ℂ) =
      ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (half_pos hr)]
  exact max_lt (half_lt_self hr) hr

/-- **Uniqueness in a chart.**  Two cocycles off the flat set which both twist at points of it
agree on the loops of the chart. -/
theorem eq_of_twistsAt_chart [NormedSpace ℝ E] (hψ : IsOpenEmbedding ψ)
    (hC : ∀ q, ψ q ∈ C ↔ q.1 = 0) {Φ Φ' : ∀ a b : X, Path a b → ℤˣ}
    (hΦ : IsCocycleOn (range ψ \ C) Φ) (hΦ' : IsCocycleOn (range ψ \ C) Φ') {x x' : X}
    (hx : x ∈ range ψ) (hx' : x' ∈ range ψ) (h : TwistsAt C Φ x) (h' : TwistsAt C Φ' x') {a : X}
    (p : Path a a) (hp : ∀ t, p t ∈ range ψ \ C) : Φ _ _ p = Φ' _ _ p := by
  -- a loop of the chart in coordinates
  have hlift : ∀ {a : X} (p : Path a a), (∀ t, p t ∈ range ψ \ C) →
      ∃ (b : ℂ × E) (q : Path b b), (∀ t, ψ (q t) = p t) ∧ ∀ t, (q t).1 ≠ 0 := by
    intro a p hp
    let e := hψ.isEmbedding.toHomeomorph
    have he : ∀ y, ψ (e.symm y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply y)
    refine ⟨_, (p.subtypeMk fun t => (hp t).1).map e.symm.continuous, fun t => he _, fun t h0 =>
      (hp t).2 ?_⟩
    have h1 := (hC _).2 h0
    rwa [show ψ _ = p t from he _] at h1
  have hmaps : MapsTo ψ {q | q.1 ≠ 0} (range ψ \ C) := fun q hq =>
    ⟨⟨q, rfl⟩, fun h => hq ((hC q).1 h)⟩
  have hval : ∀ (Φ : ∀ a b : X, Path a b → ℤˣ) {a : X} (p : Path a a) {b : ℂ × E} (q : Path b b),
      (∀ t, ψ (q t) = p t) → Φ _ _ (q.map hψ.continuous) = Φ _ _ p := fun Φ _ p _ q h =>
    congr_of_forall_eq Φ (q.map hψ.continuous) p h
  -- a cocycle that twists somewhere is `-1` on the unit circle
  have key : ∀ {Φ : ∀ a b : X, Path a b → ℤˣ}, IsCocycleOn (range ψ \ C) Φ → ∀ {x : X},
      x ∈ range ψ → TwistsAt C Φ x →
        Φ _ _ ((circleLoop 1 (0 : E)).map hψ.continuous) = -1 := by
    intro Φ hΦ x hx h
    obtain ⟨a, p, hp, h1⟩ := h _ (hψ.isOpen_range.mem_nhds hx)
    obtain ⟨b, q, hq, hq0⟩ := hlift p hp
    obtain ⟨k, hk⟩ := exists_zpow_circleLoop q hq0
    have h2 := hk _ (hΦ.comap_of_mapsTo hψ.continuous hmaps)
    rw [hval Φ p q hq, h1] at h2
    rcases Int.units_eq_one_or (Φ _ _ ((circleLoop 1 (0 : E)).map hψ.continuous)) with h3 | h3
    · rw [h3, one_zpow] at h2
      exact absurd h2 (by decide)
    · exact h3
  obtain ⟨b, q, hq, hq0⟩ := hlift p hp
  obtain ⟨k, hk⟩ := exists_zpow_circleLoop q hq0
  rw [← hval Φ p q hq, ← hval Φ' p q hq, hk _ (hΦ.comap_of_mapsTo hψ.continuous hmaps),
    hk _ (hΦ'.comap_of_mapsTo hψ.continuous hmaps), key hΦ hx h, key hΦ' hx' h']

/-- **The value on a meridian.**  A cocycle off the flat set that twists at some point of a chart
has the value `-1` on all circles of the chart round the flat set. -/
theorem TwistsAt.apply_circleLoop [NormedSpace ℝ E] (hψ : IsOpenEmbedding ψ)
    (hC : ∀ q, ψ q ∈ C ↔ q.1 = 0) {Φ : ∀ a b : X, Path a b → ℤˣ}
    (hΦ : IsCocycleOn (range ψ \ C) Φ) {x : X} (hx : x ∈ range ψ) (h : TwistsAt C Φ x) {r : ℝ}
    (hr : 0 < r) (e : E) : Φ _ _ ((circleLoop r e).map hψ.continuous) = -1 := by
  obtain ⟨Φ', hΦ', hval, ht⟩ := exists_twisted_chart hψ hC
  rw [← hval r hr e]
  exact eq_of_twistsAt_chart hψ hC hΦ hΦ' hx ⟨(0, e), rfl⟩ h
    (ht _ ⟨⟨(0, e), rfl⟩, (hC _).2 rfl⟩) _ fun t =>
      ⟨⟨_, rfl⟩, fun h => circleLoop_fst_ne_zero hr e t ((hC _).1 h)⟩

end Model

end FurtherNotions.SpinSurface
