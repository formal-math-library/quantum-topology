/-
A turn carried by an embedding of a ring which keeps the unit circle is deformed to a turn.
-/
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.Topology.PlanarSignFamily
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twist.Extend
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twist.Turn

/-!
# Turns carried by embeddings

Let `ψ` embed the ring `1 ≤ ‖z‖ ≤ β` into the plane, keeping orientation, the unit circle and its
outer side.  Extend `ψ` inside by the cone on its restriction to the circle and conjugate by
homotheties: a turn supported in a thin ring and carried by `ψ` is deformed, with support near
the unit circle, to the turn carried by the cone, and this to the turn.

## Main results

* `BordismPresentation.ModularFunctor.exists_family_of_embedding`.
-/

open Set Metric Function Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- Inversion of the circle has the reflection of the plane as cone. -/
theorem circleCone_inv (z : ℂ) : circleCone (fun u => u ^ (-1 : ℤ)) z = conj z := by
  by_cases hz : z = 0
  · simp [circleCone, hz]
  · conv_rhs => rw [← Jordan.norm_mul_dir hz, map_mul, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj]
    simp [circleCone]

/-- The continuous extension by a cone of an embedding which keeps the unit circle. -/
private theorem exists_extended {β : ℝ} (hβ : 1 < β) {ψ : ℂ → ℂ}
    (hc : ContinuousOn ψ (closedRing 1 β)) (hi : InjOn ψ (closedRing 1 β))
    {g : Circle → Circle} (hg : Continuous g) (hgi : Injective g)
    (hgψ : ∀ u : Circle, ψ u = g u) (hout : ∀ z ∈ closedRing 1 β, 1 ≤ ‖ψ z‖) :
    ∃ Ψ : ℂ → ℂ, ContinuousOn Ψ (closedRing (1 / β) β) ∧ InjOn Ψ (closedRing (1 / β) β) ∧
      (∀ z, 1 ≤ ‖z‖ → Ψ z = ψ z) ∧ ∀ z, ‖z‖ ≤ 1 → Ψ z = circleCone g z := by
  classical
  have hkey : ∀ z : ℂ, ‖z‖ = 1 → circleCone g z = ψ z := fun z hz => by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have : z = (Jordan.dir z : ℂ) := by
      conv_lhs => rw [← Jordan.norm_mul_dir hz0, hz, Complex.ofReal_one, one_mul]
    conv_rhs => rw [this, hgψ]
    simp [circleCone, hz]
  let Ψ : ℂ → ℂ := fun z => if 1 ≤ ‖z‖ then ψ z else circleCone g z
  have h1 : ∀ z, 1 ≤ ‖z‖ → Ψ z = ψ z := fun z hz => if_pos hz
  have h2 : ∀ z, ‖z‖ ≤ 1 → Ψ z = circleCone g z := fun z hz => by
    rcases hz.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · exact (if_pos h.ge).trans (hkey z h).symm
  have hci : Continuous fun z => circleCone g z :=
    (continuous_circleCone (P := Unit) (G := fun _ => g) (hg.comp continuous_snd)).comp
      (continuous_const.prodMk continuous_id : Continuous fun z : ℂ => ((), z))
  have hcase : ∀ z, Ψ z = ψ z ∧ 1 ≤ ‖z‖ ∨ Ψ z = circleCone g z ∧ ‖z‖ < 1 := fun z =>
    (le_or_gt 1 ‖z‖).imp (fun h => ⟨h1 z h, h⟩) fun h => ⟨h2 z h.le, h⟩
  refine ⟨Ψ, ?_, fun x hx y hy hxy => ?_, h1, h2⟩
  · have e : closedRing (1 / β) β = closedRing (1 / β) β ∩ closedRing 1 β ∪
        closedRing (1 / β) β ∩ closedBall 0 1 := by
      ext z
      simp only [mem_union, mem_inter_iff, mem_closedRing, mem_closedBall_zero_iff]
      constructor
      · exact fun h => (le_or_gt 1 ‖z‖).imp (fun h' => ⟨h, h', h.2⟩) fun h' => ⟨h, h'.le⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    rw [e]
    refine ContinuousOn.union_of_isClosed ((hc.mono inter_subset_right).congr fun z hz =>
      h1 z (mem_closedRing.1 hz.2).1) (hci.continuousOn.congr fun z hz =>
        h2 z (mem_closedBall_zero_iff.1 hz.2)) ?_ ?_
    · exact isCompact_closedRing.isClosed.inter isCompact_closedRing.isClosed
    · exact isCompact_closedRing.isClosed.inter isClosed_closedBall
  · rw [mem_closedRing] at hx hy
    rcases hcase x with ⟨ex, hx1⟩ | ⟨ex, hx1⟩ <;> rcases hcase y with ⟨ey, hy1⟩ | ⟨ey, hy1⟩ <;>
      rw [ex, ey] at hxy
    · exact hi (mem_closedRing.2 ⟨hx1, hx.2⟩) (mem_closedRing.2 ⟨hy1, hy.2⟩) hxy
    · have := hout x (mem_closedRing.2 ⟨hx1, hx.2⟩)
      rw [hxy, norm_circleCone] at this
      exact absurd this (not_le.2 hy1)
    · have := hout y (mem_closedRing.2 ⟨hy1, hy.2⟩)
      rw [← hxy, norm_circleCone] at this
      exact absurd this (not_le.2 hx1)
    · have hx0 : x ≠ 0 := norm_pos_iff.1 ((div_pos one_pos (zero_lt_one.trans hβ)).trans_le hx.1)
      have hy0 : y ≠ 0 := norm_pos_iff.1 ((div_pos one_pos (zero_lt_one.trans hβ)).trans_le hy.1)
      have hn : ‖x‖ = ‖y‖ := by simpa [norm_circleCone] using congrArg norm hxy
      simp only [circleCone, hn, mul_eq_mul_left_iff, Complex.ofReal_eq_zero, norm_eq_zero, hy0,
        or_false] at hxy
      rw [← Jordan.norm_mul_dir hx0, ← Jordan.norm_mul_dir hy0, hn, hgi (Subtype.ext hxy)]

/-- A thin ring whose image lies near the circle. -/
private theorem exists_thin {β : ℝ} (hβ : 1 < β) {ψ : ℂ → ℂ}
    (hc : ContinuousOn ψ (closedRing 1 β)) (hS : MapsTo ψ (sphere 0 1) (sphere 0 1)) :
    ∃ β', 1 < β' ∧ β' ≤ β ∧ β' ≤ 5 / 4 ∧ ∀ z ∈ closedRing 1 β', ‖ψ z‖ < 3 / 2 := by
  set Z : Set ℂ := closedRing 1 β ∩ (fun z => ‖ψ z‖) ⁻¹' Ici (3 / 2)
  have hZ : IsCompact Z := isCompact_closedRing.of_isClosed_subset
    (hc.norm.preimage_isClosed_of_isClosed isCompact_closedRing.isClosed isClosed_Ici)
    inter_subset_left
  obtain ⟨m, hm, hmZ⟩ : ∃ m > (1 : ℝ), ∀ z ∈ Z, m ≤ ‖z‖ := by
    rcases Z.eq_empty_or_nonempty with hZe | hZn
    · exact ⟨2, one_lt_two, by simp [hZe]⟩
    · obtain ⟨z, hz, hzm⟩ := hZ.exists_isMinOn hZn continuous_norm.continuousOn
      refine ⟨‖z‖, lt_of_le_of_ne (mem_closedRing.1 hz.1).1 fun h => ?_, fun w hw => hzm hw⟩
      have h1 : ‖ψ z‖ = 1 := mem_sphere_zero_iff_norm.1 (hS (mem_sphere_zero_iff_norm.2 h.symm))
      have h2 : (3 / 2 : ℝ) ≤ ‖ψ z‖ := hz.2
      linarith
  refine ⟨min (min β (5 / 4)) ((1 + m) / 2),
    lt_min (lt_min hβ (by norm_num)) (by linarith), (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), fun z hz => not_le.1 fun h => ?_⟩
  obtain ⟨h1, h2⟩ := mem_closedRing.1 hz
  have h3 := hmZ z ⟨mem_closedRing.2
    ⟨h1, h2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩, h⟩
  linarith [h2.trans (min_le_right _ _)]

/-- An embedding which keeps orientation does not reverse the circle. -/
private theorem not_reflection {β' : ℝ} (hβ1 : 1 < β') {ψ Ψ : ℂ → ℂ} {g : Circle → Circle}
    (hor : ∀ z ∈ openRing 1 β', IsOrientationPreservingAt ψ z)
    (hΨc : ContinuousOn Ψ (closedRing (1 / β') β')) (hΨi : InjOn Ψ (closedRing (1 / β') β'))
    (hΨ1 : ∀ z, 1 ≤ ‖z‖ → Ψ z = ψ z) (hΨ2 : ∀ z, ‖z‖ ≤ 1 → Ψ z = circleCone g z)
    {σ τ : unitInterval → Circle → Circle} (hσ : Continuous (uncurry σ))
    (hτσ : ∀ t u, τ t (σ t u) = u) (hσ1 : ∀ u, σ 1 u = g u) :
    ¬ ∀ u, σ 0 u = u ^ (-1 : ℤ) := by
  intro hσ0
  have hβ0 : (0 : ℝ) < β' := zero_lt_one.trans hβ1
  let lam : unitInterval → ℝ := fun t => 1 + t * (β' - 1)
  have hlam : ∀ t, 1 ≤ lam t ∧ lam t ≤ β' := fun t => by
    constructor <;> simp only [lam] <;> nlinarith [t.2.1, t.2.2]
  have hlam0 : ∀ t, (lam t : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (hlam t).1).ne'
  set D := closedRing (1 / β') β' with hD
  set p : ℂ := (((1 + β') / 2 : ℝ) : ℂ)
  have hp : p ∈ openRing 1 β' := by
    rw [mem_openRing, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (isOpen_openRing (a := 1) (b := β')) p hp
  have hscale : ∀ t : unitInterval, ∀ z ∈ ball p R, z / (lam t : ℂ) ∈ D := fun t z hz => by
    obtain ⟨h1, h2⟩ := mem_openRing.1 (hball hz)
    obtain ⟨l1, l2⟩ := hlam t
    rw [hD, mem_closedRing, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, div_le_iff₀ hβ0]
      nlinarith
    · rw [div_le_iff₀ (by linarith)]
      nlinarith
  let π₀ : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hπ₀ : Continuous π₀ := continuous_projIcc
  have hmul : ∀ t : unitInterval, Injective fun z : ℂ => z / (lam t : ℂ) := fun t a b h =>
    (div_left_inj' (hlam0 t)).1 h
  have h0 : IsOrientationPreservingAt
      (fun z => (lam (π₀ 0) : ℂ) * Ψ (z / lam (π₀ 0))) p := by
    refine (hor p hp).congr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with z hz
    have : lam (π₀ 0) = 1 := by simp [lam, π₀]
    simp [this, hΨ1 z (mem_openRing.1 (hball hz)).1.le]
  have h1 := Complex.isOrientationPreservingAt_of_family
    (H := fun q : ℝ × ℂ => (lam (π₀ q.1) : ℂ) * Ψ (q.2 / lam (π₀ q.1))) hR
    (by
      have hl : Continuous fun q : ℝ × ℂ => (lam (π₀ q.1) : ℂ) := by
        simp only [lam]
        fun_prop
      exact hl.continuousOn.mul (hΨc.comp (continuous_snd.div hl fun q => hlam0 _).continuousOn
        fun q hq => hscale _ _ hq.2))
    (fun t _ a ha b hb hab => hmul _ (hΨi (hscale _ a ha) (hscale _ b hb)
      (mul_left_cancel₀ (hlam0 _) hab))) h0
  have h2 : IsOrientationPreservingAt (circleCone g) p := by
    refine h1.congr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with z hz
    have e : lam (π₀ 1) = β' := by simp [lam, π₀]
    have hn : ‖z / (β' : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hβ0.le, div_le_one hβ0]
      exact (mem_openRing.1 (hball hz)).2.le
    rw [e, hΨ2 _ hn, ← circleCone_ofReal_mul _ hβ0,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hβ0.ne')]
  have hcfam : Continuous fun q : ℝ × ℂ => circleCone (σ (π₀ (1 - q.1))) q.2 :=
    (continuous_circleCone (P := unitInterval) hσ).comp
      ((hπ₀.comp (continuous_const.sub continuous_fst)).prodMk continuous_snd)
  have hcinj : ∀ t, Injective (circleCone (σ t)) := fun t a b h => by
    have := congrArg (circleCone (τ t)) h
    rwa [circleCone_circleCone, circleCone_circleCone,
      show τ t ∘ σ t = id from funext fun v => hτσ t v, circleCone_id, circleCone_id] at this
  have h3 := Complex.isOrientationPreservingAt_of_family
    (H := fun q : ℝ × ℂ => circleCone (σ (π₀ (1 - q.1))) q.2) hR hcfam.continuousOn
    (fun t _ a _ b _ h => hcinj _ h) (by
      simpa [π₀, show σ 1 = g from funext hσ1] using h2)
  have e : (fun z => circleCone (σ (π₀ (1 - 1))) z) = fun z => conj z := by
    funext z
    rw [sub_self, show π₀ 0 = 0 from projIcc_left _, show σ 0 = fun u => u ^ (-1 : ℤ) from
      funext hσ0, circleCone_inv]
  rw [e] at h3
  exact Complex.not_isOrientationPreservingAt_conj (g := id) (isOrientationPreservingAt_id p) h3

/-- Two families with a common end, run one after the other, the second backwards. -/
private theorem exists_concat {A B : unitInterval → ℂ → ℂ} (hA : Continuous (uncurry A))
    (hB : Continuous (uncurry B)) (h : ∀ y, A 1 y = B 1 y) :
    ∃ K : unitInterval → ℂ → ℂ, Continuous (uncurry K) ∧
      (∀ t, ∃ s, K t = A s ∨ K t = B s) ∧ K 0 = A 0 ∧ K 1 = B 0 := by
  let π₁ : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let π₂ : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 - 2 * (t : ℝ))
  have hπ₁ : Continuous π₁ := continuous_projIcc.comp (by fun_prop)
  have hπ₂ : Continuous π₂ := continuous_projIcc.comp (by fun_prop)
  let K : unitInterval → ℂ → ℂ := fun t =>
    if (t : ℝ) ≤ 1 / 2 then A (π₁ t) else B (π₂ t)
  have hKq : uncurry K = fun q : unitInterval × ℂ =>
      if (q.1 : ℝ) ≤ 1 / 2 then uncurry A (π₁ q.1, q.2) else uncurry B (π₂ q.1, q.2) := by
    funext q
    show K q.1 q.2 = _
    simp only [K]
    split_ifs <;> rfl
  refine ⟨K, ?_, fun t => ?_, ?_, ?_⟩
  · rw [hKq]
    refine Continuous.if_le (hA.comp ((hπ₁.comp continuous_fst).prodMk continuous_snd))
      (hB.comp ((hπ₂.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun q hq => ?_
    have h1 : π₁ q.1 = 1 := by simp only [π₁, hq]; norm_num
    have h2 : π₂ q.1 = 1 := by simp only [π₂, hq]; norm_num
    simp only [h1, h2, uncurry_apply_pair, h]
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · exact ⟨π₁ t, .inl (if_pos ht)⟩
    · exact ⟨π₂ t, .inr (if_neg ht)⟩
  · simp [K, π₁]
  · have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [K, if_neg h1]
    simp [π₂]

/-- **Turns carried by embeddings.** -/
theorem exists_family_of_embedding {β : ℝ} (hβ : 1 < β) {ψ : ℂ → ℂ}
    (hc : ContinuousOn ψ (closedRing 1 β)) (hi : InjOn ψ (closedRing 1 β))
    (hS : MapsTo ψ (sphere 0 1) (sphere 0 1)) (hout : ∀ z ∈ closedRing 1 β, 1 ≤ ‖ψ z‖)
    (hor : ∀ z ∈ openRing 1 β, IsOrientationPreservingAt ψ z) :
    ∃ (β' : ℝ) (f : ℝ → ℝ) (K : unitInterval → ℂ → ℂ), 1 < β' ∧ β' ≤ β ∧ β' ≤ 5 / 4 ∧
      IsTwistProfile f 1 β' ∧ Continuous (uncurry K) ∧ (∀ t, Bijective (K t)) ∧
      (∀ t, ∀ z ∉ openRing (1 / 2) 2, K t z = z) ∧
      (∀ z ∈ closedRing 1 β', K 0 (ψ z) = ψ (turnBy f z)) ∧
      (∀ y ∉ ψ '' closedRing 1 β', K 0 y = y) ∧ ∀ y, K 1 y = turnBy f y := by
  -- the map of the circle
  have hsphere : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  have hring : ∀ u : Circle, (u : ℂ) ∈ closedRing 1 β := fun u =>
    mem_closedRing.2 ⟨(Circle.norm_coe u).ge, (Circle.norm_coe u).le.trans hβ.le⟩
  let g : Circle → Circle := fun u =>
    ⟨ψ u, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 (hS (hsphere u)))⟩
  have hgψ : ∀ u : Circle, ψ u = g u := fun u => rfl
  have hgc : Continuous g := (hc.comp_continuous continuous_subtype_val hring).subtype_mk _
  have hgi : Injective g := fun u v h =>
    Subtype.ext (hi (hring u) (hring v) (congrArg Subtype.val h))
  obtain ⟨d, σ, τ, hd, hσ, hτ, hστ, hτσ, hσ1, hσ0⟩ := exists_circle_family hgc hgi
  -- a thin ring
  obtain ⟨β', hβ1, hβ'β, hβ'4, hsmall⟩ := exists_thin hβ hc hS
  have hβ0 : (0 : ℝ) < β' := zero_lt_one.trans hβ1
  have hsub : closedRing 1 β' ⊆ closedRing 1 β := closedRing_subset le_rfl hβ'β
  have hb1 : 1 / β' ≤ 1 := by rw [div_le_one hβ0]; exact hβ1.le
  obtain ⟨Ψ, hΨc, hΨi, hΨ1, hΨ2⟩ := exists_extended hβ1 (hc.mono hsub) (hi.mono hsub) hgc hgi hgψ
    fun z hz => hout z (hsub hz)
  set D := closedRing (1 / β') β' with hD
  have hW : IsOpen (Ψ '' openRing (1 / β') β') :=
    Complex.isOpen_image_of_continuousOn_of_injOn isOpen_openRing
      (hΨc.mono openRing_subset_closedRing) (hΨi.mono openRing_subset_closedRing)
  -- the homotheties
  let lam : unitInterval → ℝ := fun t => 1 + t * (β' - 1)
  have hlam : ∀ t, 1 ≤ lam t ∧ lam t ≤ β' := fun t => by
    constructor <;> simp only [lam] <;> nlinarith [t.2.1, t.2.2]
  have hlam0 : ∀ t, (lam t : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (hlam t).1).ne'
  set f := fun r => 2 * Real.pi * Surface.Planar.profile 1 β' r
  have hf : IsTwistProfile f 1 β' := isTwistProfile_profile hβ1
  let F : unitInterval → ℝ → ℝ := fun t r => f (lam t * r)
  have hFp : ∀ t, IsTwistProfile (F t) (1 / β') β' := fun t => by
    refine ⟨hf.1.comp (by fun_prop), fun r hr => hf.2.1 _ ?_, fun r hr => hf.2.2 _ ?_⟩
    · rw [le_div_iff₀ hβ0] at hr
      rcases le_or_gt r 0 with h | h
      · nlinarith [(hlam t).1]
      · nlinarith [(hlam t).2]
    · nlinarith [(hlam t).1]
  have hFc : Continuous (uncurry F) := hf.1.comp (by
    simp only [lam]
    fun_prop)
  obtain ⟨H, hH, hH'⟩ := exists_extension (P := unitInterval) (g := fun t => turnBy (F t))
    isCompact_closedRing openRing_subset_closedRing hΨc hΨi hW
    (continuous_turnBy hFc).continuousOn (fun t => (bijOn_turnBy _ _ _).mapsTo)
    fun t z hz => (hFp t).turnBy_eq hz.2
  let KA : unitInterval → ℂ → ℂ := fun t y => lam t * H (t, y / lam t)
  -- points carried by the cone are found in the image of the inner half
  have hcone : ∀ w : ℂ, 1 / β' < ‖w‖ → ‖w‖ < 1 →
      w = Ψ (circleCone (τ 1) w) ∧ circleCone (τ 1) w ∈ openRing (1 / β') β' := fun w h1 h2 => by
    refine ⟨?_, mem_openRing.2 (by rw [norm_circleCone]; exact ⟨h1, h2.trans hβ1⟩)⟩
    rw [hΨ2 _ (by rw [norm_circleCone]; exact h2.le), circleCone_circleCone,
      show g ∘ τ 1 = id from funext fun u => by
        simp only [Function.comp_apply, ← hσ1, hστ, id], circleCone_id]
  -- the cone conjugate of the turn
  let Q : unitInterval → ℂ → ℂ := fun u y => circleCone (σ u) (turnBy f (circleCone (τ u) y))
  have hQid : ∀ u y, y ∉ openRing 1 β' → Q u y = y := fun u y hy => by
    have h : circleCone (τ u) y ∉ openRing 1 β' := by
      rwa [mem_openRing, norm_circleCone, ← mem_openRing]
    simp only [Q, hf.turnBy_eq h, circleCone_circleCone,
      show σ u ∘ τ u = id from funext fun v => hστ u v, circleCone_id]
  have hend : ∀ y, KA 1 y = Q 1 y := fun y => by
    have hl : lam 1 = β' := by simp [lam]
    simp only [KA, hl]
    set w : ℂ := y / (β' : ℂ) with hw
    have hy : y = (β' : ℂ) * w := by
      rw [hw, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hβ0.ne')]
    have hny : ‖y‖ = β' * ‖w‖ := by
      rw [hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
    by_cases hw1 : 1 / β' < ‖w‖ ∧ ‖w‖ < 1
    · obtain ⟨e, hmem⟩ := hcone w hw1.1 hw1.2
      conv_lhs => rw [e, hH 1 _ (openRing_subset_closedRing hmem)]
      rw [hΨ2 _ (by rw [norm_turnBy, norm_circleCone]; exact hw1.2.le),
        ← circleCone_ofReal_mul g hβ0]
      show _ = circleCone (σ 1) _
      rw [show σ 1 = g from funext hσ1]
      refine congrArg (circleCone g) ?_
      rw [hy, circleCone_ofReal_mul (τ 1) hβ0]
      have hl' : ∀ v : ℂ, ‖(β' : ℂ) * v‖ = β' * ‖v‖ := fun v => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
      simp only [turnBy, F, hl, hl', norm_circleCone]
      ring
    · have hid : H (1, w) = w := by
        by_cases hwW : w ∈ Ψ '' openRing (1 / β') β'
        · obtain ⟨z, hz, hzw⟩ := hwW
          obtain ⟨hz1, hz2⟩ := mem_openRing.1 hz
          rw [← hzw, hH 1 z (openRing_subset_closedRing hz)]
          rcases le_or_gt 1 ‖z‖ with h | h
          · congr 1
            refine turnBy_of_eq_zero (hf.2.2 _ ?_)
            rw [hl]
            exact le_mul_of_one_le_right hβ0.le h
          · exact absurd ⟨by rwa [← hzw, hΨ2 _ h.le, norm_circleCone],
              by rwa [← hzw, hΨ2 _ h.le, norm_circleCone]⟩ hw1
        · exact hH' 1 w hwW
      rw [hid, ← hy]
      refine (hQid 1 y fun h => hw1 ?_).symm
      obtain ⟨h1, h2⟩ := mem_openRing.1 h
      rw [hny] at h1 h2
      refine ⟨(div_lt_iff₀ hβ0).2 (by linarith), ?_⟩
      nlinarith
  -- the cone on the circle map is not the reflection
  have hd1 : d = 1 := hd.resolve_right fun h => not_reflection hβ1
    (fun z hz => hor z ⟨ball_subset_ball hβ'β hz.1, hz.2⟩) hΨc hΨi hΨ1 hΨ2 hσ hτσ hσ1
    fun u => h ▸ hσ0 u
  -- the two stages
  have hKAc : Continuous (uncurry KA) := by
    have hl : Continuous fun q : unitInterval × ℂ => (lam q.1 : ℂ) := by
      simp only [lam]
      fun_prop
    exact hl.mul (H.continuous.comp (continuous_fst.prodMk (continuous_snd.div hl fun q =>
      hlam0 _)))
  have hQc : Continuous (uncurry Q) := (continuous_circleCone hσ).comp (continuous_fst.prodMk
    ((continuous_turnBy (P := Unit) (F := fun _ => f) (hf.1.comp continuous_snd)).comp
      (continuous_const.prodMk (continuous_circleCone hτ) :
        Continuous fun q : unitInterval × ℂ => ((), circleCone (τ q.1) q.2))))
  have hKAb : ∀ t, Bijective (KA t) := fun t => by
    have h := bijective_extension (g := fun t => turnBy (F t)) (p := t) (H := H) hΨi
      openRing_subset_closedRing (bijOn_turnBy (F t) _ _) (hH t) (hH' t)
    have h2 : Bijective fun y : ℂ => y / (lam t : ℂ) := ⟨fun _ _ e => (div_left_inj' (hlam0 t)).1 e,
      fun y => ⟨y * lam t, mul_div_cancel_right₀ y (hlam0 t)⟩⟩
    have h3 : Bijective fun y : ℂ => (lam t : ℂ) * y := ⟨mul_right_injective₀ (hlam0 t),
      fun y => ⟨y / lam t, mul_div_cancel₀ y (hlam0 t)⟩⟩
    exact h3.comp (h.comp h2)
  have hQb : ∀ u, Bijective (Q u) := fun u => by
    have h : ∀ a b : Circle → Circle, a ∘ b = id → LeftInverse (circleCone a) (circleCone b) :=
      fun a b hab z => by rw [circleCone_circleCone, hab, circleCone_id]
    have h1 := h _ _ (funext fun v => hστ u v)
    have h2 := h _ _ (funext fun v => hτσ u v)
    exact (Bijective.comp ⟨h2.injective, h1.surjective⟩ (bijective_turnBy f)).comp
      ⟨h1.injective, h2.surjective⟩
  have hKAfix : ∀ t, ∀ y ∉ openRing (1 / 2) 2, KA t y = y := fun t y hy => by
    obtain ⟨l1, l2⟩ := hlam t
    have hno : y / (lam t : ℂ) ∉ Ψ '' openRing (1 / β') β' := by
      rintro ⟨z, hz, hzy⟩
      obtain ⟨hz1, hz2⟩ := mem_openRing.1 hz
      have hn : ‖y‖ = lam t * ‖Ψ z‖ := by
        rw [hzy, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          mul_div_cancel₀ _ (by linarith : lam t ≠ 0)]
      have hb : (4 / 5 : ℝ) ≤ 1 / β' := by rw [le_div_iff₀ hβ0]; linarith
      refine hy (mem_openRing.2 ?_)
      rw [hn]
      rcases le_or_gt 1 ‖z‖ with h | h
      · rw [hΨ1 z h]
        have hzr : z ∈ closedRing 1 β' := mem_closedRing.2 ⟨h, hz2.le⟩
        constructor <;> nlinarith [hout z (hsub hzr), hsmall z hzr]
      · rw [hΨ2 z h.le, norm_circleCone]
        constructor <;> nlinarith
    simp only [KA, hH' t _ hno, mul_div_cancel₀ _ (hlam0 t)]
  have hQfix : ∀ u, ∀ y ∉ openRing (1 / 2) 2, Q u y = y := fun u y hy => hQid u y fun h => hy
    (mem_openRing.2 ⟨by linarith [(mem_openRing.1 h).1], by linarith [(mem_openRing.1 h).2]⟩)
  -- one after the other
  obtain ⟨K, hKc, hKcases, hK0, hK1⟩ := exists_concat hKAc hQc hend
  refine ⟨β', f, K, hβ1, hβ'β, hβ'4, hf, hKc, fun t => ?_, fun t y hy => ?_, fun z hz => ?_,
    fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨s, h | h⟩ := hKcases t
    · exact h ▸ hKAb s
    · exact h ▸ hQb s
  · obtain ⟨s, h | h⟩ := hKcases t
    · exact h ▸ hKAfix s y hy
    · exact h ▸ hQfix s y hy
  · obtain ⟨h1, h2⟩ := mem_closedRing.1 hz
    have hzD : z ∈ D := mem_closedRing.2 ⟨hb1.trans h1, h2⟩
    simp only [hK0, KA, lam, Set.Icc.coe_zero, zero_mul, add_zero, Complex.ofReal_one, div_one,
      one_mul]
    rw [← hΨ1 z h1, hH 0 z hzD, hΨ1 _ (by rwa [norm_turnBy])]
    congr 1
    simp [turnBy, F, lam]
  · simp only [hK0, KA, lam, Set.Icc.coe_zero, zero_mul, add_zero, Complex.ofReal_one, div_one,
      one_mul]
    by_cases hyW : y ∈ Ψ '' openRing (1 / β') β'
    · obtain ⟨z, hz, rfl⟩ := hyW
      rw [hH 0 z (openRing_subset_closedRing hz)]
      rcases le_or_gt 1 ‖z‖ with h | h
      · exact absurd ⟨z, mem_closedRing.2 ⟨h, (mem_openRing.1 hz).2.le⟩, (hΨ1 z h).symm⟩ hy
      · congr 1
        refine turnBy_of_eq_two_pi (hf.2.1 _ ?_)
        simpa [lam] using h.le
    · exact hH' 0 y hyW
  · have e : σ 0 = id := funext fun u => by rw [hσ0, hd1, zpow_one]; rfl
    have e' : τ 0 = id := funext fun u => by
      have h := hστ 0 u
      rwa [e] at h
    simp only [hK1, Q, e, e', circleCone_id]

end BordismPresentation.ModularFunctor

end
