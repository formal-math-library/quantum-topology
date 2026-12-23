/-
Cuts of families of fields and their rounded minima.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic
import Canon.Bridge.Proofs.Heegaard.Stable.Ramp

/-!
# Cuts along families

For a compact family of fields the cuts stay cuts, with the same zeros below them, when a small
multiple of any function is added, and the rounded minimum of two cuts is one for a small radius
of rounding.

## Main definitions and results

* `HandleCalculus.Trisect.roundMin η u v`: the minimum of `u` and `v`, rounded at the scale `η`.
* `HandleCalculus.Trisect.IsConvergentFlow X φ`: a flow with linear zeros to which orbits converge.
* `HandleCalculus.Trisect.IsRatedFamily X u`, `IsCutFamily X u`: families of functions and cuts.
* `HandleCalculus.Trisect.IsCutFamily.eventually_add_mul`: cuts survive small perturbations.
* `HandleCalculus.Trisect.IsCutFamily.eventually_roundMin`: rounded minima of cuts are cuts.
-/

noncomputable section

open Set Filter Canon Bridge.HeegaardStable
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- The minimum of two numbers, rounded where they differ by less than `η / 16`. -/
def roundMin (η u v : ℝ) : ℝ := u - η * ramp ((u - v) / η)

section Real

variable {η u v : ℝ} (hη : 0 < η)
include hη

/-- The rounded minimum is at most the first number. -/
theorem roundMin_le_left : roundMin η u v ≤ u := by
  rw [roundMin]
  nlinarith [ramp_nonneg ((u - v) / η)]

/-- The rounded minimum is at most the second number. -/
theorem roundMin_le_right : roundMin η u v ≤ v := by
  have h := mul_le_mul_of_nonneg_left (isRamp_ramp.self_le ((u - v) / η)) hη.le
  rw [mul_div_cancel₀ _ hη.ne'] at h
  rw [roundMin]
  linarith

/-- The rounded minimum is the first number where this is well below the second. -/
theorem roundMin_eq_left (h : u ≤ v - η / 16) : roundMin η u v = u := by
  rw [roundMin, ramp_eq_zero, mul_zero, sub_zero]
  rw [div_le_iff₀ hη]; linarith

/-- The rounded minimum is the second number where this is well below the first. -/
theorem roundMin_eq_right (h : v ≤ u - η / 16) : roundMin η u v = v := by
  rw [roundMin, ramp_eq_self, mul_div_cancel₀ _ hη.ne']
  · ring
  rw [le_div_iff₀ hη]; linarith

/-- The rounded minimum is within `η / 16` of the minimum. -/
theorem min_sub_le_roundMin : min u v - η / 16 ≤ roundMin η u v := by
  rcases le_or_gt ((u - v) / η) (1 / 16) with h | h
  · have := mul_le_mul_of_nonneg_left (isRamp_ramp.le_of_le h) hη.le
    rw [roundMin]
    linarith [min_le_left u v]
  · rw [roundMin_eq_right hη (by rw [lt_div_iff₀ hη] at h; linarith)]
    linarith [min_le_right u v]

/-- The rounded minimum is positive when the first number is and the second exceeds the scale. -/
theorem roundMin_pos_left (hu : 0 < u) (hv : η < v) : 0 < roundMin η u v := by
  rcases le_or_gt u (v - η / 16) with hle | hgt
  · rwa [roundMin_eq_left hη hle]
  · have := min_sub_le_roundMin hη (u := u) (v := v)
    have := lt_min (show η / 2 < u by linarith) (show η / 2 < v by linarith)
    linarith

/-- The rounded minimum is positive when the second number is and the first exceeds the scale. -/
theorem roundMin_pos_right (hv : 0 < v) (hu : η < u) : 0 < roundMin η u v := by
  rcases le_or_gt v (u - η / 16) with hle | hgt
  · rwa [roundMin_eq_right hη hle]
  · have := min_sub_le_roundMin hη (u := u) (v := v)
    have := lt_min (show η / 2 < u by linarith) (show η / 2 < v by linarith)
    linarith

/-- A level point of the rounded minimum where it moves with the first number has the first one
small. -/
theorem mem_Icc_of_deriv_ne_one (h : deriv ramp ((u - v) / η) ≠ 1) (h0 : roundMin η u v = 0) :
    u ∈ Icc 0 η := by
  have hw : (u - v) / η < 1 / 16 := lt_of_not_ge fun hc =>
    h (isRamp_ramp.deriv_eq_one_of_eq_self (ramp_eq_self hc))
  have := mul_le_mul_of_nonneg_left (isRamp_ramp.le_of_le hw.le) hη.le
  have := mul_nonneg hη.le (ramp_nonneg ((u - v) / η))
  rw [roundMin] at h0
  exact ⟨by linarith, by linarith⟩

/-- A level point of the rounded minimum where it moves with the second number has the second one
small. -/
theorem mem_Icc_of_deriv_ne_zero (h : deriv ramp ((u - v) / η) ≠ 0) (h0 : roundMin η u v = 0) :
    v ∈ Icc 0 η := by
  have hw : -(1 / 16) < (u - v) / η := lt_of_not_ge fun hc =>
    h (isRamp_ramp.deriv_eq_zero_of_eq_zero (ramp_eq_zero hc))
  refine ⟨h0 ▸ roundMin_le_right hη, ?_⟩
  rcases le_or_gt ((u - v) / η) (1 / 16) with hle | hgt
  · have := mul_le_mul_of_nonneg_left (isRamp_ramp.le_of_le hle) hη.le
    rw [lt_div_iff₀ hη] at hw
    rw [roundMin] at h0
    linarith
  · have := roundMin_eq_right hη (u := u) (v := v) (by rw [lt_div_iff₀ hη] at hgt; linarith)
    linarith

end Real

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The flow `φ` of the smooth field `X` has linear zeros and every orbit runs between zeros. -/
structure IsConvergentFlow (X : M → EuclideanSpace ℝ (Fin n)) (φ : ℝ → M → M) : Prop where
  /-- The field is smooth. -/
  contMDiff_field :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)
  /-- The flow of the field. -/
  isFlow : IsFlowOf φ X
  /-- The zeros are linear. -/
  isLinearZero : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i
  /-- Orbits come from zeros. -/
  exists_tendsto_atBot : ∀ x, ∃ p, X p = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p)
  /-- Orbits end at zeros. -/
  exists_tendsto_atTop : ∀ x, ∃ p, X p = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 p)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The rounded minimum of smooth functions is smooth. -/
theorem contMDiff_roundMin {u v : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (η : ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => roundMin η (u x) (v x) :=
  hu.sub (contMDiff_const.mul
    (contDiff_ramp.contMDiff.comp ((contDiff_id.div_const η).contMDiff.comp (hu.sub hv))))

/-- The rate of a perturbed function along the field. -/
theorem differential_add_mul {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}
    (hφ : IsFlowOf φ X) {u v : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (c : ℝ) (x : M) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) (fun y => u y + c * v y) x (X x) =
      differential (𝓡 n) 𝓘(ℝ, ℝ) u x (X x) + c * differential (𝓡 n) 𝓘(ℝ, ℝ) v x (X x) := by
  have d1 := hφ.hasDerivAt_comp (hu.mdifferentiable (by simp)) x 0
  have d2 := hφ.hasDerivAt_comp (hv.mdifferentiable (by simp)) x 0
  rw [hφ.map_zero] at d1 d2
  exact hφ.differential_eq_of_hasDerivAt (hu.add (contMDiff_const.mul hv))
    (d1.fun_add (d2.const_mul c))

/-- The rate of a linear combination along the field. -/
theorem differential_combination {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}
    (hφ : IsFlowOf φ X) {u v : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (a b : ℝ) (x : M) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) (fun y => a * u y + b * v y) x (X x) =
      a * differential (𝓡 n) 𝓘(ℝ, ℝ) u x (X x) + b * differential (𝓡 n) 𝓘(ℝ, ℝ) v x (X x) := by
  have d1 := hφ.hasDerivAt_comp (hu.mdifferentiable (by simp)) x 0
  have d2 := hφ.hasDerivAt_comp (hv.mdifferentiable (by simp)) x 0
  rw [hφ.map_zero] at d1 d2
  exact hφ.differential_eq_of_hasDerivAt
    ((contMDiff_const.mul hu).add (contMDiff_const.mul hv))
    ((d1.const_mul a).fun_add (d2.const_mul b))

/-- The rate of a rounded minimum along the field. -/
theorem differential_roundMin {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}
    (hφ : IsFlowOf φ X) {u v : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) {η : ℝ} (hη : η ≠ 0) (x : M) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) (fun y => roundMin η (u y) (v y)) x (X x) =
      (1 - deriv ramp ((u x - v x) / η)) * differential (𝓡 n) 𝓘(ℝ, ℝ) u x (X x) +
        deriv ramp ((u x - v x) / η) * differential (𝓡 n) 𝓘(ℝ, ℝ) v x (X x) := by
  have d1 := hφ.hasDerivAt_comp (hu.mdifferentiable (by simp)) x 0
  have d2 := hφ.hasDerivAt_comp (hv.mdifferentiable (by simp)) x 0
  rw [hφ.map_zero] at d1 d2
  have dc : HasDerivAt (fun t => ramp ((u (φ t x) - v (φ t x)) / η))
      (deriv ramp ((u x - v x) / η) * ((differential (𝓡 n) 𝓘(ℝ, ℝ) u x (X x) -
        differential (𝓡 n) 𝓘(ℝ, ℝ) v x (X x)) / η)) 0 :=
    HasDerivAt.comp_of_eq (h₂ := ramp) (0 : ℝ) (isRamp_ramp.hasDerivAt _)
      ((d1.fun_sub d2).div_const η) (by simp [hφ.map_zero])
  refine hφ.differential_eq_of_hasDerivAt (contMDiff_roundMin hu hv η)
    ((d1.fun_sub (dc.const_mul η)).congr_deriv ?_)
  field_simp
  ring

variable {P : Type*} [TopologicalSpace P]

/-- A family of smooth functions whose values and rates along the family of fields are jointly
continuous. -/
structure IsRatedFamily (X : P → M → EuclideanSpace ℝ (Fin n)) (u : P → M → ℝ) : Prop where
  /-- Each function is smooth. -/
  contMDiff : ∀ p, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (u p)
  /-- The values are continuous. -/
  continuous : Continuous fun q : P × M => u q.1 q.2
  /-- The rates are continuous. -/
  continuous_rate :
    Continuous fun q : P × M => differential (𝓡 n) 𝓘(ℝ, ℝ) (u q.1) q.2 (X q.1 q.2)

/-- A rated family of cuts. -/
structure IsCutFamily (X : P → M → EuclideanSpace ℝ (Fin n)) (u : P → M → ℝ) : Prop extends
    IsRatedFamily X u where
  /-- The zero levels are crossed upwards. -/
  pos : ∀ p x, u p x = 0 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (u p) x (X p x)

variable {X : P → M → EuclideanSpace ℝ (Fin n)} {φ : P → ℝ → M → M} {h u v : P → M → ℝ}

omit [IsManifold (𝓡 n) ∞ M] in
/-- Each member of a family of cuts is a cut. -/
theorem IsCutFamily.isFlowCut (hu : IsCutFamily X u) (p : P) : IsFlowCut (X p) (u p) :=
  ⟨hu.contMDiff p, hu.pos p⟩

/-- A perturbation of a rated family is rated. -/
theorem IsRatedFamily.add_mul (hu : IsRatedFamily X u) (hv : IsRatedFamily X v)
    (hφ : ∀ p, IsFlowOf (φ p) (X p)) {c : P → ℝ} (hc : Continuous c) :
    IsRatedFamily X fun p x => u p x + c p * v p x where
  contMDiff p := (hu.contMDiff p).add (contMDiff_const.mul (hv.contMDiff p))
  continuous := hu.continuous.add ((hc.comp continuous_fst).mul hv.continuous)
  continuous_rate := by
    simp only [fun p x => differential_add_mul (hφ p) (hu.contMDiff p) (hv.contMDiff p) (c p) x]
    exact hu.continuous_rate.add ((hc.comp continuous_fst).mul hv.continuous_rate)

/-- A smooth function is a rated family along a constant family of smooth fields. -/
theorem isRatedFamily_const {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) :
    IsRatedFamily (fun _ : P => X) fun _ => u :=
  ⟨fun _ => hu, hu.continuous.comp continuous_snd,
    (continuous_differential_apply hX hu).comp continuous_snd⟩

/-- A cut is a family of cuts along a constant family of smooth fields. -/
theorem isCutFamily_const {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {u : M → ℝ} (hu : IsFlowCut X u) : IsCutFamily (fun _ : P => X) fun _ => u :=
  ⟨isRatedFamily_const hX hu.contMDiff, fun _ => hu.pos⟩

/-- Moved far back along a convergent flow, a cut is positive on a compact set whose orbits all end
above it. -/
theorem IsConvergentFlow.exists_forall_pos {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}
    (hflow : IsConvergentFlow X φ) {v : M → ℝ} (hv : IsFlowCut X v) {A : Set M} (hA : IsCompact A)
    (hpos : ∀ y ∈ A, ∀ b, X b = 0 → Tendsto (fun t => φ t y) atTop (𝓝 b) → 0 < v b) :
    ∃ S : ℝ, ∀ s, S ≤ s → ∀ y ∈ A, 0 < v (φ s y) := by
  obtain ⟨F, hF⟩ := hA.elim_finite_subcover (fun s : ℝ => {y | 0 < v (φ s y)})
    (fun s => isOpen_lt continuous_const (hv.contMDiff.continuous.comp
      (hflow.isFlow.continuous.comp (continuous_const.prodMk continuous_id)))) fun y hy => by
      obtain ⟨b, hb, htb⟩ := hflow.exists_tendsto_atTop y
      obtain ⟨s, hs⟩ := (((hv.contMDiff.continuous.tendsto b).comp htb).eventually
        (eventually_gt_nhds (hpos y hy b hb htb))).exists
      exact mem_iUnion.2 ⟨s, hs⟩
  obtain ⟨S, hS⟩ := F.finite_toSet.bddAbove
  refine ⟨S, fun s hs y hy => ?_⟩
  obtain ⟨r, hr, hry : 0 < v (φ r y)⟩ := mem_iUnion₂.1 (hF hy)
  rcases (show r ≤ s from (hS hr).trans hs).eq_or_lt with rfl | hlt
  · exact hry
  · exact hv.pos_of_lt hflow.isFlow hry.le hlt

/-- A point not below a cut has the end of its orbit above it. -/
theorem IsConvergentFlow.pos_of_tendsto {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}
    (hflow : IsConvergentFlow X φ) {v : M → ℝ} (hv : IsFlowCut X v) {y b : M} (hy : 0 ≤ v y)
    (hb : X b = 0) (hlim : Tendsto (fun t => φ t y) atTop (𝓝 b)) : 0 < v b := by
  refine (hv.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun hneg => ?_
  obtain ⟨t, ht, ht0⟩ := ((((hv.contMDiff.continuous.tendsto b).comp hlim).eventually
    (eventually_lt_nhds hneg)).and (eventually_gt_atTop 0)).exists
  exact ((hv.pos_of_lt hflow.isFlow (s := 0) (by rwa [hflow.isFlow.map_zero]) ht0).trans ht).false

variable [CompactSpace P] [CompactSpace M]

/-- Adding a small multiple of a rated family to a family of cuts leaves cuts with the same signs at
the zeros. -/
theorem IsCutFamily.eventually_add_mul (hh : IsCutFamily X h) (hv : IsRatedFamily X v)
    (hφ : ∀ p, IsFlowOf (φ p) (X p)) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∀ p, IsFlowCut (X p) (fun x => h p x + c * v p x) ∧
      ∀ x, X p x = 0 → (h p x + c * v p x < 0 ↔ h p x < 0) := by
  have hF : Continuous fun z : ℝ × P × M => h z.2.1 z.2.2 + z.1 * v z.2.1 z.2.2 :=
    (hh.continuous.comp continuous_snd).add
      (continuous_fst.mul (hv.continuous.comp continuous_snd))
  have hR : Continuous fun z : ℝ × P × M =>
      differential (𝓡 n) 𝓘(ℝ, ℝ) (h z.2.1) z.2.2 (X z.2.1 z.2.2) +
        z.1 * differential (𝓡 n) 𝓘(ℝ, ℝ) (v z.2.1) z.2.2 (X z.2.1 z.2.2) :=
    (hh.continuous_rate.comp continuous_snd).add
      (continuous_fst.mul (hv.continuous_rate.comp continuous_snd))
  have key : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ q ∈ (univ : Set (P × M)),
      (h q.1 q.2 + c * v q.1 q.2 = 0 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (h q.1) q.2 (X q.1 q.2) +
        c * differential (𝓡 n) 𝓘(ℝ, ℝ) (v q.1) q.2 (X q.1 q.2)) ∧
      (X q.1 q.2 = 0 → (h q.1 q.2 + c * v q.1 q.2 < 0 ↔ h q.1 q.2 < 0)) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
    have hfst : Continuous fun z : ℝ × P × M => h z.2.1 z.2.2 :=
      hh.continuous.comp continuous_snd
    rcases lt_trichotomy (h q.1 q.2) 0 with hneg | hz | hpos
    · filter_upwards [(hF.tendsto (0, q)).eventually (eventually_lt_nhds (by simpa using hneg)),
        (hfst.tendsto (0, q)).eventually (eventually_lt_nhds hneg)] with z h1 h2
      exact ⟨fun h0 => absurd h0 h1.ne, fun _ => iff_of_true h1 h2⟩
    · have hr := hh.pos q.1 q.2 hz
      filter_upwards [(hR.tendsto (0, q)).eventually (eventually_gt_nhds (by simpa using hr)),
        ((hh.continuous_rate.comp continuous_snd).tendsto ((0 : ℝ), q)).eventually
          (eventually_gt_nhds (by simpa using hr))] with z h1 h2
      refine ⟨fun _ => h1, fun h0 => absurd h2 ?_⟩
      simp [h0]
    · filter_upwards [(hF.tendsto (0, q)).eventually (eventually_gt_nhds (by simpa using hpos)),
        (hfst.tendsto (0, q)).eventually (eventually_gt_nhds hpos)] with z h1 h2
      exact ⟨fun h0 => absurd h0 h1.ne', fun _ => iff_of_false h1.asymm h2.asymm⟩
  filter_upwards [key] with c hc p
  refine ⟨⟨(hh.contMDiff p).add (contMDiff_const.mul (hv.contMDiff p)), fun x hx => ?_⟩,
    fun x hx => (hc (p, x) trivial).2 hx⟩
  rw [differential_add_mul (hφ p) (hh.contMDiff p) (hv.contMDiff p)]
  exact (hc (p, x) trivial).1 hx

/-- The rounded minima of two families of cuts are cuts for a small radius, below the zeros below
either of the two. -/
theorem IsCutFamily.eventually_roundMin (hu : IsCutFamily X u) (hv : IsCutFamily X v)
    (hφ : ∀ p, IsFlowOf (φ p) (X p)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p, IsFlowCut (X p) (fun x => roundMin η (u p x) (v p x)) ∧
      ∀ x, X p x = 0 → (roundMin η (u p x) (v p x) < 0 ↔ u p x < 0 ∨ v p x < 0) := by
  have key : ∀ {w : P → M → ℝ}, IsCutFamily X w → ∀ᶠ η in 𝓝 (0 : ℝ), ∀ q ∈ (univ : Set (P × M)),
      (w q.1 q.2 ∈ Icc 0 η → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (w q.1) q.2 (X q.1 q.2)) ∧
      (X q.1 q.2 = 0 → w q.1 q.2 ∉ Icc 0 η) := by
    intro w hw
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
    have hval : Continuous fun z : ℝ × P × M => w z.2.1 z.2.2 := hw.continuous.comp continuous_snd
    rcases lt_trichotomy (w q.1 q.2) 0 with hneg | hz | hpos
    · filter_upwards [(hval.tendsto (0, q)).eventually (eventually_lt_nhds hneg)] with z h1
      exact ⟨fun hm => absurd hm.1 h1.not_ge, fun _ hm => absurd hm.1 h1.not_ge⟩
    · filter_upwards [((hw.continuous_rate.comp continuous_snd).tendsto ((0 : ℝ), q)).eventually
        (eventually_gt_nhds (by simpa using hw.pos q.1 q.2 hz))] with z h1
      refine ⟨fun _ => h1, fun h0 => absurd h1 ?_⟩
      simp [h0]
    · filter_upwards [(continuous_fst.continuousAt (x := ((0 : ℝ), q))).eventually_lt
        hval.continuousAt hpos] with z h1
      exact ⟨fun hm => absurd hm.2 h1.not_ge, fun _ hm => absurd hm.2 h1.not_ge⟩
  filter_upwards [(key hu).filter_mono nhdsWithin_le_nhds,
    (key hv).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with η hu' hv' (hη : 0 < η) p
  refine ⟨⟨contMDiff_roundMin (hu.contMDiff p) (hv.contMDiff p) η, fun x hx => ?_⟩,
    fun x hx => ?_⟩
  · rw [differential_roundMin (hφ p) (hu.contMDiff p) (hv.contMDiff p) hη.ne']
    set c := deriv ramp ((u p x - v p x) / η) with hc
    obtain ⟨hc0, hc1⟩ := isRamp_ramp.deriv_mem ((u p x - v p x) / η)
    have hA : c ≠ 1 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (u p) x (X p x) := fun h1 =>
      (hu' (p, x) trivial).1 (mem_Icc_of_deriv_ne_one hη h1 hx)
    have hB : c ≠ 0 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (v p) x (X p x) := fun h1 =>
      (hv' (p, x) trivial).1 (mem_Icc_of_deriv_ne_zero hη h1 hx)
    rcases eq_or_ne c 1 with h1 | h1
    · simpa [h1] using hB (by simp [h1])
    rcases eq_or_ne c 0 with h0 | h0
    · simpa [h0] using hA h1
    exact add_pos (mul_pos (sub_pos.2 (lt_of_le_of_ne hc1 h1)) (hA h1))
      (mul_pos (lt_of_le_of_ne hc0 h0.symm) (hB h0))
  · constructor
    · intro h0
      by_contra! hcon
      have h1 : η < u p x :=
        lt_of_not_ge fun hle => (hu' (p, x) trivial).2 hx ⟨hcon.1, hle⟩
      have h2 : η < v p x :=
        lt_of_not_ge fun hle => (hv' (p, x) trivial).2 hx ⟨hcon.2, hle⟩
      linarith [min_sub_le_roundMin hη (u := u p x) (v := v p x), lt_min h1 h2]
    · rintro (h0 | h0)
      · exact (roundMin_le_left hη).trans_lt h0
      · exact (roundMin_le_right hη).trans_lt h0

end HandleCalculus.Trisect

end
