/-
Unit sections over an orbifold which are combinations of one and a given section near a compact set.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallReducible
import Canon.Lemmas.Quaternion.FourRotation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.UnitSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Combinations of one and a given section

Let `ν` be an imaginary section of norm one of a bundle of quaternion algebras over an orbifold,
and let a section `u` of norm one be a combination of `1` and `ν` at the points of a compact set.
Let the orbifold be mapped smoothly to a vector space, so that the compact set is embedded.  After a
small change near the compact set, `u` is `α + β ν` there, and the functions `α` and `β` are smooth
on the vector space.

## Main results

* `FurtherProofs.Orbifold.exists_contDiff_abs_sub_lt`: continuous functions on the compact set are
  close to smooth functions on the vector space.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_eq_add_smul_of_isTwistedAt`: at the points with
  a twisted fibre each section is a combination of `1` and `ν`.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isSmoothAt_eq_add_smul`: the change near the
  compact set.
-/

open scoped ContDiff Manifold Quaternion Topology RealInnerProductSpace
open Set Filter
open FarTopology.InstantonClosed (eq_inner_smul_of_commute)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **Continuous functions** on a compact set which is embedded into a vector space are close to
smooth functions on the vector space. -/
theorem exists_contDiff_abs_sub_lt {X : Type*} [TopologicalSpace X] [T2Space X] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A : Set X} (hA : IsCompact A)
    {r : X → V} (hr : ContinuousOn r A) (hrA : InjOn r A) {a : X → ℝ} (ha : ContinuousOn a A)
    {ε : ℝ} (hε : 0 < ε) : ∃ α : V → ℝ, ContDiff ℝ ∞ α ∧ ∀ x ∈ A, |α (r x) - a x| < ε := by
  let t (y : V) : Set ℝ := {c | ∀ x ∈ A, r x = y → |c - a x| < ε}
  have ht (y : V) : Convex ℝ (t y) := by
    have h1 : t y = ⋂ (x : X) (_ : x ∈ A) (_ : r x = y), Metric.ball (a x) ε := by
      ext c
      simp [t, Real.dist_eq]
    rw [h1]
    exact convex_iInter fun x => convex_iInter fun _ => convex_iInter fun _ => convex_ball _ _
  have hloc (y : V) : ∃ c : ℝ, ∀ᶠ z in 𝓝 y, c ∈ t z := by
    by_cases hy : y ∈ r '' A
    · obtain ⟨x₀, hx₀, rfl⟩ := hy
      have h1 : IsCompact (A ∩ {x | ε ≤ |a x₀ - a x|}) := hA.of_isClosed_subset
        ((continuousOn_const.sub ha).abs.preimage_isClosed_of_isClosed hA.isClosed isClosed_Ici)
        inter_subset_left
      have h2 := (h1.image_of_continuousOn (hr.mono inter_subset_left)).isClosed.isOpen_compl
      refine ⟨a x₀, eventually_of_mem (h2.mem_nhds ?_) fun z hz x hx hxz =>
        not_le.1 fun h3 => hz ⟨x, ⟨hx, h3⟩, hxz⟩⟩
      rintro ⟨x, ⟨hx, h3⟩, h4⟩
      obtain rfl := hrA hx hx₀ h4
      exact hε.not_ge (h3.trans_eq (by rw [sub_self, abs_zero]))
    · exact ⟨0, eventually_of_mem ((hA.image_of_continuousOn hr).isClosed.isOpen_compl.mem_nhds hy)
        fun z hz x hx hxz => absurd ⟨x, hx, hxz⟩ hz⟩
  obtain ⟨α, hα⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, V) ht hloc
  exact ⟨α, α.contMDiff.contDiff, fun x hx => hα (r x) x hx rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **At a twisted point** the values of smooth sections are combinations of `1` and the value of an
imaginary section of norm one. -/
theorem QuaternionBundle.exists_eq_add_smul_of_isTwistedAt {F : QuaternionBundle T} {x : X}
    (h : F.IsTwistedAt x) {u ν : X → ℍ[ℝ]} (hu : F.IsSmoothAt u x) (hν : F.IsSmoothAt ν x)
    (h0 : (ν x).re = 0) (h1 : ‖ν x‖ = 1) : ∃ a b : ℝ, u x = a + b • ν x := by
  obtain ⟨v, hv⟩ := h
  have hi : ν x * ν x = -1 := Quaternion.mul_self_eq_neg_one h0 h1
  have hi' (q : ℍ[ℝ]) : ν x * (ν x * q) = -q := by rw [← mul_assoc, hi, neg_one_mul]
  have key {q : ℍ[ℝ]} (hq : q * ν x = ν x * q) : ∃ a b : ℝ, q = a + b • ν x := by
    have h2 : (q - (q.re : ℍ[ℝ])) * ν x = ν x * (q - (q.re : ℍ[ℝ])) := by
      rw [sub_mul, mul_sub, hq, Quaternion.coe_commutes]
    exact ⟨q.re, _, sub_eq_iff_eq_add'.1 (eq_inner_smul_of_commute (by simp) h0 h1 h2)⟩
  by_contra hne
  -- the part of `u` which anticommutes with `ν`
  set w : X → ℍ[ℝ] := fun y => u y + ν y * (u y * ν y)
  have hw0 : w x ≠ 0 := fun hw => hne <| key <| by
    have h2 := congrArg (ν x * ·) hw
    simp only [w, mul_add, hi', mul_zero] at h2
    exact (add_neg_eq_zero.1 h2).symm
  have hwν : w x * ν x = -(ν x * w x) := by
    simp only [w, mul_add, add_mul, hi', mul_assoc, hi, mul_neg, mul_one]
    abel
  obtain ⟨a, b, h2⟩ := key (q := v - ν x * (v * ν x)) (by
    simp only [mul_sub, sub_mul, hi', mul_assoc, hi, mul_neg, mul_one]
    abel)
  have hwν' : (w x)⁻¹ * ν x = -(ν x * (w x)⁻¹) := by
    have h3 := congrArg ((w x)⁻¹ * · * (w x)⁻¹) hwν
    simp only [mul_neg, neg_mul, mul_assoc, mul_inv_cancel₀ hw0, mul_one,
      inv_mul_cancel_left₀ hw0] at h3
    rw [h3, neg_neg]
  have hm : (v + ν x * (v * ν x)) * ν x = -(ν x * (v + ν x * (v * ν x))) := by
    simp only [mul_add, add_mul, hi', mul_assoc, hi, mul_neg, mul_one]
    abel
  obtain ⟨c, d, h3⟩ := key (q := (v + ν x * (v * ν x)) * (w x)⁻¹) (by
    rw [mul_assoc, hwν', mul_neg, ← mul_assoc, hm, neg_mul, neg_neg, mul_assoc])
  have hone : F.IsSmoothAt (fun _ => 1) x := isSmooth_one.isSmoothAt x
  have hr (r : ℝ) : IsSmoothFunctionAt I (fun _ => r) x :=
    (isSmoothFunction_const r).isSmoothFunctionAt x
  have hab (a b : ℝ) : F.IsSmoothAt (fun y => a • 1 + b • ν y) x :=
    (MetricBundle.IsSmoothAt.smul (hr a) hone).add (.smul (hr b) hν)
  refine hv _ (MetricBundle.IsSmoothAt.smul (hr (1 / 2)) ((hab a b).add
    (isSmoothAt_mul (hab c d) (hu.add (isSmoothAt_mul hν (isSmoothAt_mul hu hν)))))) ?_
  have hcoe (c : ℝ) : (c : ℍ[ℝ]) = c • 1 := by simp [← Quaternion.coe_mul_eq_smul]
  have h4 := (mul_inv_eq_iff_eq_mul₀ hw0).1 h3
  show (1 / 2 : ℝ) • (a • 1 + b • ν x + (c • 1 + d • ν x) * w x) = v
  rw [← hcoe, ← hcoe, ← h2, ← h4]
  module

/-- **Combinations of one and a given section.**  The section `u` of norm one is a combination of
`1` and `ν` on the compact set `A`.  After a change in a compact part of `O` it is one near `A`, and
its coefficients are smooth functions on the vector space `V`. -/
theorem QuaternionBundle.exists_isSmoothAt_eq_add_smul [I.Boundaryless] [T2Space X]
    (F : QuaternionBundle T) {A O : Set X}
    (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) {u ν : X → ℍ[ℝ]}
    (hu : ∀ x ∈ O, F.IsSmoothAt u x ∧ ‖u x‖ = 1)
    (hν : ∀ x ∈ O, F.IsSmoothAt ν x ∧ (ν x).re = 0 ∧ ‖ν x‖ = 1)
    (h : ∀ x ∈ A, ∃ a b : ℝ, u x = a + b • ν x) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {r : X → V} (hr : IsSmoothFunction I r)
    (hrA : InjOn r A) :
    ∃ (u' : X → ℍ[ℝ]) (α β : V → ℝ) (K : Set X), IsCompact K ∧ K ⊆ O ∧
      (∀ x ∈ O, F.IsSmoothAt u' x ∧ ‖u' x‖ = 1) ∧ (∀ x ∉ K, u' x = u x) ∧
      ∀ᶠ x in 𝓝ˢ A, ContDiffAt ℝ ∞ α (r x) ∧ ContDiffAt ℝ ∞ β (r x) ∧
        α (r x) ^ 2 + β (r x) ^ 2 = 1 ∧ u' x = α (r x) + β (r x) • ν x := by
  classical
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  have hcoe (c : ℝ) : (c : ℍ[ℝ]) = c • 1 := by simp [← Quaternion.coe_mul_eq_smul]
  have hone (x : X) : F.IsSmoothAt (fun _ => 1) x := isSmooth_one.isSmoothAt x
  -- the coefficients on `A`
  have hsq (p q : ℍ[ℝ]) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (‖p + q‖ ^ 2 - 2) / 2 = ⟪p, q⟫ := by
    rw [norm_add_sq_real, hp, hq]
    ring
  have hc {v : X → ℍ[ℝ]} (hv : ∀ x ∈ O, F.IsSmoothAt v x ∧ ‖v x‖ = 1) :
      ContinuousOn (fun x => ⟪v x, u x⟫) A := fun x hx =>
    ((((((hv x (hAO hx)).1.add (hu x (hAO hx)).1).continuousAt_norm.pow 2).sub
      continuousAt_const).div_const 2).congr (eventually_of_mem (hO.mem_nhds (hAO hx)) fun y hy =>
        hsq _ _ (hv y hy).2 (hu y hy).2)).continuousWithinAt
  obtain ⟨α₀, hα₀, hα⟩ := exists_contDiff_abs_sub_lt hA hr.continuous.continuousOn hrA
    (hc fun x _ => ⟨hone x, norm_one⟩) (ε := 1 / 4) (by norm_num)
  obtain ⟨β₀, hβ₀, hβ⟩ := exists_contDiff_abs_sub_lt hA hr.continuous.continuousOn hrA
    (hc fun x hx => ⟨(hν x hx).1, (hν x hx).2.2⟩) (ε := 1 / 4) (by norm_num)
  set s : X → ℍ[ℝ] := fun x => α₀ (r x) • 1 + β₀ (r x) • ν x
  have hφ {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : X) : IsSmoothFunctionAt I (fun y => φ (r y)) x :=
    ContMDiffAt.comp (g := φ) (f := r ∘ proj) _ hφ.contMDiff.contMDiffAt (hr _)
  have hs (x : X) (hx : x ∈ O) : F.IsSmoothAt s x :=
    (MetricBundle.IsSmoothAt.smul (hφ hα₀ x) (hone x)).add (.smul (hφ hβ₀ x) (hν x hx).1)
  have hs2 (x : X) (hx : x ∈ O) : ‖s x‖ ^ 2 = α₀ (r x) ^ 2 + β₀ (r x) ^ 2 := by
    have h1 : ⟪(1 : ℍ[ℝ]), ν x⟫ = 0 := by simp [Quaternion.inner_def, (hν x hx).2.1]
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, h1, norm_one,
      (hν x hx).2.2]
    simp
  set d : X → ℍ[ℝ] := fun x => s x + (-1 : ℝ) • u x
  have hd (x : X) (hx : x ∈ O) : F.IsSmoothAt d x := (hs x hx).add
    (.smul ((isSmoothFunction_const (-1 : ℝ)).isSmoothFunctionAt x) (hu x hx).1)
  have hd' (x : X) (hx : x ∈ A) : ‖d x‖ < 1 / 2 := by
    obtain ⟨a, b, h1⟩ := h x hx
    obtain ⟨-, h2, h3⟩ := hν x (hAO hx)
    have h4 : ⟪(1 : ℍ[ℝ]), u x⟫ = a := by simp [Quaternion.inner_def, h1, h2]
    have h5 : ⟪ν x, u x⟫ = b := by
      rw [h1, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, h3]
      simp [Quaternion.inner_def, h2]
    have h6 : d x = (α₀ (r x) - a) • 1 + (β₀ (r x) - b) • ν x := by
      simp only [d, s, h1, hcoe]
      module
    have h7 := hα x hx
    have h8 := hβ x hx
    rw [h4] at h7
    rw [h5] at h8
    rw [h6]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, norm_one, h3, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  -- the change near `A`
  obtain ⟨O₁, hO₁, hAO₁, hO₁d⟩ : ∃ O₁ : Set X, IsOpen O₁ ∧ A ⊆ O₁ ∧
      O₁ ⊆ {x | x ∈ O ∧ ‖d x‖ < 1 / 2} := mem_nhdsSet_iff_exists.1 <|
    mem_nhdsSet_iff_forall.2 fun x hx => inter_mem (hO.mem_nhds (hAO hx))
      ((hd x (hAO hx)).continuousAt_norm.eventually_lt continuousAt_const (hd' x hx))
  obtain ⟨K, hK, hAK, hKO⟩ := exists_compact_between hA hO₁ hAO₁
  obtain ⟨χ, hχ, hχ0, hχ1, hχI⟩ := exists_isSmoothFunction_zero_one_nhds I
    isOpen_interior.isClosed_compl hA.isClosed (disjoint_compl_left_iff_subset.2 hAK)
  have hχK {x : X} (hx : x ∉ K) : χ x = 0 :=
    hχ0.self_of_nhdsSet x fun h => hx (interior_subset h)
  set t : X → ℍ[ℝ] := fun x => u x + χ x • d x
  have ht (x : X) (hx : x ∈ O) : F.IsSmoothAt t x :=
    (hu x hx).1.add (.smul (hχ.isSmoothFunctionAt x) (hd x hx))
  have htK {x : X} (hx : x ∉ K) : t x = u x := by simp [t, hχK hx]
  have ht0 (x : X) (hx : x ∈ O) : t x ≠ 0 := by
    by_cases hxK : x ∈ K
    · have h1 : ‖χ x • d x‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (hχI x).1]
        nlinarith [(hχI x).2, (hO₁d (hKO hxK)).2, norm_nonneg (d x), (hχI x).1]
      intro h0
      rw [← norm_neg, ← eq_neg_of_add_eq_zero_left h0, (hu x hx).2] at h1
      exact h1.false
    · rw [htK hxK]
      exact norm_ne_zero_iff.1 ((hu x hx).2.trans_ne one_ne_zero)
  refine ⟨fun x => if x ∈ K then ‖t x‖⁻¹ • t x else u x,
    fun p => α₀ p / √(α₀ p ^ 2 + β₀ p ^ 2), fun p => β₀ p / √(α₀ p ^ 2 + β₀ p ^ 2), K, hK,
    hKO.trans fun x hx => (hO₁d hx).1, fun x hx => ?_, fun x hx => if_neg hx, ?_⟩
  · have h1 : (fun y => if y ∈ K then ‖t y‖⁻¹ • t y else u y) =ᶠ[𝓝 x] fun y => ‖t y‖⁻¹ • t y := by
      filter_upwards [hO.mem_nhds hx] with y hy
      split_ifs with hyK
      · rfl
      · rw [htK hyK, (hu y hy).2, inv_one, one_smul]
    have h2 : F.IsSmoothAt (fun y => ‖t y‖⁻¹ • t y) x :=
      (InstantonKnot.MetricBundle.IsSmoothAt.inv_norm_smul (F := F.onCover.toMetricBundle)
        (u := t ∘ proj) (ht x hx) (by rw [Function.comp_apply, proj_lift]; exact ht0 x hx)).2
    refine ⟨h2.congr_of_eventuallyEq h1, ?_⟩
    rw [h1.self_of_nhds]
    exact norm_smul_inv_norm (𝕜 := ℝ) (ht0 x hx)
  · filter_upwards [hχ1, isOpen_interior.mem_nhdsSet.2 hAK] with x hx hxK
    have hxK' := interior_subset hxK
    have hxO := (hO₁d (hKO hxK')).1
    have h1 : t x = s x := by simp [t, d, hx]
    have h2 := hs2 x hxO
    have h3 : 0 < α₀ (r x) ^ 2 + β₀ (r x) ^ 2 := h2 ▸ pow_pos (norm_pos_iff.2 (h1 ▸ ht0 x hxO)) 2
    have h4 {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) :
        ContDiffAt ℝ ∞ (fun p => φ p / √(α₀ p ^ 2 + β₀ p ^ 2)) (r x) :=
      hφ.contDiffAt.div (((hα₀.pow 2).add (hβ₀.pow 2)).contDiffAt.sqrt h3.ne')
        (Real.sqrt_ne_zero'.2 h3)
    refine ⟨h4 hα₀, h4 hβ₀, ?_, ?_⟩
    · rw [div_pow, div_pow, Real.sq_sqrt h3.le, ← add_div, div_self h3.ne']
    · rw [if_pos hxK', h1, (Real.sqrt_eq_iff_eq_sq h3.le (norm_nonneg (s x))).2 h2.symm]
      simp only [s, hcoe, div_eq_inv_mul]
      module

end FurtherProofs.Orbifold
