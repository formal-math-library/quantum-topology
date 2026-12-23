/-
Flat connections from locally constant cocycles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Bianchi
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Patching
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TwistedExtension

/-!
# Flat connections from locally constant cocycles

A connection has gauges on the members of a covering, and their transition functions are close to a
cocycle which is locally constant. Then a flat connection is close to the connection: averages of
the gauges, corrected by the cocycle, trivialise it.

## Main definitions

* `FurtherProofs.PropertyP.IsFlatCocycle q U c`: locally constant cocycles.

## Main results

* `FurtherProofs.PropertyP.IsFlatCocycle.exists_flat`: the flat connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The functions `c k m` are a cocycle on the covering `U`: twisted, locally constant, with values
in the unit quaternions. -/
structure IsFlatCocycle {M G ν : Type*} [TopologicalSpace M] [Group G] [MulAction G M]
    (q : G → ℍ[ℝ]) (U : ν → Set M) (c : ν → ν → M → ℍ[ℝ]) : Prop where
  isTwisted (k m : ν) : IsTwisted q (c k m)
  norm_eq_one {k m : ν} {x : M} (hk : x ∈ U k) (hm : x ∈ U m) : ‖c k m x‖ = 1
  eventually_eq {k m : ν} {x : M} (hk : x ∈ U k) (hm : x ∈ U m) : ∀ᶠ y in 𝓝 x, c k m y = c k m x
  mul_eq {a k m : ν} {x : M} (ha : x ∈ U a) (hk : x ∈ U k) (hm : x ∈ U m) :
    c a k x * c k m x = c a m x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Local

variable {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]} {c f f' u : M → ℍ[ℝ]}
  {x : M}

/-- A gauge corrected by a locally constant function carries the zero form to `A` up to the form of
`A` in this gauge. -/
theorem norm_defect_mul_inv (hc : ∀ᶠ y in 𝓝 x, c y = c x) (hc1 : ‖c x‖ = 1)
    (hu : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x) (hu1 : ‖u x‖ = 1) (i : ι) :
    ‖defect e 0 A (fun y => c y * (u y)⁻¹) i x‖ = ‖gaugeTransform e u A i x‖ := by
  have hc' : c =ᶠ[𝓝 x] fun _ => c x := hc
  have hcd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) c x :=
    mdifferentiableAt_const.congr_of_eventuallyEq hc'
  have hd : frameDeriv e i c x = 0 := by
    rw [frameDeriv, hc'.mfderiv_eq, mfderiv_const]
    rfl
  have hu0 : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1])
  rw [defect_mul (B := gaugeTransform e u A) hcd
    ((contMDiffAt_inv hu hu0).mdifferentiableAt (by simp)),
    defect_gaugeTransform_inv (hu.mdifferentiableAt (by simp)) hu0, mul_zero, add_zero, defect, hd]
  simp [hu1, hc1]

/-- Constant factors do not change the transform of the zero form. -/
theorem gaugeTransform_zero_const_mul {z : ℍ[ℝ]} (hz : z ≠ 0) (hf : f' =ᶠ[𝓝 x] fun y => z * f y)
    (hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) (i : ι) :
    gaugeTransform e f' 0 i x = gaugeTransform e f 0 i x := by
  have h1 := frameDeriv_clm_apply e i (ContinuousLinearMap.mul ℝ ℍ[ℝ] z) hd
  simp only [ContinuousLinearMap.mul_apply'] at h1
  rw [gaugeTransform_congr hf, gaugeTransform, gaugeTransform, h1]
  simp only [Pi.zero_apply, mul_zero, zero_mul, zero_add, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left₀ hz]

end Local

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {ν : Type*} [Fintype ν]
  {U : ν → Set M} {w : ν → M → ℝ} {c : ν → ν → M → ℍ[ℝ]} {u : ν → M → ℍ[ℝ]} {x : M} {a b : ν}

/-- The average of the gauges `u`, corrected by the cocycle `c`: a function which trivialises a flat
connection on the `a`-th member of the covering. -/
def cocycleAverage (w : ν → M → ℝ) (c : ν → ν → M → ℍ[ℝ]) (u : ν → M → ℍ[ℝ]) (a : ν) (x : M) :
    ℍ[ℝ] :=
  ‖∑ k, w k x • (c a k x * (u k x)⁻¹)‖⁻¹ • ∑ k, w k x • (c a k x * (u k x)⁻¹)

/-- The averages are twisted. -/
theorem IsFlatCocycle.isTwisted_cocycleAverage (h : IsFlatCocycle q U c) (hq : ∀ g, ‖q g‖ = 1)
    (hw : ∀ k (g : G) (x : M), w k (g • x) = w k x) (hu : ∀ k, IsTwisted q (u k)) (a : ν) :
    IsTwisted q (cocycleAverage w c u a) := fun g x => by
  have h0 : ∀ g, q g ≠ 0 := fun g => norm_ne_zero_iff.1 (by simp [hq g])
  have h1 : ∑ k, w k (g • x) • (c a k (g • x) * (u k (g • x))⁻¹) =
      q g * (∑ k, w k x • (c a k x * (u k x)⁻¹)) * (q g)⁻¹ :=
    IsTwisted.sum (fun k _ => ((h.isTwisted a k).mul h0 (hu k).inv).smul (hw k)) g x
  rw [cocycleAverage, h1, cocycleAverage]
  simp [hq g]

/-- The averages on two members of the covering differ by the cocycle. -/
theorem IsFlatCocycle.cocycleAverage_eq (h : IsFlatCocycle q U c) (hw : ∀ k, tsupport (w k) ⊆ U k)
    (ha : x ∈ U a) (hb : x ∈ U b) :
    cocycleAverage w c u b x = c b a x * cocycleAverage w c u a x := by
  have h1 : ∑ k, w k x • (c b k x * (u k x)⁻¹) =
      c b a x * ∑ k, w k x • (c a k x * (u k x)⁻¹) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : x ∈ tsupport (w k)
    · rw [← h.mul_eq hb ha (hw k hk), mul_smul_comm, mul_assoc]
    · simp [image_eq_zero_of_notMem_tsupport hk]
  rw [cocycleAverage, cocycleAverage, h1, norm_mul, h.norm_eq_one hb ha, one_mul, mul_smul_comm]

variable {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]}

/-- **The averages nearly carry the zero form to `A`.** -/
theorem IsFlatCocycle.norm_defect_cocycleAverage_le (h : IsFlatCocycle q U c)
    (hA : ∀ i, (A i x).re = 0) (hw : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (w k) ∧ (∀ x, 0 ≤ w k x) ∧
      tsupport (w k) ⊆ U k) (hw1 : ∀ᶠ y in 𝓝 x, ∑ k, w k y = 1)
    (hu : ∀ k, ∀ x ∈ U k, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (u k) x ∧ ‖u k x‖ = 1) {δ : ℝ}
    (hδ : δ ≤ 1 / 2) (huc : ∀ k m, x ∈ tsupport (w k) → x ∈ tsupport (w m) →
      ‖(u k x)⁻¹ * u m x - c k m x‖ ≤ δ) (ha : x ∈ U a) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (cocycleAverage w c u a) x ∧ ‖cocycleAverage w c u a x‖ = 1 ∧ ∀ i,
      ‖defect e 0 A (cocycleAverage w c u a) i x‖ ≤ 2 *
        (∑ k, w k x * ‖gaugeTransform e (u k) A i x‖ + (∑ k, ‖frameDeriv e i (w k) x‖) * δ) := by
  have hne : ∀ {z : ℍ[ℝ]}, ‖z‖ = 1 → z ≠ 0 := fun hz => norm_ne_zero_iff.1 (by simp [hz])
  have hU : ∀ k, x ∈ tsupport (w k) → x ∈ U k := fun k hk => (hw k).2.2 hk
  obtain ⟨h1, h2, h3⟩ := norm_defect_average_le (e := e) (A := 0) (B := A) (w := w)
    (f := fun k y => c a k y * (u k y)⁻¹) hδ (fun i => by simp) hA (fun k => (hw k).1)
    (fun k => (hw k).2.1 x) hw1 (fun k hk => by
      obtain ⟨h2, h3⟩ := hu k x (hU k hk)
      exact ⟨contMDiffAt_mul (contMDiffAt_const.congr_of_eventuallyEq
        (h.eventually_eq ha (hU k hk))) (contMDiffAt_inv h2 (hne h3)), by
          simp [h3, h.norm_eq_one ha (hU k hk)]⟩) fun k m hk hm => by
      obtain ⟨-, h2⟩ := hu k x (hU k hk)
      obtain ⟨-, h3⟩ := hu m x (hU m hm)
      have h4 : c a k x * (u k x)⁻¹ - c a m x * (u m x)⁻¹ =
          c a k x * ((u k x)⁻¹ * u m x - c k m x) * (u m x)⁻¹ := by
        rw [← h.mul_eq ha (hU k hk) (hU m hm), mul_sub, sub_mul, mul_assoc, mul_assoc,
          mul_assoc (u k x)⁻¹, mul_inv_cancel₀ (hne h3), mul_one]
      rw [h4, norm_mul, norm_mul, norm_inv, h3, inv_one, mul_one, h.norm_eq_one ha (hU k hk),
        one_mul]
      exact huc k m hk hm
  have h4 : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) (∑ k, w k x • (c a k x * (u k x)⁻¹)) :=
    ((contDiffAt_norm ℝ h2).inv (norm_ne_zero_iff.2 h2)).smul contDiffAt_id
  refine ⟨h4.comp_contMDiffAt (f := fun y => ∑ k, w k y • (c a k y * (u k y)⁻¹)) h1,
    by simp [cocycleAverage, norm_smul, h2], fun i => (h3 i).trans ?_⟩
  gcongr 2 * (?_ + _)
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : x ∈ tsupport (w k)
  · obtain ⟨h5, h6⟩ := hu k x (hU k hk)
    rw [norm_defect_mul_inv (h.eventually_eq ha (hU k hk)) (h.norm_eq_one ha (hU k hk)) h5 h6]
  · simp [image_eq_zero_of_notMem_tsupport hk]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ)

/-- **A flat connection close to `A`**, where the functions `w` are a partition of unity and the
cut-off `χ` is one. -/
theorem IsFlatCocycle.exists_flat (h : IsFlatCocycle q U c) (ht : IsTwist e q)
    (hA : ∀ i x, (A i x).re = 0) (hU : ∀ k, IsOpen (U k)) (hw : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (w k) ∧
      (∀ x, 0 ≤ w k x) ∧ (∀ (g : G) (x : M), w k (g • x) = w k x) ∧ tsupport (w k) ⊆ U k)
    {O : Set M} (hO : IsOpen O) (hw1 : ∀ x ∈ O, ∑ k, w k x = 1) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχG : ∀ (g : G) (x : M), χ (g • x) = χ x) (hχO : tsupport χ ⊆ O)
    (hut : ∀ k, IsTwisted q (u k))
    (hu : ∀ k, ∀ x ∈ U k, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (u k) x ∧ ‖u k x‖ = 1) {δ : ℝ}
    (hδ : δ ≤ 1 / 2) (huc : ∀ k m, ∀ x ∈ O, x ∈ tsupport (w k) → x ∈ tsupport (w m) →
      ‖(u k x)⁻¹ * u m x - c k m x‖ ≤ δ) :
    ∃ B, IsConnection I q B ∧ ∀ x, (∀ᶠ y in 𝓝 x, χ y = 1) → (∀ i j, curvature he B i j x = 0) ∧
      ∀ i, ‖A i x - B i x‖ ≤ 2 * (∑ k, w k x * ‖gaugeTransform e (u k) A i x‖ +
        (∑ k, ‖frameDeriv e i (w k) x‖) * δ) := by
  set F := cocycleAverage w c u with hF
  have hwU : ∀ k, tsupport (w k) ⊆ U k := fun k => (hw k).2.2.2
  have hOU : ∀ a, IsOpen (O ∩ U a) := fun a => hO.inter (hU a)
  have key : ∀ a, ∀ x ∈ O ∩ U a, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (F a) x ∧ ‖F a x‖ = 1 ∧ ∀ i,
      ‖defect e 0 A (F a) i x‖ ≤ 2 * (∑ k, w k x * ‖gaugeTransform e (u k) A i x‖ +
        (∑ k, ‖frameDeriv e i (w k) x‖) * δ) := fun a x hx =>
    h.norm_defect_cocycleAverage_le (fun i => hA i x) (fun k => ⟨(hw k).1, (hw k).2.1, hwU k⟩)
      ((hO.eventually_mem hx.1).mono hw1) hu hδ (fun k m => huc k m x hx.1) hx.2
  have hFd : ∀ a, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (F a) (O ∩ U a) := fun a x hx =>
    (key a x hx).1.contMDiffWithinAt
  have hF1 : ∀ a, ∀ x ∈ O ∩ U a, ‖F a x‖ = 1 := fun a x hx => (key a x hx).2.1
  have hzero : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ((0 : ι → M → ℍ[ℝ]) i) := fun i => contMDiff_const
  have hex : ∀ x ∈ O, ∃ a, x ∈ O ∩ U a := fun x hx => by
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hw1 x hx).trans_ne one_ne_zero)
    exact ⟨a, hx, hwU a (subset_tsupport _ ha)⟩
  set B : ι → M → ℍ[ℝ] := fun i x => ∑ a, (χ x * w a x) • gaugeTransform e (F a) 0 i x with hB
  -- the flat connections on the members of the covering fit together
  have hBa : ∀ a, ∀ x ∈ O ∩ U a, ∀ i, B i x = χ x • gaugeTransform e (F a) 0 i x := by
    intro a x hx i
    have h1 : ∀ b, (χ x * w b x) • gaugeTransform e (F b) 0 i x =
        (χ x * w b x) • gaugeTransform e (F a) 0 i x := fun b => by
      by_cases hb : x ∈ tsupport (w b)
      · rw [gaugeTransform_zero_const_mul (norm_ne_zero_iff.1 (by
          rw [h.norm_eq_one (hwU b hb) hx.2]
          exact one_ne_zero)) (z := c b a x) (f := F a) ?_ ((key a x hx).1.mdifferentiableAt
            (by simp))]
        filter_upwards [(hU a).mem_nhds hx.2, (hU b).mem_nhds (hwU b hb),
          h.eventually_eq (hwU b hb) hx.2] with y hya hyb hy
        rw [← hy]
        exact h.cocycleAverage_eq hwU hya hyb
      · simp [image_eq_zero_of_notMem_tsupport hb]
    refine (Finset.sum_congr rfl fun b _ => h1 b).trans ?_
    rw [← Finset.sum_smul, ← Finset.mul_sum, hw1 x hx.1, mul_one]
  refine ⟨B, fun i => ⟨ContMDiff.sum fun a _ => ?_, fun x => ?_, IsTwisted.sum fun a _ g x => ?_⟩,
    fun x hx => ?_⟩
  · refine contMDiff_smul_gaugeTransform he (hOU a) (hFd a) (hF1 a) (hχ.mul (hw a).1) ?_ hzero i
    exact subset_inter ((tsupport_mul_subset_left).trans hχO) (tsupport_mul_subset_right.trans
      (hwU a))
  · by_cases hx : x ∈ O
    · obtain ⟨a, ha⟩ := hex x hx
      rw [hBa a x ha, Quaternion.re_smul, re_gaugeTransform_of_contMDiffOn (hOU a) (hFd a) (hF1 a)
        ha i (by simp), smul_zero]
    · have h1 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hχO h)
      simp [hB, h1]
  · rw [hχG, (hw a).2.2.1]
    by_cases hx : x ∈ O ∩ U a
    · have h1 : F a = fun y => q g * F a (g⁻¹ • y) * (q g)⁻¹ := funext fun y => by
        rw [← h.isTwisted_cocycleAverage ht.norm_eq_one (fun k => (hw k).2.2.1) hut a g,
          smul_inv_smul]
      conv_lhs => rw [h1]
      rw [ht.gaugeTransform_conj ((key a x hx).1.mdifferentiableAt (by simp)) isTwisted_zero g,
        mul_smul_comm, smul_mul_assoc]
    · have h1 : χ x * w a x = 0 := by
        by_contra h0
        exact hx ⟨hχO (subset_tsupport _ (left_ne_zero_of_mul h0)),
          hwU a (subset_tsupport _ (right_ne_zero_of_mul h0))⟩
      simp [h1]
  · have hxO : x ∈ O := hχO (subset_tsupport _ (hx.self_of_nhds.trans_ne one_ne_zero))
    obtain ⟨a, ha⟩ := hex x hxO
    have h1 : ∀ i, B i =ᶠ[𝓝 x] gaugeTransform e (F a) 0 i := fun i => by
      filter_upwards [hx, (hOU a).mem_nhds ha] with y hy hya
      rw [hBa a y hya, hy, one_smul]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [curvature_congr he h1, curvature_gaugeTransform_of_contMDiffOn he (hOU a) (hFd a) (hF1 a)
        ha hzero, curvature_zero, mul_zero, zero_mul]
    · rw [norm_sub_rev, (h1 i).self_of_nhds, norm_gaugeTransform_sub (hF1 a x ha)]
      exact (key a x ha).2.2 i

end FurtherProofs.PropertyP
