/-
Estimates of the gradient of a function of holonomies in a box.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.CutSpread
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FieldTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.DefectForm

/-!
# Gradients in a box

In a box, the gradient of an invariant function of the holonomies along one of the loops, multiplied
by a smooth function with compact support, is a one-form on the manifold that depends on the
connection.  The one-form, its derivative and the differences of its derivative are bounded by the
averages of the connections over the loops.

## Main definitions

* `FurtherProofs.InstantonKnot.LoopSystem.tori S`: the solid tori of the loops.
* `FurtherProofs.InstantonKnot.LoopSystem.average S b χ g`: averages over the loops.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.enorm_spread_fieldDeriv_le`: the derivative.
* `FurtherProofs.InstantonKnot.LoopSystem.enorm_mul_spread_field_sub_le`: approximate gauge
  transformations.
* `FurtherProofs.InstantonKnot.LoopSystem.orderSize_spread_field_le`,
  `FurtherProofs.InstantonKnot.LoopSystem.orderSize_spread_fieldDeriv_le`: covariant derivatives.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {F : QuaternionBundle T} {ι : Type} (S : LoopSystem F ι)

/-- The solid tori of the loops. -/
def tori : Set N := {x | ∃ j, ∃ p : ℝ × Plane, ‖p.2‖ ≤ 1 ∧ S.loop j p = x}

variable [Fintype ι] {k : ι} (b : Box T (S.loop k)) (χ : ℝ × Plane → ℝ)

/-- The averages of a function over the loops through the points of a part of a box. -/
def average (g : N → ℝ≥0∞) : N → ℝ≥0∞ :=
  (S.loop k '' tsupport χ).indicator fun x => ∑ j, ∫⁻ s in Icc 0 (4 * Real.pi + S.width),
    g (S.loop j (s, (b.map.invFun x).2))

variable {χ} (hχb : tsupport χ ⊆ b.map.source)
  (hχt : ∀ p ∈ tsupport χ, p.1 ∈ Icc Real.pi (4 * Real.pi + S.width))
  (hχS : ∀ p ∈ tsupport χ, p.2 ∈ S.core) {p : ℝ × Plane}
include hχb

omit [CompleteSpace E] in
theorem average_apply (g : N → ℝ≥0∞) (hp : p ∈ tsupport χ) : S.average b χ g (S.loop k p) =
    ∑ j, ∫⁻ s in Icc 0 (4 * Real.pi + S.width), g (S.loop j (s, p.2)) := by
  rw [average, indicator_of_mem (mem_image_of_mem _ hp), b.invFun_map (hχb hp)]

omit [CompleteSpace E] in
include hχS in
/-- The averages are taken in the solid tori. -/
theorem dependsOn_average : DependsOn (S.average b χ) S.tori := fun g g' hg => funext fun x => by
  by_cases hx : x ∈ S.loop k '' tsupport χ
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [S.average_apply b hχb _ hp, S.average_apply b hχb _ hp]
    exact Finset.sum_congr rfl fun j _ => lintegral_congr fun s =>
      hg _ ⟨j, (s, p.2), (S.norm_lt (hχS p hp)).le, rfl⟩
  · rw [average, average, indicator_of_notMem hx, indicator_of_notMem hx]

section Norm

variable {K : ℝ≥0} (hK : S.IsFormBound 0 K) {A B a u v : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
include hχt hK

/-- The paths are bounded by the averages. -/
theorem enorm_paths_le_average (ha : F.forms.IsSmooth a) (hp : p ∈ tsupport χ) :
    ‖S.paths k a p‖ₑ ≤ K * S.average b χ (fun y => ‖a y‖ₑ) (S.loop k p) := by
  rw [S.average_apply b hχb _ hp]
  exact S.enorm_paths_le k ha (fun j => hK.enorm_form_le ha j)
    (by linarith [Real.pi_pos, S.width_pos]) ⟨Real.pi_pos.le.trans (hχt p hp).1, (hχt p hp).2⟩

variable [DecidableEq ι] {f : (ι → ℍ[ℝ]) → ℝ} {D C : ℝ≥0}
  (hD : ∀ (w : ℝ × Plane → ℍ[ℝ]) (R : ℝ≥0∞) (x : N),
    (∀ p ∈ tsupport χ, S.loop k p = x → ‖w p‖ₑ ≤ R) →
      ‖S.spread b (fun p => χ p • w p) x‖ₑ ≤ D * R)
include hD

/-- **The derivative.** -/
theorem enorm_spread_fieldDeriv_le (hC : IsDerivBound 1 (S.fieldMap f k) C)
    (ha : F.forms.IsSmooth a) (x : N) :
    ‖S.spread b (fun p => χ p • S.fieldDeriv f k A a p) x‖ₑ ≤
      (D * (C * K) : ℝ≥0) * S.average b χ (fun y => ‖a y‖ₑ) x := by
  refine (hD _ (C * (K * S.average b χ (fun y => ‖a y‖ₑ) x)) x fun p hp hx => ?_).trans_eq ?_
  · exact hx ▸ (S.enorm_fieldDeriv_le k hC A a p).trans
      (mul_le_mul_right (S.enorm_paths_le_average b hχb hχt hK ha hp) _)
  · push_cast
    ring

/-- Differences of the derivative. -/
theorem enorm_spread_fieldDeriv_sub_le (hC : IsDerivBound 2 (S.fieldMap f k) C)
    (hA : F.forms.IsSmooth A) (ha : F.forms.IsSmooth a) (hu : F.forms.IsSmooth u) (x : N) :
    ‖S.spread b (fun p => χ p • S.fieldDeriv f k (A + u) a p) x -
      S.spread b (fun p => χ p • S.fieldDeriv f k A a p) x‖ₑ ≤
        (D * (C * K ^ 2) : ℝ≥0) *
          (S.average b χ (fun y => ‖u y‖ₑ) x * S.average b χ (fun y => ‖a y‖ₑ) x) := by
  rw [← S.spread_sub]
  simp only [← smul_sub]
  refine (hD _ (C * (K * S.average b χ (fun y => ‖u y‖ₑ) x) *
    (K * S.average b χ (fun y => ‖a y‖ₑ) x)) x fun p hp hx => ?_).trans_eq ?_
  · have h {a} := S.enorm_paths_le_average b hχb hχt hK (a := a) (p := p)
    exact hx ▸ (S.enorm_fieldDeriv_sub_le k hC hA a hu p).trans
      (mul_le_mul' (mul_le_mul_right (h hu hp) _) (h ha hp))
  · push_cast
    ring

/-- Second differences of the derivative. -/
theorem enorm_spread_secondDifference_le (hC : IsDerivBound 3 (S.fieldMap f k) C)
    (hA : F.forms.IsSmooth A) (ha : F.forms.IsSmooth a) (hu : F.forms.IsSmooth u)
    (hv : F.forms.IsSmooth v) (x : N) :
    ‖S.spread b (fun p => χ p • S.fieldDeriv f k (A + u + v) a p) x -
      S.spread b (fun p => χ p • S.fieldDeriv f k (A + u) a p) x -
      S.spread b (fun p => χ p • S.fieldDeriv f k (A + v) a p) x +
      S.spread b (fun p => χ p • S.fieldDeriv f k A a p) x‖ₑ ≤
        (D * (C * K ^ 3) : ℝ≥0) * (S.average b χ (fun y => ‖u y‖ₑ) x *
          S.average b χ (fun y => ‖v y‖ₑ) x * S.average b χ (fun y => ‖a y‖ₑ) x) := by
  rw [← S.spread_sub, ← S.spread_sub, ← S.spread_add]
  simp only [← smul_sub, ← smul_add]
  refine (hD _ (C * (K * S.average b χ (fun y => ‖u y‖ₑ) x) *
    (K * S.average b χ (fun y => ‖v y‖ₑ) x) * (K * S.average b χ (fun y => ‖a y‖ₑ) x)) x
      fun p hp hx => ?_).trans_eq ?_
  · have h {a} := S.enorm_paths_le_average b hχb hχt hK (a := a) (p := p)
    exact hx ▸ (S.enorm_secondDifference_le k hC hA a hu hv p).trans (mul_le_mul' (mul_le_mul'
      (mul_le_mul_right (h hu hp) _) (h hv hp)) (h ha hp))
  · push_cast
    ring

include hχS in
/-- **Approximate gauge transformations.** -/
theorem enorm_mul_spread_field_sub_le {M : ℝ≥0}
    (hM : ∀ (φ φ' z z' : ℍ[ℝ]) (x x' : ι → ℍ[ℝ]), ‖z‖ = 1 → ‖z'‖ = 1 → (∀ j, ‖x j‖ = 1) →
      (∀ j, ‖x' j‖ = 1) →
        ‖φ' * (z * holonomyWeight f k x * star z) - z' * holonomyWeight f k x' * star z' * φ'‖ ≤
          M * (‖φ' * z - z' * φ‖ + ∑ j, ‖φ * x j - x' j * φ‖))
    (hA : F.IsConnection A) (hB : F.IsConnection B) {g : N → ℍ[ℝ]} (hg : F.IsSmooth g) (x : N) :
    ‖WithLp.toLp 2 fun i => g x * S.spread b (fun p => χ p • S.field f k B p) x i -
      S.spread b (fun p => χ p • S.field f k A p) x i * g x‖ₑ ≤
        (D * (M * (1 + Fintype.card ι) * K) : ℝ≥0) *
          S.average b χ (fun y => ‖F.defect A B g y‖ₑ) x := by
  have h (p : ℝ × Plane) : χ p • ((S.gauge k).turn p (g (S.loop k p)) * S.field f k B p -
      S.field f k A p * (S.gauge k).turn p (g (S.loop k p))) =
        (S.gauge k).turn p (g (S.loop k p)) * χ p • S.field f k B p -
          χ p • S.field f k A p * (S.gauge k).turn p (g (S.loop k p)) := by
    rw [smul_sub, mul_smul_comm, smul_mul_assoc]
  have h' : (WithLp.toLp 2 fun i => g x * S.spread b (fun p => χ p • S.field f k B p) x i -
      S.spread b (fun p => χ p • S.field f k A p) x i * g x) =
      S.spread b (fun p => χ p • ((S.gauge k).turn p (g (S.loop k p)) * S.field f k B p -
        S.field f k A p * (S.gauge k).turn p (g (S.loop k p)))) x := by
    simp only [h]
    rw [S.spread_sub]
    ext i : 1
    rw [PiLp.sub_apply, ← S.mul_spread, ← S.spread_mul]
  rw [h']
  refine (hD _ ((M * (1 + Fintype.card ι) * K : ℝ≥0) *
    S.average b χ (fun y => ‖F.defect A B g y‖ₑ) x) x fun p hp hx => ?_).trans_eq ?_
  · rw [← hx, S.average_apply b hχb _ hp]
    exact S.enorm_mul_field_sub_le hM hA hB hg (fun j => hK.enorm_form_le
      (QuaternionBundle.isSmooth_defect hA.1 hB.1 hg) j)
        ⟨Real.pi_pos.le.trans (hχt p hp).1, (hχt p hp).2⟩ (hχS p hp)
  · rw [← mul_assoc, ← ENNReal.coe_mul]

end Norm

variable [DecidableEq ι] {f : (ι → ℍ[ℝ]) → ℝ} (hf : ContDiff ℝ ∞ f) {m : ℕ} {K C D : ℝ≥0}
  (hK : ∀ i ≤ m, S.IsFormBound i K)
  (hD : ∀ w : ℝ → ℝ × Plane → ℍ[ℝ], (ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) => w z.1 z.2) →
    ∀ (t : ℝ) (x : N) (R B : ℝ≥0), 1 ≤ R → (∀ p ∈ tsupport χ, S.loop k p = x → ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun z : ℝ × (ℝ × Plane) => w z.1 z.2) (t, p)‖ₑ ≤ B * R ^ i) →
        F.forms.cylinder.orderSize m (fun q => S.spread b (fun p => χ p • w q.1 p) q.2) (t, x) ≤
          D * B * R ^ m)
  {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (hA : F.forms.cylinder.IsSmooth fun q : ℝ × N => A q.1 q.2) {t : ℝ} {x : N} {R : ℝ≥0}
  (hR : 1 ≤ R) (h : ∀ i, 1 ≤ i → i ≤ m → S.average b χ
    (fun y => F.forms.cylinder.orderSize i (fun q => A q.1 q.2) (t, y)) x ≤ R ^ i)
include hf hK hD hA hR h hχt

/-- **The covariant derivatives** of the gradient along a path of connections. -/
theorem orderSize_spread_field_le (hC : IsDerivBound m (S.fieldMap f k) C) :
    F.forms.cylinder.orderSize m
      (fun q => S.spread b (fun p => χ p • S.field f k (A q.1) p) q.2) (t, x) ≤
        (D * (m.factorial * C * (1 + 5 * 2 ^ m * K) ^ m) : ℝ≥0) * R ^ m := by
  refine (hD (fun r => S.field f k (A r)) (S.contDiff_field k hf fun k => (hA k).mono
    fun z hz => hz.2) t x R _ hR fun p hp hx i hi => ?_).trans_eq (by rw [← ENNReal.coe_mul])
  subst hx
  exact S.enorm_iteratedFDeriv_field_le hK hA (hχt p hp) hR (fun l hl hl' =>
    (S.average_apply b hχb _ hp).symm.trans_le (h l hl hl')) hC hi

/-- **The covariant derivatives** of the derivative of the gradient along a path of connections. -/
theorem orderSize_spread_fieldDeriv_le (hC : IsDerivBound (m + 1) (S.fieldMap f k) C)
    {a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.forms.cylinder.IsSmooth fun q : ℝ × N => a q.1 q.2) {B : ℝ≥0}
    (h' : ∀ i ≤ m, S.average b χ
      (fun y => F.forms.cylinder.orderSize i (fun q => a q.1 q.2) (t, y)) x ≤ B * R ^ i) :
    F.forms.cylinder.orderSize m
      (fun q => S.spread b (fun p => χ p • S.fieldDeriv f k (A q.1) (a q.1) p) q.2) (t, x) ≤
        (D * (2 ^ m * (m.factorial * C * (1 + 5 * 2 ^ m * K) ^ (m + 1))) : ℝ≥0) * B * R ^ m := by
  refine (hD (fun r => S.fieldDeriv f k (A r) (a r)) (S.contDiff_fieldDeriv k hf
    (fun k => (hA k).mono fun z hz => hz.2) fun k => (ha k).mono fun z hz => hz.2) t x R _ hR
      fun p hp hx i hi => ?_).trans_eq (by rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, mul_assoc])
  subst hx
  exact S.enorm_iteratedFDeriv_fieldDeriv_le hK hA (hχt p hp) hR (fun l hl hl' =>
    (S.average_apply b hχb _ hp).symm.trans_le (h l hl hl')) hC ha (fun l hl =>
      (S.average_apply b hχb _ hp).symm.trans_le (h' l hl)) hi

end FurtherProofs.InstantonKnot.LoopSystem
