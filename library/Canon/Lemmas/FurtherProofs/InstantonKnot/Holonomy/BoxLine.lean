/-
The gradient of a function of holonomies in a box along paths of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.BoxField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LineDerivs

/-!
# Gradients in a box along paths of connections

The gradient of an invariant function of holonomies is a smooth function of the paths of the
connection along the loops.  So it carries smooth paths of connections to smooth paths of forms, and
its derivatives of all orders along lines of connections are bounded by powers of the averages of
the direction.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.isConnectionPath_spread_smul`: smooth paths.
* `FurtherProofs.InstantonKnot.LoopSystem.enorm_iteratedDeriv_spread_field_le`: the derivatives.
* `FurtherProofs.InstantonKnot.LoopSystem.enorm_gradient_iteratedDeriv_spread_field_le`: their
  covariant derivatives.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

private theorem add_mul_le {r X Y : ℝ≥0∞} (K : ℝ≥0) (h : r ≤ X) :
    (5 * 2 ^ 1 * K : ℝ≥0) * X + (1 + (5 * 2 ^ 1 * K : ℝ≥0) * Y) * (K * r) ≤
      ((1 + 10 * K) * (1 + K) : ℝ≥0) * (X + Y * r) := calc
  _ = 10 * K * X + K * r + 10 * K * K * (Y * r) := by
    push_cast
    ring
  _ ≤ 10 * K * X + K * X + 10 * K * K * (Y * r) := by gcongr
  _ ≤ 10 * K * X + K * X + 10 * K * K * (Y * r) +
      (X + 10 * K * K * X + (1 + 10 * K + K) * (Y * r)) := le_self_add
  _ = _ := by
    push_cast
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {F : QuaternionBundle T} {ι : Type} (S : LoopSystem F ι) [Fintype ι] [DecidableEq ι]
  {f : (ι → ℍ[ℝ]) → ℝ} {k : ι} (b : Box T (S.loop k)) {χ : ℝ × Plane → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- **Smooth paths of functions** with imaginary values give smooth paths of connections. -/
theorem isConnectionPath_spread_smul [T2Space N] (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχb : tsupport χ ⊆ b.map.source) (hχS : tsupport χ ⊆ S.domain) {w : ℝ → ℝ × Plane → ℍ[ℝ]}
    (hw : ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) => w z.1 z.2) (hre : ∀ t p, (w t p).re = 0) :
    F.IsConnectionPath fun t => S.spread b fun p => χ p • w t p :=
  ⟨fun l => (S.isSmoothFamily_spread_smul b hχ hχc hχb hχS hw l).mono fun z hz => ⟨mem_univ _, hz⟩,
    fun t => S.re_spread b fun p => by rw [Quaternion.re_smul, hre, smul_zero]⟩

/-- The derivatives of the gradient along a line of connections. -/
private def lineDeriv (f : (ι → ℍ[ℝ]) → ℝ) (k : ι) (m : ℕ) (A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (p : ℝ × Plane) : ℍ[ℝ] :=
  iteratedFDeriv ℝ m (S.fieldMap f k) ((p.2, 0) + S.paths k A p) fun _ => S.paths k a p

private theorem iteratedDeriv_spread_field (hf : ContDiff ℝ ∞ f) (m : ℕ)
    {A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) (ha : F.IsConnection a)
    (x : N) : iteratedDeriv m
      (fun s : ℝ => S.spread b (fun p => χ p • S.field f k (A + s • a) p) x) 0 =
        S.spread b (fun p => χ p • S.lineDeriv f k m A a p) x := by
  have h1 (p : ℝ × Plane) : iteratedDeriv m (fun s : ℝ => S.field f k (A + s • a) p) 0 =
      S.lineDeriv f k m A a p := by
    have h := iteratedDeriv_line (S.hasBoundedDerivs_fieldMap k hf m).contDiff
      ((p.2, 0) + S.paths k A p) (S.paths k a p) 0
    rw [zero_smul, add_zero] at h
    refine Eq.trans (congrArg (fun g => iteratedDeriv m g 0) (funext fun s => ?_)) h
    rw [field, S.paths_add k hA.1 (b := s • a) (ha.1.const_smul s), S.paths_smul k s ha.1,
      add_assoc]
  rw [S.iteratedDeriv_spread b (w := fun s p => χ p • S.field f k (A + s • a) p) m fun p => ?_]
  · simp only [iteratedDeriv_fun_const_smul_field, h1]
  · have h2 : F.forms.IsSmoothFamily univ fun s : ℝ => A + s • a :=
      fun k => ((hA.line ha).isSmooth k).mono fun z hz => hz.2
    exact (((S.contDiff_field k hf h2).comp (contDiff_prodMk_left (𝕜 := ℝ) (n := ∞) (E := ℝ)
      p)).const_smul (χ p)).of_le (mod_cast le_top)

variable (hf : ContDiff ℝ ∞ f) (hχb : tsupport χ ⊆ b.map.source)
  (hχt : ∀ p ∈ tsupport χ, p.1 ∈ Icc Real.pi (4 * Real.pi + S.width)) {m : ℕ} {K C D : ℝ≥0}
include hf hχb hχt

/-- **The derivatives along a line.** -/
theorem enorm_iteratedDeriv_spread_field_le (hK : S.IsFormBound 0 K)
    (hD : ∀ (w : ℝ × Plane → ℍ[ℝ]) (R : ℝ≥0∞) (x : N),
      (∀ p ∈ tsupport χ, S.loop k p = x → ‖w p‖ₑ ≤ R) →
        ‖S.spread b (fun p => χ p • w p) x‖ₑ ≤ D * R)
    (hC : IsDerivBound m (S.fieldMap f k) C) {A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) (ha : F.IsConnection a) (x : N) :
    ‖iteratedDeriv m (fun s : ℝ => S.spread b (fun p => χ p • S.field f k (A + s • a) p) x) 0‖ₑ ≤
      (D * (C * K ^ m) : ℝ≥0) * S.average b χ (fun y => ‖a y‖ₑ) x ^ m := by
  rw [S.iteratedDeriv_spread_field b hf m hA ha]
  refine (hD _ (C * (K * S.average b χ (fun y => ‖a y‖ₑ) x) ^ m) x fun p hp hx => ?_).trans_eq
    (by push_cast; ring)
  exact (hC.enorm_line_le _ _).trans (mul_le_mul_right (pow_le_pow_left'
    (hx ▸ S.enorm_paths_le_average b hχb hχt hK ha.1 hp) _) _)

/-- **The covariant derivatives of the derivatives along lines.** -/
theorem enorm_gradient_iteratedDeriv_spread_field_le (hK : ∀ i ≤ 1, S.IsFormBound i K)
    (hD : ∀ w : ℝ → ℝ × Plane → ℍ[ℝ], (ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) => w z.1 z.2) →
      ∀ (t : ℝ) (x : N) (R B : ℝ≥0), 1 ≤ R → (∀ p ∈ tsupport χ, S.loop k p = x → ∀ i ≤ 1,
        ‖iteratedFDeriv ℝ i (fun z : ℝ × (ℝ × Plane) => w z.1 z.2) (t, p)‖ₑ ≤ B * R ^ i) →
          F.forms.cylinder.orderSize 1 (fun q => S.spread b (fun p => χ p • w q.1 p) q.2) (t, x) ≤
            D * B * R ^ 1)
    (hC : IsDerivBound (m + 2) (S.fieldMap f k) C) {A a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnectionPath A) (ha : F.IsConnectionPath a) (t : ℝ) (x : N) :
    ‖F.forms.cylinder.gradient (fun q : ℝ × N => iteratedDeriv (m + 1) (fun s : ℝ =>
        S.spread b (fun p => χ p • S.field f k (A q.1 + s • a q.1) p) q.2) 0) (t, x)‖ₑ ≤
      (D * (C * (m + 1) * K ^ m * (1 + 10 * K) * (1 + K)) + 1 : ℝ≥0) *
        S.average b χ (fun y => ‖a t y‖ₑ) x ^ m *
          (S.average b χ (fun y => F.forms.cylinder.orderSize 1 (fun p => a p.1 p.2) (t, y)) x +
            S.average b χ (fun y => F.forms.cylinder.orderSize 1 (fun p => A p.1 p.2) (t, y)) x *
              S.average b χ (fun y => ‖a t y‖ₑ) x) := by
  have hA' : F.forms.IsSmoothFamily univ A := fun k => (hA.isSmooth k).mono fun z hz => hz.2
  have ha' : F.forms.IsSmoothFamily univ a := fun k => (ha.isSmooth k).mono fun z hz => hz.2
  have hZ : ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) =>
      ((z.2.2, 0) : LoopPaths ι) + S.paths k (A z.1) z.2 :=
    ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const).add (S.contDiff_paths k hA')
  have hU := S.contDiff_paths k ha'
  have hw : ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) =>
      S.lineDeriv f k (m + 1) (A z.1) (a z.1) z.2 :=
    contDiff_iteratedFDeriv_line (contDiff_infty.2 fun m =>
      (S.hasBoundedDerivs_fieldMap k hf m).contDiff) hZ hU (m + 1)
  have h1 : (fun q : ℝ × N => iteratedDeriv (m + 1) (fun s : ℝ =>
      S.spread b (fun p => χ p • S.field f k (A q.1 + s • a q.1) p) q.2) 0) =
      fun q => S.spread b (fun p => χ p • S.lineDeriv f k (m + 1) (A q.1) (a q.1) p) q.2 :=
    funext fun q => S.iteratedDeriv_spread_field b hf (m + 1) (hA.isConnection q.1)
      (ha.isConnection q.1) q.2
  have hrX : S.average b χ (fun y => ‖a t y‖ₑ) x ≤
      S.average b χ (fun y => F.forms.cylinder.orderSize 1 (fun p => a p.1 p.2) (t, y)) x :=
    indicator_le_indicator (Finset.sum_le_sum fun j _ => lintegral_mono fun s =>
      MetricBundle.enorm_le_orderSize _ 1 _ (t, _))
  have hn {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : ℝ × (ℝ × Plane) → V)
      (z : ℝ × (ℝ × Plane)) : ‖fderiv ℝ g z‖ₑ = ‖iteratedFDeriv ℝ 1 g z‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_one]
  have h2 (p : ℝ × Plane) (hp : p ∈ tsupport χ) (hx : S.loop k p = x) :
      ‖S.paths k (a t) p‖ₑ ≤ K * S.average b χ (fun y => ‖a t y‖ₑ) x :=
    hx ▸ S.enorm_paths_le_average b hχb hχt (hK 0 zero_le_one) (ha.isConnection t).1 hp
  have h3 (p : ℝ × Plane) (hp : p ∈ tsupport χ) (hx : S.loop k p = x) :
      ‖fderiv ℝ (fun z : ℝ × (ℝ × Plane) => S.paths k (a z.1) z.2) (t, p)‖ₑ ≤
        (5 * 2 ^ 1 * K : ℝ≥0) *
          S.average b χ (fun y => F.forms.cylinder.orderSize 1 (fun p => a p.1 p.2) (t, y)) x := by
    rw [hn, ← hx, S.average_apply b hχb _ hp]
    exact S.enorm_iteratedFDeriv_paths_le hK ha.isSmooth k t (hχt p hp) p.2
  have h4 (p : ℝ × Plane) (hp : p ∈ tsupport χ) (hx : S.loop k p = x) :
      ‖fderiv ℝ (fun z : ℝ × (ℝ × Plane) =>
          ((z.2.2, 0) : LoopPaths ι) + S.paths k (A z.1) z.2) (t, p)‖ₑ ≤
        1 + (5 * 2 ^ 1 * K : ℝ≥0) *
          S.average b χ (fun y => F.forms.cylinder.orderSize 1 (fun p => A p.1 p.2) (t, y)) x := by
    rw [hn, ← hx, S.average_apply b hχb _ hp]
    exact S.enorm_iteratedFDeriv_add_paths_le hK hA.isSmooth k le_rfl t (hχt p hp) p.2
  rw [h1]
  generalize S.average b χ (fun y => ‖a t y‖ₑ) x = r at *
  generalize S.average b χ
    (fun y => F.forms.cylinder.orderSize 1 (fun p => a p.1 p.2) (t, y)) x = X at *
  generalize S.average b χ
    (fun y => F.forms.cylinder.orderSize 1 (fun p => A p.1 p.2) (t, y)) x = Y at *
  rw [mul_assoc]
  generalize hR : r ^ m * (X + Y * r) = R
  cases R with
  | top => exact le_top.trans_eq (by rw [ENNReal.mul_top]; simp)
  | coe R =>
    refine ((MetricBundle.enorm_le_orderSize _ 0 _ (t, x)).trans le_add_self).trans
      ((hD (fun t => S.lineDeriv f k (m + 1) (A t) (a t)) hw t x 1
        (C * (m + 1) * K ^ m * (1 + 10 * K) * (1 + K) * R) le_rfl fun p hp hx i hi => ?_).trans ?_)
    · rw [ENNReal.coe_one, one_pow, mul_one, ENNReal.coe_mul, ← hR]
      interval_cases i
      · rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]
        refine (((hC.of_le (Nat.le_succ _)).enorm_line_le _ _).trans (mul_le_mul_right
          (pow_le_pow_left' (h2 p hp hx) _) _)).trans ?_
        have h5 : C * K ^ m * K ≤ C * (m + 1) * K ^ m * (1 + 10 * K) * (1 + K) := calc
          _ = C * 1 * K ^ m * 1 * K := by ring
          _ ≤ _ := by
            gcongr
            exacts [le_add_self, le_self_add, le_add_self]
        calc _ = (C * K ^ m * K : ℝ≥0) * (r ^ m * r) := by
              push_cast
              ring
          _ ≤ _ := mul_le_mul' (ENNReal.coe_le_coe.2 h5)
              (mul_le_mul_right (hrX.trans le_self_add) _)
      · have h5 := hC.enorm_fderiv_line_le (hZ.differentiable (by simp) (t, p))
          (hU.differentiable (by simp) (t, p))
        rw [← hn]
        refine h5.trans ((mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (h2 p hp hx) _) _)
          (add_le_add (h3 p hp hx) (mul_le_mul' (h4 p hp hx) (h2 p hp hx)))).trans
            ((mul_le_mul_right (add_mul_le K hrX) _).trans_eq ?_))
        push_cast
        ring
    · rw [ENNReal.coe_one, one_pow, mul_one, ENNReal.coe_mul, ← mul_assoc, ← ENNReal.coe_mul]
      exact mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _

end FurtherProofs.InstantonKnot.LoopSystem
