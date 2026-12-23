/-
The pair increments of the edges of a triangle with pushed arcs.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.CrossingTurns
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TriangleSelfIncidence
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TurnJumps

/-!
# Full turns against pushed arcs

The three edges of a triangle pair with a pushed arc by the difference of the windings of the
triangle about the two ends of the arc.  Comparing two triangles whose edges differ by turns, the
circles weighted by the turns pair with the arc by the difference of the values of the domain
between the triangles.  A pushed circle may also be exchanged with the one it is paired with,
pushed the other way.

## Main definitions

* `FloerTheory.NegativeDefinite.turnBox`: weighted full turns against pushed arcs.

## Main results

* `FloerTheory.NegativeDefinite.pairIncrement_push_swap`: exchanging the pushed curve.
* `FloerTheory.NegativeDefinite.pushBox_edges_eq`: the three edges against a pushed arc.
* `FloerTheory.NegativeDefinite.turnBox_edges_eq`: the weighted circles against pushed arcs.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment
  FloerAnalysis.TransverseField
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a b c : Fin d → Circle → S} {Φ : ℝ → S → S} {W : Set S} {s : ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A small time stays one when its sign is changed. -/
theorem isSmallTime_neg (hs : IsSmallTime Φ a b c W s) : IsSmallTime Φ a b c W (-s) := by
  have h : ∀ {A B : Set S}, PushApart Φ A B s → PushApart Φ A B (-s) := fun h t t' ht ht' =>
    h t t' (abs_neg s ▸ ht) (abs_neg s ▸ ht')
  exact ⟨neg_ne_zero.2 hs.ne_zero, h hs.first, h hs.second, h hs.third, h hs.points⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- Small times of the same absolute value exclude that a point of `W` meets a pushed curve. -/
theorem avoidsAt_push (hΦ0 : ∀ p, Φ 0 p = p) (hs : IsSmallTime Φ a b c W s) {γ δ : Circle → S}
    {t : ℝ} (hγ : γ (Circle.exp t) ∈ W)
    (hδ : range δ ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))) :
    AvoidsAt γ (Φ s ∘ δ) t := fun r =>
  hs.points.ne hΦ0 hs.ne_zero le_rfl hγ (hδ (mem_range_self r))

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A pushed point of `W` is off the curves. -/
theorem push_avoidsAt (hΦ0 : ∀ p, Φ 0 p = p) (hs : IsSmallTime Φ a b c W s) {γ δ : Circle → S}
    {t : ℝ} (hδ : δ (Circle.exp t) ∈ W)
    (hγ : range γ ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))) :
    AvoidsAt (Φ s ∘ δ) γ t := fun r =>
  (hs.points.symm.ne hΦ0 hs.ne_zero le_rfl (hγ (mem_range_self r)) hδ).symm

variable [RiemannSurface S] [Nonempty S]

/-- Exchanging two paths changes the sign of their pair increment. -/
theorem pairIncrement_swap {γ δ : ℝ → S} (hγ : Continuous γ) (hδ : Continuous δ) {p q r w : ℝ}
    (h : EndsApart γ δ p q r w) :
    pairIncrement δ γ r w p q = -pairIncrement γ δ p q r w := by
  obtain ⟨-, hg⟩ := pairFunction_spec hγ hδ (cornerBound p q r w)
  have hR := rect_subset_paramSquare (a := p) (b := q) (c := r) (d := w) le_rfl
  have h' : EndsApart δ γ r w p q := by
    rintro ⟨x, t⟩ (⟨hx, ht⟩ | ⟨hx, ht⟩)
    exacts [(h (t, x) (Or.inr ⟨ht, hx⟩)).symm, (h (t, x) (Or.inl ⟨ht, hx⟩)).symm]
  have hsw := (hg.comp (K' := uIcc r w ×ˢ uIcc p q) (h := Prod.swap) continuous_swap.continuousOn
    fun z hz => hR ⟨hz.2, hz.1⟩).swap_resultant
  rw [← pairIncrement_eq hδ hγ h' Subset.rfl hsw, pairIncrement]
  simp only [rectIncrement, Function.comp_apply, Prod.swap_prod_mk]
  ring

variable {V : S → ℂ}

/-- **A pushed curve may be exchanged** with the one it is paired with, pushed the other way,
when the ends are points of `W`. -/
theorem pairIncrement_push_swap (hΦ : IsPush Φ V) (hs : IsSmallTime Φ a b c W s)
    {γ δ : Circle → S} (hγ : Continuous γ) (hδ : Continuous δ)
    (hγU : range γ ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    (hδU : range δ ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))) {p q r w : ℝ}
    (hp : γ (Circle.exp p) ∈ W) (hq : γ (Circle.exp q) ∈ W) (hr : δ (Circle.exp r) ∈ W)
    (hw : δ (Circle.exp w) ∈ W) :
    pairIncrement (γ ∘ Circle.exp) ((Φ s ∘ δ) ∘ Circle.exp) p q r w =
      -pairIncrement (δ ∘ Circle.exp) ((Φ (-s) ∘ γ) ∘ Circle.exp) r w p q := by
  have hs0 := hs.ne_zero
  have hside : ∀ ρ ∈ Icc (0 : ℝ) 1, |-(ρ * s)| ≤ |s| ∧ |(1 - ρ) * s| ≤ |s| ∧
      -(ρ * s) * ((1 - ρ) * s) ≤ 0 ∧ ¬ (-(ρ * s) = 0 ∧ (1 - ρ) * s = 0) := fun ρ hρ => by
    refine ⟨?_, ?_, ?_, fun h => hs0 (by linarith [h.1, h.2])⟩
    · rw [abs_neg, abs_mul, abs_of_nonneg hρ.1]
      exact mul_le_of_le_one_left (abs_nonneg s) hρ.2
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hρ.2)]
      exact mul_le_of_le_one_left (abs_nonneg s) (by linarith [hρ.1])
    · nlinarith [mul_nonneg hρ.1 (sub_nonneg.2 hρ.2), mul_self_nonneg s]
  have hapart : ∀ ρ ∈ Icc (0 : ℝ) 1, EndsApart ((Φ (-(ρ * s)) ∘ γ) ∘ Circle.exp)
      ((Φ ((1 - ρ) * s) ∘ δ) ∘ Circle.exp) p q r w := by
    intro ρ hρ
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hside ρ hρ
    rintro ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
    exacts [hs.points.symm _ _ h₁ h₂ h₃ h₄ _ (hγU (mem_range_self _)) _ hr,
      hs.points.symm _ _ h₁ h₂ h₃ h₄ _ (hγU (mem_range_self _)) _ hw,
      hs.points _ _ h₁ h₂ h₃ h₄ _ hp _ (hδU (mem_range_self _)),
      hs.points _ _ h₁ h₂ h₃ h₄ _ hq _ (hδU (mem_range_self _))]
  have h := pairIncrement_eq_of_homotopy
    (Γ := fun ρ => (Φ (-(ρ * s)) ∘ γ) ∘ Circle.exp)
    (Δ := fun ρ => (Φ ((1 - ρ) * s) ∘ δ) ∘ Circle.exp)
    (hΦ.continuous.comp (f := fun z : ℝ × ℝ => (-(z.1 * s), γ (Circle.exp z.2))) (by fun_prop))
    (hΦ.continuous.comp (f := fun z : ℝ × ℝ => ((1 - z.1) * s, δ (Circle.exp z.2))) (by fun_prop))
    hapart
  have hapart₁ := hapart 1 (right_mem_Icc.2 zero_le_one)
  simp only [one_mul, zero_mul, sub_self, sub_zero, neg_zero, Function.comp_def,
    hΦ.apply_zero] at h hapart₁ ⊢
  have hγc : Continuous fun t : ℝ => Φ (-s) (γ (Circle.exp t)) :=
    hΦ.continuous.comp (f := fun t : ℝ => (-s, γ (Circle.exp t))) (by fun_prop)
  have hδc : Continuous fun t : ℝ => δ (Circle.exp t) := hδ.comp Circle.exp.continuous
  rw [h, pairIncrement_swap hγc hδc hapart₁, neg_neg]

/-- The full turns of the circles of `e` from the angles `x₀`, weighted by `j`, against the arcs
of `e'` between the angles `y₀`, `y₁` pushed by `f`. -/
def turnBox {m m' : ℕ} (f : S → S) (e : Fin m → Circle → S) (e' : Fin m' → Circle → S)
    (j : Fin m → ℤ) (x₀ : Fin m → ℝ) (y₀ y₁ : Fin m' → ℝ) : ℂ :=
  ∑ k, (j k : ℂ) * ∑ l, pairIncrement (e k ∘ Circle.exp) ((f ∘ e' l) ∘ Circle.exp)
    (x₀ k) (x₀ k + 2 * π) (y₀ l) (y₁ l)

/-- Arcs off the pushed curves add nothing. -/
theorem turnBox_eq_zero {m m' : ℕ} {f : S → S} (hf : Continuous f) {e : Fin m → Circle → S}
    {e' : Fin m' → Circle → S} (he : ∀ k, Continuous (e k)) (he' : ∀ l, Continuous (e' l))
    {y₀ y₁ : Fin m' → ℝ}
    (h : ∀ k l u, ∀ t ∈ uIcc (y₀ l) (y₁ l), e k u ≠ f (e' l (Circle.exp t)))
    (j : Fin m → ℤ) (x₀ : Fin m → ℝ) : turnBox f e e' j x₀ y₀ y₁ = 0 :=
  Finset.sum_eq_zero fun k _ => by
    rw [Finset.sum_eq_zero fun l _ => pairIncrement_eq_zero ((he k).comp Circle.exp.continuous)
      ((hf.comp (he' l)).comp Circle.exp.continuous) fun z hz => h k l _ _ hz.2, mul_zero]

/-- Pairings of arcs with pushed circles are minus those of the circles with pushed arcs. -/
theorem sum_mul_pairIncrement_eq_neg_turnBox (hΦ : IsPush Φ V) (hs : IsSmallTime Φ a b c W s)
    {m m' : ℕ} {e : Fin m → Circle → S} {e' : Fin m' → Circle → S} (he : ∀ k, Continuous (e k))
    (he' : ∀ l, Continuous (e' l))
    (heU : ∀ k, range (e k) ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    (he'U : ∀ l, range (e' l) ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    {x₀ x₁ : Fin m → ℝ} {y₀ : Fin m' → ℝ}
    (hx : ∀ k, e k (Circle.exp (x₀ k)) ∈ W ∧ e k (Circle.exp (x₁ k)) ∈ W)
    (hy : ∀ l, e' l (Circle.exp (y₀ l)) ∈ W) (j : Fin m' → ℤ) :
    ∑ l, (j l : ℂ) * ∑ k, pairIncrement (e k ∘ Circle.exp) ((Φ s ∘ e' l) ∘ Circle.exp)
        (x₀ k) (x₁ k) (y₀ l) (y₀ l + 2 * π) =
      -turnBox (Φ (-s)) e' e j y₀ x₀ x₁ := by
  have hy' : ∀ l, e' l (Circle.exp (y₀ l + 2 * π)) ∈ W := fun l => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]; exact hy l
  rw [turnBox, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  exact pairIncrement_push_swap hΦ hs (he k) (he' l) (heU k) (he'U l) (hx k).1 (hx k).2 (hy l)
    (hy' l)

variable {x y v : SymmetricProductSpace S d} {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **The three edges against a pushed arc**: the difference of the windings of the triangle
about the ends of the pushed arc. -/
theorem pushBox_edges_eq (hΦ : IsPush Φ V) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u)
    (hs : IsSmallTime Φ a b c W s) (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W)
    (hvW : ∀ p ∈ points v, p ∈ W) {va vc vb : Fin d → ℝ → ℝ}
    (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) (hvc : IsBoundaryLift c u (π / 2) π vc)
    (hvb : IsBoundaryLift b u π (3 * π / 2) vb) {δ : Circle → S} (hδ : Continuous δ)
    (hδU : range δ ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))) {τ₀ τ₁ : ℝ}
    (hτ₀ : δ (Circle.exp τ₀) ∈ W) (hτ₁ : δ (Circle.exp τ₁) ∈ W) {n₀ n₁ : ℤ}
    (hn₀ : HasWindingAt (Φ s (δ (Circle.exp τ₀))) u n₀)
    (hn₁ : HasWindingAt (Φ s (δ (Circle.exp τ₁))) u n₁) :
    pushBox (Φ s) a (fun _ : Fin 1 => δ) (fun k => va k (-(π / 2))) (fun k => va k (π / 2))
        (fun _ => τ₀) (fun _ => τ₁) +
      pushBox (Φ s) c (fun _ : Fin 1 => δ) (fun k => vc k (π / 2)) (fun k => vc k π)
        (fun _ => τ₀) (fun _ => τ₁) +
      pushBox (Φ s) b (fun _ : Fin 1 => δ) (fun k => vb k π) (fun k => vb k (3 * π / 2))
        (fun _ => τ₀) (fun _ => τ₁) = ((n₀ - n₁ : ℤ) : ℂ) * (2 * π * Complex.I) := by
  have hs0 := hs.ne_zero
  set f := diskExtension u with hfdef
  have hf : ContinuousOn f (closedBall (0 : ℂ) 1) := MultiplicityUnique.continuousOn_diskExtension u
  set U : Set S := (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  rw [← hfdef] at hfx hfy hfv
  set e : ℝ → ℂ := fun t => Complex.exp (t * Complex.I) with he
  have hen : ∀ t, ‖e t‖ = 1 := fun t => by simp [he, Complex.norm_exp_ofReal_mul_I]
  have hec : Continuous e := by fun_prop
  have het₀ : e (-(π / 2)) = -Complex.I := exp_neg_pi_div_two_mul_I
  have het₁ : e (π / 2) = Complex.I := exp_pi_div_two_mul_I'
  have het₂ : e π = -1 := Complex.exp_pi_mul_I
  have het₃ : e (3 * π / 2) = -Complex.I := exp_three_pi_div_two_mul_I
  set β : ℝ → ℝ := fun t => τ₀ + t * (τ₁ - τ₀) with hβ
  have hβ₀ : β 0 = τ₀ := by simp [hβ]
  have hβ₁ : β 1 = τ₁ := by simp [hβ]
  have hβc : Continuous β := by fun_prop
  -- the glued resultant with the pushed arc
  set q : ℝ → S := fun t => Φ s (δ (Circle.exp (β t))) with hq
  have hqc : Continuous q := hΦ.continuous.comp (continuous_const.prodMk
    ((hδ.comp Circle.exp.continuous).comp hβc))
  set K : Set (ℂ × ℝ) := closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 with hK
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc
  have hK0 : ((0 : ℂ), (0 : ℝ)) ∈ K :=
    mk_mem_prod (mem_closedBall_self zero_le_one) (left_mem_Icc.2 zero_le_one)
  have hKv : Convex ℝ K := (convex_closedBall (0 : ℂ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K := fun z hz t ht =>
    hKv.smul_mem_of_zero_mem hK0 hz ht
  obtain ⟨G, hGc, hG⟩ := exists_isGlued_resultant (K := K) hKc hray
    (f := fun w : ℂ × ℝ => f w.1) (g := fun w : ℂ × ℝ => mk fun _ : Fin 1 => q w.2)
    (hf.comp continuous_fst.continuousOn fun _ h => h.1)
    (mk.continuous.comp (continuous_pi fun _ => hqc.comp continuous_snd)).continuousOn
  have hD1 : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  set T : ℝ × ℝ → ℂ := fun p => G (e p.1, p.2) with hT
  have hTc : ContinuousOn T (univ ×ˢ Icc 0 1) :=
    hGc.comp (by fun_prop) fun p hp => ⟨hD1 _ (hen _), hp.2⟩
  have hat : ∀ t ∈ Icc (0 : ℝ) 1, δ (Circle.exp (β t)) ∈ W → ∀ {N : ℤ},
      HasWindingAt (q t) u N →
      increment (fun r => T (r, t)) (-(π / 2)) (π / 2) + increment (fun r => T (r, t)) (π / 2) π +
        increment (fun r => T (r, t)) π (3 * π / 2) = (N : ℂ) * (2 * π * Complex.I) := by
    intro t ht htW N hN
    have hne : ∀ z : ℂ, ‖z‖ = 1 → G (z, t) ≠ 0 := fun z hz =>
      glued_resultant_ne_zero hG ⟨hD1 z hz, ht⟩ fun p hp r hr => by
        obtain ⟨-, rfl⟩ := mem_points_mk.1 hr
        exact hs.points.symm.ne hΦ.apply_zero hs0 le_rfl (mem_circles_of_triangle hu hz hp) htW
    have hw := (hasWindingAt_iff_of_isGlued (u := u) (w := q t) (F := fun z => G (z, t))
      ((hG.comp (h := fun z : ℂ => (z, t)) (K' := closedBall 0 1) (by fun_prop)
        fun z hz => ⟨hz, ht⟩).congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
          fun _ _ => rfl)).1 hN
    have m₀ : -(π / 2) ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have m₁ : π / 2 ∈ Icc (-(π / 2)) (3 * π / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have m₂ : π ∈ Icc (-(π / 2)) (3 * π / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have m₃ : 3 * π / 2 ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hc' : ContinuousOn (fun r => T (r, t)) (Icc (-(π / 2)) (3 * π / 2)) :=
      hTc.comp (by fun_prop) fun r _ => ⟨trivial, ht⟩
    rw [increment_add hc' (fun r _ => hne _ (hen r)) m₀ m₁ m₂,
      increment_add hc' (fun r _ => hne _ (hen r)) m₀ m₂ m₃]
    exact increment_circle hw (hGc.comp (by fun_prop) fun z hz =>
      ⟨sphere_subset_closedBall hz, ht⟩)
  have hbox : ∀ {e₁ : Fin d → Circle → S} {p r : ℝ} {w₁ : Fin d → ℝ → ℝ}
      {A B : SymmetricProductSpace S d},
      IsCurveFamily e₁ → (⋃ k, range (e₁ k)) ⊆ U → p ≤ r → IsBoundaryLift e₁ u p r w₁ →
      f (e p) = A → f (e r) = B → (∀ o ∈ points A, o ∈ W) → (∀ o ∈ points B, o ∈ W) →
      rectIncrement T p r 0 1 = pushBox (Φ s) e₁ (fun _ : Fin 1 => δ)
        (fun k => w₁ k p) (fun k => w₁ k r) (fun _ => τ₀) fun _ => τ₁ := by
    intro e₁ p r w₁ A B he₁ hsub hpr hw₁ hA hB hAW hBW
    refine (rectIncrement_eq_pushBox (T := T) hΦ.continuous hΦ.apply_zero hs0 he₁.continuous (fun _ => hδ)
      (fun t t' ht ht' htt h0 o ho o' ho' => hs.points t t' ht ht' htt h0 o ho o' (hsub ho'))
      (fun t t' ht ht' htt h0 o ho o' ho' => hs.points t t' ht ht' htt h0 o ho o'
        (hδU ((mem_iUnion.1 ho').choose_spec)))
      hpr zero_le_one hw₁.1 (v' := fun _ : Fin 1 => β) (fun _ => hβc.continuousOn)
      (ends_mem_of_isBoundaryLift hpr hw₁ hA hB hAW hBW)
      (fun _ => ⟨hβ₀.symm ▸ hτ₀, hβ₁.symm ▸ hτ₁⟩)
      (f := fun z : ℝ × ℝ => f (e z.1)) (g := fun z : ℝ × ℝ => mk fun _ : Fin 1 => q z.2)
      (fun z hz => (hw₁.2 _ hz.1).symm) (fun z _ => rfl)
      ((hG.comp (h := fun z : ℝ × ℝ => (e z.1, z.2)) (by fun_prop)
        fun z hz => ⟨hD1 _ (hen _), hz.2⟩).congr
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)).trans ?_
    simp only [hβ₀, hβ₁]
  have h01 : -(π / 2) ≤ π / 2 := neg_pi_div_two_le_pi_div_two
  have h12 : π / 2 ≤ π := by linarith [Real.pi_pos]
  have h23 : π ≤ 3 * π / 2 := by linarith [Real.pi_pos]
  rw [← hbox ha subset_union_left h01 hva ((congrArg f het₀).trans hfx)
      ((congrArg f het₁).trans hfv) hxW hvW,
    ← hbox hc (subset_union_right.trans subset_union_right) h12 hvc ((congrArg f het₁).trans hfv)
      ((congrArg f het₂).trans hfy) hvW hyW,
    ← hbox hb (subset_union_left.trans subset_union_right) h23 hvb ((congrArg f het₂).trans hfy)
      ((congrArg f het₃).trans hfx) hyW hxW]
  have e₀ := hat 0 (left_mem_Icc.2 zero_le_one) (hβ₀.symm ▸ hτ₀) (N := n₀)
    (by simpa only [hq, hβ₀] using hn₀)
  have e₁ := hat 1 (right_mem_Icc.2 zero_le_one) (hβ₁.symm ▸ hτ₁) (N := n₁)
    (by simpa only [hq, hβ₁] using hn₁)
  have hclose : increment (fun t => T (3 * π / 2, t)) 0 1 =
      increment (fun t => T (-(π / 2), t)) 0 1 := by simp only [hT, het₀, het₃]
  simp only [rectIncrement]
  push_cast
  linear_combination e₀ - e₁ + hclose

/-- **Weighted circles against pushed arcs**: for two triangles with turned angles whose windings
differ by `P` and a constant, the circles weighted by the turns pair with the pushed arcs by the
differences of the values of `P` at their ends. -/
theorem turnBox_edges_eq (hΦ : IsPush Φ V) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u)
    (hu' : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u')
    (hs : IsSmallTime Φ a b c W s) (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W)
    (hvW : ∀ p ∈ points v, p ∈ W) {va vc vb va' vc' vb' : Fin d → ℝ → ℝ}
    {ma mb mc : Fin d → ℤ} (H : HasTurnedLifts a b c u u' va vc vb va' vc' vb' ma mb mc)
    {n n' : S → ℤ}
    (hn : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u (n w))
    (hn' : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u' (n' w))
    {P : S → ℤ} {k₀ : ℤ} (hP : ∀ p ∈ offTriple a b c, n' p = n p + P p + k₀) {m' : ℕ}
    {e' : Fin m' → Circle → S} (he' : ∀ l, Continuous (e' l))
    (he'U : ∀ l, range (e' l) ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    {y₀ y₁ : Fin m' → ℝ}
    (hy : ∀ l, e' l (Circle.exp (y₀ l)) ∈ W ∧ e' l (Circle.exp (y₁ l)) ∈ W) :
    turnBox (Φ s) a e' ma (fun k => va k (-(π / 2))) y₀ y₁ +
      turnBox (Φ s) c e' mc (fun k => vc k (π / 2)) y₀ y₁ +
      turnBox (Φ s) b e' mb (fun k => vb k π) y₀ y₁ =
      ((∑ l, (P (Φ s (e' l (Circle.exp (y₀ l)))) - P (Φ s (e' l (Circle.exp (y₁ l))))) : ℤ) : ℂ) *
        (2 * π * Complex.I) := by
  have hs0 := hs.ne_zero
  have hΦs : Continuous (Φ s) := hΦ.continuous.comp (Continuous.prodMk_right s)
  set U : Set S := (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))
  have hUa : ∀ k, range (a k) ⊆ U := fun k _ hp => Or.inl (mem_iUnion.2 ⟨k, hp⟩)
  have hUb : ∀ k, range (b k) ⊆ U := fun k _ hp => Or.inr (Or.inl (mem_iUnion.2 ⟨k, hp⟩))
  have hUc : ∀ k, range (c k) ⊆ U := fun k _ hp => Or.inr (Or.inr (mem_iUnion.2 ⟨k, hp⟩))
  have h01 : -(π / 2) ≤ π / 2 := neg_pi_div_two_le_pi_div_two
  have h12 : π / 2 ≤ π := by linarith [Real.pi_pos]
  have h23 : π ≤ 3 * π / 2 := by linarith [Real.pi_pos]
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  have hx₀ : diskExtension u (Complex.exp ((-(π / 2) : ℝ) * Complex.I)) = x := by
    rw [ModelDisk.exp_neg_pi_div_two_mul_I, hfx]
  have hv₁ : diskExtension u (Complex.exp ((π / 2 : ℝ) * Complex.I)) = v := by
    rw [ModelDisk.exp_pi_div_two_mul_I', hfv]
  have hy₂ : diskExtension u (Complex.exp ((π : ℝ) * Complex.I)) = y := by
    rw [Complex.exp_pi_mul_I, hfy]
  have hx₃ : diskExtension u (Complex.exp ((3 * π / 2 : ℝ) * Complex.I)) = x := by
    rw [ModelDisk.exp_three_pi_div_two_mul_I, hfx]
  have ea := ends_mem_of_isBoundaryLift h01 H.first hx₀ hv₁ hxW hvW
  have ec := ends_mem_of_isBoundaryLift h12 H.third hv₁ hy₂ hvW hyW
  have eb := ends_mem_of_isBoundaryLift h23 H.second hy₂ hx₃ hyW hxW
  have hoff : ∀ {q}, q ∈ W → Φ s q ∈ offTriple a b c ∧ (∀ k t, a k t ≠ Φ s q) ∧
      (∀ k t, b k t ≠ Φ s q) ∧ ∀ k t, c k t ≠ Φ s q := fun {q} hq => by
    have h : ∀ {p : S}, p ∈ U → p ≠ Φ s q := fun {p} hp =>
      hs.points.symm.ne hΦ.apply_zero hs0 le_rfl hp hq
    refine ⟨?_, fun k t => h (hUa k (mem_range_self t)), fun k t => h (hUb k (mem_range_self t)),
      fun k t => h (hUc k (mem_range_self t))⟩
    rintro ((h' | h') | h')
    exacts [h (Or.inl h') rfl, h (Or.inr (Or.inl h')) rfl, h (Or.inr (Or.inr h')) rfl]
  -- turned angles add the full turns
  have hturn : ∀ {e : Fin d → Circle → S} {x₀ x₁ : Fin d → ℝ}, IsCurveFamily e →
      (∀ k, range (e k) ⊆ U) →
      (∀ k, e k (Circle.exp (x₀ k)) ∈ W ∧ e k (Circle.exp (x₁ k)) ∈ W) → ∀ (μ : Fin d → ℤ) (l),
      pushBox (Φ s) e (fun _ : Fin 1 => e' l) x₀ (fun k => x₁ k + μ k * (2 * π))
          (fun _ => y₀ l) (fun _ => y₁ l) =
        pushBox (Φ s) e (fun _ : Fin 1 => e' l) x₀ x₁ (fun _ => y₀ l) (fun _ => y₁ l) +
          ∑ k, (μ k : ℂ) * pairIncrement (e k ∘ Circle.exp) ((Φ s ∘ e' l) ∘ Circle.exp)
            (x₀ k) (x₀ k + 2 * π) (y₀ l) (y₁ l) := by
    intro e x₀ x₁ he heU hx μ l
    simp only [pushBox, Fin.sum_univ_one, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => pairIncrement_add_turns_fst (he.continuous k)
      (hΦs.comp (he' l)) (avoidsAt_push hΦ.apply_zero hs (hx k).1 (he'U l))
      (avoidsAt_push hΦ.apply_zero hs (hx k).2 (he'U l))
      (push_avoidsAt hΦ.apply_zero hs (hy l).1 (heU k))
      (push_avoidsAt hΦ.apply_zero hs (hy l).2 (heU k)) (μ k)
  have key : ∀ l,
      ∑ k, (ma k : ℂ) * pairIncrement (a k ∘ Circle.exp) ((Φ s ∘ e' l) ∘ Circle.exp)
          (va k (-(π / 2))) (va k (-(π / 2)) + 2 * π) (y₀ l) (y₁ l) +
        ∑ k, (mc k : ℂ) * pairIncrement (c k ∘ Circle.exp) ((Φ s ∘ e' l) ∘ Circle.exp)
          (vc k (π / 2)) (vc k (π / 2) + 2 * π) (y₀ l) (y₁ l) +
        ∑ k, (mb k : ℂ) * pairIncrement (b k ∘ Circle.exp) ((Φ s ∘ e' l) ∘ Circle.exp)
          (vb k π) (vb k π + 2 * π) (y₀ l) (y₁ l) =
      ((P (Φ s (e' l (Circle.exp (y₀ l)))) - P (Φ s (e' l (Circle.exp (y₁ l)))) : ℤ) : ℂ) *
        (2 * π * Complex.I) := by
    intro l
    obtain ⟨g₀, a₀, b₀, c₀⟩ := hoff (hy l).1
    obtain ⟨g₁, a₁, b₁, c₁⟩ := hoff (hy l).2
    have e₀ := pushBox_edges_eq hΦ ha hb hc hu hs hxW hyW hvW H.first H.third H.second (he' l)
      (he'U l) (hy l).1 (hy l).2 (hn _ a₀ b₀ c₀) (hn _ a₁ b₁ c₁)
    have e₁ := pushBox_edges_eq hΦ ha hb hc hu' hs hxW hyW hvW H.first' H.third' H.second' (he' l)
      (he'U l) (hy l).1 (hy l).2 (hn' _ a₀ b₀ c₀) (hn' _ a₁ b₁ c₁)
    simp only [H.first_start, H.third_start, H.second_start, H.first_end, H.third_end,
      H.second_end, hP _ g₀, hP _ g₁] at e₁
    rw [hturn ha hUa ea ma l, hturn hc hUc ec mc l, hturn hb hUb eb mb l] at e₁
    push_cast at e₀ e₁ ⊢
    linear_combination e₁ - e₀
  simp only [turnBox, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun k l => (mc k : ℂ) *
      pairIncrement (c k ∘ Circle.exp) ((Φ s ∘ e' l) ∘ Circle.exp)
        (vc k (π / 2)) (vc k (π / 2) + 2 * π) (y₀ l) (y₁ l)),
    Finset.sum_comm (f := fun k l => (mb k : ℂ) *
      pairIncrement (b k ∘ Circle.exp) ((Φ s ∘ e' l) ∘ Circle.exp)
        (vb k π) (vb k π + 2 * π) (y₀ l) (y₁ l)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun l _ => key l]
  push_cast
  rw [Finset.sum_mul]

end FloerTheory.NegativeDefinite

end
