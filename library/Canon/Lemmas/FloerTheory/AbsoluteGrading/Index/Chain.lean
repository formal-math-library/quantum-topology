/-
Rational chains of paths on a surface and their averaged crossing pairing.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.SmallPush
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.CrossingTurns

/-!
# The crossing pairing of chains of paths

A chain is a formal rational combination of paths on a surface, read on the parameters from `0` to
`1`.  For a push `Φ` and a time `s` two paths have the crossing counts of the first with the pushes
by `s` and by `-s` of the second, and their average extends to a bilinear pairing of chains.  On
chains whose ends are apart from the pushes of all their paths it is alternating, it is additive
when an arc of a circle is cut, and it vanishes on two chains of arcs of one family of disjoint
circles.

## Main definitions

* `FloerTheory.AbsoluteGrading.Chain`: rational chains of paths.
* `FloerTheory.AbsoluteGrading.arcs`: the chain of the arcs of a family between angles.
* `FloerTheory.AbsoluteGrading.chainBoundary`: the value of a function at the boundary of a chain.
* `FloerTheory.AbsoluteGrading.pairing`: the averaged crossing pairing.

## Main results

* `FloerTheory.AbsoluteGrading.pairing_swap`: it is alternating.
* `FloerTheory.AbsoluteGrading.pairing_arcs_split`: arcs add.
* `FloerTheory.AbsoluteGrading.pairing_arcs_self`: arcs of one family pair to zero.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.Increment
  HeegaardFloer
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} {d : ℕ}

/-- Formal rational combinations of paths, each read from `0` to `1`. -/
abbrev Chain (S : Type*) : Type _ := (ℝ → S) →₀ ℚ

/-- The arc of a closed curve from the angle `p` to the angle `q`. -/
def arc (e : Circle → S) (p q : ℝ) : ℝ → S := fun t => e (Circle.exp (p + t * (q - p)))

/-- An arc starts at its first angle. -/
theorem arc_zero (e : Circle → S) (p q : ℝ) : arc e p q 0 = e (Circle.exp p) := by simp [arc]

/-- An arc ends at its second angle. -/
theorem arc_one (e : Circle → S) (p q : ℝ) : arc e p q 1 = e (Circle.exp q) := by simp [arc]

/-- An arc lies on its curve. -/
theorem range_arc_subset (e : Circle → S) (p q : ℝ) : range (arc e p q) ⊆ range e :=
  range_subset_iff.2 fun _ => mem_range_self _

/-- Whole turns of both angles do not change an arc. -/
theorem arc_add_turns (e : Circle → S) (p q : ℝ) (m : ℤ) :
    arc e (p + m * (2 * π)) (q + m * (2 * π)) = arc e p q :=
  funext fun t => congrArg e (Circle.exp_eq_exp.2 ⟨m, by ring⟩)

/-- The chain of the arcs of the curves `g k` from the angles `p k` to `q k`. -/
def arcs (g : Fin d → Circle → S) (p q : Fin d → ℝ) : Chain S :=
  ∑ k, Finsupp.single (arc (g k) (p k) (q k)) 1

/-- The sum over the paths of a chain of the differences of the values of `f` at their ends. -/
def chainBoundary (f : S → ℚ) : Chain S →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun γ => f (γ 1) - f (γ 0)

/-- The boundary of one path. -/
theorem chainBoundary_single (f : S → ℚ) (γ : ℝ → S) (q : ℚ) :
    chainBoundary f (Finsupp.single γ q) = q * (f (γ 1) - f (γ 0)) := by
  simp [chainBoundary]

/-- The boundary of the arcs of a family. -/
theorem chainBoundary_arcs (f : S → ℚ) (g : Fin d → Circle → S) (p q : Fin d → ℝ) :
    chainBoundary f (arcs g p q) =
      ∑ k, f (g k (Circle.exp (q k))) - ∑ k, f (g k (Circle.exp (p k))) := by
  simp [arcs, chainBoundary_single, arc_zero, arc_one]

/-- A linear map on chains is known from its values on their paths. -/
theorem linearMap_apply_eq {L L' : Chain S →ₗ[ℚ] ℚ} {Q : Chain S}
    (h : ∀ δ ∈ Q.support, L (Finsupp.single δ 1) = L' (Finsupp.single δ 1)) : L Q = L' Q := by
  rw [← Finsupp.sum_single Q, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [← Finsupp.smul_single_one, map_smul, map_smul, h δ hδ]

section Pushable

variable [TopologicalSpace S]

/-- The path is continuous, its ends lie in `W`, and pushes of `W` are apart from those of the
path. -/
structure IsPushablePath (Φ : ℝ → S → S) (s : ℝ) (W : Set S) (γ : ℝ → S) : Prop where
  /-- The path is continuous. -/
  continuous : Continuous γ
  /-- It starts in `W`. -/
  start_mem : γ 0 ∈ W
  /-- It ends in `W`. -/
  end_mem : γ 1 ∈ W
  /-- The points of `W` are pushed apart from it. -/
  apart : PushApart Φ W (range γ) s

/-- All paths of the chain are pushed apart from the set `W` of their ends. -/
def IsPushable (Φ : ℝ → S → S) (s : ℝ) (W : Set S) (P : Chain S) : Prop :=
  ∀ γ ∈ P.support, IsPushablePath Φ s W γ

variable {Φ : ℝ → S → S} {s : ℝ} {W : Set S} {P Q : Chain S}

/-- The opposite time does as well. -/
theorem IsPushablePath.neg {γ : ℝ → S} (h : IsPushablePath Φ s W γ) :
    IsPushablePath Φ (-s) W γ :=
  ⟨h.continuous, h.start_mem, h.end_mem, fun t t' ht ht' => by
    rw [abs_neg] at ht ht'
    exact h.apart t t' ht ht'⟩

/-- The empty chain. -/
theorem IsPushable.zero : IsPushable Φ s W (0 : Chain S) := by simp [IsPushable]

/-- A sum of chains. -/
theorem IsPushable.add (hP : IsPushable Φ s W P) (hQ : IsPushable Φ s W Q) :
    IsPushable Φ s W (P + Q) := fun γ hγ => by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_add hγ) with h | h
  exacts [hP γ h, hQ γ h]

/-- The opposite chain. -/
theorem IsPushable.neg (hP : IsPushable Φ s W P) : IsPushable Φ s W (-P) := fun γ hγ =>
  hP γ (by rwa [Finsupp.support_neg] at hγ)

/-- A difference of chains. -/
theorem IsPushable.sub (hP : IsPushable Φ s W P) (hQ : IsPushable Φ s W Q) :
    IsPushable Φ s W (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

/-- A multiple of a chain. -/
theorem IsPushable.smul (q : ℚ) (hP : IsPushable Φ s W P) : IsPushable Φ s W (q • P) :=
  fun γ hγ => hP γ (Finsupp.support_smul hγ)

/-- One path. -/
theorem isPushable_single {γ : ℝ → S} (h : IsPushablePath Φ s W γ) (q : ℚ) :
    IsPushable Φ s W (Finsupp.single γ q) := fun _ hδ =>
  Finset.mem_singleton.1 (Finsupp.support_single_subset hδ) ▸ h

/-- A finite sum of chains. -/
theorem IsPushable.sum {ι : Type*} (I : Finset ι) {R : ι → Chain S}
    (h : ∀ i ∈ I, IsPushable Φ s W (R i)) : IsPushable Φ s W (∑ i ∈ I, R i) :=
  Finset.sum_induction _ _ (fun _ _ => IsPushable.add) IsPushable.zero h

/-- An arc with both ends in `W`. -/
theorem isPushablePath_arc {e : Circle → S} (he : Continuous e) (hW : PushApart Φ W (range e) s)
    {p q : ℝ} (hp : e (Circle.exp p) ∈ W) (hq : e (Circle.exp q) ∈ W) :
    IsPushablePath Φ s W (arc e p q) :=
  ⟨he.comp (Circle.exp.continuous.comp (by fun_prop)), by rwa [arc_zero], by rwa [arc_one],
    fun t t' ht ht' hts h0 x hx y hy => hW t t' ht ht' hts h0 x hx y (range_arc_subset e p q hy)⟩

/-- The arcs of a family with all ends in `W`. -/
theorem isPushable_arcs {g : Fin d → Circle → S} (hg : ∀ k, Continuous (g k))
    (hW : PushApart Φ W (⋃ k, range (g k)) s) {p q : Fin d → ℝ}
    (hp : ∀ k, g k (Circle.exp (p k)) ∈ W) (hq : ∀ k, g k (Circle.exp (q k)) ∈ W) :
    IsPushable Φ s W (arcs g p q) :=
  IsPushable.sum _ fun k _ => isPushable_single
    (isPushablePath_arc (hg k) (fun t t' ht ht' hts h0 x hx y hy =>
      hW t t' ht ht' hts h0 x hx y (mem_iUnion.2 ⟨k, hy⟩)) (hp k) (hq k)) 1

end Pushable

/-! ### The pairing -/

variable [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The integer nearest to the pair increment over `2 π i` of the path `γ` and the image under `f`
of the path `δ`. -/
def crossCount (f : S → S) (γ δ : ℝ → S) : ℤ :=
  round (pairIncrement γ (f ∘ δ) 0 1 0 1 / (2 * π * Complex.I)).re

/-- Where the ends are apart it is that number. -/
theorem crossCount_mul {f : S → S} {γ δ : ℝ → S} (hf : Continuous f) (hγ : Continuous γ)
    (hδ : Continuous δ) (h : EndsApart γ (f ∘ δ) 0 1 0 1) :
    (crossCount f γ δ : ℂ) * (2 * π * Complex.I) = pairIncrement γ (f ∘ δ) 0 1 0 1 := by
  obtain ⟨hc, hg⟩ := pairFunction_spec hγ (hf.comp hδ) (cornerBound 0 1 0 1)
  have hR := rect_subset_paramSquare (a := (0 : ℝ)) (b := 1) (c := 0) (d := 1) le_rfl
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (exp_rectIncrement (hc.mono
    (rectEdges_subset.trans hR)) fun p hp =>
      glued_pair_ne_zero hg (hR (rectEdges_subset hp)) (h p hp))
  change pairIncrement γ (f ∘ δ) 0 1 0 1 = _ at hm
  rw [crossCount, hm, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero, Complex.intCast_re,
    round_intCast]

/-- The average of the crossing counts with the pushes by `s` and by `-s`. -/
def pairWeight (Φ : ℝ → S → S) (s : ℝ) (γ δ : ℝ → S) : ℚ :=
  ((crossCount (Φ s) γ δ + crossCount (Φ (-s)) γ δ : ℤ) : ℚ) / 2

/-- The averaged crossing pairing of two chains. -/
def pairing (Φ : ℝ → S → S) (s : ℝ) : Chain S →ₗ[ℚ] Chain S →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun γ => Finsupp.linearCombination ℚ (pairWeight Φ s γ)

omit [RiemannSurface S] [Nonempty S] in
/-- The pairing of two paths. -/
theorem pairing_single_single (Φ : ℝ → S → S) (s : ℝ) (γ δ : ℝ → S) (p q : ℚ) :
    pairing Φ s (Finsupp.single γ p) (Finsupp.single δ q) = p * q * pairWeight Φ s γ δ := by
  simp [pairing, mul_assoc]

omit [RiemannSurface S] [Nonempty S] in
/-- The pairing is the sum over the pairs of paths. -/
theorem pairing_apply (Φ : ℝ → S → S) (s : ℝ) (P Q : Chain S) :
    pairing Φ s P Q = ∑ γ ∈ P.support, ∑ δ ∈ Q.support, P γ * Q δ * pairWeight Φ s γ δ := by
  simp only [pairing, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

variable {Φ : ℝ → S → S} {V : S → ℂ} {s : ℝ} {W : Set S}

omit [RiemannSurface S] [Nonempty S] in
/-- Each map of a push is continuous. -/
theorem continuous_push (hΦ : IsPush Φ V) (t : ℝ) : Continuous (Φ t) :=
  hΦ.continuous.comp (Continuous.prodMk_right t)

omit [RiemannSurface S] [Nonempty S] in
/-- A path and the push of another are apart on the edges. -/
theorem endsApart_push (hΦ : IsPush Φ V) (hs : s ≠ 0) {γ δ : ℝ → S}
    (hγ : IsPushablePath Φ s W γ) (hδ : IsPushablePath Φ s W δ) :
    EndsApart γ (Φ s ∘ δ) 0 1 0 1 := by
  rintro ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
  exacts [hγ.apart.symm.ne hΦ.apply_zero hs le_rfl (mem_range_self x) hδ.start_mem,
    hγ.apart.symm.ne hΦ.apply_zero hs le_rfl (mem_range_self x) hδ.end_mem,
    hδ.apart.ne hΦ.apply_zero hs le_rfl hγ.start_mem (mem_range_self t),
    hδ.apart.ne hΦ.apply_zero hs le_rfl hγ.end_mem (mem_range_self t)]

/-- Exchanging two paths changes the sign of their pair increment. -/
theorem pairIncrement_swap {γ δ : ℝ → S} (hγ : Continuous γ) (hδ : Continuous δ) {a b c e : ℝ}
    (h : EndsApart γ δ a b c e) :
    pairIncrement δ γ c e a b = -pairIncrement γ δ a b c e := by
  obtain ⟨-, hg⟩ := pairFunction_spec hγ hδ (cornerBound a b c e)
  have hR := rect_subset_paramSquare (a := a) (b := b) (c := c) (d := e) le_rfl
  have h' : EndsApart δ γ c e a b := by
    rintro ⟨x, t⟩ (⟨hx, ht⟩ | ⟨hx, ht⟩)
    exacts [(h (t, x) (Or.inr ⟨ht, hx⟩)).symm, (h (t, x) (Or.inl ⟨ht, hx⟩)).symm]
  have hmap : MapsTo Prod.swap (uIcc c e ×ˢ uIcc a b) (paramSquare (cornerBound a b c e)) :=
    fun p hp => hR ⟨hp.2, hp.1⟩
  rw [← pairIncrement_eq hδ hγ h' Subset.rfl
    (IsGlued.swap_resultant (hg.comp continuous_swap.continuousOn hmap)), pairIncrement]
  simp only [rectIncrement, Function.comp_apply, Prod.swap_prod_mk]
  ring

/-- **The crossing count changes sign** when the paths and the time are exchanged. -/
theorem crossCount_swap (hΦ : IsPush Φ V) (hs : s ≠ 0) {γ δ : ℝ → S}
    (hγ : IsPushablePath Φ s W γ) (hδ : IsPushablePath Φ s W δ) :
    crossCount (Φ s) γ δ = -crossCount (Φ (-s)) δ γ := by
  have hc : ∀ t, Continuous (Φ t) := continuous_push hΦ
  have e₁ := crossCount_mul (hc s) hγ.continuous hδ.continuous (endsApart_push hΦ hs hγ hδ)
  have e₂ := crossCount_mul (hc (-s)) hδ.continuous hγ.continuous
    (endsApart_push hΦ (neg_ne_zero.2 hs) hδ.neg hγ.neg)
  have hsw := pairIncrement_swap hγ.continuous ((hc s).comp hδ.continuous)
    (endsApart_push hΦ hs hγ hδ)
  -- slide the time from the first path to the second
  have hH := pairIncrement_eq_of_homotopy (Γ := fun r => Φ ((1 - r) * s) ∘ δ)
    (Δ := fun r => Φ (-(r * s)) ∘ γ) (a := 0) (b := 1) (c := 0) (d' := 1)
    (hΦ.continuous.comp (((continuous_const.sub continuous_fst).mul continuous_const).prodMk
      (hδ.continuous.comp continuous_snd)))
    (hΦ.continuous.comp ((continuous_fst.mul continuous_const).neg.prodMk
      (hγ.continuous.comp continuous_snd))) fun r hr => by
      have ht : |(1 - r) * s| ≤ |s| := by
        rw [abs_mul, abs_of_nonneg (by linarith [hr.2] : (0 : ℝ) ≤ 1 - r)]
        exact mul_le_of_le_one_left (abs_nonneg s) (by linarith [hr.1])
      have ht' : |(-(r * s))| ≤ |s| := by
        rw [abs_neg, abs_mul, abs_of_nonneg hr.1]
        exact mul_le_of_le_one_left (abs_nonneg s) hr.2
      have hts : (1 - r) * s * -(r * s) ≤ 0 := by
        nlinarith [mul_nonneg (mul_nonneg hr.1 (by linarith [hr.2] : (0 : ℝ) ≤ 1 - r))
          (mul_self_nonneg s)]
      have h0 : ¬ ((1 - r) * s = 0 ∧ -(r * s) = 0) := fun h => hs (by linarith [h.1, h.2])
      have key : ∀ {α β : ℝ → S} {x t : ℝ}, IsPushablePath Φ s W β → α x ∈ W →
          Φ ((1 - r) * s) (α x) ≠ Φ (-(r * s)) (β t) := fun {α β x t} hβ hα =>
        hβ.apart _ _ ht ht' hts h0 _ hα _ (mem_range_self t)
      have key' : ∀ {α β : ℝ → S} {x t : ℝ}, IsPushablePath Φ s W α → β t ∈ W →
          Φ ((1 - r) * s) (α x) ≠ Φ (-(r * s)) (β t) := fun {α β x t} hα hβ =>
        hα.apart.symm _ _ ht ht' hts h0 _ (mem_range_self x) _ hβ
      rintro ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
      exacts [key' hδ hγ.start_mem, key' hδ hγ.end_mem, key hγ hδ.start_mem,
        key hγ hδ.end_mem]
  simp only [sub_zero, one_mul, zero_mul, neg_zero, sub_self] at hH
  rw [show Φ 0 ∘ γ = γ from funext fun x => hΦ.apply_zero _,
    show Φ 0 ∘ δ = δ from funext fun x => hΦ.apply_zero _, hsw] at hH
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero
    (show (crossCount (Φ s) γ δ : ℂ) * (2 * π * Complex.I) =
      -(crossCount (Φ (-s)) δ γ : ℂ) * (2 * π * Complex.I) by linear_combination e₁ + e₂ - hH)

/-- **The pairing is alternating.** -/
theorem pairing_swap (hΦ : IsPush Φ V) (hs : s ≠ 0) {P Q : Chain S} (hP : IsPushable Φ s W P)
    (hQ : IsPushable Φ s W Q) : pairing Φ s P Q = -pairing Φ s Q P := by
  rw [pairing_apply, pairing_apply, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have e₁ := crossCount_swap hΦ hs (hP γ hγ) (hQ δ hδ)
  have e₂ := crossCount_swap hΦ hs (hQ δ hδ) (hP γ hγ)
  rw [pairWeight, pairWeight, e₁, e₂]
  push_cast
  ring

/-- A chain pairs with itself to zero. -/
theorem pairing_self (hΦ : IsPush Φ V) (hs : s ≠ 0) {P : Chain S} (hP : IsPushable Φ s W P) :
    pairing Φ s P P = 0 := by
  linarith [pairing_swap hΦ hs hP hP]

/-- An arc in the first place read on its circle. -/
theorem pairIncrement_arc_left {e : Circle → S} {δ : ℝ → S} (he : Continuous e)
    (hδ : Continuous δ) {p q c c' : ℝ} (hc : ∀ u, e u ≠ δ c ∧ e u ≠ δ c')
    (hp : ∀ t, e (Circle.exp p) ≠ δ t ∧ e (Circle.exp q) ≠ δ t) :
    pairIncrement (arc e p q) δ 0 1 c c' = pairIncrement (e ∘ Circle.exp) δ p q c c' := by
  have h := pairIncrement_comp (γ := e ∘ Circle.exp) (a := 0) (b := 1) (c := c) (d' := c')
    (he.comp Circle.exp.continuous) hδ (α := fun t => p + t * (q - p)) (β := id) (by fun_prop)
    continuous_id (fun x => hc _) fun t => by
      simpa only [Function.comp_apply, zero_mul, add_zero, one_mul, add_sub_cancel] using hp t
  simp only [id, Function.comp_id, zero_mul, add_zero, one_mul, add_sub_cancel] at h
  exact h

/-- An arc cut in two, in the crossing count with a pushed path. -/
theorem crossCount_arc_split (hΦ : IsPush Φ V) (hs : s ≠ 0) {e : Circle → S} (he : Continuous e)
    (hW : PushApart Φ W (range e) s) {p q r : ℝ} (hp : e (Circle.exp p) ∈ W)
    (hq : e (Circle.exp q) ∈ W) (hr : e (Circle.exp r) ∈ W) {δ : ℝ → S}
    (hδ : IsPushablePath Φ s W δ) :
    crossCount (Φ s) (arc e p q) δ + crossCount (Φ s) (arc e q r) δ =
      crossCount (Φ s) (arc e p r) δ := by
  have hc : Continuous (Φ s ∘ δ) :=
    (continuous_push hΦ s).comp hδ.continuous
  have h₁ : ∀ u, e u ≠ (Φ s ∘ δ) 0 ∧ e u ≠ (Φ s ∘ δ) 1 := fun u =>
    ⟨hW.symm.ne hΦ.apply_zero hs le_rfl (mem_range_self u) hδ.start_mem,
      hW.symm.ne hΦ.apply_zero hs le_rfl (mem_range_self u) hδ.end_mem⟩
  have h₂ : ∀ {x : ℝ}, e (Circle.exp x) ∈ W → ∀ t, e (Circle.exp x) ≠ (Φ s ∘ δ) t := fun hx t =>
    hδ.apart.ne hΦ.apply_zero hs le_rfl hx (mem_range_self t)
  have key : ∀ {x y : ℝ}, e (Circle.exp x) ∈ W → e (Circle.exp y) ∈ W →
      (crossCount (Φ s) (arc e x y) δ : ℂ) * (2 * π * Complex.I) =
        pairIncrement (e ∘ Circle.exp) (Φ s ∘ δ) x y 0 1 := fun hx hy => by
    have hγ := isPushablePath_arc he hW hx hy
    rw [crossCount_mul (continuous_push hΦ s) hγ.continuous
      hδ.continuous (endsApart_push hΦ hs hγ hδ),
      pairIncrement_arc_left he hc h₁ fun t => ⟨h₂ hx t, h₂ hy t⟩]
  have hsplit := pairIncrement_split_fst (a := p) (m := q) (b := r) (c := (0 : ℝ)) (d' := 1)
    (he.comp Circle.exp.continuous) hc (fun x => h₁ _) fun x hx t => by
      rcases hx with rfl | rfl | rfl
      exacts [h₂ hp t, h₂ hq t, h₂ hr t]
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero
    (show ((crossCount (Φ s) (arc e p q) δ : ℂ) + crossCount (Φ s) (arc e q r) δ) *
      (2 * π * Complex.I) = (crossCount (Φ s) (arc e p r) δ : ℂ) * (2 * π * Complex.I) by
      rw [add_mul, key hp hq, key hq hr, key hp hr, hsplit])

/-- **Arcs of a family add**, paired with any chain. -/
theorem pairing_arcs_split (hΦ : IsPush Φ V) (hs : s ≠ 0) {g : Fin d → Circle → S}
    (hg : ∀ k, Continuous (g k)) (hW : PushApart Φ W (⋃ k, range (g k)) s) {p q r : Fin d → ℝ}
    (hp : ∀ k, g k (Circle.exp (p k)) ∈ W) (hq : ∀ k, g k (Circle.exp (q k)) ∈ W)
    (hr : ∀ k, g k (Circle.exp (r k)) ∈ W) {Q : Chain S} (hQ : IsPushable Φ s W Q) :
    pairing Φ s (arcs g p q) Q + pairing Φ s (arcs g q r) Q = pairing Φ s (arcs g p r) Q := by
  rw [← LinearMap.add_apply]
  refine linearMap_apply_eq fun δ hδ => ?_
  simp only [arcs, map_sum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.add_apply,
    pairing_single_single, one_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hWk : PushApart Φ W (range (g k)) s := fun t t' ht ht' hts h0 x hx y hy =>
    hW t t' ht ht' hts h0 x hx y (mem_iUnion.2 ⟨k, hy⟩)
  have e₁ := crossCount_arc_split hΦ hs (hg k) hWk (hp k) (hq k) (hr k) (hQ δ hδ)
  have e₂ := crossCount_arc_split (s := -s) hΦ (neg_ne_zero.2 hs) (hg k)
    (fun t t' ht ht' => hWk t t' (by rwa [abs_neg] at ht) (by rwa [abs_neg] at ht'))
    (hp k) (hq k) (hr k) (hQ δ hδ).neg
  rw [pairWeight, pairWeight, pairWeight, ← e₁, ← e₂]
  push_cast
  ring

/-- **Arcs of one family pair to zero.** -/
theorem pairing_arcs_self (hΦ : IsPush Φ V) (hs : s ≠ 0) {g : Fin d → Circle → S}
    (hg : ∀ k, Continuous (g k)) (hgg : PushApart Φ (⋃ k, range (g k)) (⋃ k, range (g k)) s)
    (p q p' q' : Fin d → ℝ) : pairing Φ s (arcs g p q) (arcs g p' q') = 0 := by
  have hz : ∀ t : ℝ, t ≠ 0 → |t| ≤ |s| → ∀ k l,
      crossCount (Φ t) (arc (g k) (p k) (q k)) (arc (g l) (p' l) (q' l)) = 0 := by
    intro t ht hts k l
    have hc : ∀ (e : Circle → S) (x y : ℝ), Continuous e → Continuous (arc e x y) :=
      fun e x y he => he.comp (Circle.exp.continuous.comp (by fun_prop))
    rw [crossCount, pairIncrement_eq_zero (hc _ _ _ (hg k))
      ((continuous_push hΦ t).comp (hc _ _ _ (hg l))) fun x _ =>
        hgg.ne hΦ.apply_zero ht hts
          (mem_iUnion.2 ⟨k, range_arc_subset _ _ _ (mem_range_self _)⟩)
          (mem_iUnion.2 ⟨l, range_arc_subset _ _ _ (mem_range_self _)⟩)]
    simp
  simp only [arcs, map_sum, LinearMap.coe_sum, Finset.sum_apply, pairing_single_single, pairWeight,
    hz s hs le_rfl, hz (-s) (neg_ne_zero.2 hs) (abs_neg s).le]
  simp

/-- A full turn of a circle does not depend on where it starts. -/
theorem pairing_circle_base (hΦ : IsPush Φ V) (hs : s ≠ 0) {e : Circle → S} (he : Continuous e)
    (hW : PushApart Φ W (range e) s) {p q : ℝ} (hp : e (Circle.exp p) ∈ W)
    (hq : e (Circle.exp q) ∈ W) {Q : Chain S} (hQ : IsPushable Φ s W Q) :
    pairing Φ s (Finsupp.single (arc e q (q + 2 * π)) 1) Q =
      pairing Φ s (Finsupp.single (arc e p (p + 2 * π)) 1) Q := by
  have hW' : PushApart Φ W (⋃ _k : Fin 1, range e) s := by rwa [iUnion_const]
  have hturn : ∀ {x : ℝ}, e (Circle.exp x) ∈ W → e (Circle.exp (x + 2 * π)) ∈ W := fun {x} h => by
    rwa [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have e₁ := pairing_arcs_split hΦ hs (g := fun _ : Fin 1 => e) (fun _ => he) hW'
    (p := fun _ => p) (q := fun _ => q) (r := fun _ => q + 2 * π) (fun _ => hp) (fun _ => hq)
    (fun _ => hturn hq) hQ
  have e₂ := pairing_arcs_split hΦ hs (g := fun _ : Fin 1 => e) (fun _ => he) hW'
    (p := fun _ => p) (q := fun _ => p + 2 * π) (r := fun _ => q + 2 * π) (fun _ => hp)
    (fun _ => hturn hp) (fun _ => hturn hq) hQ
  have e₃ : arc e (p + 2 * π) (q + 2 * π) = arc e p q := by
    simpa using arc_add_turns e p q 1
  simp only [arcs, Finset.univ_unique, Finset.sum_singleton, e₃] at e₁ e₂
  linarith

end FloerTheory.AbsoluteGrading
