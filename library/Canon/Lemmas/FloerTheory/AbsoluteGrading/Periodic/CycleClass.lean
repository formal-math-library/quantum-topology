/-
The classes of cycles of paths as functionals on the classes of maps to the circle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CycleCrossing
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm

/-!
# The class of a cycle

The turns of a map to the circle along a path are the increment of a logarithm.  Their sum over a
cycle of paths is `2 π i` times a rational number, which depends only on the class of the map: the
value of the class of the cycle.  A full circle has the class of its degrees, and moving a cycle
by a push keeps its class.

## Main definitions

* `FloerTheory.AbsoluteGrading.turns`: the increment along a path.
* `FloerTheory.AbsoluteGrading.chainClass`: the class of a cycle.

## Main results

* `FloerTheory.AbsoluteGrading.chainClass_mul_eq`: its value through increments.
* `FloerTheory.AbsoluteGrading.chainClass_circle`: the class of a full circle.
* `FloerTheory.AbsoluteGrading.chainClass_mapDomain`: moving a cycle.
-/

noncomputable section

open Set Bruschlinsky FloerAnalysis FloerAnalysis.Increment HeegaardFloer
open scoped Manifold ContDiff Topology Real unitInterval

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S]

/-- The increment of a logarithm of the map along the path. -/
def turns (u : C(S, Circle)) (γ : ℝ → S) : ℂ := increment (fun t => (u (γ t) : ℂ)) 0 1

/-- The whole turns of the map along the path beyond the difference of the principal logarithms
at its ends. -/
def turnsCount (u : C(S, Circle)) (γ : ℝ → S) : ℤ :=
  round ((turns u γ - (Complex.log (u (γ 1)) - Complex.log (u (γ 0)))) / (2 * π * Complex.I)).re

/-- The values of a map along a path have no zero. -/
theorem coe_circle_ne_zero (u : C(S, Circle)) (p : S) : (u p : ℂ) ≠ 0 := Circle.coe_ne_zero _

/-- The turns and the whole turns. -/
theorem turnsCount_mul (u : C(S, Circle)) {γ : ℝ → S} (hγ : Continuous γ) :
    (turnsCount u γ : ℂ) * (2 * π * Complex.I) =
      turns u γ - (Complex.log (u (γ 1)) - Complex.log (u (γ 0))) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1
    (show Complex.exp (turns u γ - (Complex.log (u (γ 1)) - Complex.log (u (γ 0)))) = 1 by
      rw [turns, Complex.exp_sub, Complex.exp_sub, Complex.exp_log (coe_circle_ne_zero u _),
        Complex.exp_log (coe_circle_ne_zero u _),
        exp_increment (by fun_prop) fun t _ => coe_circle_ne_zero u _,
        div_self (div_ne_zero (coe_circle_ne_zero u _) (coe_circle_ne_zero u _))])
  rw [turnsCount, hn, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero, Complex.intCast_re,
    round_intCast]

/-- The turns of a product add. -/
theorem turns_mul (u v : C(S, Circle)) {γ : ℝ → S} (hγ : Continuous γ) :
    turns (u * v) γ = turns u γ + turns v γ := by
  rw [turns, turns, turns, ← increment_mul (by fun_prop) (fun t _ => coe_circle_ne_zero u _)
    (by fun_prop) fun t _ => coe_circle_ne_zero v _]
  exact increment_congr fun t _ => by simp

/-- Where the map has a logarithm the turns are the difference of its values. -/
theorem turns_eq_of_lift {u : C(S, Circle)} {γ : ℝ → S} {F : ℝ → ℝ}
    (hF : ContinuousOn F (uIcc 0 1)) (he : ∀ t ∈ uIcc (0 : ℝ) 1, u (γ t) = Circle.exp (F t)) :
    turns u γ = (F 1 - F 0) * Complex.I := by
  rw [turns, increment_eq (L := fun t => (F t : ℂ) * Complex.I)
    ((Complex.continuous_ofReal.comp_continuousOn hF).mul continuousOn_const) fun t ht => by
      rw [he t ht, Circle.coe_exp]]
  ring

/-- Paths that agree on the interval have equal turns. -/
theorem turns_congr (u : C(S, Circle)) {γ γ' : ℝ → S} (h : EqOn γ γ' (uIcc 0 1)) :
    turns u γ = turns u γ' :=
  increment_congr fun t ht => by rw [h ht]

/-- The turns along a composition add. -/
theorem turns_trans (u : C(S, Circle)) {a b c : S} (γ : Path a b) (γ' : Path b c) :
    turns u (γ.trans γ').extend = turns u γ.extend + turns u γ'.extend := by
  have hc : ∀ {p q : S} (η : Path p q), Continuous fun t => (u (η.extend t) : ℂ) := fun η =>
    continuous_subtype_val.comp (u.continuous.comp η.continuous_extend)
  have h0 : ∀ {p q : S} (η : Path p q) (t : ℝ), (u (η.extend t) : ℂ) ≠ 0 :=
    fun η t => coe_circle_ne_zero u _
  rw [turns, ← increment_add (p := 0) (q := 1) (b := 1 / 2) (hc (γ.trans γ')).continuousOn
    (fun t _ => h0 _ t) (left_mem_Icc.2 zero_le_one) ⟨by norm_num, by norm_num⟩
    (right_mem_Icc.2 zero_le_one)]
  congr 1
  · rw [turns, increment_congr (g := fun t => (u (γ.extend (2 * t)) : ℂ)) fun t ht => by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        rw [Path.extend_trans_of_le_half _ _ ht.2],
      increment_comp (α := fun t => 2 * t) (p := 0) (q := 1) (f := fun t => (u (γ.extend t) : ℂ))
        (by fun_prop) (fun t ht => by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
          exact ⟨mul_nonneg zero_le_two ht.1, by linarith [ht.2]⟩) (hc γ).continuousOn fun t _ => h0
              _ t]
    norm_num
  · rw [turns, increment_congr (g := fun t => (u (γ'.extend (2 * t - 1)) : ℂ)) fun t ht => by
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
        rw [Path.extend_trans_of_half_le _ _ ht.1],
      increment_comp (α := fun t => 2 * t - 1) (p := 0) (q := 1)
        (f := fun t => (u (γ'.extend t) : ℂ)) (by fun_prop) (fun t ht => by
          rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) (hc γ').continuousOn fun t _ => h0 _ t]
    norm_num

/-- A homotopy changes the turns by those of the paths of the two ends. -/
theorem turns_homotopy (u : C(S, Circle)) {Γ : ℝ → ℝ → S}
    (hΓ : Continuous fun z : ℝ × ℝ => Γ z.1 z.2) :
    turns u (Γ 1) - turns u (Γ 0) = turns u (fun r => Γ r 1) - turns u (fun r => Γ r 0) := by
  have hc : Continuous fun z : ℝ × ℝ => (u (Γ z.2 z.1) : ℂ) :=
    continuous_subtype_val.comp (u.continuous.comp (hΓ.comp continuous_swap))
  have h := rectIncrement_eq_zero (a := 0) (b := 1) (c := 0) (d := 1) hc.continuousOn
    fun _ _ => coe_circle_ne_zero u _
  simp only [rectIncrement] at h
  simp only [turns]
  linear_combination -h

/-- Homotopic paths have equal turns. -/
theorem turns_eq_of_homotopic (u : C(S, Circle)) {a b : S} {γ γ' : Path a b}
    (h : γ.Homotopic γ') : turns u γ.extend = turns u γ'.extend := by
  obtain ⟨H⟩ := h
  let G : ℝ → ℝ → S := fun r x => H (projIcc 0 1 zero_le_one r, projIcc 0 1 zero_le_one x)
  have hG : Continuous fun z : ℝ × ℝ => G z.1 z.2 := H.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  have e : ∀ r x, x = 0 ∨ x = 1 → G r x = G 0 x := by
    rintro r x (rfl | rfl) <;> simp [G]
  have hconst : ∀ x, x = 0 ∨ x = 1 → turns u (fun r => G r x) = 0 := fun x hx => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (u (G 0 x))
    rw [turns_eq_of_lift (F := fun _ => θ) continuousOn_const fun t _ => by rw [e t x hx, hθ]]
    simp
  have h := turns_homotopy u hG
  rw [hconst 0 (Or.inl rfl), hconst 1 (Or.inr rfl), sub_self, sub_eq_zero,
    show G 1 = γ'.extend from funext fun x => by simp [G, Path.extend, IccExtend],
    show G 0 = γ.extend from funext fun x => by simp [G, Path.extend, IccExtend]] at h
  exact h.symm

/-- The sum of the whole turns over a chain. -/
def chainTurns (u : C(S, Circle)) : Chain S →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun γ => (turnsCount u γ : ℚ)

/-- Over a cycle it is the sum of the turns. -/
theorem chainTurns_mul (u : C(S, Circle)) {P : Chain S} (hP : IsCycle P) :
    (chainTurns u P : ℂ) * (2 * π * Complex.I) = ∑ γ ∈ P.support, (P γ : ℂ) * turns u γ := by
  simp only [chainTurns, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib,
    ← sum_ends_eq_zero hP.boundary fun p => Complex.log (u p)]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [Rat.smul_def, mul_assoc, turnsCount_mul u (hP.continuous γ hγ)]
  ring

/-- A sum of cycles is a cycle. -/
theorem IsCycle.add {P Q : Chain S} (hP : IsCycle P) (hQ : IsCycle Q) : IsCycle (P + Q) :=
  ⟨fun γ hγ => by
    classical
    exact (Finset.mem_union.1 (Finsupp.support_add hγ)).elim (hP.continuous γ) (hQ.continuous γ),
    fun f => by rw [map_add, hP.boundary, hQ.boundary, add_zero]⟩

/-- A multiple of a cycle is a cycle. -/
theorem IsCycle.smul {P : Chain S} (hP : IsCycle P) (q : ℚ) : IsCycle (q • P) :=
  ⟨fun γ hγ => hP.continuous γ (Finsupp.support_smul hγ),
    fun f => by rw [map_smul, hP.boundary, smul_zero]⟩

/-- The empty chain is a cycle. -/
theorem IsCycle.zero : IsCycle (0 : Chain S) := ⟨by simp, fun f => map_zero _⟩

/-- Over a cycle the sum of turns is additive in the map and vanishes on maps with logarithms. -/
def cycleHom {P : Chain S} (hP : IsCycle P) : H1 S →+ ℚ :=
  QuotientAddGroup.lift _
    { toFun := fun u => chainTurns (Additive.toMul u) P
      map_zero' := by
        refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
        rw [chainTurns_mul _ hP, Rat.cast_zero, zero_mul]
        refine Finset.sum_eq_zero fun γ _ => ?_
        rw [turns_eq_of_lift (F := fun _ => 0) continuousOn_const fun t _ => by simp]
        simp
      map_add' := fun u v => by
        refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
        rw [Rat.cast_add, add_mul, chainTurns_mul _ hP, chainTurns_mul _ hP, chainTurns_mul _ hP,
          toMul_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun γ hγ => ?_
        rw [turns_mul _ _ (hP.continuous γ hγ)]
        ring }
    fun u hu => by
      obtain ⟨F, hF⟩ := (hu : IsNull (Additive.toMul u))
      change chainTurns (Additive.toMul u) P = 0
      refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
      rw [Rat.cast_zero, zero_mul]
      rw [chainTurns_mul _ hP, ← sum_ends_eq_zero hP.boundary fun p => (F p : ℂ) * Complex.I]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [turns_eq_of_lift (F := fun t => F (γ t))
        (F.continuous.comp (hP.continuous γ hγ)).continuousOn fun t _ => hF _, Rat.smul_def]
      ring

open Classical in
/-- The class of a cycle; zero on chains that are no cycles. -/
def chainClass (P : Chain S) : H1 S →ₗ[ℤ] ℚ :=
  if hP : IsCycle P then (cycleHom hP).toIntLinearMap else 0

/-- The value on the class of a map. -/
theorem chainClass_cls {P : Chain S} (hP : IsCycle P) (u : C(S, Circle)) :
    chainClass P (cls u) = chainTurns u P := by
  rw [chainClass, dif_pos hP]
  rfl

/-- **The value through increments.** -/
theorem chainClass_mul_eq {P : Chain S} (hP : IsCycle P) (u : C(S, Circle)) :
    (chainClass P (cls u) : ℂ) * (2 * π * Complex.I) =
      ∑ γ ∈ P.support, (P γ : ℂ) * turns u γ := by
  rw [chainClass_cls hP, chainTurns_mul u hP]

/-- The class is additive. -/
theorem chainClass_add {P Q : Chain S} (hP : IsCycle P) (hQ : IsCycle Q) :
    chainClass (P + Q) = chainClass P + chainClass Q := LinearMap.ext fun x => by
  obtain ⟨u, rfl⟩ := cls_surjective x
  rw [LinearMap.add_apply, chainClass_cls (hP.add hQ), chainClass_cls hP, chainClass_cls hQ,
    map_add]

/-- The class is homogeneous. -/
theorem chainClass_smul {P : Chain S} (hP : IsCycle P) (q : ℚ) :
    chainClass (q • P) = q • chainClass P := LinearMap.ext fun x => by
  obtain ⟨u, rfl⟩ := cls_surjective x
  rw [LinearMap.smul_apply, chainClass_cls (hP.smul q), chainClass_cls hP, map_smul]

/-- One closed path is a cycle. -/
theorem isCycle_single {γ : ℝ → S} (hγ : Continuous γ) (h : γ 0 = γ 1) (q : ℚ) :
    IsCycle (Finsupp.single γ q) :=
  ⟨fun δ hδ => by rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hδ)],
    fun f => by rw [chainBoundary_single, h, sub_self, mul_zero]⟩

/-- The value of the class of one closed path. -/
theorem chainClass_single_mul {γ : ℝ → S} (hγ : Continuous γ) (h : γ 0 = γ 1) (u : C(S, Circle)) :
    (chainClass (Finsupp.single γ (1 : ℚ)) (cls u) : ℂ) * (2 * π * Complex.I) = turns u γ := by
  rw [chainClass_mul_eq (isCycle_single hγ h 1), Finsupp.support_single _ one_ne_zero,
    Finset.sum_singleton]
  simp

/-- **A full circle** has the class of its degrees. -/
theorem chainClass_circle (g : C(Circle, S)) (p : ℝ) :
    chainClass (Finsupp.single (arc g p (p + 2 * π)) (1 : ℚ)) = circleClass ℚ g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, rfl⟩ := cls_surjective x
  have hc : Continuous (arc g p (p + 2 * π)) :=
    g.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  have hloop : arc g p (p + 2 * π) 0 = arc g p (p + 2 * π) 1 := by
    rw [arc_zero, arc_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [chainClass_single_mul hc hloop, circleClass_apply, Bruschlinsky.degree_cls, Rat.cast_intCast]
  obtain ⟨F, hF⟩ := Circle.exists_lift (u.comp g)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (show Circle.exp (F (p + 2 * π)) = Circle.exp (F p) by
    rw [hF, hF, Circle.exp_add, Circle.exp_two_pi, mul_one])
  rw [Circle.degree_eq_of_lift F.continuous hF hn,
    turns_eq_of_lift (u := u) (γ := arc g p (p + 2 * π)) (F := fun t => F (p + t * (p + 2 * π - p)))
      ((F.continuous.comp (by fun_prop :
        Continuous fun t : ℝ => p + t * (p + 2 * π - p))).continuousOn) fun t _ => (hF _).symm]
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel, hn]
  push_cast
  ring

/-- **Moving a cycle** along a homotopy of the identity keeps its class. -/
theorem chainClass_mapDomain {Φ : ℝ → S → S} (hΦ : Continuous fun x : ℝ × S => Φ x.1 x.2)
    (hΦ0 : ∀ p, Φ 0 p = p) (s : ℝ) {P : Chain S} (hP : IsCycle P) :
    IsCycle (Finsupp.mapDomain (Φ s ∘ ·) P) ∧
      chainClass (Finsupp.mapDomain (Φ s ∘ ·) P) = chainClass P := by
  classical
  have hc : Continuous (Φ s) := hΦ.comp (Continuous.prodMk_right s)
  have hcyc : IsCycle (Finsupp.mapDomain (Φ s ∘ ·) P) := by
    refine ⟨fun γ hγ => ?_, fun f => ?_⟩
    · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hγ)
      exact hc.comp (hP.continuous δ hδ)
    · rw [← hP.boundary (fun p => f (Φ s p)), chainBoundary, chainBoundary,
        Finsupp.linearCombination_mapDomain]
      rfl
  refine ⟨hcyc, LinearMap.ext fun x => ?_⟩
  obtain ⟨u, rfl⟩ := cls_surjective x
  refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [chainClass_mul_eq hcyc, chainClass_mul_eq hP]
  change (Finsupp.mapDomain (Φ s ∘ ·) P).sum (fun γ q => (q : ℂ) * turns u γ) = _
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; exact add_mul _ _ _),
      Finsupp.sum,
    ← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← sum_ends_eq_zero hP.boundary fun p => turns u (fun r => Φ (r * s) p)]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have h := turns_homotopy u (Γ := fun r t => Φ (r * s) (γ t))
    (hΦ.comp ((continuous_fst.mul continuous_const).prodMk ((hP.continuous γ hγ).comp continuous_snd)))
  simp only [one_mul, zero_mul, hΦ0] at h
  rw [Rat.smul_def, show Φ s ∘ γ = fun t => Φ s (γ t) from rfl]
  linear_combination (P γ : ℂ) * h

end FloerTheory.AbsoluteGrading
