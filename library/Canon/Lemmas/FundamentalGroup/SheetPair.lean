/-
Homomorphisms of a fundamental group from a pair of circle-valued functions that are never both
equal to `1`.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.FundamentalGroup.Winding

/-!
# A pair of sheets

Let `A`, `B` be continuous maps from a space `X` to the circle which do not take the value `1` at
the same point.  The level sets `A = 1` and `B = 1` are two disjoint "sheets", and for any two
elements `x`, `y` of a group `H` there is a function `Ψ` on the paths of `X` which counts the
crossings: it is multiplicative, invariant under homotopy, sends a path that avoids the sheet
`B = 1` to the power of `x` given by the number of times the path crosses the sheet `A = 1`, and
a path that avoids the sheet `A = 1` to the corresponding power of `y`.  The number of crossings
is read off from a continuous real lift `Γ` of the circle-valued function along the path
(`Circle.exp ∘ Γ = A ∘ γ`): it is `⌊Γ 1 / 2π⌋ - ⌊Γ 0 / 2π⌋`.

The function is obtained from the cocycle form of the Seifert-van Kampen theorem
(`VanKampen.exists_extension`) for the open sets `B ≠ 1` and `A ≠ 1`.  On loops it gives a
homomorphism of the fundamental group.

## Main definitions and results

* `FundamentalGroup.crossNum A γ`: the number of crossings of the sheet `A = 1` along `γ`.
* `FundamentalGroup.IsSheetCocycle A B x y Ψ`: the function `Ψ` counts crossings as above.
* `FundamentalGroup.exists_isSheetCocycle`: such a function exists.
* `FundamentalGroup.arcPath c a b`: the path `t ↦ c (a + t (b - a))` along a curve `c : ℝ → X`.
* `FundamentalGroup.IsSheetCocycle.arcPath_mul`, `arcPath_left`, `arcPath_right`,
  `arcPath_eq_one`: the values on the arcs of a curve.
* `FundamentalGroup.IsSheetCocycle.exists_monoidHom`: the homomorphism of the fundamental group,
  which kills every closed curve on which `Ψ` is trivial.
-/

open Set unitInterval Topology

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]

/-- Two continuous real lifts of one circle-valued function on the unit interval differ by a
constant multiple of `2π`. -/
theorem exists_int_forall_eq_add_of_exp_eq (Γ Γ' : C(I, ℝ))
    (h : ∀ t, Circle.exp (Γ' t) = Circle.exp (Γ t)) :
    ∃ m : ℤ, ∀ t, Γ' t = Γ t + m * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h 0)
  refine ⟨m, fun t => ?_⟩
  have key : (Γ' : I → ℝ) = fun t => Γ t + m * (2 * Real.pi) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq Γ'.continuous (by fun_prop) ?_ 0 hm
    funext t
    change Circle.exp (Γ' t) = Circle.exp (Γ t + m * (2 * Real.pi))
    rw [h t]
    exact (Circle.exp_eq_exp.2 ⟨m, rfl⟩).symm
  exact congrFun key t

/-- The number of times a real lift crosses the multiples of `2π`, from its end values, is the
same for two continuous real lifts of one circle-valued function. -/
theorem floor_sub_floor_eq_of_exp_eq (Γ Γ' : C(I, ℝ))
    (h : ∀ t, Circle.exp (Γ' t) = Circle.exp (Γ t)) :
    ⌊Γ' 1 / (2 * Real.pi)⌋ - ⌊Γ' 0 / (2 * Real.pi)⌋ =
      ⌊Γ 1 / (2 * Real.pi)⌋ - ⌊Γ 0 / (2 * Real.pi)⌋ := by
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add_of_exp_eq Γ Γ' h
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have e : ∀ t, ⌊Γ' t / (2 * Real.pi)⌋ = ⌊Γ t / (2 * Real.pi)⌋ + m := by
    intro t
    rw [hm t, add_div, mul_div_assoc, div_self hpi, mul_one, Int.floor_add_intCast]
  rw [e 1, e 0]
  ring

/-- A continuous real lift of a circle-valued function that avoids `1` stays between two
consecutive multiples of `2π`. -/
theorem floor_eq_of_forall_exp_ne_one (Γ : C(I, ℝ)) (h : ∀ t, Circle.exp (Γ t) ≠ 1) :
    ⌊Γ 1 / (2 * Real.pi)⌋ = ⌊Γ 0 / (2 * Real.pi)⌋ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hcont : Continuous fun t : I => Γ t / (2 * Real.pi) := by fun_prop
  have hint : ∀ (t : I) (k : ℤ), Γ t / (2 * Real.pi) ≠ k := by
    intro t k hk
    apply h t
    have : Γ t = 0 + k * (2 * Real.pi) := by
      rw [zero_add, ← hk, div_mul_cancel₀ _ hpi]
    rw [← Circle.exp_zero]
    exact Circle.exp_eq_exp.2 ⟨k, this⟩
  rcases lt_trichotomy ⌊Γ 1 / (2 * Real.pi)⌋ ⌊Γ 0 / (2 * Real.pi)⌋ with hlt | heq | hgt
  · exfalso
    have h1 : Γ 1 / (2 * Real.pi) < (⌊Γ 1 / (2 * Real.pi)⌋ + 1 : ℤ) := by
      push_cast
      exact Int.lt_floor_add_one _
    have h2 : ((⌊Γ 1 / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) ≤ Γ 0 / (2 * Real.pi) :=
      (Int.cast_le.2 (Int.add_one_le_iff.2 hlt)).trans (Int.floor_le _)
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) 0 hcont ⟨h1.le, h2⟩
    exact hint t _ ht
  · exact heq
  · exfalso
    have h1 : Γ 0 / (2 * Real.pi) < (⌊Γ 0 / (2 * Real.pi)⌋ + 1 : ℤ) := by
      push_cast
      exact Int.lt_floor_add_one _
    have h2 : ((⌊Γ 0 / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) ≤ Γ 1 / (2 * Real.pi) :=
      (Int.cast_le.2 (Int.add_one_le_iff.2 hgt)).trans (Int.floor_le _)
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hcont ⟨h1.le, h2⟩
    exact hint t _ ht

/-- The number of times the circle-valued function `A` crosses the value `1` along a path,
counted with sign: `⌊Γ 1 / 2π⌋ - ⌊Γ 0 / 2π⌋` for a continuous real lift `Γ` of `A` along the
path. -/
noncomputable def crossNum (A : C(X, Circle)) {p q : X} (γ : Path p q) : ℤ :=
  ⌊(Circle.isAddQuotientCoveringMap_exp.exists_lift (γ.map A.continuous)).choose 1 /
      (2 * Real.pi)⌋ -
    ⌊(Circle.isAddQuotientCoveringMap_exp.exists_lift (γ.map A.continuous)).choose 0 /
      (2 * Real.pi)⌋

/-- The crossing number is read off from any continuous real lift. -/
theorem crossNum_eq (A : C(X, Circle)) {p q : X} (γ : Path p q) (Γ : C(I, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = A (γ t)) :
    crossNum A γ = ⌊Γ 1 / (2 * Real.pi)⌋ - ⌊Γ 0 / (2 * Real.pi)⌋ :=
  floor_sub_floor_eq_of_exp_eq Γ _ fun t =>
    ((Circle.isAddQuotientCoveringMap_exp.exists_lift (γ.map A.continuous)).choose_spec t).trans
      (hΓ t).symm

/-- The crossing number vanishes on a path along which the function avoids `1`. -/
theorem crossNum_eq_zero (A : C(X, Circle)) {p q : X} (γ : Path p q) (h : ∀ t, A (γ t) ≠ 1) :
    crossNum A γ = 0 := by
  obtain ⟨Γ, hΓ⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift (γ.map A.continuous)
  have hΓ' : ∀ t, Circle.exp (Γ t) = A (γ t) := hΓ
  rw [crossNum_eq A γ Γ hΓ', floor_eq_of_forall_exp_ne_one Γ fun t => by rw [hΓ' t]; exact h t,
    sub_self]

/-- The crossing number is additive along composable paths. -/
theorem crossNum_trans (A : C(X, Circle)) {p q r : X} (γ : Path p q) (δ : Path q r) :
    crossNum A (γ.trans δ) = crossNum A γ + crossNum A δ := by
  obtain ⟨Γ, hΓ⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift (γ.map A.continuous)
  have hΓ' : ∀ t, Circle.exp (Γ t) = A (γ t) := hΓ
  obtain ⟨Δ, hΔ0, hΔ⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift_from
    (δ.map A.continuous) (Γ 1) (by rw [hΓ' 1, γ.target])
  have hΔ' : ∀ t, Circle.exp (Δ t) = A (δ t) := hΔ
  let P : Path (Γ 0) (Γ 1) := ⟨Γ, rfl, rfl⟩
  let Q : Path (Γ 1) (Δ 1) := ⟨Δ, hΔ0, rfl⟩
  have hPQ : ∀ t, Circle.exp ((P.trans Q : C(I, ℝ)) t) = A ((γ.trans δ) t) := by
    intro t
    change Circle.exp ((P.trans Q) t) = A ((γ.trans δ) t)
    simp only [Path.trans_apply]
    split_ifs
    · exact hΓ' _
    · exact hΔ' _
  have e1 : (P.trans Q : C(I, ℝ)) 1 = Δ 1 := (P.trans Q).target
  have e0 : (P.trans Q : C(I, ℝ)) 0 = Γ 0 := (P.trans Q).source
  rw [crossNum_eq A _ _ hPQ, crossNum_eq A γ Γ hΓ', crossNum_eq A δ Δ hΔ', e1, e0, hΔ0]
  ring

/-- The crossing number is the same on homotopic paths. -/
theorem crossNum_eq_of_homotopic (A : C(X, Circle)) {p q : X} {γ δ : Path p q}
    (h : γ.Homotopic δ) : crossNum A γ = crossNum A δ := by
  obtain ⟨e, he⟩ := Circle.isAddQuotientCoveringMap_exp.surjective (A p)
  have h0 : (γ.map A.continuous : C(I, Circle)) 0 = Circle.exp e := by
    rw [he]
    exact (γ.map A.continuous).source
  have h0' : (δ.map A.continuous : C(I, Circle)) 0 = Circle.exp e := by
    rw [he]
    exact (δ.map A.continuous).source
  have hrel : ContinuousMap.HomotopicRel (γ.map A.continuous : C(I, Circle))
      (δ.map A.continuous : C(I, Circle)) {0, 1} := h.map A
  have h1 := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel hrel e h0 h0'
  have hl : ∀ t, Circle.exp (Circle.isCoveringMap_exp.liftPath _ e h0 t) = A (γ t) := fun t =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ e h0) t
  have hl' : ∀ t, Circle.exp (Circle.isCoveringMap_exp.liftPath _ e h0' t) = A (δ t) := fun t =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ e h0') t
  rw [crossNum_eq A γ _ hl, crossNum_eq A δ _ hl', h1,
    Circle.isCoveringMap_exp.liftPath_zero _ e h0, Circle.isCoveringMap_exp.liftPath_zero _ e h0']

/-- The function `Ψ` on the paths of `X` counts the crossings of the sheets `A = 1` and `B = 1`
with the elements `x` and `y` of the group `H`: it is multiplicative on composable paths and
invariant under homotopy, and on a path `γ` that avoids the sheet `B = 1` it is the power of `x`
with exponent `⌊Γ 1 / 2π⌋ - ⌊Γ 0 / 2π⌋`, for every continuous real lift `Γ` of `A` along `γ`;
likewise with `A`, `B` and `x`, `y` exchanged. -/
def IsSheetCocycle (A B : C(X, Circle)) (x y : H) (Ψ : ∀ p q : X, Path p q → H) : Prop :=
  (∀ {p q r : X} (γ : Path p q) (δ : Path q r), Ψ _ _ (γ.trans δ) = Ψ _ _ γ * Ψ _ _ δ) ∧
  (∀ {p q : X} (γ δ : Path p q), γ.Homotopic δ → Ψ _ _ γ = Ψ _ _ δ) ∧
  (∀ {p q : X} (γ : Path p q) (Γ : C(I, ℝ)), (∀ t, B (γ t) ≠ 1) →
    (∀ t, Circle.exp (Γ t) = A (γ t)) →
      Ψ _ _ γ = x ^ (⌊Γ 1 / (2 * Real.pi)⌋ - ⌊Γ 0 / (2 * Real.pi)⌋)) ∧
  ∀ {p q : X} (γ : Path p q) (Γ : C(I, ℝ)), (∀ t, A (γ t) ≠ 1) →
    (∀ t, Circle.exp (Γ t) = B (γ t)) →
      Ψ _ _ γ = y ^ (⌊Γ 1 / (2 * Real.pi)⌋ - ⌊Γ 0 / (2 * Real.pi)⌋)

/-- **Two disjoint sheets give a crossing function.**  For continuous maps `A`, `B` to the circle
which are never both `1`, and any two elements `x`, `y` of a group, there is a function on paths
that counts the crossings of the sheet `A = 1` with `x` and those of the sheet `B = 1` with
`y`. -/
theorem exists_isSheetCocycle (A B : C(X, Circle)) (hAB : ∀ p, A p ≠ 1 ∨ B p ≠ 1) (x y : H) :
    ∃ Ψ : ∀ p q : X, Path p q → H, IsSheetCocycle A B x y Ψ := by
  classical
  have hU : IsOpen {p : X | B p ≠ 1} := isOpen_ne_fun B.continuous continuous_const
  have hV : IsOpen {p : X | A p ≠ 1} := isOpen_ne_fun A.continuous continuous_const
  have hUV : {p : X | B p ≠ 1} ∪ {p : X | A p ≠ 1} = univ :=
    eq_univ_of_forall fun p => (hAB p).symm
  let Φ : ∀ a b : X, Path a b → H := fun a b γ =>
    if ∀ t, B (γ t) ≠ 1 then x ^ crossNum A γ
    else if ∀ t, A (γ t) ≠ 1 then y ^ crossNum B γ else 1
  have hΦU : ∀ {a b : X} (γ : Path a b), (∀ t, B (γ t) ≠ 1) → Φ a b γ = x ^ crossNum A γ :=
    fun γ h => if_pos h
  have hΦV : ∀ {a b : X} (γ : Path a b), (∀ t, A (γ t) ≠ 1) → Φ a b γ = y ^ crossNum B γ := by
    intro a b γ h
    by_cases hB : ∀ t, B (γ t) ≠ 1
    · rw [hΦU γ hB, crossNum_eq_zero A γ h, crossNum_eq_zero B γ hB, zpow_zero, zpow_zero]
    · exact (if_neg hB).trans (if_pos h)
  have hhom : ∀ {s : Set X} {a b : X} (p q : Path a b) (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → p.Homotopic q := by
    intro s a b p q hp hq hpq
    exact Path.Homotopic.of_forall_eq
      (p' := (p.subtypeMk hp).map continuous_subtype_val)
      (q' := (q.subtypeMk hq).map continuous_subtype_val) (fun t => rfl) (fun t => rfl)
      (hpq.map ⟨Subtype.val, continuous_subtype_val⟩)
  have hcU : VanKampen.IsCocycleOn {p : X | B p ≠ 1} Φ := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
    · rw [hΦU _ (Path.trans_mem hp hq), hΦU p hp, hΦU q hq, crossNum_trans, zpow_add]
    · rw [hΦU p hp, hΦU q hq, crossNum_eq_of_homotopic A (hhom p q hp hq hpq)]
  have hcV : VanKampen.IsCocycleOn {p : X | A p ≠ 1} Φ := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
    · rw [hΦV _ (Path.trans_mem hp hq), hΦV p hp, hΦV q hq, crossNum_trans, zpow_add]
    · rw [hΦV p hp, hΦV q hq, crossNum_eq_of_homotopic B (hhom p q hp hq hpq)]
  obtain ⟨Ψ, hΨ, hmul, hinv⟩ := VanKampen.exists_extension hU hV hUV hcU hcV
  refine ⟨Ψ, fun γ δ => hmul γ δ, fun γ δ h => hinv γ δ h, fun γ Γ hB hΓ => ?_,
    fun γ Γ hA hΓ => ?_⟩
  · rw [hΨ γ (Or.inl hB), hΦU γ hB, crossNum_eq A γ Γ hΓ]
  · rw [hΨ γ (Or.inr hA), hΦV γ hA, crossNum_eq B γ Γ hΓ]

/-- The path `t ↦ c (a + t (b - a))`, `t ∈ [0, 1]`, along a curve `c : ℝ → X`. -/
def arcPath (c : C(ℝ, X)) (a b : ℝ) : Path (c a) (c b) where
  toFun t := c (a + t * (b - a))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The point at the time `t` of the path along `c` from `c a` to `c b` is `c (a + t (b - a))`. -/
@[simp]
theorem arcPath_apply (c : C(ℝ, X)) (a b : ℝ) (t : I) :
    arcPath c a b t = c (a + t * (b - a)) := rfl

/-- The points of an arc of a curve lie on the curve between its end parameters. -/
theorem add_mul_sub_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : I) : a + t * (b - a) ∈ Icc a b := by
  have h0 := t.2.1
  have h1 := t.2.2
  constructor
  · nlinarith
  · nlinarith

namespace IsSheetCocycle

variable {A B : C(X, Circle)} {x y : H} {Ψ : ∀ p q : X, Path p q → H}

/-- A crossing function is trivial on the constant paths. -/
theorem refl (h : IsSheetCocycle A B x y Ψ) (p : X) : Ψ _ _ (Path.refl p) = 1 := by
  have h1 := h.1 (Path.refl p) (Path.refl p)
  rw [Path.refl_trans_refl] at h1
  exact mul_eq_left.1 h1.symm

/-- The value of a crossing function on the reverse of a path is the inverse of its value on
the path. -/
theorem symm (h : IsSheetCocycle A B x y Ψ) {p q : X} (γ : Path p q) :
    Ψ _ _ γ.symm = (Ψ _ _ γ)⁻¹ := by
  have h1 := h.1 γ γ.symm
  rw [← h.2.1 _ _ ⟨Path.Homotopy.reflTransSymm γ⟩, h.refl] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

/-- The value on an arc of a curve is the product of the values on two consecutive pieces. -/
theorem arcPath_mul (h : IsSheetCocycle A B x y Ψ) (c : C(ℝ, X)) (a b d : ℝ) :
    Ψ _ _ (arcPath c a d) = Ψ _ _ (arcPath c a b) * Ψ _ _ (arcPath c b d) := by
  rw [← h.1]
  refine h.2.1 _ _ ?_
  have key := (SimplyConnectedSpace.paths_homotopic (arcPath (ContinuousMap.id ℝ) a d)
    ((arcPath (ContinuousMap.id ℝ) a b).trans (arcPath (ContinuousMap.id ℝ) b d))).map c
  rw [Path.map_trans] at key
  exact key

/-- On an arc of a curve that avoids the sheet `B = 1`, the value is the power of `x` whose
exponent is read off from a continuous real lift of `A` along the arc. -/
theorem arcPath_left (h : IsSheetCocycle A B x y Ψ) (c : C(ℝ, X)) {a b : ℝ} (hab : a ≤ b)
    {Γ : ℝ → ℝ} (hΓ : ContinuousOn Γ (Icc a b)) (hB : ∀ s ∈ Icc a b, B (c s) ≠ 1)
    (hA : ∀ s ∈ Icc a b, Circle.exp (Γ s) = A (c s)) :
    Ψ _ _ (arcPath c a b) = x ^ (⌊Γ b / (2 * Real.pi)⌋ - ⌊Γ a / (2 * Real.pi)⌋) := by
  let Γ' : C(I, ℝ) := ⟨fun t => Γ (a + t * (b - a)),
    hΓ.comp_continuous (by fun_prop) (add_mul_sub_mem_Icc hab)⟩
  have h1 := h.2.2.1 (arcPath c a b) Γ' (fun t => hB _ (add_mul_sub_mem_Icc hab t))
    (fun t => hA _ (add_mul_sub_mem_Icc hab t))
  have e1 : Γ' 1 = Γ b := by
    change Γ (a + ((1 : I) : ℝ) * (b - a)) = Γ b
    rw [Icc.coe_one, one_mul, add_sub_cancel]
  have e0 : Γ' 0 = Γ a := by
    change Γ (a + ((0 : I) : ℝ) * (b - a)) = Γ a
    rw [Icc.coe_zero, zero_mul, add_zero]
  rw [h1, e1, e0]

/-- On an arc of a curve that avoids the sheet `A = 1`, the value is the power of `y` whose
exponent is read off from a continuous real lift of `B` along the arc. -/
theorem arcPath_right (h : IsSheetCocycle A B x y Ψ) (c : C(ℝ, X)) {a b : ℝ} (hab : a ≤ b)
    {Γ : ℝ → ℝ} (hΓ : ContinuousOn Γ (Icc a b)) (hA : ∀ s ∈ Icc a b, A (c s) ≠ 1)
    (hB : ∀ s ∈ Icc a b, Circle.exp (Γ s) = B (c s)) :
    Ψ _ _ (arcPath c a b) = y ^ (⌊Γ b / (2 * Real.pi)⌋ - ⌊Γ a / (2 * Real.pi)⌋) := by
  let Γ' : C(I, ℝ) := ⟨fun t => Γ (a + t * (b - a)),
    hΓ.comp_continuous (by fun_prop) (add_mul_sub_mem_Icc hab)⟩
  have h1 := h.2.2.2 (arcPath c a b) Γ' (fun t => hA _ (add_mul_sub_mem_Icc hab t))
    (fun t => hB _ (add_mul_sub_mem_Icc hab t))
  have e1 : Γ' 1 = Γ b := by
    change Γ (a + ((1 : I) : ℝ) * (b - a)) = Γ b
    rw [Icc.coe_one, one_mul, add_sub_cancel]
  have e0 : Γ' 0 = Γ a := by
    change Γ (a + ((0 : I) : ℝ) * (b - a)) = Γ a
    rw [Icc.coe_zero, zero_mul, add_zero]
  rw [h1, e1, e0]

/-- The value is trivial on an arc of a curve that avoids both sheets. -/
theorem arcPath_eq_one (h : IsSheetCocycle A B x y Ψ) (c : C(ℝ, X)) {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ s ∈ Icc a b, A (c s) ≠ 1) (hB : ∀ s ∈ Icc a b, B (c s) ≠ 1) :
    Ψ _ _ (arcPath c a b) = 1 := by
  obtain ⟨Γ, hΓ⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift
    ((arcPath c a b).map A.continuous)
  have hΓ' : ∀ t, Circle.exp (Γ t) = A (arcPath c a b t) := hΓ
  rw [h.2.2.1 (arcPath c a b) Γ (fun t => hB _ (add_mul_sub_mem_Icc hab t)) hΓ',
    floor_eq_of_forall_exp_ne_one Γ fun t => by
      rw [hΓ' t]
      exact hA _ (add_mul_sub_mem_Icc hab t),
    sub_self, zpow_zero]

/-- The value on the loop that runs once around a closed curve `γ` is the value on the arc of
the curve `s ↦ γ (exp s)` from `a` to `a + 2π`, up to conjugation; in particular the one is
trivial exactly when the other is. -/
theorem circleLoop_eq_one_iff (h : IsSheetCocycle A B x y Ψ) (γ : C(Circle, X)) (a : ℝ) :
    Ψ _ _ (circleLoop γ) = 1 ↔
      Ψ _ _ (arcPath (γ.comp ⟨Circle.exp, Circle.exp.continuous⟩) a (a + 2 * Real.pi)) = 1 := by
  set c : C(ℝ, X) := γ.comp ⟨Circle.exp, Circle.exp.continuous⟩ with hc
  have hper : ∀ s, c (s + 2 * Real.pi) = c s := fun s =>
    congrArg γ (Circle.exp_add_two_pi s)
  have e1 : Ψ _ _ (circleLoop γ) = Ψ _ _ (arcPath c 0 (2 * Real.pi)) :=
    VanKampen.congr_of_forall_eq Ψ _ _ fun t => by
      change γ (Circle.exp (2 * Real.pi * t)) = γ (Circle.exp (0 + t * (2 * Real.pi - 0)))
      rw [zero_add, sub_zero, mul_comm]
  have e2 : Ψ _ _ (arcPath c (2 * Real.pi) (a + 2 * Real.pi)) = Ψ _ _ (arcPath c 0 a) :=
    VanKampen.congr_of_forall_eq Ψ _ _ fun t => by
      change c (2 * Real.pi + t * (a + 2 * Real.pi - 2 * Real.pi)) = c (0 + t * (a - 0))
      rw [← hper (0 + t * (a - 0))]
      congr 1
      ring
  have e3 : Ψ _ _ (arcPath c a 0) * Ψ _ _ (arcPath c 0 a) = 1 := by
    rw [← h.arcPath_mul c a 0 a,
      VanKampen.congr_of_forall_eq Ψ (arcPath c a a) (Path.refl (c a)) fun t => by simp,
      h.refl]
  rw [h.arcPath_mul c a 0 (a + 2 * Real.pi), h.arcPath_mul c 0 (2 * Real.pi) (a + 2 * Real.pi),
    e2, ← e1, eq_inv_of_mul_eq_one_right e3]
  constructor
  · intro hL
    rw [hL, one_mul, mul_inv_cancel]
  · intro hL
    rwa [← mul_assoc, mul_inv_eq_one, mul_eq_left] at hL

/-- **The homomorphism of a crossing function.**  A crossing function gives a homomorphism of
the fundamental group at every base point: the class of a loop `l` is sent to the inverse of the
value on `l`.  It kills every closed curve `γ` on whose loop the crossing function is trivial. -/
theorem exists_monoidHom (h : IsSheetCocycle A B x y Ψ) (x₀ : X) :
    ∃ φ : FundamentalGroup X x₀ →* H,
      (∀ l : Path x₀ x₀, φ (fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l)⁻¹) ∧
      ∀ γ : C(Circle, X), Ψ _ _ (circleLoop γ) = 1 → KillsLoop φ γ := by
  let hfun : FundamentalGroup X x₀ → H := fun g =>
    Quotient.liftOn g (fun l : Path x₀ x₀ => (Ψ _ _ l)⁻¹)
      fun l l' hl => congrArg Inv.inv (h.2.1 l l' hl)
  have hmul : ∀ g g', hfun (g * g') = hfun g * hfun g' := by
    intro g g'
    induction g using Quotient.inductionOn with | _ l =>
    induction g' using Quotient.inductionOn with | _ l' =>
    change (Ψ _ _ (l'.trans l))⁻¹ = (Ψ _ _ l)⁻¹ * (Ψ _ _ l')⁻¹
    rw [h.1, mul_inv_rev]
  refine ⟨MonoidHom.mk' hfun hmul, fun l => rfl, fun γ hγ g hg => ?_⟩
  obtain ⟨q, hq⟩ := hg
  induction g using Quotient.inductionOn with | _ l =>
  have h1 : (q.symm.trans (l.trans q)).Homotopic (circleLoop γ) := Quotient.exact hq
  have h2 := h.2.1 _ _ h1
  rw [h.1, h.1, h.symm, hγ] at h2
  have h3 : Ψ _ _ l = 1 := mul_eq_right.1 (inv_mul_eq_one.1 h2).symm
  change (Ψ _ _ l)⁻¹ = 1
  rw [h3, inv_one]

end IsSheetCocycle

end FundamentalGroup
