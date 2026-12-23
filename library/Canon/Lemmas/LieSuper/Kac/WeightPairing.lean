/-
The pairing of the weight spaces of a Cartan subspace by an invariant form.
-/
import Canon.Lemmas.LieSuper.Kac.Defs

/-!
# Weight spaces of a Cartan subspace and an invariant form

Let `H` be a Cartan subspace of a Lie superalgebra `g` (`LieSuperalgebraB.IsCartanSubspace`) and
let `B` be a form that metrizes `g`.  This file collects the first properties of the
decomposition of `g` into the weight spaces of `H`.

## Main statements

* `LieSuperalgebraB.weightSpace_le_inf_part_sup_inf_part`: the weight spaces of an even subspace
  are graded.
* `LieSuperalgebraB.iSupIndep_weightSpace`, `LieSuperalgebraB.finite_setOf_weightSpace_ne_bot`:
  the weight spaces are independent, and finitely many of them are not zero.
* `LieSuperalgebraB.IsMetrized.form_eq_zero_of_mem_weightSpace`: weight vectors are orthogonal
  unless their weights are opposite.
* `LieSuperalgebraB.IsCartanSubspace.exists_form_ne_zero`: the form pairs the weight space of `α`
  with that of `-α`; `LieSuperalgebraB.IsCartanSubspace.eq_zero_of_forall_form_eq_zero`: it is
  non-degenerate on `H`.
* `LieSuperalgebraB.IsCartanSubspace.form_coweight`: every linear form `α` on `H` is represented
  by its coweight, which is linear in `α`.
* `LieSuperalgebraB.IsCartanSubspace.bracket_eq_form_smul_coweight`: for `v` of weight `α` and
  `w` of weight `-α`, `[v, w] = B(v, w) h_α` with `h_α` the coweight of `α`.
* `LieSuperalgebraB.IsCartanSubspace.eq_zero_of_forall_weight_eq_zero`: the weights span the dual
  of `H` when the adjoint action is faithful.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

/-- The bracket with an even element is antisymmetric. -/
theorem bracket_eq_neg_of_mem_part_zero (g : LieSuperalgebraB K L) {x : L} (hx : x ∈ g.part 0)
    (y : L) : g.bracket x y = -g.bracket y x := by
  have key : ∀ (j : ZMod 2) (y : L), y ∈ g.part j → g.bracket x y = -g.bracket y x := by
    intro j y hy
    have h := g.bracket_skew 0 j x y hx hy
    rwa [ZMod.val_zero, zero_mul, pow_zero, one_smul] at h
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := LieSuper.exists_add_part g 0 y
  rw [map_add, LinearMap.map_add₂, key _ _ hy₀, key _ _ hy₁, neg_add]

/-- The two homogeneous components of a weight vector of an even subspace are weight vectors:
the weight spaces are graded. -/
theorem weightSpace_le_inf_part_sup_inf_part (hH : H ≤ g.part 0) (α : Module.Dual K H) :
    g.weightSpace H α ≤ (g.weightSpace H α ⊓ g.part 0) ⊔ (g.weightSpace H α ⊓ g.part 1) := by
  intro v hv
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := LieSuper.exists_add_part g 0 v
  rw [zero_add] at hv₁
  have key : ∀ x : H, g.bracket (x : L) v₀ = α x • v₀ ∧ g.bracket (x : L) v₁ = α x • v₁ := by
    intro x
    have h := hv x
    rw [map_add, smul_add] at h
    have h0 : g.bracket (x : L) v₀ - α x • v₀ ∈ g.part 0 :=
      Submodule.sub_mem _ (by simpa using g.bracket_mem 0 0 _ _ (hH x.2) hv₀)
        (Submodule.smul_mem _ _ hv₀)
    have h1 : g.bracket (x : L) v₁ - α x • v₁ ∈ g.part 1 :=
      Submodule.sub_mem _ (by simpa using g.bracket_mem 0 1 _ _ (hH x.2) hv₁)
        (Submodule.smul_mem _ _ hv₁)
    have h01 : g.bracket (x : L) v₀ - α x • v₀ = -(g.bracket (x : L) v₁ - α x • v₁) := by
      rw [eq_neg_iff_add_eq_zero, ← sub_eq_zero.mpr h]
      abel
    have hz : g.bracket (x : L) v₀ - α x • v₀ ∈ g.part 0 ⊓ g.part 1 :=
      ⟨h0, h01 ▸ Submodule.neg_mem _ h1⟩
    rw [g.isCompl.inf_eq_bot, Submodule.mem_bot] at hz
    refine ⟨sub_eq_zero.mp hz, sub_eq_zero.mp ?_⟩
    rw [← neg_eq_zero, ← h01, hz]
  exact Submodule.add_mem_sup ⟨fun x => (key x).1, hv₀⟩ ⟨fun x => (key x).2, hv₁⟩

/-- The weight spaces of a subspace are independent. -/
theorem iSupIndep_weightSpace (g : LieSuperalgebraB K L) (H : Submodule K L) :
    iSupIndep (g.weightSpace H) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun v _ _ i hi => absurd hi (Finset.notMem_empty i)
  | insert β s hβ ih =>
    intro v hv hsum
    have hs : ∀ α ∈ s, v α = 0 := by
      intro α hα
      have hne : α ≠ β := fun h => hβ (h ▸ hα)
      obtain ⟨x, hx⟩ : ∃ x : H, α x ≠ β x := by
        by_contra hcon
        push Not at hcon
        exact hne (LinearMap.ext hcon)
      have h1 := ih (fun γ => (γ x - β x) • v γ)
        (fun γ hγ => Submodule.smul_mem _ _ (hv γ (Finset.mem_insert_of_mem hγ))) ?_ α hα
      · exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hx)
      · have h2 : g.bracket (x : L) (∑ γ ∈ insert β s, v γ) - β x • ∑ γ ∈ insert β s, v γ = 0 := by
          rw [hsum, map_zero, smul_zero, sub_zero]
        rw [Finset.sum_insert hβ, map_add, smul_add, hv β (Finset.mem_insert_self β s) x,
          map_sum, Finset.smul_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at h2
        rw [← h2]
        refine Finset.sum_congr rfl fun γ hγ => ?_
        rw [hv γ (Finset.mem_insert_of_mem hγ) x, sub_smul]
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rwa [Finset.sum_insert hβ, Finset.sum_eq_zero hs, add_zero] at hsum
    · exact hs i hi

/-- A finite-dimensional Lie superalgebra has finitely many non-zero weight spaces. -/
theorem finite_setOf_weightSpace_ne_bot [FiniteDimensional K L] (g : LieSuperalgebraB K L)
    (H : Submodule K L) : {α : Module.Dual K H | g.weightSpace H α ≠ ⊥}.Finite :=
  Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace g H)

/-- Weight vectors of an even subspace are orthogonal for an invariant form unless their weights
are opposite. -/
theorem IsMetrized.form_eq_zero_of_mem_weightSpace (h : g.IsMetrized B) (hH : H ≤ g.part 0)
    {α β : Module.Dual K H} (hαβ : α + β ≠ 0) {v w : L} (hv : v ∈ g.weightSpace H α)
    (hw : w ∈ g.weightSpace H β) : B v w = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : H, (α + β) x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hαβ (LinearMap.ext hcon)
  have h1 : B (g.bracket (x : L) v) w = α x * B v w := by
    rw [hv x, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h2 : B (g.bracket (x : L) v) w = -(β x * B v w) := by
    rw [g.bracket_eq_neg_of_mem_part_zero (hH x.2), map_neg, LinearMap.neg_apply,
      h.invariant, hw x, map_smul, smul_eq_mul]
  have h3 : (α + β) x * B v w = 0 := by
    rw [LinearMap.add_apply, add_mul, ← h1, h2, neg_add_cancel]
  exact (mul_eq_zero.mp h3).resolve_left hx

/-- An invariant non-degenerate form pairs the weight space of `α` with that of `-α`: a non-zero
vector of weight `α` is not orthogonal to all vectors of weight `-α`. -/
theorem IsCartanSubspace.exists_form_ne_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    {α : Module.Dual K H} {v : L} (hv : v ∈ g.weightSpace H α) (hv0 : v ≠ 0) :
    ∃ w ∈ g.weightSpace H (-α), B v w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hv0 (h.nondegenerate.1 v fun y => ?_)
  have hy : y ∈ ⨆ β : Module.Dual K H, g.weightSpace H β := by
    rw [hH.iSup_weightSpace]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun y => B v y = 0) hy (fun β w hw => ?_)
    (map_zero _) fun y z hy hz => by rw [map_add, hy, hz, add_zero]
  by_cases hαβ : α + β = 0
  · rw [← neg_eq_of_add_eq_zero_right hαβ] at hw
    exact hcon w hw
  · exact h.form_eq_zero_of_mem_weightSpace hH.le_part_zero hαβ hv hw

/-- The pairing of the weight spaces of `α` and `-α` respects the degree: a non-zero vector of
weight `α` and degree `i` is not orthogonal to all vectors of weight `-α` and degree `i`. -/
theorem IsCartanSubspace.exists_form_ne_zero_of_mem_part (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) {α : Module.Dual K H} {i : ZMod 2} {v : L}
    (hv : v ∈ g.weightSpace H α) (hvi : v ∈ g.part i) (hv0 : v ≠ 0) :
    ∃ w ∈ g.weightSpace H (-α), w ∈ g.part i ∧ B v w ≠ 0 := by
  obtain ⟨w, hw, hvw⟩ := hH.exists_form_ne_zero h hv hv0
  obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ :=
    Submodule.mem_sup.mp (weightSpace_le_inf_part_sup_inf_part hH.le_part_zero (-α) hw)
  rw [map_add] at hvw
  rcases LieSuper.zmod_two_cases i with rfl | rfl
  · refine ⟨w₀, hw₀.1, hw₀.2, ?_⟩
    rwa [LieSuper.apply_eq_zero_of_ne h.even (by decide : (0 : ZMod 2) ≠ 1) hvi hw₁.2,
      add_zero] at hvw
  · refine ⟨w₁, hw₁.1, hw₁.2, ?_⟩
    rwa [LieSuper.apply_eq_zero_of_ne h.even (by decide : (1 : ZMod 2) ≠ 0) hvi hw₀.2,
      zero_add] at hvw

/-- An invariant non-degenerate form is non-degenerate on a Cartan subspace. -/
theorem IsCartanSubspace.eq_zero_of_forall_form_eq_zero (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) {x : L} (hx : x ∈ H) (hx0 : ∀ y ∈ H, B x y = 0) : x = 0 := by
  by_contra hne
  rw [← hH.weightSpace_zero] at hx
  obtain ⟨w, hw, hxw⟩ := hH.exists_form_ne_zero h hx hne
  rw [neg_zero, hH.weightSpace_zero] at hw
  exact hxw (hx0 w hw)

/-- Every linear form on a Cartan subspace is represented through the form `B` by a vector of
the Cartan subspace. -/
theorem IsCartanSubspace.exists_form_eq [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (α : Module.Dual K H) : ∃ t : H, ∀ x : H, B (t : L) (x : L) = α x := by
  have hinj : Function.Injective (B.restrict H) := by
    refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
    refine Subtype.ext (hH.eq_zero_of_forall_form_eq_zero h t.2 fun y hy => ?_)
    have h1 := LinearMap.congr_fun ht ⟨y, hy⟩
    rwa [LinearMap.BilinForm.restrict_apply] at h1
  have hsurj : Function.Surjective (B.restrict H) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := H)).symm).mp hinj
  obtain ⟨t, ht⟩ := hsurj α
  refine ⟨t, fun x => ?_⟩
  rw [← ht]
  rfl

/-- The defining property of the coweight of a linear form on a Cartan subspace:
`B (coweight α) x = α x`. -/
theorem IsCartanSubspace.form_coweight [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (α : Module.Dual K H) (x : H) :
    B (coweight B H α : L) (x : L) = α x :=
  LieSuperalgebraB.form_coweight B H (hH.exists_form_eq h α) x

/-- The coweight is the only vector of the Cartan subspace that represents the form. -/
theorem IsCartanSubspace.eq_coweight [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) {α : Module.Dual K H} {t : H} (ht : ∀ x : H, B (t : L) (x : L) = α x) :
    t = coweight B H α := by
  refine sub_eq_zero.mp (Subtype.ext ?_)
  refine hH.eq_zero_of_forall_form_eq_zero h (t - coweight B H α).2 fun y hy => ?_
  rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, ht ⟨y, hy⟩,
    hH.form_coweight h α ⟨y, hy⟩, sub_self]

/-- The coweight of a sum of linear forms is the sum of the coweights. -/
theorem IsCartanSubspace.coweight_add [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (α β : Module.Dual K H) :
    coweight B H (α + β) = coweight B H α + coweight B H β :=
  (hH.eq_coweight h fun x => by
    rw [Submodule.coe_add, map_add, LinearMap.add_apply, hH.form_coweight h, hH.form_coweight h,
      LinearMap.add_apply]).symm

/-- The coweight of a multiple of a linear form is the multiple of the coweight. -/
theorem IsCartanSubspace.coweight_smul [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (c : K) (α : Module.Dual K H) :
    coweight B H (c • α) = c • coweight B H α :=
  (hH.eq_coweight h fun x => by
    rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, hH.form_coweight h,
      LinearMap.smul_apply]).symm

/-- The coweight of the opposite of a linear form is the opposite of the coweight. -/
theorem IsCartanSubspace.coweight_neg [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (α : Module.Dual K H) :
    coweight B H (-α) = -coweight B H α :=
  (hH.eq_coweight h fun x => by
    rw [Submodule.coe_neg, map_neg, LinearMap.neg_apply, hH.form_coweight h,
      LinearMap.neg_apply]).symm

/-- The coweight of a linear form on a Cartan subspace vanishes only for the zero form. -/
theorem IsCartanSubspace.coweight_eq_zero_iff [FiniteDimensional K L]
    (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) {α : Module.Dual K H} :
    coweight B H α = 0 ↔ α = 0 := by
  refine ⟨fun h0 => LinearMap.ext fun x => ?_, fun h0 => ?_⟩
  · rw [← hH.form_coweight h α x, h0, Submodule.coe_zero, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply]
  · rw [h0]
    exact (hH.eq_coweight h fun x => by
      rw [Submodule.coe_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]).symm

/-- The pairing of two linear forms on a Cartan subspace is the value of the form `B` on their
coweights. -/
theorem IsCartanSubspace.weightForm_eq_form [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (α β : Module.Dual K H) :
    weightForm B H α β = B (coweight B H α : L) (coweight B H β : L) := by
  have hs := h.supersymmetric 0 0 (coweight B H α : L) (coweight B H β : L)
    (hH.le_part_zero (coweight B H α).2) (hH.le_part_zero (coweight B H β).2)
  rw [ZMod.val_zero, zero_mul, pow_zero, one_mul] at hs
  rw [hs, hH.form_coweight h β, weightForm]

/-- The pairing of linear forms on a Cartan subspace is symmetric. -/
theorem IsCartanSubspace.weightForm_comm [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (α β : Module.Dual K H) :
    weightForm B H α β = weightForm B H β α := by
  rw [hH.weightForm_eq_form h β α, hH.form_coweight h β, weightForm]

/-- The pairing of linear forms on a subspace is additive in the second form. -/
theorem weightForm_add_right (B : LinearMap.BilinForm K L) (H : Submodule K L)
    (α β γ : Module.Dual K H) :
    weightForm B H α (β + γ) = weightForm B H α β + weightForm B H α γ :=
  LinearMap.add_apply β γ _

/-- The pairing of linear forms on a subspace is homogeneous in the second form. -/
theorem weightForm_smul_right (B : LinearMap.BilinForm K L) (H : Submodule K L) (c : K)
    (α β : Module.Dual K H) : weightForm B H α (c • β) = c * weightForm B H α β :=
  LinearMap.smul_apply c β _

/-- The pairing of a linear form on a subspace with the opposite of a linear form. -/
theorem weightForm_neg_right (B : LinearMap.BilinForm K L) (H : Submodule K L)
    (α β : Module.Dual K H) : weightForm B H α (-β) = -weightForm B H α β :=
  LinearMap.neg_apply β _

/-- The pairing of a linear form on a subspace with the zero form is zero. -/
theorem weightForm_zero_right (B : LinearMap.BilinForm K L) (H : Submodule K L)
    (α : Module.Dual K H) : weightForm B H α 0 = 0 :=
  LinearMap.zero_apply _

/-- The pairing of linear forms on a Cartan subspace is homogeneous in the first form. -/
theorem IsCartanSubspace.weightForm_smul_left [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (c : K) (α β : Module.Dual K H) :
    weightForm B H (c • α) β = c * weightForm B H α β := by
  rw [weightForm, hH.coweight_smul h, map_smul, smul_eq_mul, weightForm]

/-- The pairing of the opposite of a linear form on a Cartan subspace with a linear form. -/
theorem IsCartanSubspace.weightForm_neg_left [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (α β : Module.Dual K H) :
    weightForm B H (-α) β = -weightForm B H α β := by
  rw [weightForm, hH.coweight_neg h, map_neg, weightForm]

/-- The bracket of a vector `v` of weight `α` with a vector `w` of weight `-α` is the multiple
`B(v, w) h_α` of the coweight of `α`. -/
theorem IsCartanSubspace.bracket_eq_form_smul_coweight [FiniteDimensional K L]
    (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) {α : Module.Dual K H} {v w : L}
    (hv : v ∈ g.weightSpace H α) (hw : w ∈ g.weightSpace H (-α)) :
    g.bracket v w = B v w • (coweight B H α : L) := by
  have hvw : g.bracket v w ∈ H := by
    have h1 := g.bracket_mem_weightSpace hH.le_part_zero hv hw
    rwa [add_neg_cancel, hH.weightSpace_zero] at h1
  refine sub_eq_zero.mp (hH.eq_zero_of_forall_form_eq_zero h
    (H.sub_mem hvw (H.smul_mem _ (coweight B H α).2)) fun y hy => ?_)
  have h1 : g.bracket w y = α ⟨y, hy⟩ • w := by
    rw [← neg_eq_iff_eq_neg.mpr (g.bracket_eq_neg_of_mem_part_zero (hH.le_part_zero hy) w),
      hw ⟨y, hy⟩, LinearMap.neg_apply, neg_smul, neg_neg]
  rw [map_sub, LinearMap.sub_apply, h.invariant, h1, map_smul, map_smul, LinearMap.smul_apply,
    hH.form_coweight h α ⟨y, hy⟩, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

/-- If no non-zero element has zero adjoint action, then an element of a Cartan subspace on
which all weights vanish is zero: the weights span the dual of the Cartan subspace. -/
theorem IsCartanSubspace.eq_zero_of_forall_weight_eq_zero (hH : g.IsCartanSubspace H)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {x : H}
    (hx : ∀ α : Module.Dual K H, g.weightSpace H α ≠ ⊥ → α x = 0) : x = 0 := by
  refine Subtype.ext (hz _ (LinearMap.ext fun y => ?_))
  have hy : y ∈ ⨆ β : Module.Dual K H, g.weightSpace H β := by
    rw [hH.iSup_weightSpace]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun y => g.bracket (x : L) y = (0 : L →ₗ[K] L) y)
    hy (fun β w hw => ?_) (by rw [map_zero, map_zero])
    fun y z hy hz => by rw [map_add, hy, hz, map_add]
  rw [hw x, LinearMap.zero_apply]
  by_cases hβ : g.weightSpace H β = ⊥
  · rw [hβ, Submodule.mem_bot] at hw
    rw [hw, smul_zero]
  · rw [hx β hβ, zero_smul]

end LieSuperalgebraB
