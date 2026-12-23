/-
The roots of a simple metrized Lie superalgebra form a root datum.
-/
import Canon.Lemmas.ComparisonTheorems.BasicClassical.TrivialCentre
import Canon.Lemmas.LieSuper.Kac.RootDatum
import Canon.Lemmas.LieSuper.Kac.SimpleRoots
import Canon.Lemmas.LieSuper.Kac.EvenRootString
import Canon.Lemmas.LieSuper.Kac.IsotropicRule
import Canon.Lemmas.LieSuper.Kac.OddSum
import Canon.Lemmas.LieSuper.Kac.Irreducible
import Canon.Lemmas.LieSuper.Kac.KillingWeights

/-!
# The root datum of a Lie superalgebra

Let `H` be a Cartan subspace of a finite-dimensional simple Lie superalgebra `g` metrized by a
form `B`.  The even and the odd roots of `g` are the non-zero linear forms on `H` whose weight
space meets the even, respectively the odd, part of `g`.  This file collects the properties of the
roots and shows that, with the pairing of linear forms induced by `B`, they form a
`LieSuperalgebraB.SuperRootDatum` if the root spaces are lines, as they are when the Killing form
is a non-zero multiple of `B`.

## Main definitions and statements

* `LieSuperalgebraB.rootSet g H j`: the roots of parity `j`.
* `LieSuperalgebraB.IsCartanSubspace.rootDatum`: the root datum of `g` when the root spaces are
  lines.
* `LieSuperalgebraB.IsCartanSubspace.superRootDatum`: the root datum of `g` when the Killing form
  is a non-zero multiple of the metrizing form.
-/

namespace LieSuperalgebraB

open ComparisonTheorems.BasicClassical (eq_zero_of_bracket_eq_zero)

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

/-- The **roots** of parity `j` of a Lie superalgebra `g` with respect to a subspace `H`: the
non-zero linear forms on `H` whose weight space meets the part of `g` of parity `j`. -/
def rootSet (g : LieSuperalgebraB K L) (H : Submodule K L) (j : ZMod 2) :
    Set (Module.Dual K H) :=
  {a | a ≠ 0 ∧ g.weightSpace H a ⊓ g.part j ≠ ⊥}

/-- The weight space of a root is not zero. -/
theorem weightSpace_ne_bot_of_mem_rootSet {j : ZMod 2} {a : Module.Dual K H}
    (ha : a ∈ g.rootSet H j) : g.weightSpace H a ≠ ⊥ := fun h0 =>
  ha.2 (by rw [h0, bot_inf_eq])

/-- There are finitely many roots. -/
theorem finite_rootSet [FiniteDimensional K L] (g : LieSuperalgebraB K L) (H : Submodule K L)
    (j : ZMod 2) : (g.rootSet H j).Finite :=
  (finite_setOf_weightSpace_ne_bot g H).subset fun _ ha => weightSpace_ne_bot_of_mem_rootSet ha

namespace IsCartanSubspace

/-- The roots are the non-zero linear forms with a non-zero weight space. -/
theorem mem_rootSet_union_iff (hH : g.IsCartanSubspace H) {a : Module.Dual K H} :
    a ∈ g.rootSet H 0 ∪ g.rootSet H 1 ↔ a ≠ 0 ∧ g.weightSpace H a ≠ ⊥ := by
  constructor
  · rintro (ha | ha)
    · exact ⟨ha.1, weightSpace_ne_bot_of_mem_rootSet ha⟩
    · exact ⟨ha.1, weightSpace_ne_bot_of_mem_rootSet ha⟩
  · rintro ⟨ha, hne⟩
    by_contra hcon
    have h0 : g.weightSpace H a ⊓ g.part 0 = ⊥ := by
      by_contra h0
      exact hcon (Or.inl ⟨ha, h0⟩)
    have h1 : g.weightSpace H a ⊓ g.part 1 = ⊥ := by
      by_contra h1
      exact hcon (Or.inr ⟨ha, h1⟩)
    have hle := weightSpace_le_inf_part_sup_inf_part hH.le_part_zero a
    rw [h0, h1, bot_sup_eq] at hle
    exact hne (le_bot_iff.mp hle)

/-- The opposite of a root is a root of the same parity. -/
theorem neg_mem_rootSet (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) {j : ZMod 2}
    {a : Module.Dual K H} (ha : a ∈ g.rootSet H j) : -a ∈ g.rootSet H j :=
  ⟨neg_ne_zero.mpr ha.1, hH.weightSpace_neg_inf_part_ne_bot h ha.2⟩

variable [CharZero K] [FiniteDimensional K L]

/-- An even root is not an odd root. -/
theorem notMem_rootSet_one (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {a : Module.Dual K H} (ha : a ∈ g.rootSet H 0) :
    a ∉ g.rootSet H 1 := fun ha' =>
  ha'.2 (le_bot_iff.mp ((inf_le_inf_right _ (hH.weightSpace_le_part_zero h hz ha.1 ha.2)).trans
    g.isCompl.inf_eq_bot.le))

/-- **Strings through an even root.**  Let `b` be a root of parity `j` and `e` an even root,
and let no point of the line `b + ℤ e` whose weight space meets the part of parity `j` be zero.
Then the roots of parity `j` on this line form an unbroken string `b - q e, …, b + p e`, and
`2 (b, e) = (q - p) (e, e)`. -/
theorem exists_string_rootSet (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {e : Module.Dual K H} (he : e ∈ g.rootSet H 0)
    {b : Module.Dual K H} {j : ZMod 2} (hb : b ∈ g.rootSet H j)
    (hne : ∀ k : ℤ, g.weightSpace H (b + k • e) ⊓ g.part j ≠ ⊥ → b + k • e ≠ 0) :
    ∃ p q : ℕ, (∀ k : ℤ, b + k • e ∈ g.rootSet H j ↔ -(q : ℤ) ≤ k ∧ k ≤ p) ∧
      2 * weightForm B H b e = ((q : K) - p) * weightForm B H e e := by
  obtain ⟨p, q, hpq, hval⟩ := hH.exists_string h hz he.1 he.2 hb.2
  refine ⟨p, q, fun k => ⟨fun hk => (hpq k).mp hk.2, fun hk => ⟨hne k ((hpq k).mpr hk),
    (hpq k).mpr hk⟩⟩, ?_⟩
  rw [apply_coroot, div_eq_iff (hH.weightForm_self_ne_zero h hz he.1 he.2)] at hval
  rw [hH.weightForm_comm h b e, hval]

/-- **The neighbours of a root along an isotropic root.**  Let the root spaces be lines.  For an
odd root `a` of length zero and a root `b` of parity `j` not orthogonal to `a`, exactly one of
`b + a`, `b - a` is a root, and its parity is `j + 1`. -/
theorem add_mem_rootSet_or_sub_mem_rootSet (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0)
    (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
      ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v)
    {a : Module.Dual K H} (ha : a ∈ g.rootSet H 1) (haa : weightForm B H a a = 0)
    {b : Module.Dual K H} {j : ZMod 2} (hb : b ∈ g.rootSet H j)
    (hab : weightForm B H a b ≠ 0) :
    (b + a ∈ g.rootSet H (j + 1) ∧ b - a ∉ g.rootSet H 0 ∪ g.rootSet H 1) ∨
      (b - a ∈ g.rootSet H (j + 1) ∧ b + a ∉ g.rootSet H 0 ∪ g.rootSet H 1) := by
  have h1 : b + a ≠ 0 := fun h0 => hab (by
    rw [eq_neg_of_add_eq_zero_left h0, weightForm_neg_right, haa, neg_zero])
  have h2 : b - a ≠ 0 := fun h0 => hab (by rw [sub_eq_zero.mp h0, haa])
  rcases hH.weightSpace_add_or_sub_of_isotropic h hz hone ha.1 haa
    (weightSpace_ne_bot_of_mem_rootSet ha) hab hb.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨⟨h1, h3⟩, fun h5 => (hH.mem_rootSet_union_iff.mp h5).2 h4⟩
  · exact Or.inr ⟨⟨h2, h3⟩, fun h5 => (hH.mem_rootSet_union_iff.mp h5).2 h4⟩

/-- **The Killing identity on the roots.**  If the Killing form is `c` times the form `B`, then
`c` times the pairing of two linear forms is the sum over the even roots `b` of
`(μ, b) (b, ν)` minus the same sum over the odd roots. -/
theorem smul_weightForm_eq_sum_rootSet (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    {c : K} (hc : c ≠ 0)
    (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    (μ ν : Module.Dual K H) :
    c * weightForm B H μ ν =
      ∑ b ∈ (finite_rootSet g H 0).toFinset, weightForm B H μ b * weightForm B H b ν -
        ∑ b ∈ (finite_rootSet g H 1).toFinset, weightForm B H μ b * weightForm B H b ν := by
  classical
  have hz : ∀ x : L, g.bracket x = 0 → x = 0 := fun x hx =>
    h.eq_zero_of_bracket_eq_zero hc hκ hx
  rw [hH.smul_weightForm_eq_sum h hκ μ ν]
  have hdisj : Disjoint (finite_rootSet g H 0).toFinset (finite_rootSet g H 1).toFinset := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    rw [Set.Finite.mem_toFinset] at ha ha'
    exact hH.notMem_rootSet_one h hz ha ha'
  have hsub : (finite_rootSet g H 0).toFinset ∪ (finite_rootSet g H 1).toFinset ⊆
      (finite_setOf_weightSpace_ne_bot g H).toFinset := by
    intro a ha
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at ha
    rw [Set.Finite.mem_toFinset]
    exact (hH.mem_rootSet_union_iff.mp ha).2
  rw [← Finset.sum_subset hsub, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  · congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Set.Finite.mem_toFinset] at ha
      have h1 : g.weightSpace H a ⊓ g.part 0 = g.weightSpace H a :=
        inf_eq_left.mpr (hH.weightSpace_le_part_zero h hz ha.1 ha.2)
      have h2 : g.weightSpace H a ⊓ g.part 1 = ⊥ := by
        by_contra h2
        exact hH.notMem_rootSet_one h hz ha ⟨ha.1, h2⟩
      rw [h1, h2, hH.finrank_weightSpace_eq_one h hz ha.1 ha.2, finrank_bot,
        hH.weightForm_comm h ν a]
      simp
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Set.Finite.mem_toFinset] at ha
      have h1 : g.weightSpace H a ⊓ g.part 0 = ⊥ := by
        by_contra h1
        exact hH.notMem_rootSet_one h hz ⟨ha.1, h1⟩ ha
      have h2 : g.weightSpace H a ⊓ g.part 1 = g.weightSpace H a :=
        inf_eq_left.mpr (hH.weightSpace_le_part_one_of_inf_part_zero_eq_bot h1)
      rw [h1, h2, hH.finrank_weightSpace_eq_one_of_ne_bot h hc hκ ha.1
        (weightSpace_ne_bot_of_mem_rootSet ha), finrank_bot, hH.weightForm_comm h ν a]
      simp
  · intro a ha ha'
    rw [Set.Finite.mem_toFinset] at ha
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at ha'
    have h0 : a = 0 := by
      by_contra h0
      exact ha' (hH.mem_rootSet_union_iff.mpr ⟨h0, ha⟩)
    rw [h0, weightForm_zero_right, zero_mul, mul_zero]

/-- On the line through an even root `b` in the direction of an even root `e` other than `b`
and `-b`, no point is zero. -/
theorem add_zsmul_ne_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {e b : Module.Dual K H} (he : e ∈ g.rootSet H 0)
    (hb : b ∈ g.rootSet H 0) (hbe : b ≠ e) (hbe' : b ≠ -e) (k : ℤ) : b + k • e ≠ 0 := by
  intro h0
  have h1 : b = ((-k : ℤ) : K) • e := by
    rw [Int.cast_smul_eq_zsmul K (-k) e, neg_smul]
    exact eq_neg_of_add_eq_zero_left h0
  have h2 : ((-k : ℤ) : K) ≠ 0 := fun h3 => hb.1 (by rw [h1, h3, zero_smul])
  rcases hH.eq_one_or_eq_neg_one_of_smul h hz he.1 he.2 h2 (h1 ▸ hb.2) with h3 | h3
  · exact hbe (by rw [h1, h3, one_smul])
  · exact hbe' (by rw [h1, h3, neg_one_smul K e])

/-- The **root datum** of a finite-dimensional simple Lie superalgebra `g` over a field of
characteristic zero, metrized by a form `B`, with respect to a Cartan subspace `H` whose root
spaces are lines: the even and the odd roots, in the dual of `H` with the pairing induced by
`B`. -/
noncomputable def rootDatum (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) (hs : g.IsSimple)
    (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
      ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v) :
    SuperRootDatum K (Module.Dual K H) where
  form := hH.weightBilin h
  even := g.rootSet H 0
  odd := g.rootSet H 1
  form_symm x y := hH.weightForm_comm h x y
  finite_even := finite_rootSet g H 0
  finite_odd := finite_rootSet g H 1
  zero_notMem_even h0 := h0.1 rfl
  zero_notMem_odd h0 := h0.1 rfl
  notMem_odd _ he := hH.notMem_rootSet_one h (fun _ => eq_zero_of_bracket_eq_zero hs) he
  neg_mem_even _ he := hH.neg_mem_rootSet h he
  neg_mem_odd _ ha := hH.neg_mem_rootSet h ha
  eq_zero_of_forall_form _ hx :=
    hH.eq_zero_of_forall_root_weightForm_eq_zero h (fun _ => eq_zero_of_bracket_eq_zero hs)
      fun b hb0 hb => hx b (hH.mem_rootSet_union_iff.mpr ⟨hb0, hb⟩)
  mem_of_orthogonal S hS _ haS ha _ hb :=
    hH.mem_of_orthogonal h hs (fun _ => eq_zero_of_bracket_eq_zero hs) S
      (fun a haS ha0 ha' b hbS hb0 hb' => hS a haS (hH.mem_rootSet_union_iff.mpr ⟨ha0, ha'⟩) b hbS
        (hH.mem_rootSet_union_iff.mpr ⟨hb0, hb'⟩))
      haS (hH.mem_rootSet_union_iff.mp ha).1 (hH.mem_rootSet_union_iff.mp ha).2
      (hH.mem_rootSet_union_iff.mp hb).1 (hH.mem_rootSet_union_iff.mp hb).2
  form_self_ne_zero _ he :=
    hH.weightForm_self_ne_zero h (fun _ => eq_zero_of_bracket_eq_zero hs) he.1 he.2
  smul_mem_even _ he r hr :=
    hH.eq_one_or_eq_neg_one_of_smul h (fun _ => eq_zero_of_bracket_eq_zero hs) he.1 he.2
      (fun h0 => hr.1 (by rw [h0, zero_smul])) hr.2
  string_even _ he _ hb hbe hbe' :=
    hH.exists_string_rootSet h (fun _ => eq_zero_of_bracket_eq_zero hs) he hb fun k _ =>
      hH.add_zsmul_ne_zero h (fun _ => eq_zero_of_bracket_eq_zero hs) he hb hbe hbe' k
  string_odd _ he _ hb :=
    hH.exists_string_rootSet h (fun _ => eq_zero_of_bracket_eq_zero hs) he hb fun _ hk =>
      hH.ne_zero_of_inf_part_one_ne_bot hk
  two_smul_mem_even a ha haa :=
    ⟨smul_ne_zero two_ne_zero ha.1, by
      rw [two_smul]
      exact hH.weightSpace_add_self_inf_part_zero_ne_bot h haa ha.2⟩
  isotropic_even _ ha haa _ hb hab := by
    have key := hH.add_mem_rootSet_or_sub_mem_rootSet h (fun _ => eq_zero_of_bracket_eq_zero hs)
      hone ha haa hb hab
    rwa [zero_add] at key
  isotropic_odd _ ha haa _ hb hab :=
    hH.add_mem_rootSet_or_sub_mem_rootSet h (fun _ => eq_zero_of_bracket_eq_zero hs) hone ha haa
      hb hab

section

variable (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) (hs : g.IsSimple)
  (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
    ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v)

/-- The pairing of the root datum is the pairing of the linear forms on the Cartan subspace. -/
@[simp]
theorem rootDatum_form_apply (a b : Module.Dual K H) :
    (hH.rootDatum h hs hone).form a b = weightForm B H a b :=
  rfl

/-- The even roots of the root datum are the even roots of the Lie superalgebra. -/
@[simp]
theorem rootDatum_even : (hH.rootDatum h hs hone).even = g.rootSet H 0 :=
  rfl

/-- The odd roots of the root datum are the odd roots of the Lie superalgebra. -/
@[simp]
theorem rootDatum_odd : (hH.rootDatum h hs hone).odd = g.rootSet H 1 :=
  rfl

end

/-- The root datum of a finite-dimensional simple Lie superalgebra `g` over a field of
characteristic zero, metrized by a form `B` of which the Killing form is the multiple by
`c ≠ 0`, with respect to a Cartan subspace `H`. -/
noncomputable def superRootDatum (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hs : g.IsSimple) {c : K} (hc : c ≠ 0)
    (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y) :
    SuperRootDatum K (Module.Dual K H) :=
  hH.rootDatum h hs fun _ ha _ hv hv0 _ hw =>
    hH.exists_eq_smul_of_mem_weightSpace h hc hκ ha hv hv0 hw

section

variable (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) (hs : g.IsSimple) {c : K} (hc : c ≠ 0)
  (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y)

/-- The even roots of the root datum are the even roots of the Lie superalgebra. -/
@[simp]
theorem superRootDatum_even : (hH.superRootDatum h hs hc hκ).even = g.rootSet H 0 :=
  rfl

/-- The odd roots of the root datum are the odd roots of the Lie superalgebra. -/
@[simp]
theorem superRootDatum_odd : (hH.superRootDatum h hs hc hκ).odd = g.rootSet H 1 :=
  rfl

/-- The Killing form of the roots is the multiple by `c` of the pairing, as for the algebra. -/
theorem isKillingScalar_superRootDatum : (hH.superRootDatum h hs hc hκ).IsKillingScalar c :=
  hH.smul_weightForm_eq_sum_rootSet h hc hκ

end

end IsCartanSubspace

end LieSuperalgebraB
