/-
The sum of two odd roots of a Cartan subspace is not an odd root.
-/
import Canon.Lemmas.LieSuper.Kac.RootSpace

/-!
# The sum of two odd roots is not an odd root

Let `H` be a Cartan subspace of a finite-dimensional Lie superalgebra `g` over a field of
characteristic zero, metrized by a form `B` of which the Killing form is a non-zero multiple.
Then the degree is additive on the roots: if `a` and `b` are odd roots, the weight space of
`a + b` has no non-zero odd vector.

Without the Killing form this fails: a quotient of a subalgebra of three copies of `gl(1|1)` has
the odd roots `a`, `b` and `a + b`.

## Main statements

* `LieSuperalgebraB.IsCartanSubspace.false_of_weightForm_self_ne_zero`: the case of an odd root
  `a` of non-zero length, by the representation theory of the `sl₂`-triple of the even root
  `2 a`.
* `LieSuperalgebraB.IsCartanSubspace.false_of_weightForm_eq_zero`: the case of three isotropic
  roots, where the Killing form would vanish on a root vector of `a + b` and a dual one.
* `LieSuperalgebraB.IsCartanSubspace.weightSpace_add_inf_part_one_eq_bot`: the sum of two odd
  roots is not an odd root.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieSuperalgebraB

namespace IsCartanSubspace

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

/-- A weight whose weight space contains a non-zero odd vector is not zero. -/
theorem ne_zero_of_inf_part_one_ne_bot (hH : g.IsCartanSubspace H) {a : Module.Dual K H}
    (ha : g.weightSpace H a ⊓ g.part 1 ≠ ⊥) : a ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  rw [hH.weightSpace_zero] at hx
  exact hx0 (Submodule.disjoint_def.mp g.isCompl.disjoint x (hH.le_part_zero hx.1) hx.2)

variable [FiniteDimensional K L]

/-- The pairing of the opposite of a linear form with itself. -/
theorem weightForm_neg_neg (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (α : Module.Dual K H) : weightForm B H (-α) (-α) = weightForm B H α α := by
  rw [hH.weightForm_neg_left h, weightForm_neg_right, neg_neg]

/-- The pairing of a sum of two linear forms with itself. -/
theorem weightForm_add_self (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (α β : Module.Dual K H) : weightForm B H (α + β) (α + β) =
      weightForm B H α α + 2 * weightForm B H α β + weightForm B H β β := by
  have h1 := hH.weightForm_comm h α β
  simp only [weightForm] at h1 ⊢
  rw [hH.coweight_add h, LinearMap.add_apply, map_add, map_add, ← h1]
  ring

variable [CharZero K]

/-- An even vector in a weight space that contains a non-zero odd vector is zero. -/
theorem eq_zero_of_mem_part_zero_of_mem_part_one (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0) {γ : Module.Dual K H} {v w : L}
    (hv : v ∈ g.weightSpace H γ) (hv1 : v ∈ g.part 1) (hv0 : v ≠ 0)
    (hw : w ∈ g.weightSpace H γ) (hw0 : w ∈ g.part 0) : w = 0 := by
  by_contra hne
  have hγ : γ ≠ 0 :=
    hH.ne_zero_of_inf_part_one_ne_bot ((Submodule.ne_bot_iff _).2 ⟨v, ⟨hv, hv1⟩, hv0⟩)
  have h1 := hH.weightSpace_le_part_zero h hz hγ
    ((Submodule.ne_bot_iff _).2 ⟨w, ⟨hw, hw0⟩, hne⟩) hv
  exact hv0 (Submodule.disjoint_def.mp g.isCompl.disjoint v h1 hv1)

/-- If `a` is an odd root that is not isotropic and `b` is an odd root, then `a + b` is not an
odd root: the root vectors of `b` and of `a + b` would be a highest and a lowest weight vector
for the `sl₂`-triple of the even root `2 a`, of weights `n` and `n + 1`. -/
theorem false_of_weightForm_self_ne_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {a b : Module.Dual K H}
    (haa : weightForm B H a a ≠ 0) {x v v' : L}
    (hx : x ∈ g.weightSpace H a) (hx1 : x ∈ g.part 1) (hx0 : x ≠ 0)
    (hv : v ∈ g.weightSpace H b) (hv1 : v ∈ g.part 1) (hv0 : v ≠ 0)
    (hv' : v' ∈ g.weightSpace H (a + b)) (hv'1 : v' ∈ g.part 1) (hv'0 : v' ≠ 0) : False := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact haa (by rw [weightForm, LinearMap.zero_apply])
  have ha2 : a + a ≠ 0 := by
    intro h0
    rw [← two_smul K a, smul_eq_zero] at h0
    exact h0.elim two_ne_zero ha
  obtain ⟨y, hy, hy1, hxy⟩ := hH.exists_form_ne_zero_of_mem_part h hx hx1 hx0
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hxy (map_zero _)
  have haa' : weightForm B H (-a) (-a) ≠ 0 := by rwa [hH.weightForm_neg_neg h]
  -- the even root vectors `[x, x]` and `[y, y]`
  have hE : g.bracket x x ∈ g.weightSpace H (a + a) :=
    g.bracket_mem_weightSpace hH.le_part_zero hx hx
  have hev : g.weightSpace H (a + a) ⊓ g.part 0 ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨_, ⟨hE, g.bracket_mem_part_zero_of_mem_part_one hx1 hx1⟩,
      hH.bracket_self_ne_zero_of_mem_part_one h haa hx hx1 hx0⟩
  obtain ⟨e, f, he, hf, -, t⟩ := hH.exists_isSl2Triple h hz ha2 hev
  -- the brackets that vanish by parity
  have hxv : g.bracket x v = 0 :=
    hH.eq_zero_of_mem_part_zero_of_mem_part_one h hz hv' hv'1 hv'0
      (g.bracket_mem_weightSpace hH.le_part_zero hx hv)
      (g.bracket_mem_part_zero_of_mem_part_one hx1 hv1)
  have hyv' : g.bracket y v' = 0 := by
    refine hH.eq_zero_of_mem_part_zero_of_mem_part_one h hz hv hv1 hv0 ?_
      (g.bracket_mem_part_zero_of_mem_part_one hy1 hv'1)
    have h1 := g.bracket_mem_weightSpace hH.le_part_zero hy hv'
    rwa [neg_add_cancel_left] at h1
  have hev' : g.bracket e v = 0 := by
    have he' : e ∈ Submodule.span K {g.bracket x x} := by
      rw [← hH.weightSpace_add_self_eq_span_singleton_of_mem_part_one h haa hx hx1 hx0]
      exact he.1
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 he'
    rw [map_smul, LinearMap.smul_apply, bracket_bracket_of_mem_part_one hx1 hx1,
      LinearMap.add_apply, LinearMap.comp_apply, hxv, map_zero, add_zero, smul_zero]
  have hfv' : g.bracket f v' = 0 := by
    have hf' : f ∈ Submodule.span K {g.bracket y y} := by
      rw [← hH.weightSpace_add_self_eq_span_singleton_of_mem_part_one h haa' hy hy1 hy0,
        ← neg_add]
      exact hf.1
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hf'
    rw [map_smul, LinearMap.smul_apply, bracket_bracket_of_mem_part_one hy1 hy1,
      LinearMap.add_apply, LinearMap.comp_apply, hyv', map_zero, add_zero, smul_zero]
  -- the two primitive vectors
  obtain ⟨n, hn⟩ := (IsSl2Triple.HasPrimitiveVectorWith.mk (t := t) hv0
    (hv (coroot B H (a + a))) hev').exists_nat
  have hv'c : g.bracket (coroot B H (a + a) : L) v' = (a + b) (coroot B H (a + a)) • v' :=
    hv' (coroot B H (a + a))
  obtain ⟨n', hn'⟩ := (IsSl2Triple.HasPrimitiveVectorWith.mk (t := t.symm)
    (μ := -((a + b) (coroot B H (a + a)))) hv'0
    (by
      change -(g.bracket (coroot B H (a + a) : L) v') = _
      rw [hv'c, neg_smul]) hfv').exists_nat
  have h2 : (a + a) (coroot B H (a + a)) = 2 :=
    apply_coroot_self (hH.weightForm_self_ne_zero h hz ha2 hev)
  rw [LinearMap.add_apply, hn] at hn'
  rw [LinearMap.add_apply] at h2
  have h3 : ((n' + n + 1 : ℕ) : K) = 0 := by
    push_cast
    linear_combination (-1 : K) * hn' - (1 / 2 : K) * h2
  exact (Nat.cast_ne_zero (R := K)).2 (Nat.succ_ne_zero (n' + n)) h3

/-- Two distinct isotropic odd roots `a` and `b` that are orthogonal to each other, with
`2 a + b ≠ 0` and `a + 2 b ≠ 0`: their sum is not an odd root when the Killing form is a non-zero
multiple of the metrizing form.  Indeed a sum of root vectors of `a` and `b` would commute with
a root vector of `a + b` and with a dual one, and its bracket with a sum of dual root vectors
represents `a + b`; so the Killing form would vanish on the root vector of `a + b` and the dual
one. -/
theorem false_of_weightForm_eq_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) {c : K}
    (hc : c ≠ 0) (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    {a b : Module.Dual K H} (haa : weightForm B H a a = 0) (hbb : weightForm B H b b = 0)
    (hab : weightForm B H a b = 0) (hne : a ≠ b) (h1 : a + b + a ≠ 0) (h2 : a + b + b ≠ 0)
    {x v w : L} (hx : x ∈ g.weightSpace H a) (hx1 : x ∈ g.part 1) (hx0 : x ≠ 0)
    (hv : v ∈ g.weightSpace H b) (hv1 : v ∈ g.part 1) (hv0 : v ≠ 0)
    (hw : w ∈ g.weightSpace H (a + b)) (hw1 : w ∈ g.part 1) (hw0 : w ≠ 0) : False := by
  have hz : ∀ x : L, g.bracket x = 0 → x = 0 := fun x hx => h.eq_zero_of_bracket_eq_zero hc hκ hx
  have ha0 : a ≠ 0 :=
    hH.ne_zero_of_inf_part_one_ne_bot ((Submodule.ne_bot_iff _).2 ⟨x, ⟨hx, hx1⟩, hx0⟩)
  have hb0 : b ≠ 0 :=
    hH.ne_zero_of_inf_part_one_ne_bot ((Submodule.ne_bot_iff _).2 ⟨v, ⟨hv, hv1⟩, hv0⟩)
  have hc0 : a + b ≠ 0 :=
    hH.ne_zero_of_inf_part_one_ne_bot ((Submodule.ne_bot_iff _).2 ⟨w, ⟨hw, hw1⟩, hw0⟩)
  have hba : weightForm B H b a = 0 := by rw [hH.weightForm_comm h, hab]
  have hca : weightForm B H (a + b) a = 0 := by
    have h3 : weightForm B H (a + b) a = weightForm B H a a + weightForm B H b a := by
      rw [weightForm, hH.coweight_add h, map_add]
      rfl
    rw [h3, haa, hba, add_zero]
  have hcb : weightForm B H (a + b) b = 0 := by
    have h3 : weightForm B H (a + b) b = weightForm B H a b + weightForm B H b b := by
      rw [weightForm, hH.coweight_add h, map_add]
      rfl
    rw [h3, hab, hbb, add_zero]
  have hcc : weightForm B H (a + b) (a + b) = 0 := by
    rw [hH.weightForm_add_self h, haa, hab, hbb]
    ring
  obtain ⟨y, P⟩ := IsOddPair.exists_of_mem hH h hw hw1 hw0
  obtain ⟨x', Pa⟩ := IsOddPair.exists_of_mem hH h hx hx1 hx0
  obtain ⟨v', Pb⟩ := IsOddPair.exists_of_mem hH h hv hv1 hv0
  -- the bracket of two odd vectors vanishes when the sum of their weights is isotropic
  have key : ∀ {γ δ : Module.Dual K H} {p q : L}, γ + δ ≠ 0 →
      weightForm B H (γ + δ) (γ + δ) = 0 → p ∈ g.weightSpace H γ → p ∈ g.part 1 →
      q ∈ g.weightSpace H δ → q ∈ g.part 1 → g.bracket p q = 0 := by
    intro γ δ p q h0 h00 hp hp1 hq hq1
    have h3 : g.bracket p q ∈ g.weightSpace H (γ + δ) ⊓ g.part 0 :=
      ⟨g.bracket_mem_weightSpace hH.le_part_zero hp hq,
        g.bracket_mem_part_zero_of_mem_part_one hp1 hq1⟩
    rwa [hH.weightSpace_inf_part_zero_eq_bot_of_weightForm_self_eq_zero h hz h0 h00,
      Submodule.mem_bot] at h3
  have hww : g.bracket w w = 0 := by
    refine key (fun h0 => ?_) (by rw [hH.weightForm_add_self h, hcc]; ring) hw hw1 hw hw1
    rw [← two_smul K (a + b), smul_eq_zero] at h0
    exact h0.elim two_ne_zero hc0
  have hwx : g.bracket w x = 0 :=
    key h1 (by rw [hH.weightForm_add_self h, hcc, hca, haa]; ring) hw hw1 hx hx1
  have hwv : g.bracket w v = 0 :=
    key h2 (by rw [hH.weightForm_add_self h, hcc, hcb, hbb]; ring) hw hw1 hv hv1
  have hyx : g.bracket y x = 0 := by
    refine key (γ := -(a + b)) (fun h0 => hb0 ?_) (by
      rw [hH.weightForm_add_self h, hH.weightForm_neg_neg h, hH.weightForm_neg_left h, hcc, hca,
        haa]; ring) P.mem_right P.odd_right hx hx1
    rwa [neg_add_rev, neg_add_cancel_right, neg_eq_zero] at h0
  have hyv : g.bracket y v = 0 := by
    refine key (γ := -(a + b)) (fun h0 => ha0 ?_) (by
      rw [hH.weightForm_add_self h, hH.weightForm_neg_neg h, hH.weightForm_neg_left h, hcc, hcb,
        hbb]; ring) P.mem_right P.odd_right hv hv1
    rwa [neg_add, neg_add_cancel_right, neg_eq_zero] at h0
  have hxv' : g.bracket x v' = 0 :=
    key (δ := -b) (fun h0 => hne (add_neg_eq_zero.1 h0)) (by
      rw [hH.weightForm_add_self h, hH.weightForm_neg_neg h, weightForm_neg_right, haa, hab,
        hbb]; ring) hx hx1 Pb.mem_right Pb.odd_right
  have hvx' : g.bracket v x' = 0 :=
    key (δ := -a) (fun h0 => hne (add_neg_eq_zero.1 h0).symm) (by
      rw [hH.weightForm_add_self h, hH.weightForm_neg_neg h, weightForm_neg_right, hbb, hba,
        haa]; ring) hv hv1 Pa.mem_right Pa.odd_right
  have h3 : g.bracket (x + v) (x' + v') = (1 : K) • (coweight B H (a + b) : L) := by
    simp only [map_add, LinearMap.add_apply]
    rw [Pa.bracket_eq hH h, Pb.bracket_eq hH h, hxv', hvx', add_zero, zero_add, one_smul,
      hH.coweight_add h, Submodule.coe_add]
  have h4 : g.bracket (coweight B H (a + b) : L) (x + v) = 0 := by
    have e1 : g.bracket (coweight B H (a + b) : L) x = weightForm B H (a + b) a • x := hx _
    have e2 : g.bracket (coweight B H (a + b) : L) v = weightForm B H (a + b) b • v := hv _
    rw [map_add, e1, e2, hca, hcb, zero_smul, zero_smul, add_zero]
  have h0 := P.supertrace_bracket_comp_bracket_eq_zero hH h hcc hww
    (Submodule.add_mem _ hx1 hv1) (Submodule.add_mem _ Pa.odd_right Pb.odd_right) one_ne_zero h3
    (by rw [map_add, hwx, hwv, add_zero]) (by rw [map_add, hyx, hyv, add_zero]) h4
  rw [hκ, P.form_eq, mul_one] at h0
  exact hc h0

/-- **The sum of two odd roots is not an odd root.**  Let `H` be a Cartan subspace of a
finite-dimensional Lie superalgebra over a field of characteristic zero, metrized by a form `B`
of which the Killing form is a non-zero multiple.  If the weight spaces of `a` and of `b`
contain non-zero odd vectors, the weight space of `a + b` contains none. -/
theorem weightSpace_add_inf_part_one_eq_bot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    {c : K} (hc : c ≠ 0)
    (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    {a b : Module.Dual K H} (ha : g.weightSpace H a ⊓ g.part 1 ≠ ⊥)
    (hb : g.weightSpace H b ⊓ g.part 1 ≠ ⊥) : g.weightSpace H (a + b) ⊓ g.part 1 = ⊥ := by
  have hz : ∀ x : L, g.bracket x = 0 → x = 0 := fun x hx => h.eq_zero_of_bracket_eq_zero hc hκ hx
  by_contra hab
  obtain ⟨x, ⟨hx, hx1⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  obtain ⟨v, ⟨hv, hv1⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨w, ⟨hw, hw1⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hab
  have ha0 := hH.ne_zero_of_inf_part_one_ne_bot ha
  have hc0 := hH.ne_zero_of_inf_part_one_ne_bot hab
  by_cases haa : weightForm B H a a = 0
  swap
  · exact hH.false_of_weightForm_self_ne_zero h hz haa hx hx1 hx0 hv hv1 hv0 hw hw1 hw0
  by_cases hbb : weightForm B H b b = 0
  swap
  · exact hH.false_of_weightForm_self_ne_zero h hz hbb hv hv1 hv0 hx hx1 hx0
      (by rwa [add_comm]) hw1 hw0
  by_cases hcc : weightForm B H (a + b) (a + b) = 0
  swap
  · obtain ⟨y, hy, hy1, hxy⟩ := hH.exists_form_ne_zero_of_mem_part h hx hx1 hx0
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hxy (map_zero _)
    exact hH.false_of_weightForm_self_ne_zero h hz hcc hw hw1 hw0 hy hy1 hy0
      (by rwa [add_neg_cancel_comm]) hv1 hv0
  -- the three roots are isotropic: twice an isotropic root is not a root
  have htwo : ∀ {r s : Module.Dual K H} {u p : L}, r ≠ 0 → weightForm B H r r = 0 →
      u ∈ g.weightSpace H r → u ≠ 0 → p ∈ g.weightSpace H s → p ≠ 0 → r + r ≠ s := by
    rintro r s u p hr hrr hu hu0 hp hp0 rfl
    rw [hH.weightSpace_add_self_eq_bot_of_weightForm_self_eq_zero h hc hκ hr hrr
      ((Submodule.ne_bot_iff _).2 ⟨u, hu, hu0⟩), Submodule.mem_bot] at hp
    exact hp0 hp
  have hab' : weightForm B H a b = 0 := by
    rw [hH.weightForm_add_self h, haa, hbb, zero_add, add_zero] at hcc
    exact (mul_eq_zero.1 hcc).resolve_left two_ne_zero
  refine hH.false_of_weightForm_eq_zero h hc hκ haa hbb hab' ?_ (fun h1 => ?_) (fun h2 => ?_)
    hx hx1 hx0 hv hv1 hv0 hw hw1 hw0
  · rintro rfl
    exact htwo ha0 haa hx hx0 hw hw0 rfl
  · exact htwo hc0 hcc hw hw0 hv hv0 (by linear_combination (norm := module) h1)
  · exact htwo hc0 hcc hw hw0 hx hx0 (by linear_combination (norm := module) h2)

end IsCartanSubspace

end LieSuperalgebraB
