/-
Even roots of a Cartan subspace of a metrized Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Kac.WeightPairing
import Canon.Lemmas.LieSuper.Kac.EvenPart
import Canon.Lemmas.Algebra.Lie.Sl2Eigenvector

/-!
# Even roots of a Cartan subspace

Let `H` be a Cartan subspace of a finite-dimensional Lie superalgebra `g` with trivial centre
over a field of characteristic zero, and let `B` be a form that metrizes `g`.  An *even root* is
a non-zero linear form `α` on `H` whose weight space contains a non-zero even vector.

## Main statements

* `LieSuperalgebraB.IsCartanSubspace.weightForm_self_ne_zero`: an even root is not isotropic.
* `LieSuperalgebraB.coroot`, `LieSuperalgebraB.IsCartanSubspace.exists_isSl2Triple`: the coroot
  `h_α` of an even root and even root vectors `e`, `f` of `α`, `-α` with `[e, f] = h_α`, whose
  adjoint actions form an `sl₂`-triple of endomorphisms of `g`.
* `LieSuperalgebraB.IsCartanSubspace.exists_int_apply_coroot`: every weight takes an integer
  value on the coroot of an even root.
* `LieSuperalgebraB.IsCartanSubspace.finrank_weightSpace_eq_one`,
  `LieSuperalgebraB.IsCartanSubspace.weightSpace_le_part_zero`: the weight space of an even root
  is an even line.
* `LieSuperalgebraB.IsCartanSubspace.weightSpace_nsmul_eq_bot`,
  `LieSuperalgebraB.IsCartanSubspace.eq_one_or_eq_neg_one_of_smul`: the multiples `n α`, `n ≥ 2`,
  of an even root are not weights, and the only multiples that are even roots are `± α`.
-/

/-- If `T = A F - F A` commutes with `F`, then a vector killed by `A` and by some power of `F` on
which `T` acts by a non-zero scalar is zero, in characteristic zero. -/
theorem Module.End.eq_zero_of_mul_sub_mul_eq {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] {A F T : Module.End K M} (hAF : A * F - F * A = T)
    (hTF : Commute T F) {w : M} {μ : K} (hμ : μ ≠ 0) (hA : A w = 0) (hT : T w = μ • w)
    (hF : ∃ n : ℕ, (F ^ n) w = 0) : w = 0 := by
  by_contra hw
  obtain ⟨n, hn0, hn1⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n => (F ^ n) w = 0) (by simpa using hw) hF
  have key : ∀ k : ℕ, A ((F ^ (k + 1)) w) = ((k + 1 : K) * μ) • (F ^ k) w := by
    intro k
    have hAF' : ∀ x : M, A (F x) = F (A x) + T x := fun x => by
      rw [← hAF, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, add_sub_cancel]
    have hT' : ∀ k : ℕ, T ((F ^ k) w) = μ • (F ^ k) w := fun k => by
      rw [← Module.End.mul_apply, (hTF.pow_right k).eq, Module.End.mul_apply, hT, map_smul]
    induction k with
    | zero => simp [hAF', hA, hT]
    | succ k ih =>
      rw [pow_succ' F (k + 1), Module.End.mul_apply, hAF', ih, map_smul, hT',
        ← Module.End.mul_apply, ← pow_succ', ← add_smul]
      congr 1
      push_cast
      ring
  have h1 := key n
  rw [hn1, map_zero, eq_comm, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact (mul_ne_zero (Nat.cast_add_one_ne_zero n) hμ) h1
  · exact hn0 h1

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

/-- The adjoint action of the bracket of an even element `x` with `y` is the commutator of the
adjoint actions of `x` and `y`. -/
theorem bracket_bracket_eq_lie (g : LieSuperalgebraB K L) {x : L} (hx : x ∈ g.part 0) (y : L) :
    g.bracket (g.bracket x y) = ⁅g.bracket x, g.bracket y⁆ := by
  refine LinearMap.ext fun z => ?_
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    g.bracket_bracket_of_mem_part_zero hx y z, add_sub_cancel_right]

/-- The powers of the adjoint action of a weight vector shift the weights. -/
theorem pow_bracket_mem_weightSpace (g : LieSuperalgebraB K L) (hH : H ≤ g.part 0)
    {α β : Module.Dual K H} {e v : L} (he : e ∈ g.weightSpace H α) (hv : v ∈ g.weightSpace H β)
    (k : ℕ) : (g.bracket e ^ k) v ∈ g.weightSpace H (β + k • α) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, show β + (k + 1) • α = α + (β + k • α) by
      rw [succ_nsmul]; abel]
    exact g.bracket_mem_weightSpace hH he ih

/-- The powers of the adjoint action of an even vector preserve the degree. -/
theorem pow_bracket_mem_part (g : LieSuperalgebraB K L) {e v : L} (he : e ∈ g.part 0)
    {j : ZMod 2} (hv : v ∈ g.part j) (k : ℕ) : (g.bracket e ^ k) v ∈ g.part j := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    simpa using g.bracket_mem 0 j e _ he ih

/-- The translates of a linear form by the multiples of a non-zero linear form are eventually
not weights. -/
theorem exists_weightSpace_add_nsmul_eq_bot [CharZero K] [FiniteDimensional K L]
    (g : LieSuperalgebraB K L) {α : Module.Dual K H} (hα : α ≠ 0) (β : Module.Dual K H) :
    ∃ k : ℕ, g.weightSpace H (β + k • α) = ⊥ := by
  by_contra! hcon
  obtain ⟨x, hx⟩ : ∃ x : H, α x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hα (LinearMap.ext hcon)
  have hinj : Function.Injective fun k : ℕ => β + k • α := by
    intro k l hkl
    have h1 := LinearMap.congr_fun (add_left_cancel hkl) x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at h1
    exact Nat.cast_injective (mul_right_cancel₀ hx h1)
  refine (Set.infinite_range_of_injective hinj).mono ?_ (finite_setOf_weightSpace_ne_bot g H)
  rintro _ ⟨k, rfl⟩
  exact hcon k

/-- Some power of the adjoint action of a weight vector of a non-zero weight kills a given
weight vector. -/
theorem exists_pow_bracket_eq_zero [CharZero K] [FiniteDimensional K L]
    (g : LieSuperalgebraB K L) (hH : H ≤ g.part 0) {α β : Module.Dual K H} (hα : α ≠ 0)
    {e v : L} (he : e ∈ g.weightSpace H α) (hv : v ∈ g.weightSpace H β) :
    ∃ k : ℕ, (g.bracket e ^ k) v = 0 := by
  obtain ⟨k, hk⟩ := g.exists_weightSpace_add_nsmul_eq_bot hα β
  refine ⟨k, ?_⟩
  have h1 := g.pow_bracket_mem_weightSpace hH he hv k
  rwa [hk, Submodule.mem_bot] at h1

/-- The **coroot** of a linear form `α` on the subspace `H` with respect to the form `B`: the
multiple `2 / (α, α) • h_α` of the coweight of `α`, on which `α` takes the value `2` when `α` is
not isotropic. -/
noncomputable def coroot (B : LinearMap.BilinForm K L) (H : Submodule K L)
    (α : Module.Dual K H) : H :=
  (2 / weightForm B H α α) • coweight B H α

/-- The value of a linear form `β` on the coroot of `α` is `2 (α, β) / (α, α)`. -/
theorem apply_coroot (B : LinearMap.BilinForm K L) (H : Submodule K L)
    (α β : Module.Dual K H) :
    β (coroot B H α) = 2 * weightForm B H α β / weightForm B H α α := by
  rw [coroot, map_smul, smul_eq_mul, weightForm, weightForm, div_mul_eq_mul_div]

/-- A linear form `α` that is not isotropic takes the value `2` on its coroot. -/
theorem apply_coroot_self {α : Module.Dual K H} (h0 : weightForm B H α α ≠ 0) :
    α (coroot B H α) = 2 := by
  rw [apply_coroot, mul_div_assoc, div_self h0, mul_one]

namespace IsCartanSubspace

variable [CharZero K] [FiniteDimensional K L]

/-- An even root is not isotropic: if the weight space of a non-zero linear form `α` contains a
non-zero even vector, then `(α, α) ≠ 0`. -/
theorem weightForm_self_ne_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) : weightForm B H α α ≠ 0 := by
  intro h0
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hev
  obtain ⟨f, hf, hf0, hef⟩ := hH.exists_form_ne_zero_of_mem_part h he.1 he.2 he0
  have ht0 : coweight B H α ≠ 0 := fun h1 => hα ((hH.coweight_eq_zero_iff h).mp h1)
  obtain ⟨β, hβ, hβt⟩ : ∃ β : Module.Dual K H, g.weightSpace H β ≠ ⊥ ∧
      β (coweight B H α) ≠ 0 := by
    by_contra! hcon
    exact ht0 (hH.eq_zero_of_forall_weight_eq_zero hz hcon)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ
  obtain ⟨p, hp0, hp1⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n => (g.bracket e ^ n) v = 0) (by simpa using hv0)
    (g.exists_pow_bracket_eq_zero hH.le_part_zero hα he.1 hv)
  have hw := g.pow_bracket_mem_weightSpace hH.le_part_zero he.1 hv p
  have hef' : g.bracket e f = B e f • (coweight B H α : L) :=
    hH.bracket_eq_form_smul_coweight h he.1 hf
  have htf : g.bracket (g.bracket e f) f = 0 := by
    rw [hef', map_smul, LinearMap.smul_apply, hf (coweight B H α), LinearMap.neg_apply,
      show α (coweight B H α) = 0 from h0, neg_zero, zero_smul, smul_zero]
  refine hp0 (Module.End.eq_zero_of_mul_sub_mul_eq (A := g.bracket e) (F := g.bracket f)
    (T := g.bracket (g.bracket e f)) (μ := B e f * β (coweight B H α)) ?_ ?_
    (mul_ne_zero hef hβt) ?_ ?_ ?_)
  · rw [g.bracket_bracket_eq_lie he.2 f, Ring.lie_def]
  · have h1 := g.bracket_bracket_eq_lie (g.bracket_mem 0 0 e f he.2 hf0) f
    rw [htf, map_zero, Ring.lie_def, eq_comm, sub_eq_zero] at h1
    · exact h1
  · rw [← Module.End.mul_apply, ← pow_succ']
    exact hp1
  · rw [hef', map_smul, LinearMap.smul_apply, hw (coweight B H α), LinearMap.add_apply,
      LinearMap.smul_apply, show α (coweight B H α) = 0 from h0, smul_zero, add_zero, smul_smul]
  · exact g.exists_pow_bracket_eq_zero hH.le_part_zero (neg_ne_zero.mpr hα) hf hw

/-- The `sl₂`-triple of an even root `α`: there are even vectors `e` of weight `α` and `f` of
weight `-α` with `[e, f] = h_α`, the coroot of `α`, and the adjoint actions of `h_α`, `e`, `f`
form an `sl₂`-triple of endomorphisms of `g`. -/
theorem exists_isSl2Triple (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) :
    ∃ e f : L, e ∈ g.weightSpace H α ⊓ g.part 0 ∧ f ∈ g.weightSpace H (-α) ⊓ g.part 0 ∧
      g.bracket e f = (coroot B H α : L) ∧
      IsSl2Triple (L := Module.End K L) (g.bracket (coroot B H α : L)) (g.bracket e)
        (g.bracket f) := by
  have h0 := hH.weightForm_self_ne_zero h hz hα hev
  have h2 : α (coroot B H α) = 2 := apply_coroot_self h0
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hev
  obtain ⟨f, hf, hf0, hef⟩ := hH.exists_form_ne_zero_of_mem_part h he.1 he.2 he0
  have hf' : (2 / (weightForm B H α α * B e f)) • f ∈ g.weightSpace H (-α) ⊓ g.part 0 :=
    Submodule.smul_mem _ _ ⟨hf, hf0⟩
  have hef' : g.bracket e ((2 / (weightForm B H α α * B e f)) • f) = (coroot B H α : L) := by
    rw [map_smul, hH.bracket_eq_form_smul_coweight h he.1 hf, smul_smul, coroot,
      Submodule.coe_smul]
    congr 1
    field_simp
  have hhe : g.bracket (coroot B H α : L) e = (2 : K) • e := by rw [he.1 (coroot B H α), h2]
  have hhf : g.bracket (coroot B H α : L) ((2 / (weightForm B H α α * B e f)) • f) =
      -((2 : K) • (2 / (weightForm B H α α * B e f)) • f) := by
    rw [hf'.1 (coroot B H α), LinearMap.neg_apply, h2, neg_smul]
  have hc0 : (coroot B H α : L) ∈ g.part 0 := hH.le_part_zero (coroot B H α).2
  refine ⟨e, _, he, hf', hef', ?_, ?_, ?_, ?_⟩
  · intro h1
    have h3 := LinearMap.congr_fun h1 e
    rw [hhe, LinearMap.zero_apply, smul_eq_zero] at h3
    exact h3.elim two_ne_zero he0
  · rw [← g.bracket_bracket_eq_lie he.2, hef']
  · rw [← g.bracket_bracket_eq_lie hc0, hhe, map_smul, two_smul, two_nsmul]
  · rw [← g.bracket_bracket_eq_lie hc0, hhf, map_neg, map_smul, two_smul, two_nsmul]

/-- Every weight takes an integer value on the coroot of an even root. -/
theorem exists_int_apply_coroot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) {β : Module.Dual K H}
    (hβ : g.weightSpace H β ≠ ⊥) : ∃ n : ℤ, β (coroot B H α) = n := by
  obtain ⟨e, f, -, -, -, t⟩ := hH.exists_isSl2Triple h hz hα hev
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ
  exact t.exists_int_of_lie_h hv0 (hv (coroot B H α))

/-- For root vectors `e`, `f` of an even root `α` and of `-α` with `[e, f] = h_α`, every vector
of weight `α` is a multiple of `e`. -/
theorem eq_smul_of_bracket_eq_coroot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) {e f : L} (he : e ∈ g.weightSpace H α)
    (hf : f ∈ g.weightSpace H (-α) ⊓ g.part 0) (hef : g.bracket e f = (coroot B H α : L))
    (t : IsSl2Triple (L := Module.End K L) (g.bracket (coroot B H α : L)) (g.bracket e)
      (g.bracket f)) {v : L} (hv : v ∈ g.weightSpace H α) : v = (B v f / B e f) • e := by
  have h2 : α (coroot B H α) = 2 := apply_coroot_self (hH.weightForm_self_ne_zero h hz hα hev)
  have hB : B e f ≠ 0 := by
    intro h0
    refine t.h_ne_zero ?_
    rw [← hef, hH.bracket_eq_form_smul_coweight h he hf.1, h0, zero_smul, map_zero]
  have hv' : v - (B v f / B e f) • e ∈ g.weightSpace H α :=
    Submodule.sub_mem _ hv (Submodule.smul_mem _ _ he)
  have hfv : g.bracket f (v - (B v f / B e f) • e) = 0 := by
    rw [g.bracket_eq_neg_of_mem_part_zero hf.2, hH.bracket_eq_form_smul_coweight h hv' hf.1,
      map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ hB, sub_self, zero_smul, neg_zero]
  by_contra hne
  have P : t.symm.HasPrimitiveVectorWith (v - (B v f / B e f) • e) (-2 : K) :=
    ⟨fun h0 => hne (sub_eq_zero.mp h0), by
      rw [neg_lie, Module.End.lie_apply, hv' (coroot B H α), h2, neg_smul], hfv⟩
  obtain ⟨n, hn⟩ := P.exists_nat
  have h3 : ((n + 2 : ℕ) : K) = 0 := by
    rw [Nat.cast_add, ← hn]
    norm_num
  exact absurd (Nat.cast_eq_zero.mp h3) (by omega)

/-- The weight space of an even root is even. -/
theorem weightSpace_le_part_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) : g.weightSpace H α ≤ g.part 0 := by
  obtain ⟨e, f, he, hf, hef, t⟩ := hH.exists_isSl2Triple h hz hα hev
  intro v hv
  rw [hH.eq_smul_of_bracket_eq_coroot h hz hα hev he.1 hf hef t hv]
  exact Submodule.smul_mem _ _ he.2

/-- The weight space of an even root has dimension one. -/
theorem finrank_weightSpace_eq_one (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) : Module.finrank K (g.weightSpace H α) = 1 := by
  obtain ⟨e, f, he, hf, hef, t⟩ := hH.exists_isSl2Triple h hz hα hev
  have he0 : e ≠ 0 := fun h0 => t.e_ne_zero (by rw [h0, map_zero])
  refine (finrank_eq_one_iff_of_nonzero' (⟨e, he.1⟩ : g.weightSpace H α)
    (fun h0 => he0 (congrArg Subtype.val h0))).mpr fun w => ?_
  exact ⟨B w f / B e f,
    Subtype.ext (hH.eq_smul_of_bracket_eq_coroot h hz hα hev he.1 hf hef t w.2).symm⟩

/-- The opposite of an even root is an even root. -/
theorem weightSpace_neg_inf_part_zero_ne_bot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) : g.weightSpace H (-α) ⊓ g.part 0 ≠ ⊥ := by
  obtain ⟨e, f, he, hf, hef, t⟩ := hH.exists_isSl2Triple h hz hα hev
  exact (Submodule.ne_bot_iff _).mpr ⟨f, hf, fun h0 => t.f_ne_zero (by rw [h0, map_zero])⟩

/-- The multiples `n α`, `n ≥ 2`, of an even root `α` are not weights. -/
theorem weightSpace_nsmul_eq_bot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) {n : ℕ} (hn : 2 ≤ n) :
    g.weightSpace H (n • α) = ⊥ := by
  by_contra hne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨e, f, he, hf, hef, t⟩ := hH.exists_isSl2Triple h hz hα hev
  have h2 : α (coroot B H α) = 2 := apply_coroot_self (hH.weightForm_self_ne_zero h hz hα hev)
  obtain ⟨p, P⟩ := t.exists_hasPrimitiveVectorWith_of_lie_h hv0 (hv (coroot B H α))
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hw := g.pow_bracket_mem_weightSpace hH.le_part_zero he.1 hv p
  have hx := g.pow_bracket_mem_weightSpace hH.le_part_zero hf.1 hw (m + p + 1)
  have hwt : (m + 2) • α + p • α + (m + p + 1) • -α = α := by
    simp only [add_smul, smul_neg, one_smul]
    abel
  rw [hwt] at hx
  have h3 : (g.bracket f ^ 3) e = 0 := by
    have h4 : g.bracket f e = -(coroot B H α : L) := by
      rw [g.bracket_eq_neg_of_mem_part_zero hf.2, hef]
    have h5 : g.bracket f (coroot B H α : L) = (2 : K) • f := by
      rw [g.bracket_eq_neg_of_mem_part_zero hf.2, hf.1 (coroot B H α), LinearMap.neg_apply, h2,
        neg_smul, neg_neg]
    rw [pow_succ, pow_succ, pow_one, Module.End.mul_apply, Module.End.mul_apply, h4, map_neg,
      map_neg, h5, map_smul, g.bracket_self_of_mem_part_zero hf.2, smul_zero, neg_zero]
  refine P.pow_toEnd_f_ne_zero_of_eq_nat (n := 2 * (m + p + 2)) ?_
    (i := 3 + (m + p + 1)) (by omega) ?_
  · rw [LinearMap.smul_apply, h2]
    push_cast
    simp only [nsmul_eq_mul]
    push_cast
    ring
  · rw [pow_add, Module.End.mul_apply]
    change (g.bracket f ^ 3) ((g.bracket f ^ (m + p + 1)) ((g.bracket e ^ p) v)) = 0
    rw [hH.eq_smul_of_bracket_eq_coroot h hz hα hev he.1 hf hef t hx, map_smul, h3, smul_zero]

/-- A multiple of an even root that is an even root is the root or its opposite. -/
theorem eq_one_or_eq_neg_one_of_smul (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) {c : K} (hc0 : c ≠ 0)
    (hc : g.weightSpace H (c • α) ⊓ g.part 0 ≠ ⊥) : c = 1 ∨ c = -1 := by
  have h0 : α (coweight B H α) ≠ 0 := hH.weightForm_self_ne_zero h hz hα hev
  have hcα : c • α ≠ 0 := smul_ne_zero hc0 hα
  have hne : g.weightSpace H α ≠ ⊥ := fun h1 => hev (by rw [h1, bot_inf_eq])
  have hnec : g.weightSpace H (c • α) ≠ ⊥ := fun h1 => hc (by rw [h1, bot_inf_eq])
  obtain ⟨n, hn⟩ := hH.exists_int_apply_coroot h hz hα hev hnec
  obtain ⟨m, hm⟩ := hH.exists_int_apply_coroot h hz hcα hc hne
  rw [LinearMap.smul_apply, apply_coroot_self h0, smul_eq_mul] at hn
  have hm' : (m : K) = 2 / c := by
    rw [← hm, apply_coroot, weightForm, weightForm, hH.coweight_smul h, map_smul,
      LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  have hnm : n * m = 4 := by
    have h1 : ((n * m : ℤ) : K) = ((4 : ℤ) : K) := by
      rw [Int.cast_mul, ← hn, hm']
      field_simp
      norm_num
    exact Int.cast_injective h1
  have hn4 : n ∣ 4 := Dvd.intro m hnm
  have hle : n ≤ 4 := Int.le_of_dvd (by norm_num) hn4
  have hge : -4 ≤ n := by
    have h1 : -n ≤ 4 := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr hn4)
    omega
  have key : ∀ {γ : Module.Dual K H}, γ ≠ 0 → g.weightSpace H γ ⊓ g.part 0 ≠ ⊥ →
      g.weightSpace H ((2 : K) • γ) = ⊥ := fun {γ} h1 h2 => by
    rw [ofNat_smul_eq_nsmul]
    exact hH.weightSpace_nsmul_eq_bot h hz h1 h2 le_rfl
  interval_cases n <;> push_cast at hn
  · exfalso
    refine hnec ?_
    rw [show c • α = (2 : K) • -α by rw [show c = -2 by linear_combination hn / 2]; module]
    exact key (neg_ne_zero.mpr hα) (hH.weightSpace_neg_inf_part_zero_ne_bot h hz hα hev)
  · omega
  · exact Or.inr (by linear_combination hn / 2)
  · exfalso
    refine hne ?_
    rw [show α = (2 : K) • -(c • α) by
      rw [show c = -(1 / 2) by linear_combination hn / 2]; module]
    exact key (neg_ne_zero.mpr hcα) (hH.weightSpace_neg_inf_part_zero_ne_bot h hz hcα hc)
  · omega
  · exfalso
    refine hne ?_
    rw [show α = (2 : K) • c • α by rw [show c = 1 / 2 by linear_combination hn / 2]; module]
    exact key hcα hc
  · exact Or.inl (by linear_combination hn / 2)
  · omega
  · exfalso
    refine hnec ?_
    rw [show c = 2 by linear_combination hn / 2]
    exact key hα hev

end IsCartanSubspace

end LieSuperalgebraB
