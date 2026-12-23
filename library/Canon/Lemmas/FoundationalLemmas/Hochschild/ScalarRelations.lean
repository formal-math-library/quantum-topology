import Canon.Lemmas.FoundationalLemmas.HochschildKoszul

/-!
# The standard complex with Koszul signs passes to the tensor products over the scalars

The chains over a graded-commutative ring `R` are the chains over `ℤ` modulo the scalar relations
`x r ⊗ a = x ⊗ r a`.  This file proves that every face, the last one with its Koszul sign
included, takes relations to relations when the scalars commute with `A` and act on the two
sides of the bimodule up to the Koszul sign.  The key step is that, modulo the relations, a
scalar of degree `j` moves from the front of a chain of internal degree `n` to its end at the
cost of the sign `(-1)ⁿʲ`.

Consequently the boundaries are cycles, and a relation of internal degree `q` is a cycle.
-/

universe u v

open Algebra Algebra.GradedHochschildHomology

namespace FoundationalLemmas.HochschildKoszul

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A] [AddCommGroup M]
  [Module Aᵐᵒᵖ M]
  {σR σA σM : Type*} [SetLike σR R] [SetLike σA A] [SetLike σM M]
  [AddSubgroupClass σM M] {𝓡 : ℤ → σR} {𝒜 : ℤ → σA} {ℳ : ℤ → σM}

/-- The tensor of a scalar relation with an element is a scalar relation. -/
theorem tmul_mem_scalarRelations (p : ℕ) {y : chains ℤ A M p}
    (hy : y ∈ scalarRelations 𝒜 ℳ 𝓡 p) (a : A) :
    tmul ℤ A M p y a ∈ scalarRelations 𝒜 ℳ 𝓡 (p + 1) :=
  AddSubgroup.subset_closure (Or.inl ⟨y, hy, a, rfl⟩)

/-- Moving a scalar across a tensor sign changes a chain by a scalar relation. -/
theorem balance_mem_scalarRelations (p : ℕ) {i j k : ℤ} {x : chains ℤ A M p}
    (hx : x ∈ degree ℤ 𝒜 ℳ p i) {r : R} (hr : r ∈ 𝓡 j) {a : A} (ha : a ∈ 𝒜 k) :
    tmul ℤ A M p (rightMul ℤ A M p (tmul ℤ A M p x (r • (1 : A)))) a -
      tmul ℤ A M p x (r • a) ∈ scalarRelations 𝒜 ℳ 𝓡 (p + 1) :=
  AddSubgroup.subset_closure (Or.inr ⟨i, j, k, x, hx, r, hr, a, ha, rfl⟩)

/-- An additive map takes the scalar relations of degree `p + 1` into a subgroup as soon as it
takes the two kinds of generators there. -/
theorem map_mem_of_mem_scalarRelations {p : ℕ} {N : Type*} [AddCommGroup N]
    (f : chains ℤ A M (p + 1) →+ N) (T : AddSubgroup N)
    (h₁ : ∀ y ∈ scalarRelations 𝒜 ℳ 𝓡 p, ∀ a, f (tmul ℤ A M p y a) ∈ T)
    (h₂ : ∀ i j k : ℤ, ∀ x ∈ degree ℤ 𝒜 ℳ p i, ∀ r ∈ 𝓡 j, ∀ a ∈ 𝒜 k,
      f (tmul ℤ A M p (rightMul ℤ A M p (tmul ℤ A M p x (r • (1 : A)))) a -
        tmul ℤ A M p x (r • a)) ∈ T)
    {z : chains ℤ A M (p + 1)} (hz : z ∈ scalarRelations 𝒜 ℳ 𝓡 (p + 1)) : f z ∈ T := by
  have hle : scalarRelations 𝒜 ℳ 𝓡 (p + 1) ≤ T.comap f := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ (⟨y, hy, a, rfl⟩ | ⟨i, j, k, x, hx, r, hr, a, ha, rfl⟩)
    · exact h₁ y hy a
    · exact h₂ i j k x hx r hr a ha
  exact hle hz

/-- The only scalar relation of degree zero is zero. -/
theorem eq_zero_of_mem_scalarRelations_zero {z : chains ℤ A M 0}
    (hz : z ∈ scalarRelations 𝒜 ℳ 𝓡 0) : z = 0 :=
  hz

variable [IsScalarTower R A A]

omit [SetLike σA A] [AddCommGroup M] [Module Aᵐᵒᵖ M] in
/-- A scalar acts on `A` as multiplication by its image `r • 1`. -/
theorem smul_one_mul_eq (r : R) (a : A) : (r • (1 : A)) * a = r • a := by
  rw [smul_mul_assoc, one_mul]

variable [AddSubgroupClass σA A] [GradedRing 𝒜]

/-- A property of the elements of `A` that holds of the homogeneous ones and of sums holds of
all. -/
theorem homogeneous_induction {motive : A → Prop} (hom : ∀ n, ∀ a ∈ 𝒜 n, motive a)
    (add : ∀ a b, motive a → motive b → motive (a + b)) (a : A) : motive a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact hom 0 _ (zero_mem _)
  | homogeneous b => exact hom _ _ b.2
  | add b c hb hc => exact add _ _ hb hc

variable [Module A M] [SetLike.GradedSMul 𝒜 ℳ] [SMulCommClass A Aᵐᵒᵖ M]

omit [IsScalarTower R A A] in
/-- The left action takes scalar relations to scalar relations. -/
theorem leftAction_mem_scalarRelations (p : ℕ) (c : A) {z : chains ℤ A M p}
    (hz : z ∈ scalarRelations 𝒜 ℳ 𝓡 p) :
    leftAction ℤ A M p c z ∈ scalarRelations 𝒜 ℳ 𝓡 p := by
  induction p with
  | zero => simp [eq_zero_of_mem_scalarRelations_zero hz]
  | succ p ih =>
    refine map_mem_of_mem_scalarRelations (leftAction ℤ A M (p + 1) c).toAddMonoidHom _ ?_ ?_ hz
    · intro y hy a
      show leftAction ℤ A M (p + 1) c (tmul ℤ A M p y a) ∈ scalarRelations 𝒜 ℳ 𝓡 _
      rw [leftAction_succ_tmul]
      exact tmul_mem_scalarRelations p (ih hy) a
    · intro i j k x hx r hr a ha
      rw [LinearMap.toAddMonoidHom_coe, map_sub, leftAction_succ_tmul, leftAction_succ_tmul,
          ← rightMul_leftAction,
        leftAction_succ_tmul]
      clear ih hz
      induction c using homogeneous_induction (𝒜 := 𝒜) with
      | hom n c hc =>
        exact balance_mem_scalarRelations p (leftAction_mem_degree p hc hx) hr ha
      | add c d hc hd =>
        simp only [map_add, LinearMap.add_apply]
        rw [add_sub_add_comm]
        exact add_mem hc hd

omit [Module A M] [SetLike.GradedSMul 𝒜 ℳ] [SMulCommClass A Aᵐᵒᵖ M] in
/-- Multiplying the last factor of a scalar relation gives a scalar relation. -/
theorem rightMul_tmul_mem_scalarRelations (p : ℕ) (c : A) {z : chains ℤ A M p}
    (hz : z ∈ scalarRelations 𝒜 ℳ 𝓡 p) :
    rightMul ℤ A M p (tmul ℤ A M p z c) ∈ scalarRelations 𝒜 ℳ 𝓡 p := by
  cases p with
  | zero => simp [eq_zero_of_mem_scalarRelations_zero hz]
  | succ p =>
    refine map_mem_of_mem_scalarRelations
      (AddMonoidHom.mk' (fun z => rightMul ℤ A M (p + 1) (tmul ℤ A M (p + 1) z c))
        fun z w => by rw [map_add, LinearMap.add_apply, map_add]) _ ?_ ?_ hz
    · intro y hy a
      show rightMul ℤ A M (p + 1) (tmul ℤ A M (p + 1) (tmul ℤ A M p y a) c) ∈
          scalarRelations 𝒜 ℳ 𝓡 _
      rw [rightMul_succ_tmul]
      exact tmul_mem_scalarRelations p hy _
    · intro i j k x hx r hr a ha
      rw [AddMonoidHom.mk'_apply, map_sub, LinearMap.sub_apply, map_sub, rightMul_succ_tmul,
          rightMul_succ_tmul,
        ← smul_one_mul_eq r a, mul_assoc, smul_one_mul_eq]
      induction c using homogeneous_induction (𝒜 := 𝒜) with
      | hom n c hc =>
        exact balance_mem_scalarRelations p hx hr (SetLike.GradedMul.mul_mem ha hc)
      | add c d hc hd =>
        simp only [mul_add, smul_add, map_add]
        rw [add_sub_add_comm]
        exact add_mem hc hd

variable [SetLike.GradedSMul 𝓡 𝒜]

omit [SetLike.GradedSMul 𝒜 ℳ] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A A] in
/-- The image of a scalar of degree `j` has degree `j`. -/
theorem smul_one_mem {j : ℤ} {r : R} (hr : r ∈ 𝓡 j) : r • (1 : A) ∈ 𝒜 j := by
  have h : r • (1 : A) ∈ 𝒜 (j +ᵥ (0 : ℤ)) :=
    SetLike.GradedSMul.smul_mem hr (SetLike.GradedOne.one_mem (A := 𝒜))
  rwa [vadd_eq_add, add_zero] at h

variable [SetLike.GradedSMul (opGrading 𝒜) ℳ]

omit [Module A M] [SetLike.GradedSMul 𝒜 ℳ] [SMulCommClass A Aᵐᵒᵖ M] [SetLike.GradedSMul 𝓡 𝒜] in
/-- The faces other than the last take scalar relations to scalar relations. -/
theorem innerBoundary_mem_scalarRelations (p : ℕ) {z : chains ℤ A M (p + 1)}
    (hz : z ∈ scalarRelations 𝒜 ℳ 𝓡 (p + 1)) :
    innerBoundary ℤ A M p z ∈ scalarRelations 𝒜 ℳ 𝓡 p := by
  induction p with
  | zero =>
    refine map_mem_of_mem_scalarRelations (innerBoundary ℤ A M 0).toAddMonoidHom _ ?_ ?_ hz
    · intro y hy a
      show rightMul ℤ A M 0 (tmul ℤ A M 0 y a) ∈ scalarRelations 𝒜 ℳ 𝓡 _
      exact rightMul_tmul_mem_scalarRelations 0 a hy
    · intro i j k x hx r hr a ha
      rw [LinearMap.toAddMonoidHom_coe, map_sub]
      show rightMul ℤ A M 0 (tmul ℤ A M 0 _ a) - rightMul ℤ A M 0 (tmul ℤ A M 0 x (r • a)) ∈
        scalarRelations 𝒜 ℳ 𝓡 0
      rw [rightMul_rightMul, smul_one_mul_eq, sub_self]
      exact zero_mem _
  | succ p ih =>
    refine map_mem_of_mem_scalarRelations (innerBoundary ℤ A M (p + 1)).toAddMonoidHom _ ?_ ?_ hz
    · intro y hy a
      show innerBoundary ℤ A M (p + 1) (tmul ℤ A M (p + 1) y a) ∈ scalarRelations 𝒜 ℳ 𝓡 _
      rw [innerBoundary_succ_tmul, chains_zsmul]
      exact add_mem (tmul_mem_scalarRelations p (ih hy) a)
        (AddSubgroup.zsmul_mem _ (rightMul_tmul_mem_scalarRelations (p + 1) a hy) _)
    · intro i j k x hx r hr a ha
      rw [LinearMap.toAddMonoidHom_coe, map_sub, innerBoundary_succ_tmul, innerBoundary_succ_tmul,
          innerBoundary_rightMul,
        rightMul_rightMul, smul_one_mul_eq, add_sub_add_right_eq_sub]
      exact balance_mem_scalarRelations p (innerBoundary_mem_degree p hx) hr ha

variable (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
    a * (r • 1) = Int.negOnePow (i * j) • (r • a))
  (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
    (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))

omit [IsScalarTower R A A] [AddSubgroupClass σA A] [GradedRing 𝒜] [SetLike.GradedSMul 𝒜 ℳ]
  [SMulCommClass A Aᵐᵒᵖ M] [SetLike.GradedSMul 𝓡 𝒜] [SetLike.GradedSMul (opGrading 𝒜) ℳ] in
include hA hM in
/-- Modulo the scalar relations a scalar of degree `j` moves from the front of a chain of
internal degree `n` to its end with the sign `(-1)ⁿʲ`. -/
theorem leftAction_sub_rightMul_mem_scalarRelations (p : ℕ) {n j : ℤ} {z : chains ℤ A M p}
    (hz : z ∈ degree ℤ 𝒜 ℳ p n) {r : R} (hr : r ∈ 𝓡 j) :
    leftAction ℤ A M p (r • (1 : A)) z -
        ((Int.negOnePow (n * j) : ℤˣ) : ℤ) • rightMul ℤ A M p (tmul ℤ A M p z (r • (1 : A))) ∈
      scalarRelations 𝒜 ℳ 𝓡 p := by
  induction p generalizing n with
  | zero =>
    revert z
    intro (m : M) (hm : m ∈ ℳ n)
    refine AddSubgroup.mem_bot.2 (sub_eq_zero.2 ?_)
    show (r • (1 : A)) • m = _
    rw [hM hr hm, mul_comm j n, Units.smul_def]
    rfl
  | succ p ih =>
    induction hz using AddSubgroup.closure_induction with
    | zero =>
      rw [map_zero, map_zero, LinearMap.zero_apply, map_zero, zsmul_zero, sub_zero]
      exact zero_mem _
    | add z w _ _ hz hw =>
      simp only [map_add, LinearMap.add_apply, zsmul_add]
      rw [add_sub_add_comm]
      exact add_mem hz hw
    | neg z _ hz =>
      simp only [map_neg, LinearMap.neg_apply, zsmul_neg]
      convert neg_mem hz using 1
      abel
    | mem z hz =>
      obtain ⟨l, k, rfl, y, hy, a, ha, rfl⟩ := hz
      have e : tmul ℤ A M p y (a * (r • (1 : A))) =
          ((Int.negOnePow (j * k) : ℤˣ) : ℤ) • tmul ℤ A M p y (r • a) := by
        rw [hA hr ha, Units.smul_def, map_zsmul]
      have hsign : ((Int.negOnePow ((l + k) * j) : ℤˣ) : ℤ) * (Int.negOnePow (j * k) : ℤˣ) =
          (Int.negOnePow (l * j) : ℤˣ) := by
        rw [add_mul, negOnePow_coe_add, mul_assoc, mul_comm j k, negOnePow_coe_mul_self, mul_one]
      have h₁ := tmul_mem_scalarRelations p (ih hy) a
      have h₂ := AddSubgroup.zsmul_mem _ (balance_mem_scalarRelations p hy hr ha)
        ((Int.negOnePow (l * j) : ℤˣ) : ℤ)
      rw [leftAction_succ_tmul, rightMul_succ_tmul, e, ← mul_zsmul, hsign]
      rw [map_sub, LinearMap.sub_apply, tmul_zsmul] at h₁
      rw [zsmul_sub] at h₂
      convert add_mem h₁ h₂ using 1
      abel

variable [DirectSum.Decomposition ℳ]

omit [Module A M] [SetLike.GradedSMul 𝒜 ℳ] [SMulCommClass A Aᵐᵒᵖ M] in
/-- The parity takes scalar relations to scalar relations. -/
theorem parity_mem_scalarRelations (p : ℕ) {z : chains ℤ A M p}
    (hz : z ∈ scalarRelations 𝒜 ℳ 𝓡 p) :
    parity 𝒜 ℳ p z ∈ scalarRelations 𝒜 ℳ 𝓡 p := by
  induction p with
  | zero => simp [eq_zero_of_mem_scalarRelations_zero hz]
  | succ p ih =>
    refine map_mem_of_mem_scalarRelations (parity 𝒜 ℳ (p + 1)).toAddMonoidHom _ ?_ ?_ hz
    · intro y hy a
      exact tmul_mem_scalarRelations p (ih hy) _
    · intro i j k x hx r hr a ha
      rw [LinearMap.toAddMonoidHom_coe]
      have hρ := smul_one_mem (𝒜 := 𝒜) hr
      have h₁ : tmul ℤ A M p (rightMul ℤ A M p (tmul ℤ A M p x (r • (1 : A)))) a ∈
          degree ℤ 𝒜 ℳ (p + 1) (i + (j + k)) :=
        tmul_mem_degree_of_eq (add_assoc i j k)
          (rightMul_mem_degree p (tmul_mem_degree hx hρ)) ha
      have h₂ : tmul ℤ A M p x (r • a) ∈ degree ℤ 𝒜 ℳ (p + 1) (i + (j + k)) :=
        smul_one_mul_eq r a ▸ tmul_mem_degree hx (SetLike.GradedMul.mul_mem hρ ha)
      rw [parity_of_mem_degree (p + 1) (sub_mem h₁ h₂)]
      exact AddSubgroup.zsmul_mem _ (balance_mem_scalarRelations p hx hr ha) _

include hA hM in
/-- The last face with the Koszul sign takes scalar relations to scalar relations. -/
theorem lastFace_koszulTwist_mem_scalarRelations (p : ℕ) {z : chains ℤ A M (p + 1)}
    (hz : z ∈ scalarRelations 𝒜 ℳ 𝓡 (p + 1)) :
    lastFace ℤ A M p (koszulTwist 𝒜 ℳ p z) ∈ scalarRelations 𝒜 ℳ 𝓡 p := by
  refine map_mem_of_mem_scalarRelations
    (lastFace ℤ A M p ∘ₗ koszulTwist 𝒜 ℳ p).toAddMonoidHom _ ?_ ?_ hz
  · intro y hy a
    show lastFace ℤ A M p (tmul ℤ A M p y (evenPart 𝒜 a) +
      tmul ℤ A M p (parity 𝒜 ℳ p y) (oddPart 𝒜 a)) ∈ scalarRelations 𝒜 ℳ 𝓡 _
    rw [map_add, lastFace_tmul, lastFace_tmul]
    exact add_mem (leftAction_mem_scalarRelations p _ hy)
      (leftAction_mem_scalarRelations p _ (parity_mem_scalarRelations p hy))
  · intro i j k x hx r hr a ha
    rw [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply]
    have hρ := smul_one_mem (𝒜 := 𝒜) hr
    rw [map_sub, map_sub, koszulTwist_tmul p (rightMul_mem_degree p (tmul_mem_degree hx hρ)) ha,
      ← smul_one_mul_eq r a, koszulTwist_tmul p hx (SetLike.GradedMul.mul_mem hρ ha), map_zsmul,
      map_zsmul, lastFace_tmul, lastFace_tmul, leftAction_mul, ← rightMul_leftAction,
      leftAction_succ_tmul]
    have key := AddSubgroup.zsmul_mem _ (leftAction_sub_rightMul_mem_scalarRelations hA hM p
      (leftAction_mem_degree p ha hx) hr) ((Int.negOnePow (i * (j + k)) : ℤˣ) : ℤ)
    have hsign : ((Int.negOnePow (i * (j + k)) : ℤˣ) : ℤ) * (Int.negOnePow ((k + i) * j) : ℤˣ) =
        (Int.negOnePow ((i + j) * k) : ℤˣ) := by
      rw [show i * (j + k) = i * j + i * k by ring, show (k + i) * j = i * j + j * k by ring,
        show (i + j) * k = i * k + j * k by ring, negOnePow_coe_add, negOnePow_coe_add,
        negOnePow_coe_add]
      linear_combination ((Int.negOnePow (i * k) : ℤˣ) : ℤ) * (Int.negOnePow (j * k) : ℤˣ) *
        negOnePow_coe_mul_self (i * j)
    rw [zsmul_sub, ← mul_zsmul, hsign] at key
    rw [← neg_sub]
    exact neg_mem key

include hA hM in
/-- The boundary with the Koszul sign takes scalar relations to scalar relations, so it is
defined on the tensor products over `R`. -/
theorem koszulBoundary_mem_scalarRelations (p : ℕ) {z : chains ℤ A M (p + 1)}
    (hz : z ∈ scalarRelations 𝒜 ℳ 𝓡 (p + 1)) :
    koszulBoundary 𝒜 ℳ p z ∈ scalarRelations 𝒜 ℳ 𝓡 p :=
  add_mem (innerBoundary_mem_scalarRelations p hz)
    (AddSubgroup.zsmul_mem _ (lastFace_koszulTwist_mem_scalarRelations hA hM p hz) _)

include hA hM in
/-- Within the chains of internal degree `q` every boundary, scalar relations included, is a
cycle: the homology group is the whole group of cycles modulo the boundaries. -/
theorem koszulBoundaries_inf_degree_le_koszulCycles (p : ℕ) (q : ℤ) :
    koszulBoundaries 𝒜 ℳ 𝓡 p q ⊓ degree ℤ 𝒜 ℳ p q ≤ koszulCycles 𝒜 ℳ 𝓡 p q := by
  cases p with
  | zero => exact inf_le_right
  | succ p =>
    rintro z ⟨hb, hd⟩
    refine ⟨hd, ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 hb
    show koszulBoundary 𝒜 ℳ p (koszulBoundary 𝒜 ℳ (p + 1) y + s) ∈ scalarRelations 𝒜 ℳ 𝓡 _
    rw [map_add, koszulBoundary_koszulBoundary, zero_add]
    exact koszulBoundary_mem_scalarRelations hA hM p hs

end FoundationalLemmas.HochschildKoszul
