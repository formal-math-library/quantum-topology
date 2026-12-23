import Canon.Lemmas.FoundationalLemmas.HochschildKoszul

/-!
# The standard complex computes `Tor`: vanishing on induced bimodules

For coefficients induced from the enveloping algebra, such as `A ⊗ A`, the standard complex with
Koszul signs has a contracting homotopy, so its homology vanishes in every positive degree; this
is the property of `Tor` over the enveloping algebra that fixes the standard complex.  The
homotopy exists whenever the coefficients `M` have a splitting `σ : M → M ⊗ A` of the right
action that commutes with both actions and keeps the degree; for `M = A ⊗ A` it is
`x ⊗ y ↦ (x ⊗ 1) ⊗ y`.
-/

universe u v

open TensorProduct Algebra Algebra.GradedHochschildHomology FoundationalLemmas.HochschildKoszul

noncomputable section

namespace FoundationalLemmas.HochschildInduced

section Generic

variable {A M : Type v} [Ring A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  {σA σM : Type*} [SetLike σA A] [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M]
  (𝒜 : ℤ → σA) (ℳ : ℤ → σM)

/-- A splitting of the right action on the coefficients: `σ : M → M ⊗ A` followed by the action
is the identity, and `σ` commutes with both actions and keeps the degree. -/
structure IsActionSplitting (σ : chains ℤ A M 0 →ₗ[ℤ] chains ℤ A M 1) : Prop where
  /-- `σ` splits the action. -/
  rightMul_eq : ∀ m, rightMul ℤ A M 0 (σ m) = m
  /-- `σ` commutes with the right action, which is on the last factor of `M ⊗ A`. -/
  right_eq : ∀ m a, rightMul ℤ A M 1 (tmul ℤ A M 1 (σ m) a) =
    σ (rightMul ℤ A M 0 (tmul ℤ A M 0 m a))
  /-- `σ` commutes with the left action. -/
  left_eq : ∀ b m, σ (leftAction ℤ A M 0 b m) = leftAction ℤ A M 1 b (σ m)
  /-- `σ` keeps the degree. -/
  mem_degree : ∀ i, ∀ m ∈ degree ℤ 𝒜 ℳ 0 i, σ m ∈ degree ℤ 𝒜 ℳ 1 i

/-- The homotopy in degree `p`: the splitting applied to the coefficients of a chain. -/
def homotopy (σ : chains ℤ A M 0 →ₗ[ℤ] chains ℤ A M 1) :
    (p : ℕ) → chains ℤ A M p →ₗ[ℤ] chains ℤ A M (p + 1)
  | 0 => σ
  | p + 1 => _root_.TensorProduct.map (homotopy σ p) (LinearMap.id : A →ₗ[ℤ] A)

omit [Module A M] [Module Aᵐᵒᵖ M] in
/-- The homotopy of a tensor. -/
theorem homotopy_tmul (σ : chains ℤ A M 0 →ₗ[ℤ] chains ℤ A M 1) (p : ℕ) (x : chains ℤ A M p)
    (a : A) :
    homotopy σ (p + 1) (tmul ℤ A M p x a) = tmul ℤ A M (p + 1) (homotopy σ p x) a :=
  rfl

variable {𝒜 ℳ} {σ : chains ℤ A M 0 →ₗ[ℤ] chains ℤ A M 1}

omit [AddSubgroupClass σA A] in
/-- The homotopy commutes with multiplying into the last factor. -/
theorem rightMul_homotopy (h : IsActionSplitting 𝒜 ℳ σ) (p : ℕ) (y : chains ℤ A M p) (a : A) :
    rightMul ℤ A M (p + 1) (tmul ℤ A M (p + 1) (homotopy σ p y) a) =
      homotopy σ p (rightMul ℤ A M p (tmul ℤ A M p y a)) := by
  cases p with
  | zero => exact h.right_eq y a
  | succ p =>
    induction y using chains_induction with
    | zero => simp
    | tmul x b =>
      rw [homotopy_tmul, rightMul_succ_tmul, rightMul_succ_tmul, homotopy_tmul]
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]

omit [AddSubgroupClass σA A] in
/-- The homotopy commutes with the left action. -/
theorem homotopy_leftAction (h : IsActionSplitting 𝒜 ℳ σ) (p : ℕ) (b : A)
    (y : chains ℤ A M p) :
    homotopy σ p (leftAction ℤ A M p b y) = leftAction ℤ A M (p + 1) b (homotopy σ p y) := by
  induction p with
  | zero => exact h.left_eq b y
  | succ p ih =>
    induction y using chains_induction with
    | zero => simp
    | tmul x a =>
      rw [leftAction_succ_tmul, homotopy_tmul, homotopy_tmul, leftAction_succ_tmul, ih]
    | add z w hz hw => simp only [map_add, hz, hw]

omit [AddSubgroupClass σA A] in
/-- The homotopy keeps the internal degree. -/
theorem homotopy_mem_degree (h : IsActionSplitting 𝒜 ℳ σ) (p : ℕ) {q : ℤ}
    {y : chains ℤ A M p} (hy : y ∈ degree ℤ 𝒜 ℳ p q) :
    homotopy σ p y ∈ degree ℤ 𝒜 ℳ (p + 1) q := by
  induction p generalizing q with
  | zero => exact h.mem_degree q y hy
  | succ p ih =>
    refine map_mem_of_mem_degree (homotopy σ (p + 1)).toAddMonoidHom _ ?_ hy
    intro i j hij x hx a ha
    show homotopy σ (p + 1) (tmul ℤ A M p x a) ∈ _
    rw [homotopy_tmul]
    exact tmul_mem_degree_of_eq hij (ih hx) ha

omit [AddSubgroupClass σA A] in
/-- On the faces other than the last the homotopy is a contraction. -/
theorem innerBoundary_homotopy (h : IsActionSplitting 𝒜 ℳ σ) (p : ℕ)
    (z : chains ℤ A M (p + 1)) :
    innerBoundary ℤ A M (p + 1) (homotopy σ (p + 1) z) =
      z - homotopy σ p (innerBoundary ℤ A M p z) := by
  induction p with
  | zero =>
    induction z using chains_induction with
    | zero => simp
    | tmul m a =>
      rw [homotopy_tmul, innerBoundary_succ_tmul, chains_zsmul, pow_one, neg_one_zsmul,
        rightMul_homotopy h]
      show tmul ℤ A M 0 (rightMul ℤ A M 0 (σ m)) a + _ = _
      rw [h.rightMul_eq, ← sub_eq_add_neg]
      rfl
    | add z w hz hw => simp only [map_add, hz, hw]; abel
  | succ p ih =>
    induction z using chains_induction with
    | zero => simp
    | tmul y b =>
      rw [homotopy_tmul, innerBoundary_succ_tmul, ih, rightMul_homotopy h,
        innerBoundary_succ_tmul, map_add, map_sub, LinearMap.sub_apply, homotopy_tmul,
        chains_zsmul, chains_zsmul, map_zsmul, pow_succ (-1 : ℤ) (p + 1), mul_zsmul,
        neg_one_zsmul, zsmul_neg]
      abel
    | add z w hz hw => simp only [map_add, hz, hw]; abel

section Koszul

variable [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℳ]

/-- The homotopy commutes with the Koszul twist of the last factor. -/
theorem koszulTwist_homotopy (h : IsActionSplitting 𝒜 ℳ σ) (p : ℕ)
    (z : chains ℤ A M (p + 1)) :
    koszulTwist 𝒜 ℳ (p + 1) (homotopy σ (p + 1) z) =
      homotopy σ (p + 1) (koszulTwist 𝒜 ℳ p z) := by
  induction z using degree_induction (𝒜 := 𝒜) (ℳ := ℳ) with
  | add z w hz hw => simp only [map_add, hz, hw]
  | hom n z hz =>
    induction hz using AddSubgroup.closure_induction with
    | zero => simp only [map_zero]
    | add z w _ _ hz hw => simp only [map_add, hz, hw]
    | neg z _ hz => simp only [map_neg, hz]
    | mem z hz =>
      obtain ⟨i, j, -, x, hx, a, ha, rfl⟩ := hz
      rw [homotopy_tmul, koszulTwist_tmul (p + 1) (homotopy_mem_degree h p hx) ha,
        koszulTwist_tmul p hx ha, map_zsmul, homotopy_tmul]

/-- `∂ s + s ∂ = 1` in positive degrees, for the boundary with the Koszul sign. -/
theorem koszulBoundary_homotopy (h : IsActionSplitting 𝒜 ℳ σ) (p : ℕ)
    (z : chains ℤ A M (p + 1)) :
    koszulBoundary 𝒜 ℳ (p + 1) (homotopy σ (p + 1) z) =
      z - homotopy σ p (koszulBoundary 𝒜 ℳ p z) := by
  have hl (w : chains ℤ A M (p + 1)) :
      lastFace ℤ A M (p + 1) (homotopy σ (p + 1) w) = homotopy σ p (lastFace ℤ A M p w) := by
    induction w using chains_induction with
    | zero => simp
    | tmul x a => rw [homotopy_tmul, lastFace_tmul, lastFace_tmul, homotopy_leftAction h]
    | add z w hz hw => simp only [map_add, hz, hw]
  have hs : ∀ (n : ℤ) {i : ℕ} (f : chains ℤ A M (i + 1) →ₗ[ℤ] chains ℤ A M i) y,
      (n • f) y = n • f y := fun n _ f y => rfl
  simp only [koszulBoundary, LinearMap.add_apply, hs, LinearMap.comp_apply]
  rw [innerBoundary_homotopy h, koszulTwist_homotopy h, hl, map_add, map_zsmul,
    pow_succ (-1 : ℤ) (p + 1), mul_zsmul, neg_one_zsmul, zsmul_neg]
  abel

variable {R : Type u} [Ring R] [Module R A] {σR : Type*} [SetLike σR R] {𝓡 : ℤ → σR}

omit [AddSubgroupClass σA A] [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℳ] in
/-- The homotopy preserves the relations of the tensor products over the scalars. -/
theorem homotopy_mem_scalarRelations (h : IsActionSplitting 𝒜 ℳ σ) (p : ℕ)
    {y : chains ℤ A M p} (hy : y ∈ scalarRelations 𝒜 ℳ 𝓡 p) :
    homotopy σ p y ∈ scalarRelations 𝒜 ℳ 𝓡 (p + 1) := by
  induction p with
  | zero =>
    rw [(AddSubgroup.mem_bot.1 hy : y = 0), map_zero]
    exact zero_mem _
  | succ p ih =>
    induction hy using AddSubgroup.closure_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
    | neg z _ hz => rw [map_neg]; exact neg_mem hz
    | mem z hz =>
      refine AddSubgroup.subset_closure ?_
      rcases hz with ⟨x, hx, a, rfl⟩ | ⟨i, j, k, x, hx, r, hr, a, ha, rfl⟩
      · exact Or.inl ⟨homotopy σ p x, ih hx, a, (homotopy_tmul σ p x a).symm⟩
      · refine Or.inr ⟨i, j, k, homotopy σ p x, homotopy_mem_degree h p hx, r, hr, a, ha, ?_⟩
        rw [map_sub, homotopy_tmul, homotopy_tmul, rightMul_homotopy h]

/-- With coefficients that split the action every cycle of positive degree is a boundary. -/
theorem koszulCycles_succ_le_koszulBoundaries (h : IsActionSplitting 𝒜 ℳ σ) (p : ℕ) (q : ℤ) :
    koszulCycles 𝒜 ℳ 𝓡 (p + 1) q ≤ koszulBoundaries 𝒜 ℳ 𝓡 (p + 1) q := by
  rintro z ⟨hdeg, hker⟩
  have e := koszulBoundary_homotopy h p z
  rw [eq_sub_iff_add_eq] at e
  rw [← e]
  exact add_mem (AddSubgroup.mem_sup_left ⟨_, homotopy_mem_degree h (p + 1) hdeg, rfl⟩)
    (AddSubgroup.mem_sup_right (homotopy_mem_scalarRelations h p hker))

end Koszul

/-- `HH_{p,q}(A; M)` vanishes for `p > 0` when the coefficients split the action, for any
graded-commutative scalars: this is the vanishing of `Tor` over the enveloping algebra at induced
modules. -/
theorem subsingleton_of_isActionSplitting {R : Type u} [Ring R] [Module R A]
    [IsScalarTower R A A] {σR : Type*} [SetLike σR R] [AddSubgroupClass σR R] {𝓡 : ℤ → σR}
    [GradedRing 𝓡] [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜] [DirectSum.Decomposition ℳ]
    [SMulCommClass A Aᵐᵒᵖ M] [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
    (h : IsActionSplitting 𝒜 ℳ σ)
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (hflat : IsFlatByEquations R A) (p : ℕ) (q : ℤ) :
    Subsingleton (GradedHochschildHomology 𝓡 𝒜 ℳ hR hA hM hflat (p + 1) q) :=
  subsingleton_of_forall_eq 0 fun x => by
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    exact (QuotientAddGroup.eq_zero_iff c).2 (AddSubgroup.mem_addSubgroupOf.2
      (koszulCycles_succ_le_koszulBoundaries h p q c.2))

end Generic

section Example

open DirectSum

variable {A : Type v} [Ring A] {σA : Type*} [SetLike σA A] [AddSubgroupClass σA A] {𝒜 : ℤ → σA}

/-- The bimodule `A ⊗ A` induced from the integers, `A` acting on the outer sides. -/
def Outer (A : Type v) [Ring A] : Type v := A ⊗[ℤ] A

/-- The additive group of the tensor square with its outer actions. -/
instance : AddCommGroup (Outer A) := inferInstanceAs (AddCommGroup (A ⊗[ℤ] A))

/-- The tensor `x ⊗ y` in `A ⊗ A`. -/
def outer : A →+ A →+ Outer A :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (x ⊗ₜ[ℤ] y : A ⊗[ℤ] A))
      fun y y' => tmul_add x y y')
    fun x x' => AddMonoidHom.ext fun y => add_tmul x x' y

omit [AddSubgroupClass σA A] in
/-- Additive maps out of `A ⊗ A` that agree on tensors are equal. -/
theorem outer_hom_ext {N : Type*} [AddCommMonoid N] {f g : Outer A →+ N}
    (h : ∀ x y, f (outer x y) = g (outer x y)) : f = g :=
  AddMonoidHom.ext fun z => TensorProduct.induction_on z ((map_zero f).trans (map_zero g).symm)
    h fun z w hz hw => (map_add f z w).trans ((congrArg₂ (· + ·) hz hw).trans (map_add g z w).symm)

/-- The left multiplication of the first factor. -/
def outerLeft : A →+* AddMonoid.End (Outer A) where
  toFun b := (LinearMap.rTensor A (LinearMap.mulLeft ℤ b)).toAddMonoidHom
  map_one' := outer_hom_ext fun x y => congrArg (· ⊗ₜ[ℤ] y) (one_mul x)
  map_mul' b c := outer_hom_ext fun x y => congrArg (· ⊗ₜ[ℤ] y) (mul_assoc b c x)
  map_zero' := outer_hom_ext fun x y =>
    (congrArg (· ⊗ₜ[ℤ] y) (zero_mul x)).trans (zero_tmul A y)
  map_add' b c := outer_hom_ext fun x y =>
    (congrArg (· ⊗ₜ[ℤ] y) (add_mul b c x)).trans (add_tmul _ _ y)

/-- The right multiplication of the last factor. -/
def outerRight : Aᵐᵒᵖ →+* AddMonoid.End (Outer A) where
  toFun b := (LinearMap.lTensor A (LinearMap.mulRight ℤ b.unop)).toAddMonoidHom
  map_one' := outer_hom_ext fun x y => congrArg (x ⊗ₜ[ℤ] ·) (mul_one y)
  map_mul' b c := outer_hom_ext fun x y => congrArg (x ⊗ₜ[ℤ] ·) (mul_assoc y c.unop b.unop).symm
  map_zero' := outer_hom_ext fun x y =>
    (congrArg (x ⊗ₜ[ℤ] ·) (mul_zero y)).trans (tmul_zero A x)
  map_add' b c := outer_hom_ext fun x y =>
    (congrArg (x ⊗ₜ[ℤ] ·) (mul_add y b.unop c.unop)).trans (tmul_add x _ _)

/-- The left action of the algebra on the left factor. -/
instance : Module A (Outer A) := Module.compHom _ (outerLeft (A := A))

/-- The right action of the algebra on the right factor. -/
instance : Module Aᵐᵒᵖ (Outer A) := Module.compHom _ (outerRight (A := A))

omit [AddSubgroupClass σA A] in
/-- `A` acts on `x ⊗ y` by `b (x ⊗ y) = b x ⊗ y`. -/
theorem smul_outer (b x y : A) : b • outer x y = outer (b * x) y := rfl

omit [AddSubgroupClass σA A] in
/-- `A` acts on `x ⊗ y` by `(x ⊗ y) c = x ⊗ y c`. -/
theorem op_smul_outer (c x y : A) : MulOpposite.op c • outer x y = outer x (y * c) := rfl

omit [AddSubgroupClass σA A] in
/-- Induction on `A ⊗ A`. -/
theorem outer_induction {motive : Outer A → Prop} (zero : motive 0)
    (tmul : ∀ x y, motive (outer x y)) (add : ∀ z w, motive z → motive w → motive (z + w))
    (z : Outer A) : motive z :=
  TensorProduct.induction_on z zero tmul add

/-- The two outer actions commute. -/
instance : SMulCommClass A Aᵐᵒᵖ (Outer A) where
  smul_comm b c z := by
    induction z using outer_induction with
    | zero => simp
    | tmul x y =>
      obtain ⟨c, rfl⟩ : ∃ c', MulOpposite.op c' = c := ⟨c.unop, rfl⟩
      simp only [smul_outer, op_smul_outer]
    | add z w hz hw => simp only [smul_add, hz, hw]

variable (𝒜) in
/-- The tensors of elements whose degrees add up to `q`. -/
def outerGrading (q : ℤ) : AddSubgroup (Outer A) :=
  AddSubgroup.closure {z | ∃ i j, i + j = q ∧ ∃ x ∈ 𝒜 i, ∃ y ∈ 𝒜 j, outer x y = z}

omit [AddSubgroupClass σA A] in
/-- A tensor of homogeneous elements is homogeneous. -/
theorem outer_mem {i j : ℤ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    outer x y ∈ outerGrading 𝒜 (i + j) :=
  AddSubgroup.subset_closure ⟨i, j, rfl, x, hx, y, hy, rfl⟩

/-- The left action adds degrees. -/
instance gradedSMul_outer [SetLike.GradedMul 𝒜] :
    SetLike.GradedSMul 𝒜 (outerGrading 𝒜) where
  smul_mem {i q b z} hb hz := by
    induction hz using AddSubgroup.closure_induction with
    | zero => rw [smul_zero]; exact zero_mem _
    | add z w _ _ hz hw => rw [smul_add]; exact add_mem hz hw
    | neg z _ hz => rw [smul_neg]; exact neg_mem hz
    | mem z hz =>
      obtain ⟨k, l, rfl, x, hx, y, hy, rfl⟩ := hz
      rw [smul_outer, show (i +ᵥ (k + l)) = i + k + l from (add_assoc i k l).symm]
      exact outer_mem (SetLike.GradedMul.mul_mem hb hx) hy

/-- The right action adds degrees. -/
instance gradedSMul_outer_op [SetLike.GradedMul 𝒜] :
    SetLike.GradedSMul (opGrading 𝒜) (outerGrading 𝒜) where
  smul_mem {i q b z} hb hz := by
    induction hz using AddSubgroup.closure_induction with
    | zero => rw [smul_zero]; exact zero_mem _
    | add z w _ _ hz hw => rw [smul_add]; exact add_mem hz hw
    | neg z _ hz => rw [smul_neg]; exact neg_mem hz
    | mem z hz =>
      obtain ⟨k, l, rfl, x, hx, y, hy, rfl⟩ := hz
      obtain ⟨c, rfl⟩ : ∃ c', MulOpposite.op c' = b := ⟨b.unop, rfl⟩
      rw [op_smul_outer, show (i +ᵥ (k + l)) = k + (l + i) from by rw [vadd_eq_add]; ring]
      exact outer_mem hx (SetLike.GradedMul.mul_mem hy hb)

/-- The components of `A ⊗ A`. -/
def outerDecompose [DirectSum.Decomposition 𝒜] :
    Outer A →+ ⨁ q, outerGrading 𝒜 q :=
  let L : (⨁ i, 𝒜 i) →+ (⨁ j, 𝒜 j) →+ ⨁ q, outerGrading 𝒜 q :=
    DirectSum.toAddMonoid fun i =>
      AddMonoidHom.mk' (fun x => DirectSum.toAddMonoid fun j =>
          AddMonoidHom.mk' (fun y => DirectSum.of (fun q => outerGrading 𝒜 q) (i + j)
              ⟨outer (x : A) (y : A), outer_mem x.2 y.2⟩)
            fun y y' => by
              rw [← map_add]
              exact congrArg _ (Subtype.ext (map_add (outer (x : A)) (y : A) (y' : A))))
        fun x x' => DirectSum.addHom_ext fun j y => by
          simp only [AddMonoidHom.add_apply, DirectSum.toAddMonoid_of, AddMonoidHom.mk'_apply]
          rw [← map_add]
          refine congrArg _ (Subtype.ext ?_)
          show outer ((x : A) + x') (y : A) = outer (x : A) y + outer (x' : A) y
          rw [map_add, AddMonoidHom.add_apply]
  let D : A →+ ⨁ i, 𝒜 i := (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom
  let B : A →+ A →+ ⨁ q, outerGrading 𝒜 q := (L.comp D).compl₂ D
  TensorProduct.liftAddHom B fun n x y => by rw [map_zsmul B n x, AddMonoidHom.zsmul_apply,
    map_zsmul (B x) n y]

/-- The component of a tensor of homogeneous elements. -/
theorem outerDecompose_outer [DirectSum.Decomposition 𝒜] {i j : ℤ} (x : 𝒜 i) (y : 𝒜 j) :
    outerDecompose (𝒜 := 𝒜) (outer (x : A) (y : A)) =
      DirectSum.of (fun q => outerGrading 𝒜 q) (i + j) ⟨outer (x : A) (y : A),
        outer_mem x.2 y.2⟩ := by
  unfold outerDecompose
  refine (TensorProduct.liftAddHom_tmul ..).trans ?_
  simp [DirectSum.decomposeAddEquiv_apply, DirectSum.decompose_coe]

/-- The grading of the tensor square by total degree is a decomposition. -/
instance decomposition_outer [DirectSum.Decomposition 𝒜] :
    DirectSum.Decomposition (outerGrading 𝒜) :=
  DirectSum.Decomposition.ofAddHom _ outerDecompose
    (AddMonoidHom.ext fun z => by
      induction z using outer_induction with
      | zero => simp
      | tmul x y =>
        induction x using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | @homogeneous i x =>
          induction y using DirectSum.Decomposition.inductionOn 𝒜 with
          | zero => simp
          | @homogeneous j y => simp [outerDecompose_outer]
          | add y y' hy hy' => simp only [map_add, hy, hy']
        | add x x' hx hx' => simp only [map_add, AddMonoidHom.add_apply, hx, hx']
      | add z w hz hw => simp only [map_add, hz, hw])
    (DirectSum.addHom_ext fun q ⟨z, hz⟩ => by
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨i, j, rfl, x, hx, y, hy, rfl⟩ := hz
        exact outerDecompose_outer ⟨x, hx⟩ ⟨y, hy⟩
      | zero =>
        rw [map_zero]
        exact (map_zero (DirectSum.of (fun q => outerGrading 𝒜 q) q)).symm
      | add z w hz' hw' hz hw =>
        rw [map_add, hz, hw, ← map_add]
        rfl
      | neg z hz' hz =>
        rw [map_neg, hz, ← map_neg]
        rfl)

/-- The splitting `x ⊗ y ↦ (x ⊗ 1) ⊗ y` of the action on `A ⊗ A`. -/
def outerSplitting : chains ℤ A (Outer A) 0 →ₗ[ℤ] chains ℤ A (Outer A) 1 :=
  let B : A →+ A →+ chains ℤ A (Outer A) 1 :=
    AddMonoidHom.mk' (fun x => (tmul ℤ A (Outer A) 0 (outer x 1)).toAddMonoidHom) fun x x' => by
      refine AddMonoidHom.ext fun y => ?_
      show tmul ℤ A (Outer A) 0 (outer (x + x') 1) y = _
      rw [map_add, AddMonoidHom.add_apply]
      exact (LinearMap.congr_fun ((tmul ℤ A (Outer A) 0).map_add (outer x 1) (outer x' 1)) y)
  let F : Outer A →+ chains ℤ A (Outer A) 1 :=
    TensorProduct.liftAddHom B fun n x y => by rw [map_zsmul B n x, AddMonoidHom.zsmul_apply,
      map_zsmul (B x) n y]
  { toFun := fun z => F z
    map_add' := fun z w => map_add F z w
    map_smul' := fun n z => by
      simp only [RingHom.id_apply]
      rw [chains_zsmul 0 n z, chains_zsmul 1 n]
      exact map_zsmul F n z }

/-- The splitting of a tensor. -/
theorem outerSplitting_outer (x y : A) :
    outerSplitting (outer x y) = tmul ℤ A (Outer A) 0 (outer x 1) y :=
  rfl

omit [AddSubgroupClass σA A] in
/-- `x ⊗ y ↦ (x ⊗ 1) ⊗ y` splits the action on `A ⊗ A`. -/
theorem isActionSplitting_outer [SetLike.GradedOne 𝒜] :
    IsActionSplitting 𝒜 (outerGrading 𝒜) (outerSplitting (A := A)) where
  rightMul_eq m := by
    induction m using outer_induction with
    | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
    | tmul x y =>
      rw [outerSplitting_outer, rightMul_zero_tmul, op_smul_outer, one_mul]
    | add z w hz hw => exact (congrArg _ (map_add _ z w)).trans ((map_add _ _ _).trans
        (congrArg₂ (· + ·) hz hw))
  right_eq m a := by
    let F : Outer A →+ chains ℤ A (Outer A) 1 :=
      AddMonoidHom.mk'
        (fun m => rightMul ℤ A (Outer A) 1 (tmul ℤ A (Outer A) 1 (outerSplitting m) a))
        fun m m' => (congrArg (fun w => rightMul ℤ A (Outer A) 1 (tmul ℤ A (Outer A) 1 w a))
          (map_add (outerSplitting (A := A)) m m')).trans ((congrArg (rightMul ℤ A (Outer A) 1)
            (LinearMap.congr_fun (map_add (tmul ℤ A (Outer A) 1) _ _) a)).trans
              (map_add (rightMul ℤ A (Outer A) 1) _ _))
    let G : Outer A →+ chains ℤ A (Outer A) 1 :=
      AddMonoidHom.mk'
        (fun m => outerSplitting (rightMul ℤ A (Outer A) 0 (tmul ℤ A (Outer A) 0 m a)))
        fun m m' => (congrArg (fun w => outerSplitting (rightMul ℤ A (Outer A) 0 w))
          (LinearMap.congr_fun (map_add (tmul ℤ A (Outer A) 0) m m') a)).trans
            ((congrArg outerSplitting (map_add (rightMul ℤ A (Outer A) 0) _ _)).trans
              (map_add (outerSplitting (A := A)) _ _))
    exact DFunLike.congr_fun (outer_hom_ext (f := F) (g := G) fun x y => rfl) m
  left_eq b m := by
    let F : Outer A →+ chains ℤ A (Outer A) 1 :=
      (outerSplitting.comp (leftAction ℤ A (Outer A) 0 b)).toAddMonoidHom
    let G : Outer A →+ chains ℤ A (Outer A) 1 :=
      ((leftAction ℤ A (Outer A) 1 b).comp outerSplitting).toAddMonoidHom
    exact DFunLike.congr_fun (outer_hom_ext (f := F) (g := G) fun x y => rfl) m
  mem_degree q m hm := by
    change m ∈ outerGrading 𝒜 q at hm
    induction hm using AddSubgroup.closure_induction with
    | zero => exact (map_zero (outerSplitting (A := A))).symm ▸ zero_mem _
    | add z w _ _ hz hw => exact (map_add (outerSplitting (A := A)) z w).symm ▸ add_mem hz hw
    | neg z _ hz => exact (map_neg (outerSplitting (A := A)) z).symm ▸ neg_mem hz
    | mem z hz =>
      obtain ⟨i, j, rfl, x, hx, y, hy, rfl⟩ := hz
      rw [outerSplitting_outer]
      have h1 : outer x (1 : A) ∈ outerGrading 𝒜 i := by
        have h := outer_mem hx (SetLike.GradedOne.one_mem (A := 𝒜))
        rwa [add_zero] at h
      exact tmul_mem_degree (ℳ := outerGrading 𝒜) h1 hy

/-- With coefficients in `A ⊗ A`, the standard complex of a graded ring over the integers, odd
degrees allowed, has no homology in positive degrees, as `Tor` at a free module requires. -/
theorem subsingleton_outer {σR : Type*} [SetLike σR ℤ] [AddSubgroupClass σR ℤ] (𝓡 : ℤ → σR)
    [GradedRing 𝓡] [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜]
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : ℤ⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃m : Outer A⦄, r ∈ 𝓡 i → m ∈ outerGrading 𝒜 j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (hflat : IsFlatByEquations ℤ A) (p : ℕ) (q : ℤ) :
    Subsingleton (GradedHochschildHomology 𝓡 𝒜 (outerGrading 𝒜) hR hA hM hflat (p + 1) q) :=
  subsingleton_of_isActionSplitting isActionSplitting_outer hR hA hM hflat p q

end Example

end FoundationalLemmas.HochschildInduced
