import Canon.Lemmas.FoundationalLemmas.HochschildKoszul

/-!
# The standard complex over the integers and over a commutative ring of scalars

For a commutative ring `R` of scalars the tensors over `ℤ` modulo the scalar relations are the
tensors over `R`.  When the algebra has nothing of odd degree, the boundary with the Koszul
sign then becomes the boundary without signs, so that the Hochschild homology of a graded
algebra is the homology of the complex of tensors over `R`.
-/

universe u v

open Algebra Algebra.GradedHochschildHomology

noncomputable section

namespace FoundationalLemmas.HochschildBaseChange

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M]

variable (R) in
/-- The canonical map from the tensors over `ℤ` to the tensors over `R`. -/
def toBase : (p : ℕ) → chains ℤ A M p →+ chains R A M p
  | 0 => AddMonoidHom.id M
  | p + 1 => show TensorProduct ℤ (chains ℤ A M p) A →+ chains R A M (p + 1) from
      TensorProduct.liftAddHom
        (AddMonoidHom.mk' (fun x => (tmul R A M p (toBase p x)).toAddMonoidHom) fun x y => by
          ext a
          simp) fun n x a => by
        simp only [AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe,
          HochschildKoszul.chains_zsmul, map_zsmul]
        rfl

/-- The canonical map on a tensor. -/
theorem toBase_tmul (p : ℕ) (x : chains ℤ A M p) (a : A) :
    toBase R (p + 1) (tmul ℤ A M p x a) = tmul R A M p (toBase R p x) a :=
  rfl

/-- The canonical map is onto. -/
theorem toBase_surjective (p : ℕ) : Function.Surjective (toBase R (A := A) (M := M) p) := by
  induction p with
  | zero => exact fun m => ⟨m, rfl⟩
  | succ p ih =>
    intro z
    induction z using chains_induction with
    | zero => exact ⟨0, map_zero _⟩
    | tmul x a =>
      obtain ⟨y, rfl⟩ := ih x
      exact ⟨tmul ℤ A M p y a, rfl⟩
    | add z w hz hw =>
      obtain ⟨z', rfl⟩ := hz
      obtain ⟨w', rfl⟩ := hw
      exact ⟨z' + w', map_add _ _ _⟩

section LeftFace

variable [Module A M] [IsScalarTower R A M]

/-- The canonical map commutes with the left action. -/
theorem toBase_leftAction (p : ℕ) (b : A) (x : chains ℤ A M p) :
    toBase R p (leftAction ℤ A M p b x) = leftAction R A M p b (toBase R p x) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    induction x using chains_induction with
    | zero => simp
    | tmul x a => rw [leftAction_succ_tmul, toBase_tmul, toBase_tmul, leftAction_succ_tmul, ih]
    | add z w hz hw => simp only [map_add, hz, hw]

/-- The canonical map commutes with the last face. -/
theorem toBase_lastFace (p : ℕ) (y : chains ℤ A M (p + 1)) :
    toBase R p (lastFace ℤ A M p y) = lastFace R A M p (toBase R (p + 1) y) := by
  induction y using chains_induction with
  | zero => simp
  | tmul x a => rw [lastFace_tmul, toBase_tmul, lastFace_tmul, toBase_leftAction]
  | add z w hz hw => simp only [map_add, hz, hw]

end LeftFace

section RightFace

variable [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The canonical map commutes with the product of the last two factors. -/
theorem toBase_rightMul (p : ℕ) (y : chains ℤ A M (p + 1)) :
    toBase R p (rightMul ℤ A M p y) = rightMul R A M p (toBase R (p + 1) y) := by
  induction y using chains_induction with
  | zero => simp
  | tmul x a =>
    cases p with
    | zero => rfl
    | succ p =>
      induction x using chains_induction with
      | zero => simp
      | tmul x b =>
        rw [rightMul_succ_tmul, toBase_tmul, toBase_tmul, toBase_tmul, rightMul_succ_tmul]
      | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The canonical map commutes with the faces other than the last. -/
theorem toBase_innerBoundary (p : ℕ) (y : chains ℤ A M (p + 1)) :
    toBase R p (innerBoundary ℤ A M p y) = innerBoundary R A M p (toBase R (p + 1) y) := by
  induction p with
  | zero => exact toBase_rightMul 0 y
  | succ p ih =>
    induction y using chains_induction with
    | zero => simp
    | tmul y a =>
      rw [innerBoundary_succ_tmul, toBase_tmul, innerBoundary_succ_tmul, map_add,
        HochschildKoszul.chains_zsmul, map_zsmul, toBase_tmul, ih, toBase_rightMul, toBase_tmul,
        ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
    | add z w hz hw => simp only [map_add, hz, hw]

end RightFace

section Right

variable [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

/-- Multiplying the last factor by a scalar multiplies the tensor by it. -/
theorem rightMul_tmul_scalar (p : ℕ) (y : chains R A M p) (r : R) :
    rightMul R A M p (tmul R A M p y (r • (1 : A))) = r • y := by
  cases p with
  | zero =>
    revert y
    intro (m : M)
    show MulOpposite.op (r • (1 : A)) • m = r • m
    rw [MulOpposite.op_smul, MulOpposite.op_one, smul_assoc, one_smul]
  | succ p =>
    induction y using chains_induction with
    | zero => simp
    | tmul x a => rw [rightMul_succ_tmul, mul_smul_comm, mul_one, map_smul]
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw, smul_add]

variable {σR σA σM : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A]
  [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M]
  (𝓡 : ℤ → σR) [DirectSum.Decomposition 𝓡] (𝒜 : ℤ → σA) [DirectSum.Decomposition 𝒜]
  (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ]

omit [Module R M] [IsScalarTower R Aᵐᵒᵖ M] in
/-- The scalar relations hold for all elements, homogeneous or not. -/
theorem sub_mem_scalarRelations (p : ℕ) (x : chains ℤ A M p) (r : R) (a : A) :
    tmul ℤ A M p (rightMul ℤ A M p (tmul ℤ A M p x (r • (1 : A)))) a - tmul ℤ A M p x (r • a) ∈
      scalarRelations 𝒜 ℳ 𝓡 (p + 1) := by
  induction r using DirectSum.Decomposition.inductionOn 𝓡 with
  | zero => simp
  | add r s hr hs =>
    simp only [add_smul, map_add, LinearMap.add_apply, add_sub_add_comm]
    exact add_mem hr hs
  | @homogeneous j r =>
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add a b ha hb =>
      simp only [smul_add, map_add, add_sub_add_comm]
      exact add_mem ha hb
    | @homogeneous k a =>
      induction x using HochschildKoszul.degree_induction (𝒜 := 𝒜) (ℳ := ℳ) with
      | hom i x hx =>
        exact AddSubgroup.subset_closure (Or.inr ⟨i, j, k, x, hx, r, r.2, a, a.2, rfl⟩)
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, add_sub_add_comm]
        exact add_mem hx hy

omit [AddSubgroupClass σR R] [AddSubgroupClass σA A] [DirectSum.Decomposition 𝓡]
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℳ] in
/-- The scalar relations vanish over `R`. -/
theorem scalarRelations_le_ker (p : ℕ) :
    scalarRelations 𝒜 ℳ 𝓡 p ≤ (toBase R p).ker := by
  induction p with
  | zero => exact bot_le
  | succ p ih =>
    refine (AddSubgroup.closure_le _).2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨y, hy, a, rfl⟩
      change toBase R (p + 1) (tmul ℤ A M p y a) = 0
      rw [toBase_tmul, show toBase R p y = 0 from ih hy, map_zero, LinearMap.zero_apply]
    · rintro _ ⟨i, j, k, x, -, r, -, a, -, rfl⟩
      change toBase R (p + 1) (_ - _) = 0
      rw [map_sub, toBase_tmul, toBase_tmul, toBase_rightMul, toBase_tmul, rightMul_tmul_scalar,
        map_smul, LinearMap.smul_apply, map_smul, sub_self]

/-- The scalar relations are exactly the kernel of the canonical map: the tensors over `ℤ`
modulo them are the tensors over `R`. -/
theorem scalarRelations_eq_ker (p : ℕ) :
    scalarRelations 𝒜 ℳ 𝓡 p = (toBase R p).ker := by
  induction p with
  | zero => ext m; exact AddSubgroup.mem_bot
  | succ p ih =>
    refine le_antisymm (scalarRelations_le_ker 𝓡 𝒜 ℳ (p + 1)) ?_
    let q := QuotientAddGroup.mk' (scalarRelations 𝒜 ℳ 𝓡 (p + 1))
    let g : chains ℤ A M p →+ A →+ chains ℤ A M (p + 1) ⧸ scalarRelations 𝒜 ℳ 𝓡 (p + 1) :=
      AddMonoidHom.mk' (fun x => q.comp (tmul ℤ A M p x).toAddMonoidHom) fun x y => by
        ext a
        simp
    have hg : (toBase R p).ker ≤ g.ker := fun x hx => by
      rw [← ih] at hx
      ext a
      exact (QuotientAddGroup.eq_zero_iff _).2
        (AddSubgroup.subset_closure (Or.inl ⟨x, hx, a, rfl⟩))
    let f := (toBase R p).liftOfSurjective (toBase_surjective p) ⟨g, hg⟩
    have hf : ∀ x, f (toBase R p x) = g x := fun x =>
      AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨g, hg⟩ x
    have hbal : ∀ (r : R) (y : chains R A M p) (a : A), f (r • y) a = f y (r • a) := fun r y a => by
      obtain ⟨x, rfl⟩ := toBase_surjective p y
      have hr : r • toBase R p x =
          toBase R p (rightMul ℤ A M p (tmul ℤ A M p x (r • (1 : A)))) := by
        rw [toBase_rightMul, toBase_tmul, rightMul_tmul_scalar]
      rw [hr, hf, hf]
      exact (QuotientAddGroup.eq_iff_sub_mem.2 (sub_mem_scalarRelations 𝓡 𝒜 ℳ p x r a))
    let lift : chains R A M (p + 1) →+ chains ℤ A M (p + 1) ⧸ scalarRelations 𝒜 ℳ 𝓡 (p + 1) :=
      (TensorProduct.liftAddHom f hbal : TensorProduct R (chains R A M p) A →+ _)
    have hlift : ∀ z, lift (toBase R (p + 1) z) = q z := fun z => by
      induction z using chains_induction with
      | zero => simp
      | tmul x a => exact congrArg (fun F : A →+ _ => F a) (hf x)
      | add z w hz hw => simp only [map_add, hz, hw]
    intro z hz
    have h := hlift z
    rw [show toBase R (p + 1) z = 0 from hz, map_zero] at h
    exact (QuotientAddGroup.eq_zero_iff z).1 h.symm

end Right

section Degree

variable {σA σM : Type*} [SetLike σA A] [SetLike σM M] [AddSubgroupClass σM M]
  (𝒜 : ℤ → σA) (ℳ : ℤ → σM)

/-- The canonical map sends the chains of an internal degree onto those over `R`. -/
theorem map_degree (p : ℕ) (q : ℤ) :
    (degree ℤ 𝒜 ℳ p q).map (toBase R p) = degree R 𝒜 ℳ p q := by
  induction p generalizing q with
  | zero => exact AddSubgroup.map_id _
  | succ p ih =>
    refine (AddMonoidHom.map_closure _ _).trans (congrArg AddSubgroup.closure ?_)
    ext z
    constructor
    · rintro ⟨_, ⟨i, j, hij, x, hx, a, ha, rfl⟩, rfl⟩
      exact ⟨i, j, hij, toBase R p x, ih i ▸ ⟨x, hx, rfl⟩, a, ha, (toBase_tmul p x a).symm⟩
    · rintro ⟨i, j, hij, y, hy, a, ha, rfl⟩
      rw [← ih i] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨_, ⟨i, j, hij, x, hx, a, ha, rfl⟩, toBase_tmul p x a⟩

end Degree

section Even

variable [Module A M] [Module Aᵐᵒᵖ M] {σA σM : Type*} [SetLike σA A] [AddSubgroupClass σA A]
  [SetLike σM M] [AddSubgroupClass σM M] {𝒜 : ℤ → σA} [DirectSum.Decomposition 𝒜]
  {ℳ : ℤ → σM} [DirectSum.Decomposition ℳ] (hev : ∀ i, Odd i → ∀ a ∈ 𝒜 i, a = 0)

include hev in
omit [Module A M] [Module Aᵐᵒᵖ M] [Algebra R A] [Module R M] in
/-- Without odd degrees in the algebra the Koszul twist is the identity. -/
theorem koszulTwist_eq_id (p : ℕ) (y : chains ℤ A M (p + 1)) : koszulTwist 𝒜 ℳ p y = y := by
  have he : ∀ a : A, evenPart 𝒜 a = a := fun a => by
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb]
    | @homogeneous i a =>
      rw [HochschildKoszul.evenPart_of_mem 𝒜 a.2]
      split
      · rfl
      · next h => exact (hev i (Int.not_even_iff_odd.1 h) a a.2).symm
  induction y using chains_induction with
  | zero => simp
  | tmul x a =>
    show tmul ℤ A M p x (evenPart 𝒜 a) +
      tmul ℤ A M p (parity 𝒜 ℳ p x) (a - evenPart 𝒜 a) = _
    rw [he, sub_self, map_zero, add_zero]
  | add z w hz hw => rw [map_add, hz, hw]

variable [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

include hev in
/-- Without odd degrees in the algebra the boundary with the Koszul sign becomes the boundary of
the complex over `R`. -/
theorem toBase_koszulBoundary (p : ℕ) (y : chains ℤ A M (p + 1)) :
    toBase R p (koszulBoundary 𝒜 ℳ p y) = boundary R A M p (toBase R (p + 1) y) := by
  show toBase R p (innerBoundary ℤ A M p y +
    (-1 : ℤ) ^ (p + 1) • lastFace ℤ A M p (koszulTwist 𝒜 ℳ p y)) = _
  rw [koszulTwist_eq_id hev, map_add, map_zsmul, toBase_innerBoundary, toBase_lastFace,
    ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

variable {σR : Type*} [SetLike σR R] [AddSubgroupClass σR R] {𝓡 : ℤ → σR}
  [DirectSum.Decomposition 𝓡]

include hev in
/-- The cycles over `R` are the images of the cycles with scalar relations. -/
theorem map_koszulCycles (p : ℕ) (q : ℤ) :
    (koszulCycles 𝒜 ℳ 𝓡 p q).map (toBase R p) = cycles R 𝒜 ℳ p q := by
  cases p with
  | zero => exact map_degree 𝒜 ℳ 0 q
  | succ p =>
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      refine ⟨map_degree (R := R) 𝒜 ℳ (p + 1) q ▸ ⟨y, hy, rfl⟩, ?_⟩
      change boundary R A M p (toBase R (p + 1) y) = 0
      rw [← toBase_koszulBoundary (ℳ := ℳ) hev]
      exact scalarRelations_le_ker 𝓡 𝒜 ℳ p hy'
    · rintro ⟨hz, hz'⟩
      rw [← map_degree (R := R) 𝒜 ℳ (p + 1) q] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      change koszulBoundary 𝒜 ℳ p y ∈ scalarRelations 𝒜 ℳ 𝓡 p
      rw [scalarRelations_eq_ker 𝓡 𝒜 ℳ p, AddMonoidHom.mem_ker, toBase_koszulBoundary hev]
      exact hz'

include hev in
/-- The boundaries with scalar relations are the inverse image of the boundaries over `R`. -/
theorem koszulBoundaries_eq_comap (p : ℕ) (q : ℤ) :
    koszulBoundaries 𝒜 ℳ 𝓡 p q = (boundaries R 𝒜 ℳ p q).comap (toBase R p) := by
  rw [koszulBoundaries, scalarRelations_eq_ker 𝓡 𝒜 ℳ p, ← AddSubgroup.comap_map_eq,
    boundaries, ← map_degree (R := R) 𝒜 ℳ (p + 1) q, AddSubgroup.map_map, AddSubgroup.map_map]
  congr 2
  exact AddMonoidHom.ext (toBase_koszulBoundary hev p)

include hev in
/-- The canonical map on cycles. -/
def cyclesMap (p : ℕ) (q : ℤ) : koszulCycles 𝒜 ℳ 𝓡 p q →+ cycles R 𝒜 ℳ p q :=
  ((toBase R p).comp (koszulCycles 𝒜 ℳ 𝓡 p q).subtype).codRestrict _ fun y =>
    (map_koszulCycles (R := R) (𝓡 := 𝓡) (ℳ := ℳ) hev p q).le ⟨y, y.2, rfl⟩

include hev in
/-- The class over `R` of a cycle with scalar relations. -/
def toHomologyOverBase (p : ℕ) (q : ℤ) : koszulCycles 𝒜 ℳ 𝓡 p q →+
    cycles R 𝒜 ℳ p q ⧸ (boundaries R 𝒜 ℳ p q).addSubgroupOf (cycles R 𝒜 ℳ p q) :=
  (QuotientAddGroup.mk' _).comp (cyclesMap hev p q)

include hev in
/-- Every class over `R` comes from a cycle with scalar relations. -/
theorem toHomologyOverBase_surjective (p : ℕ) (q : ℤ) :
    Function.Surjective (toHomologyOverBase (R := R) (𝓡 := 𝓡) (ℳ := ℳ) hev p q) := by
  refine (QuotientAddGroup.mk'_surjective _).comp fun z => ?_
  obtain ⟨y, hy, hyz⟩ := (map_koszulCycles (R := R) (𝓡 := 𝓡) (ℳ := ℳ) hev p q).ge z.2
  exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩

include hev in
/-- A cycle gives the zero class over `R` exactly when it is a boundary with scalar relations. -/
theorem ker_toHomologyOverBase (p : ℕ) (q : ℤ) :
    (toHomologyOverBase (R := R) (𝓡 := 𝓡) (ℳ := ℳ) hev p q).ker =
      (koszulBoundaries 𝒜 ℳ 𝓡 p q).addSubgroupOf (koszulCycles 𝒜 ℳ 𝓡 p q) := by
  ext y
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, koszulBoundaries_eq_comap hev,
    AddSubgroup.mem_comap]
  exact (QuotientAddGroup.eq_zero_iff _).trans AddSubgroup.mem_addSubgroupOf

end Even

section Comparison

variable [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  {σR σA σM : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A]
  [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M]
  (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜]
  [Module.Flat R A] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ] [SMulCommClass A Aᵐᵒᵖ M]
  [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
  [hev : Fact (∀ i, Odd i → (∀ r ∈ 𝓡 i, r = 0) ∧ ∀ a ∈ 𝒜 i, a = 0)]
  (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
  (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
    a * (r • 1) = Int.negOnePow (i * j) • (r • a))
  (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
    (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
  (hflat : IsFlatByEquations R A)

/-- When nothing has odd degree, the Hochschild homology is that of the complex of tensors over
`R` without signs. -/
def evenEquiv (p : ℕ) (q : ℤ) :
    GradedHochschildHomology 𝓡 𝒜 ℳ hR hA hM hflat p q ≃+
      cycles R 𝒜 ℳ p q ⧸ (boundaries R 𝒜 ℳ p q).addSubgroupOf (cycles R 𝒜 ℳ p q) :=
  (QuotientAddGroup.quotientAddEquivOfEq
      (ker_toHomologyOverBase (R := R) (fun i hi => (hev.out i hi).2) p q).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (toHomologyOverBase_surjective (R := R) (fun i hi => (hev.out i hi).2) p q))

/-- The comparison sends the class of a cycle to the class of its image over `R`. -/
theorem evenEquiv_classOf (p : ℕ) (q : ℤ) (y : koszulCycles 𝒜 ℳ 𝓡 p q) :
    evenEquiv 𝓡 𝒜 ℳ hR hA hM hflat p q (classOf 𝓡 𝒜 ℳ hR hA hM hflat p q y) =
      mk 𝓡 𝒜 ℳ p q (cyclesMap (fun i hi => (hev.out i hi).2) p q y) :=
  rfl

end Comparison

end FoundationalLemmas.HochschildBaseChange
