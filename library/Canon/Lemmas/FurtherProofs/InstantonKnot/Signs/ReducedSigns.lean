/-
Signs of operators which reduce to operators on a smaller space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderedCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Reduced
import Canon.Lemmas.FurtherProofs.PropertyP.Held.RelativeSign

/-!
# Signs of reduced operators

If an operator `T` reduces to an operator `A` on a smaller space, then unknowns and equations which
make `A` invertible also make `T` invertible, and the relative signs of two such operators agree up
to a factor which does not depend on the unknowns and equations.  For, up to triangular factors, the
sum of the lifted operator and the identity is the sum of the coupled operator and the operator on
the smaller space.

## Main results

* `FurtherProofs.InstantonKnot.exists_reducesTo`: the reduced operator exists.
* `FurtherProofs.InstantonKnot.ReducesTo.isInvertible_lifted_iff`: lifted operators.
* `FurtherProofs.InstantonKnot.ReducesTo.sub_mem`: differences of reduced operators.
* `FurtherProofs.InstantonKnot.ReducesTo.relSign_lifted`: their relative signs.
* `FurtherProofs.InstantonKnot.ReducesTo.sign_lifted`: **the signs** of operators near the reduced
  ones, with different numbers of unknowns and equations.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E' F' U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {κ : F' →L[ℝ] F} {π : E →L[ℝ] E'} {T T' : E →L[ℝ] F} {A A' : E' →L[ℝ] F'}

section Shear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The operator `1 + j N q`, where `q j = 0`. -/
private def shear (j : F →L[ℝ] V) (q : V →L[ℝ] E) (N : E →L[ℝ] F) : V →L[ℝ] V :=
  .id ℝ V + j ∘L N ∘L q

private theorem shear_apply (j : F →L[ℝ] V) (q : V →L[ℝ] E) (N : E →L[ℝ] F) (x : V) :
    shear j q N x = x + j (N (q x)) := rfl

variable {j : F →L[ℝ] V} {q : V →L[ℝ] E} {N N' : E →L[ℝ] F}

private theorem shear_comp_shear (h : ∀ y, q (j y) = 0) :
    shear j q N ∘L shear j q N' = shear j q (N + N') := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, shear_apply, map_add, h, map_zero, add_apply]
  abel

private theorem isInvertible_shear (h : ∀ y, q (j y) = 0) (N : E →L[ℝ] F) :
    (shear j q N).IsInvertible := by
  have h0 : shear j q 0 = .id ℝ V := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [shear_apply]
  refine .of_inverse (g := shear j q (-N)) ?_ ?_
  · rw [shear_comp_shear h, add_neg_cancel, h0]
  · rw [shear_comp_shear h, neg_add_cancel, h0]

private theorem shear_sub_mem (h : N' - N ∈ approximable E F) :
    shear j q N' - shear j q N ∈ approximable V V := by
  convert comp_mem_approximable j (mem_approximable_comp h q) using 1
  refine ContinuousLinearMap.ext fun x => ?_
  simp [shear_apply]

private theorem relSign_shear (h0 : ∀ y, q (j y) = 0) (h : N' - N ∈ approximable E F) :
    relSign (shear j q N) (shear j q N') = 1 := by
  have h1 : shear j q N' = shear j q N ∘L shear j q (N' - N) := by
    rw [shear_comp_shear h0, add_sub_cancel]
  have h2 : q ∘L j ∘L (N' - N) = 0 := ContinuousLinearMap.ext fun x => h0 _
  have h3 := signOneAdd_comp_comm (L := q) (comp_mem_approximable j h)
    (isInvertible_shear h0 (N' - N)) (by rw [h2, add_zero]; exact isInvertible_id E)
  rw [h2, signOneAdd_zero] at h3
  have h4 := relSign_comp_left (isInvertible_shear h0 N) (.id ℝ V) (shear j q (N' - N))
  rw [ContinuousLinearMap.comp_id, ← h1] at h4
  rw [h4, relSign, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_comp, shear,
    add_sub_cancel_left]
  exact h3

end Shear

/-- The relative sign of composites. -/
private theorem relSign_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {B B' : X →L[ℝ] E}
    (hT : T.IsInvertible) (hT' : T'.IsInvertible) (h : T' - T ∈ approximable E F)
    (hB : B.IsInvertible) (hB' : B'.IsInvertible) (h' : B' - B ∈ approximable X E) :
    relSign (T ∘L B) (T' ∘L B') = relSign T T' * relSign B B' := by
  have h1 : T' ∘L B - T ∘L B ∈ approximable X F := by
    rw [← ContinuousLinearMap.sub_comp]
    exact mem_approximable_comp h B
  have h2 : T' ∘L B' - T' ∘L B ∈ approximable X F := by
    rw [← ContinuousLinearMap.comp_sub]
    exact comp_mem_approximable T' h'
  rw [← relSign_mul_relSign (hT.comp hB) (hT'.comp hB) (hT'.comp hB') h1 h2,
    relSign_comp_right hT hT' h hB, relSign_comp_left hT']

/-- Inverses of comparable operators are comparable. -/
private theorem inverse_sub_mem (hT : T.IsInvertible) (hT' : T'.IsInvertible)
    (h : T' - T ∈ approximable E F) : T'.inverse - T.inverse ∈ approximable F E := by
  have h1 : T'.inverse - T.inverse = -(T'.inverse ∘L (T' - T) ∘L T.inverse) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [hT, hT']
  rw [h1]
  exact neg_mem (comp_mem_approximable _ (mem_approximable_comp h _))

/-- The reduced operator in terms of the coupled one. -/
theorem ReducesTo.eq_neg_comp (h : ReducesTo κ π T A) :
    A = -(.snd ℝ E F' ∘L (coupled κ π T).inverse ∘L .inr ℝ F E') := by
  refine ContinuousLinearMap.ext fun η => ?_
  have h1 := h.isInvertible.self_apply_inverse (0, η)
  rw [coupled_apply] at h1
  have h2 := h.apply_eq (congrArg Prod.fst h1)
  rwa [show π _ = η from congrArg Prod.snd h1] at h2

/-- **The reduced operator** exists, with a formula in terms of an approximate one. -/
theorem exists_reducesTo (h : (coupled κ π T).IsInvertible) {N : E' →L[ℝ] E}
    (hN : π ∘L N = .id ℝ E') (D : E' →L[ℝ] F') : ∃ A, ReducesTo κ π T A ∧
      ∀ η, A η = D η + ((coupled κ π T).inverse (T (N η) - κ (D η), 0)).2 := by
  refine ⟨-(.snd ℝ E F' ∘L (coupled κ π T).inverse ∘L .inr ℝ F E'), ⟨h, fun {x s} hx => ?_⟩,
    fun η => ?_⟩
  · have h1 : coupled κ π T (x, s) = (0, π x) := Prod.ext hx rfl
    change -((coupled κ π T).inverse (0, π x)).2 = -s
    rw [← h1, h.inverse_apply_self]
  · have h1 : coupled κ π T (N η, -D η) = (T (N η) - κ (D η), 0) + (0, η) :=
      Prod.ext (by simp [sub_eq_add_neg]) (by simpa using DFunLike.congr_fun hN η)
    have h2 := congrArg (fun z => ((coupled κ π T).inverse z).2) h1
    simp only [h.inverse_apply_self, map_add, Prod.snd_add] at h2
    change -((coupled κ π T).inverse (0, η)).2 = _
    rw [neg_eq_iff_eq_neg, neg_add, h2]
    abel

variable (κ π) in
/-- Coupled operators are comparable. -/
theorem coupled_sub_mem (hT : T' - T ∈ approximable E F) :
    coupled κ π T' - coupled κ π T ∈ approximable (E × F') (F × E') := by
  convert comp_mem_approximable (.inl ℝ F E') (mem_approximable_comp hT (.fst ℝ E F')) using 1
  refine ContinuousLinearMap.ext fun x => ?_
  simp

/-- The difference of two reduced operators is a limit of operators of finite rank. -/
theorem ReducesTo.sub_mem (h : ReducesTo κ π T A) (h' : ReducesTo κ π T' A')
    (hT : T' - T ∈ approximable E F) : A' - A ∈ approximable E' F' := by
  have h1 := inverse_sub_mem h.isInvertible h'.isInvertible (coupled_sub_mem κ π hT)
  rw [h.eq_neg_comp, h'.eq_neg_comp]
  convert neg_mem (comp_mem_approximable (.snd ℝ E F') (mem_approximable_comp h1 (.inr ℝ F E')))
    using 1
  refine ContinuousLinearMap.ext fun x => ?_
  simp
  abel

variable {S S' : E' × U →L[ℝ] F' × W}

/-- The unknowns of the coupled and of the small operator in another order. -/
private def swapUnknowns (E F' E' U : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup U] [NormedSpace ℝ U] :
    ((E × F') × E' × U) ≃L[ℝ] (E × U) × F' × E' :=
  { toFun := fun z => ((z.1.1, z.2.2), (z.1.2, z.2.1))
    invFun := fun z => ((z.1.1, z.2.1), (z.2.2, z.1.2))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- The equations of the coupled and of the small operator in another order, two of them with the
opposite sign. -/
private def swapEquations (F E' F' W : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((F × E') × F' × W) ≃L[ℝ] (F × W) × F' × E' :=
  { toFun := fun z => ((z.1.1, z.2.2), (-z.2.1, -z.1.2))
    invFun := fun z => ((z.1.1, -z.2.2), (-z.2.1, z.1.2))
    map_add' := fun _ _ => by simp; constructor <;> abel
    map_smul' := fun _ _ => by simp
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- Two comparable invertible operators of relative sign one. -/
private structure IsEven (T T' : E →L[ℝ] F) : Prop where
  left : T.IsInvertible
  right : T'.IsInvertible
  sub_mem : T' - T ∈ approximable E F
  relSign_eq : relSign T T' = 1

private theorem IsEven.of_equiv (e : E ≃L[ℝ] F) : IsEven (e : E →L[ℝ] F) e :=
  ⟨⟨e, rfl⟩, ⟨e, rfl⟩, by rw [sub_self]; exact zero_mem _, relSign_self _⟩

private theorem IsEven.shear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {j : F →L[ℝ] V}
    {q : V →L[ℝ] E} (h0 : ∀ y, q (j y) = 0) (h : T' - T ∈ approximable E F) :
    IsEven (shear j q T) (shear j q T') :=
  ⟨isInvertible_shear h0 T, isInvertible_shear h0 T', shear_sub_mem h, relSign_shear h0 h⟩

section Comp

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {B B' : X →L[ℝ] E} {C C' : F →L[ℝ] Y}

private theorem comp_sub_comp_mem (h : T' - T ∈ approximable E F) (h' : B' - B ∈ approximable X E) :
    T' ∘L B' - T ∘L B ∈ approximable X F := by
  convert add_mem (mem_approximable_comp h B) (comp_mem_approximable T' h') using 1
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  abel

private theorem IsEven.comp (h : IsEven T T') (h' : IsEven B B') :
    IsEven (T ∘L B) (T' ∘L B') :=
  ⟨h.left.comp h'.left, h.right.comp h'.right, comp_sub_comp_mem h.sub_mem h'.sub_mem, by
    rw [relSign_comp h.left h.right h.sub_mem h'.left h'.right h'.sub_mem, h.relSign_eq,
      h'.relSign_eq, one_mul]⟩

private theorem relSign_comp_isEven (hC : IsEven C C') (hT : T.IsInvertible) (hT' : T'.IsInvertible)
    (h : T' - T ∈ approximable E F) (hB : IsEven B B') :
    relSign (C ∘L T ∘L B) (C' ∘L T' ∘L B') = relSign T T' := by
  rw [relSign_comp hC.left hC.right hC.sub_mem (hT.comp hB.left) (hT'.comp hB.right)
    (comp_sub_comp_mem h hB.sub_mem), relSign_comp hT hT' h hB.left hB.right hB.sub_mem,
    hC.relSign_eq, hB.relSign_eq, one_mul, mul_one]

end Comp

/-- The first factor. -/
private def outerFactor (κ : F' →L[ℝ] F) (S : E' × U →L[ℝ] F' × W) :
    (F × W) × F' × E' →L[ℝ] (F × W) × F' × E' :=
  shear (.inl ℝ (F × W) (F' × E')) (.snd ℝ (F × W) (F' × E'))
    ((κ ∘L .fst ℝ F' E').prod (.snd ℝ F' W ∘L S ∘L .inl ℝ E' U ∘L .snd ℝ F' E'))

/-- The last factor. -/
private def innerFactor (κ : F' →L[ℝ] F) (π : E →L[ℝ] E') (T : E →L[ℝ] F)
    (S : E' × U →L[ℝ] F' × W) : (E × F') × E' × U →L[ℝ] (E × U) × F' × E' :=
  shear (.inr ℝ (E × U) (F' × E')) (.fst ℝ (E × U) (F' × E'))
    (-(.fst ℝ F' W ∘L S ∘L .inr ℝ E' U ∘L .snd ℝ E U).prod (π ∘L .fst ℝ E U)) ∘L
      (swapUnknowns E F' E' U : _ →L[ℝ] _) ∘L
        shear (.inl ℝ (E × F') (E' × U)) (.snd ℝ (E × F') (E' × U))
          ((coupled κ π T).inverse ∘L .inr ℝ F E' ∘L .fst ℝ E' U)

/-- The factor for the coupled operator. -/
private def coupledFactor (κ : F' →L[ℝ] F) (π : E →L[ℝ] E') (T : E →L[ℝ] F) (W : Type*)
    [NormedAddCommGroup W] [NormedSpace ℝ W] : (F × E') × F' × W →L[ℝ] (F × W) × F' × E' :=
  (swapEquations F E' F' W : _ →L[ℝ] _) ∘L
    shear (.inr ℝ (F × E') (F' × W)) (.fst ℝ (F × E') (F' × W))
      (-(.inl ℝ F' W ∘L .snd ℝ E F' ∘L (coupled κ π T).inverse))

/-- **The lifted operator in terms of the coupled one**, up to triangular factors. -/
private theorem shear_lifted (h : ReducesTo κ π T (corner S)) :
    outerFactor κ S ∘L (lifted κ π T S).prodMap (.id ℝ (F' × E')) ∘L innerFactor κ π T S =
      coupledFactor κ π T W ∘L (coupled κ π T).prodMap S := by
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨⟨x, s⟩, η, v⟩ := z
  obtain ⟨y, hy⟩ : ∃ y, (coupled κ π T).inverse (0, η) = y := ⟨_, rfl⟩
  have h1 := h.isInvertible.self_apply_inverse (0, η)
  rw [hy, coupled_apply] at h1
  have h2 : T y.1 + κ y.2 = 0 := congrArg Prod.fst h1
  have h3 : π y.1 = η := congrArg Prod.snd h1
  have h4 := h.apply_eq h2
  rw [h3, corner_apply] at h4
  have h5 : ∀ a b, S (a, b) = S (a, 0) + S (0, b) := fun a b => by rw [← map_add]; simp
  have h6 := h.isInvertible.inverse_apply_self (x, s)
  rw [coupled_apply] at h6
  have h7 : (S (π x + η, v)).2 + (S (-π x, 0)).2 = (S (η, v)).2 := by
    rw [← Prod.snd_add, ← map_add]
    simp
  have h8 := congrArg Prod.fst (h5 η v)
  rw [Prod.fst_add, h4] at h8
  simp [outerFactor, innerFactor, coupledFactor, shear_apply, swapUnknowns, swapEquations, hy, h6,
    h3, ← h7, h8]
  constructor
  · linear_combination (norm := module) h2
  · abel

/-- The summands of an invertible operator are invertible. -/
private theorem isInvertible_of_prodMap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : X →L[ℝ] Y} (h : (T.prodMap B).IsInvertible) :
    T.IsInvertible ∧ B.IsInvertible := by
  have h1 (z) := h.self_apply_inverse z
  have h2 (z) := h.inverse_apply_self z
  refine ⟨.of_inverse (g := .fst ℝ E X ∘L (T.prodMap B).inverse ∘L .inl ℝ F Y)
      (ContinuousLinearMap.ext fun y => congrArg Prod.fst (h1 (y, 0)))
      (ContinuousLinearMap.ext fun x => ?_),
    .of_inverse (g := .snd ℝ E X ∘L (T.prodMap B).inverse ∘L .inr ℝ F Y)
      (ContinuousLinearMap.ext fun y => congrArg Prod.snd (h1 (0, y)))
      (ContinuousLinearMap.ext fun x => ?_)⟩
  · simpa using congrArg Prod.fst (h2 (x, 0))
  · simpa using congrArg Prod.snd (h2 (0, x))

private theorem isEven_outerFactor (κ : F' →L[ℝ] F)
    (h : S' - S ∈ approximable (E' × U) (F' × W)) :
    IsEven (outerFactor κ S) (outerFactor κ S') := by
  refine .shear (fun _ => rfl) ?_
  convert comp_mem_approximable (.inr ℝ F W ∘L .snd ℝ F' W) (mem_approximable_comp h
    (.inl ℝ E' U ∘L .snd ℝ F' E')) using 1
  refine ContinuousLinearMap.ext fun x => ?_
  simp

private theorem isEven_innerFactor (hT : (coupled κ π T).IsInvertible)
    (hT' : (coupled κ π T').IsInvertible) (h : T' - T ∈ approximable E F)
    (h' : S' - S ∈ approximable (E' × U) (F' × W)) :
    IsEven (innerFactor κ π T S) (innerFactor κ π T' S') := by
  refine .comp (.shear (fun _ => rfl) ?_) (.comp (.of_equiv _) (.shear (fun _ => rfl) ?_))
  · convert neg_mem (comp_mem_approximable (.inl ℝ F' E' ∘L .fst ℝ F' W) (mem_approximable_comp h'
      (.inr ℝ E' U ∘L .snd ℝ E U))) using 1
    refine ContinuousLinearMap.ext fun x => ?_
    simp
    abel
  · exact mem_approximable_comp (inverse_sub_mem hT hT' (coupled_sub_mem κ π h))
      (.inr ℝ F E' ∘L .fst ℝ E' U)

private theorem isEven_coupledFactor (hT : (coupled κ π T).IsInvertible)
    (hT' : (coupled κ π T').IsInvertible) (h : T' - T ∈ approximable E F) :
    IsEven (coupledFactor κ π T W) (coupledFactor κ π T' W) := by
  refine .comp (.of_equiv _) (.shear (fun _ => rfl) ?_)
  convert neg_mem (comp_mem_approximable (.inl ℝ F' W ∘L .snd ℝ E F')
    (inverse_sub_mem hT hT' (coupled_sub_mem κ π h))) using 1
  refine ContinuousLinearMap.ext fun x => ?_
  simp
  abel

/-- **Lifted operators** are invertible if the operator on the smaller space is. -/
theorem ReducesTo.isInvertible_lifted_iff (h : ReducesTo κ π T (corner S)) :
    (lifted κ π T S).IsInvertible ↔ S.IsInvertible := by
  have h1 := shear_lifted h
  obtain ⟨e₁, h₁⟩ := (isEven_outerFactor κ (S := S) (S' := S) (by simp)).left
  obtain ⟨e₂, h₂⟩ := (isEven_innerFactor h.isInvertible h.isInvertible (S := S) (S' := S)
    (by simp) (by simp)).left
  obtain ⟨e₃, h₃⟩ := (isEven_coupledFactor (W := W) h.isInvertible h.isInvertible (by simp)).left
  have h2 : ((lifted κ π T S).prodMap (.id ℝ (F' × E'))).IsInvertible ↔
      ((coupled κ π T).prodMap S).IsInvertible := by
    rw [← ContinuousLinearMap.isInvertible_equiv_comp (e := e₃), h₃, ← h1, ← h₁, ← h₂,
      ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]
  exact ⟨fun h3 => (isInvertible_of_prodMap (h2.1 (h3.prodMap (isInvertible_id _)))).2,
    fun h3 => (isInvertible_of_prodMap (h2.2 (h.isInvertible.prodMap h3))).1⟩

/-- Lifted operators are comparable. -/
theorem lifted_sub_mem (κ : F' →L[ℝ] F) (π : E →L[ℝ] E') (hT : T' - T ∈ approximable E F)
    (hS : S' - S ∈ approximable (E' × U) (F' × W)) :
    lifted κ π T' S' - lifted κ π T S ∈ approximable (E × U) (F × W) := by
  refine mem_approximable_prod ?_ ?_
  · convert add_mem (mem_approximable_comp hT (.fst ℝ E U)) (comp_mem_approximable
      (κ ∘L .fst ℝ F' W) (mem_approximable_comp hS (.inr ℝ E' U ∘L .snd ℝ E U))) using 1
    refine ContinuousLinearMap.ext fun x => ?_
    simp
    abel
  · exact comp_mem_approximable (.snd ℝ F' W) (mem_approximable_comp hS (π.prodMap (.id ℝ U)))

/-- **The relative sign of lifted operators** is that of the operators on the smaller space, up to a
factor which only depends on the coupled operators. -/
theorem ReducesTo.relSign_lifted (h : ReducesTo κ π T (corner S))
    (h' : ReducesTo κ π T' (corner S')) (hT : T' - T ∈ approximable E F)
    (hSS' : S' - S ∈ approximable (E' × U) (F' × W)) (hS : S.IsInvertible) (hS' : S'.IsInvertible) :
    relSign (lifted κ π T S) (lifted κ π T' S') =
      relSign (coupled κ π T) (coupled κ π T') * relSign S S' := by
  have h0 := isInvertible_id (F' × E')
  have h1 := h.isInvertible_lifted_iff.2 hS
  have h1' := h'.isInvertible_lifted_iff.2 hS'
  have h2 := lifted_sub_mem κ π hT hSS'
  have h3 := h.isInvertible
  have h3' := h'.isInvertible
  have h4 := coupled_sub_mem κ π hT
  have h5 : ContinuousLinearMap.id ℝ (F' × E') - .id ℝ (F' × E') ∈ approximable _ _ := by simp
  have h6 := relSign_prodMap h1 h1' h2 h0 h0 h5
  rw [relSign_self, mul_one] at h6
  rw [← h6, ← relSign_comp_isEven (isEven_outerFactor κ hSS') (h1.prodMap h0) (h1'.prodMap h0)
    (prodMap_mem_approximable h2 h5) (isEven_innerFactor h3 h3' hT hSS'), shear_lifted h,
    shear_lifted h', relSign_comp (isEven_coupledFactor h3 h3' hT).left
      (isEven_coupledFactor h3 h3' hT).right (isEven_coupledFactor h3 h3' hT).sub_mem
      (h3.prodMap hS) (h3'.prodMap hS') (prodMap_mem_approximable h4 hSS'),
    (isEven_coupledFactor h3 h3' hT).relSign_eq, one_mul, relSign_prodMap h3 h3' h4 hS hS' hSS']

section Padded

variable {p q p' q' : ℕ} {R : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)}

/-- The lift of a padded operator is the padded lift. -/
private theorem padded_lifted (κ : F' →L[ℝ] F) (π : E →L[ℝ] E') (T : E →L[ℝ] F)
    (R : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)) :
    padded (lifted κ π T R) = lifted κ π T (padded R) := rfl

/-- The operator with another corner. -/
private def moved (R : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)) (D : E' →L[ℝ] F') :
    E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ) :=
  R + .inl ℝ F' (Fin q → ℝ) ∘L D ∘L .fst ℝ E' (Fin p → ℝ)

private theorem corner_moved (D : E' →L[ℝ] F') : corner (moved R D) = corner R + D := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp [moved]

private theorem lifted_moved (κ : F' →L[ℝ] F) (π : E →L[ℝ] E') (T : E →L[ℝ] F) (D : E' →L[ℝ] F') :
    lifted κ π T (moved R D) = lifted κ π T R := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp [moved]

private theorem isInvertible_moved [CompleteSpace E'] (hR : R.IsInvertible) {c : ℝ}
    (hc : ∀ x, c * ‖x‖ ≤ ‖R x‖) {D : E' →L[ℝ] F'} (hD : ‖D‖ < c) : (moved R D).IsInvertible := by
  refine isInvertible_of_norm_sub_lt hR hc (lt_of_le_of_lt ?_ hD)
  rw [moved, add_sub_cancel_left]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun x => ?_
  simpa using (D.le_opNorm x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg D))

/-- Small changes of the corners do not change the sign. -/
private theorem sign_moved [CompleteSpace E'] [CompleteSpace F']
    {R' : E' × (Fin p' → ℝ) →L[ℝ] F' × (Fin q' → ℝ)} (hR : R.IsInvertible) (hR' : R'.IsInvertible)
    (h : corner R' - corner R ∈ approximable E' F') {c : ℝ} (hc : ∀ x, c * ‖x‖ ≤ ‖R x‖)
    (hc' : ∀ x, c * ‖x‖ ≤ ‖R' x‖) {D D' : E' →L[ℝ] F'} (hD : ‖D‖ < c) (hD' : ‖D'‖ < c)
    (hDD' : D' - D ∈ approximable E' F') : sign (moved R D) (moved R' D') = sign R R' := by
  let τ (t : ℝ) : ℝ := Set.projIcc 0 1 zero_le_one t
  have hτ : Continuous τ := continuous_subtype_val.comp continuous_projIcc
  have h1 : ∀ (t : ℝ) {D : E' →L[ℝ] F'}, ‖D‖ < c → ‖τ t • D‖ < c := fun t D hD => by
    rw [norm_smul, Real.norm_of_nonneg (Set.projIcc 0 1 zero_le_one t).2.1]
    exact (mul_le_of_le_one_left (norm_nonneg D) (Set.projIcc 0 1 zero_le_one t).2.2).trans_lt hD
  have h2 (t) := isInvertible_moved hR hc (h1 t hD)
  have h2' (t) := isInvertible_moved hR' hc' (h1 t hD')
  have h3 : ∀ {p q : ℕ} (R : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)) (D : E' →L[ℝ] F'),
      Continuous fun t => padded (moved R (τ t • D)) := fun R D =>
    continuous_padded.comp (continuous_const.add (by fun_prop))
  have h4 := relSign_eq_of_paths (h3 R D) (h3 R' D') (fun t _ => isInvertible_padded (h2 t))
    (fun t _ => isInvertible_padded (h2' t)) fun t => padded_sub_padded_mem (h2 t) (h2' t) (by
      rw [corner_moved, corner_moved, add_sub_add_comm, ← smul_sub]
      exact add_mem h (Submodule.smul_mem _ _ hDD'))
  have h5 : τ 0 = 0 := congrArg Subtype.val (Set.projIcc_left (h := zero_le_one))
  have h6 : τ 1 = 1 := congrArg Subtype.val (Set.projIcc_right (h := zero_le_one))
  have h7 : ∀ {p q : ℕ} (R : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)), moved R 0 = R := fun R => by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [moved]
  rw [h5, h6, zero_smul, zero_smul, one_smul, one_smul, h7, h7] at h4
  exact h4.symm

/-- **The sign of lifted operators** with different numbers of unknowns and equations, for operators
whose corners are near the reduced ones. -/
theorem ReducesTo.sign_lifted [CompleteSpace E] [CompleteSpace F] [CompleteSpace E']
    [CompleteSpace F'] (h : ReducesTo κ π T A) (h' : ReducesTo κ π T' A')
    (hT : T' - T ∈ approximable E F) {p q p' q' : ℕ}
    {S : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)} {S' : E' × (Fin p' → ℝ) →L[ℝ] F' × (Fin q' → ℝ)}
    (hSS' : corner S' - corner S ∈ approximable E' F') (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    {c : ℝ} (hc : ∀ x, c * ‖x‖ ≤ ‖S x‖) (hc' : ∀ x, c * ‖x‖ ≤ ‖S' x‖) (hA : ‖A - corner S‖ < c)
    (hA' : ‖A' - corner S'‖ < c) :
    (lifted κ π T S).IsInvertible ∧ (lifted κ π T' S').IsInvertible ∧
      sign (lifted κ π T S) (lifted κ π T' S') =
        relSign (coupled κ π T) (coupled κ π T') * sign S S' := by
  have h1 := isInvertible_moved hS hc hA
  have h1' := isInvertible_moved hS' hc' hA'
  have h2 : corner (moved S (A - corner S)) = A := by rw [corner_moved, add_sub_cancel]
  have h2' : corner (moved S' (A' - corner S')) = A' := by rw [corner_moved, add_sub_cancel]
  have h3 := h.sub_mem h' hT
  have h4 : (lifted κ π T S).IsInvertible := by
    rw [← lifted_moved κ π T (A - corner S)]
    exact (ReducesTo.isInvertible_lifted_iff (by rwa [h2])).2 h1
  have h4' : (lifted κ π T' S').IsInvertible := by
    rw [← lifted_moved κ π T' (A' - corner S')]
    exact (ReducesTo.isInvertible_lifted_iff (by rwa [h2'])).2 h1'
  refine ⟨h4, h4', ?_⟩
  rw [← sign_moved hS hS' hSS' hc hc' hA hA' (by
      rw [sub_sub_sub_comm]
      exact _root_.sub_mem h3 hSS'), ← lifted_moved κ π T (A - corner S),
    ← lifted_moved κ π T' (A' - corner S'), sign, sign, padded_lifted, padded_lifted]
  refine ReducesTo.relSign_lifted (by rwa [corner_padded, h2]) (by rwa [corner_padded, h2']) hT
    (padded_sub_padded_mem h1 h1' (by rwa [h2, h2'])) (isInvertible_padded h1)
    (isInvertible_padded h1')

end Padded

end FurtherProofs.InstantonKnot
