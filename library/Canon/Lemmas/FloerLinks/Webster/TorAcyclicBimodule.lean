/-
Tor and bimodules over rings that need not commute.
-/
import Canon.Lemmas.FloerLinks.Webster.TorAcyclic

/-!
# Vanishing of higher Tor and bimodules

For an `A`-`B`-bimodule `X` the balanced tensor products with `X` are modules, and the tensor
product is associative. If `X` is projective on either side, then `M ⊗ X` and `N` have no higher
`Tor` over `B` exactly when `M` and `X ⊗ N` have none over `A`.

## Main results

* `FloerLinks.Webster.tensorAssoc`: associativity.
* `FloerLinks.Webster.torVanishes_tensor_iff`: change of rings along a bimodule.
* `FloerLinks.Webster.IsTorAcyclic.tensor`: vanishing for a composite of two bimodules.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

variable {A B : Type u} [Ring A] [Ring B] {M M' : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
  [AddCommGroup M'] [Module Aᵐᵒᵖ M'] {X : Type u} [AddCommGroup X] [Module A X] [Module Bᵐᵒᵖ X]
  [SMulCommClass A Bᵐᵒᵖ X] {N N' : Type u} [AddCommGroup N] [Module B N] [AddCommGroup N']
  [Module B N']

/-- An element of `A` acting on `X ⊗ N`. -/
def leftAction (a : A) : BalancedTensorProduct B X N →+ BalancedTensorProduct B X N :=
  map (DistribSMul.toLinearMap Bᵐᵒᵖ X a) LinearMap.id

@[simp]
theorem leftAction_tmul (a : A) (x : X) (n : N) :
    leftAction a (tmulHom B X N x n) = tmulHom B X N (a • x) n := rfl

/-- An element of `B` acting on `M ⊗ X` from the right. -/
def rightAction (b : Bᵐᵒᵖ) : BalancedTensorProduct A M X →+ BalancedTensorProduct A M X :=
  haveI : SMulCommClass Bᵐᵒᵖ A X := SMulCommClass.symm _ _ _
  map LinearMap.id (DistribSMul.toLinearMap A X b)

@[simp]
theorem rightAction_tmul (b : Bᵐᵒᵖ) (m : M) (x : X) :
    rightAction b (tmulHom A M X m x) = tmulHom A M X m (b • x) := rfl

/-- `X ⊗ N` as a module over `A`. -/
@[implicit_reducible] def tensorLeftModule : Module A (BalancedTensorProduct B X N) where
  smul a z := leftAction a z
  one_smul z := DFunLike.congr_fun (addHom_ext (φ := leftAction (1 : A))
    (ψ := AddMonoidHom.id (BalancedTensorProduct B X N)) fun x n => by simp) z
  mul_smul a b z := DFunLike.congr_fun (addHom_ext (φ := leftAction (a * b))
    (ψ := (leftAction a).comp (leftAction (N := N) b)) fun x n => by simp [mul_smul]) z
  smul_zero a := map_zero (leftAction a)
  smul_add a := map_add (leftAction a)
  add_smul a b z := DFunLike.congr_fun (addHom_ext (φ := leftAction (a + b))
    (ψ := leftAction a + leftAction (N := N) b) fun x n => by simp [add_smul]) z
  zero_smul z := DFunLike.congr_fun (addHom_ext (φ := leftAction (0 : A))
    (ψ := (0 : BalancedTensorProduct B X N →+ BalancedTensorProduct B X N))
      fun x n => by simp) z

/-- `M ⊗ X` as a right module over `B`. -/
@[implicit_reducible] def tensorRightModule : Module Bᵐᵒᵖ (BalancedTensorProduct A M X) where
  smul b z := rightAction b z
  one_smul z := DFunLike.congr_fun (addHom_ext (φ := rightAction (1 : Bᵐᵒᵖ))
    (ψ := AddMonoidHom.id (BalancedTensorProduct A M X)) fun m x => by simp) z
  mul_smul a b z := DFunLike.congr_fun (addHom_ext (φ := rightAction (a * b))
    (ψ := (rightAction a).comp (rightAction (M := M) b)) fun m x => by simp [mul_smul]) z
  smul_zero b := map_zero (rightAction b)
  smul_add b := map_add (rightAction b)
  add_smul a b z := DFunLike.congr_fun (addHom_ext (φ := rightAction (a + b))
    (ψ := rightAction a + rightAction (M := M) b) fun m x => by simp [add_smul]) z
  zero_smul z := DFunLike.congr_fun (addHom_ext (φ := rightAction (0 : Bᵐᵒᵖ))
    (ψ := (0 : BalancedTensorProduct A M X →+ BalancedTensorProduct A M X))
      fun m x => by simp) z

attribute [local instance] tensorLeftModule tensorRightModule

@[simp]
theorem smul_tmul_left (a : A) (x : X) (n : N) :
    a • tmulHom B X N x n = tmulHom B X N (a • x) n := rfl

@[simp]
theorem smul_tmul_right (b : Bᵐᵒᵖ) (m : M) (x : X) :
    b • tmulHom A M X m x = tmulHom A M X m (b • x) := rfl

/-- `X ⊗ f` as a map of modules over `A`. -/
def mapLeftLinear (f : N →ₗ[B] N') :
    BalancedTensorProduct B X N →ₗ[A] BalancedTensorProduct B X N' where
  toFun := map LinearMap.id f
  map_add' := map_add _
  map_smul' a z := by
    induction z using tmul_induction with
    | zero => simp
    | tmul x n => rfl
    | add y z hy hz => simp only [smul_add, map_add, RingHom.id_apply] at hy hz ⊢; rw [hy, hz]

@[simp]
theorem mapLeftLinear_apply (f : N →ₗ[B] N') (z : BalancedTensorProduct B X N) :
    mapLeftLinear (A := A) f z = map LinearMap.id f z := rfl

/-- `f ⊗ X` as a map of right modules over `B`. -/
def mapRightLinear (f : M →ₗ[Aᵐᵒᵖ] M') :
    BalancedTensorProduct A M X →ₗ[Bᵐᵒᵖ] BalancedTensorProduct A M' X where
  toFun := map f LinearMap.id
  map_add' := map_add _
  map_smul' b z := by
    induction z using tmul_induction with
    | zero => simp
    | tmul m x => rfl
    | add y z hy hz => simp only [smul_add, map_add, RingHom.id_apply] at hy hz ⊢; rw [hy, hz]

@[simp]
theorem mapRightLinear_apply (f : M →ₗ[Aᵐᵒᵖ] M') (z : BalancedTensorProduct A M X) :
    mapRightLinear (B := B) f z = map f LinearMap.id z := rfl

/-! ### Associativity -/

/-- `x ⊗ n ↦ (m ⊗ x) ⊗ n`. -/
def tensorAssocInvAux (m : M) : BalancedTensorProduct B X N →+
    BalancedTensorProduct B (BalancedTensorProduct A M X) N :=
  lift (AddMonoidHom.mk' (fun x => tmulHom B _ N (tmulHom A M X m x))
      fun x y => by rw [map_add, map_add])
    fun x b n => tmulHom_balanced (tmulHom A M X m x) b n

@[simp]
theorem tensorAssocInvAux_tmul (m : M) (x : X) (n : N) :
    tensorAssocInvAux (A := A) (B := B) m (tmulHom B X N x n) =
      tmulHom B _ N (tmulHom A M X m x) n := rfl

variable (A B M X N) in
/-- `m ⊗ (x ⊗ n)` as `(m ⊗ x) ⊗ n`. -/
def tensorAssocInv : BalancedTensorProduct A M (BalancedTensorProduct B X N) →+
    BalancedTensorProduct B (BalancedTensorProduct A M X) N :=
  lift (AddMonoidHom.mk' tensorAssocInvAux fun m m' => addHom_ext fun x n => by simp)
    fun m a z => by
      induction z using tmul_induction with
      | zero => simp
      | tmul x n => simp [tmulHom_balanced]
      | add y z hy hz => simp only [map_add, smul_add, AddMonoidHom.mk'_apply] at hy hz ⊢
                         rw [hy, hz]

/-- `n ↦ m ⊗ (x ⊗ n)`, balanced in `m` and `x`. -/
def assocHomAux : BalancedTensorProduct A M X →+ N →+
    BalancedTensorProduct A M (BalancedTensorProduct B X N) :=
  lift (AddMonoidHom.mk'
      (fun m => AddMonoidHom.mk' (fun x => (tmulHom A M _ m).comp (tmulHom B X N x))
        fun x y => AddMonoidHom.ext fun n => by simp)
      fun m m' => AddMonoidHom.ext fun x => AddMonoidHom.ext fun n => by simp)
    fun m a x => AddMonoidHom.ext fun n => tmulHom_balanced m a (tmulHom B X N x n)

@[simp]
theorem assocHomAux_tmul (m : M) (x : X) (n : N) :
    assocHomAux (A := A) (B := B) (tmulHom A M X m x) n =
      tmulHom A M _ m (tmulHom B X N x n) := rfl

variable (A B M X N) in
/-- `(m ⊗ x) ⊗ n` as `m ⊗ (x ⊗ n)`. -/
def assocHom : BalancedTensorProduct B (BalancedTensorProduct A M X) N →+
    BalancedTensorProduct A M (BalancedTensorProduct B X N) :=
  lift assocHomAux fun z b n => by
    induction z using tmul_induction with
    | zero => simp
    | tmul m x => simp [tmulHom_balanced]
    | add y z hy hz => simp only [smul_add, map_add, AddMonoidHom.add_apply, hy, hz]

variable (A B M X N) in
/-- The balanced tensor product is associative. -/
def tensorAssoc : BalancedTensorProduct B (BalancedTensorProduct A M X) N ≃+
    BalancedTensorProduct A M (BalancedTensorProduct B X N) :=
  AddMonoidHom.toAddEquiv (assocHom A B M X N) (tensorAssocInv A B M X N)
    (addHom_ext fun z n => by
      induction z using tmul_induction with
      | zero => simp
      | tmul m x => rfl
      | add y z hy hz => simp only [map_add, AddMonoidHom.add_apply, hy, hz])
    (addHom_ext fun m z => by
      induction z using tmul_induction with
      | zero => simp
      | tmul x n => rfl
      | add y z hy hz => simp only [map_add, hy, hz])

@[simp]
theorem tensorAssoc_tmul (m : M) (x : X) (n : N) :
    tensorAssoc A B M X N (tmulHom B _ N (tmulHom A M X m x) n) =
      tmulHom A M _ m (tmulHom B X N x n) := rfl

theorem tensorAssoc_map_right (f : N →ₗ[B] N')
    (z : BalancedTensorProduct B (BalancedTensorProduct A M X) N) :
    tensorAssoc A B M X N' (map LinearMap.id f z) =
      map LinearMap.id (mapLeftLinear f) (tensorAssoc A B M X N z) :=
  DFunLike.congr_fun (addHom_ext
    (φ := (tensorAssoc A B M X N').toAddMonoidHom.comp (map LinearMap.id f))
    (ψ := (map LinearMap.id (mapLeftLinear f)).comp (tensorAssoc A B M X N).toAddMonoidHom)
      fun w n => by
        induction w using tmul_induction with
        | zero => simp
        | tmul m x => rfl
        | add y y' hy hy' => simp only [map_add, AddMonoidHom.add_apply, hy, hy']) z

theorem tensorAssoc_map_left (f : M →ₗ[Aᵐᵒᵖ] M')
    (z : BalancedTensorProduct B (BalancedTensorProduct A M X) N) :
    tensorAssoc A B M' X N (map (mapRightLinear f) LinearMap.id z) =
      map f LinearMap.id (tensorAssoc A B M X N z) :=
  DFunLike.congr_fun (addHom_ext
    (φ := (tensorAssoc A B M' X N).toAddMonoidHom.comp (map (mapRightLinear f) LinearMap.id))
    (ψ := (map f LinearMap.id).comp (tensorAssoc A B M X N).toAddMonoidHom)
      fun w n => by
        induction w using tmul_induction with
        | zero => simp
        | tmul m x => rfl
        | add y y' hy hy' => simp only [map_add, AddMonoidHom.add_apply, hy, hy']) z

/-! ### Change of rings -/

/-- `X ⊗ F` is projective over `A` if `X` is and `F` is projective over `B`. -/
theorem projective_tensor {F : Type u} [AddCommGroup F] [Module B F] [Module.Projective A X]
    [Module.Projective B F] : Module.Projective A (BalancedTensorProduct B X F) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective B F)
  let toSum : BalancedTensorProduct B X F →ₗ[A] (F →₀ X) :=
    { toFun := fun z => freeRight B X F (map LinearMap.id s z)
      map_add' := fun y z => by simp only [map_add]
      map_smul' := fun a z => DFunLike.congr_fun (addHom_ext
        (φ := ((freeRight B X F).comp (map LinearMap.id s)).comp (leftAction a))
        (ψ := (DistribSMul.toAddMonoidHom (F →₀ X) a).comp
          ((freeRight B X F).comp (map LinearMap.id s))) fun x n => Finsupp.ext fun j => by
            simp [freeRight, smul_comm a]) z }
  let ofSum : (F →₀ X) →ₗ[A] BalancedTensorProduct B X F :=
    Finsupp.lsum ℕ fun j =>
      { toFun := fun x => tmulHom B X F x j
        map_add' := fun x y => by simp
        map_smul' := fun a x => rfl }
  classical
  have : Module.Projective A (F →₀ X) :=
    Module.Projective.of_equiv (finsuppLequivDFinsupp A).symm
  refine Module.Projective.of_split toSum ofSum (LinearMap.ext fun z => ?_)
  refine DFunLike.congr_fun (addHom_ext (φ := (ofSum ∘ₗ toSum).toAddMonoidHom)
    (ψ := AddMonoidHom.id (BalancedTensorProduct B X F)) fun x f => ?_) z
  have hf : f = cover B F (s f) := (LinearMap.congr_fun hs f).symm
  have key : ∀ c : F →₀ B, ofSum (freeRight B X F (tmulHom B X (F →₀ B) x c)) =
      tmulHom B X F x (cover B F c) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single j r =>
      simp [freeRight, ofSum]
      exact tmulHom_balanced x r j
  show ofSum (freeRight B X F (tmulHom B X (F →₀ B) x (s f))) = tmulHom B X F x f
  rw [key, ← hf]

/-- Change of rings along a bimodule that is projective on either side. -/
theorem torVanishes_tensor_iff [Module.Projective A X] [Module.Projective Bᵐᵒᵖ X] (n : ℕ) :
    TorVanishes B (BalancedTensorProduct A M X) n N ↔
      TorVanishes A M n (BalancedTensorProduct B X N) := by
  induction n generalizing N with
  | zero =>
    have := projective_tensor (A := A) (B := B) (X := X) (F := N →₀ B)
    have hi := injective_map_of_projective_left (A := B) (M := X) (N := syzygy B N)
      (N' := N →₀ B) (leftInc_injective N)
    rw [torVanishes_zero, torVanishes_zero, torOneVanishes_iff_syzygy,
      torOneVanishes_iff_right (K := BalancedTensorProduct B X (syzygy B N))
        (F := BalancedTensorProduct B X (N →₀ B)) (i := mapLeftLinear (leftInc B N))
        (p := mapLeftLinear (cover B N)) hi
        (exact_map_right (exact_leftInc N) (cover_surjective B N))
        (map_surjective Function.surjective_id (cover_surjective B N))]
    constructor
    · intro h x y e
      obtain ⟨x, rfl⟩ := (tensorAssoc A B M X _).surjective x
      obtain ⟨y, rfl⟩ := (tensorAssoc A B M X _).surjective y
      rw [← tensorAssoc_map_right, ← tensorAssoc_map_right] at e
      rw [h ((tensorAssoc A B M X _).injective e)]
    · intro h x y e
      refine (tensorAssoc A B M X _).injective (h ?_)
      rw [← tensorAssoc_map_right, ← tensorAssoc_map_right, e]
  | succ n ih =>
    have := projective_tensor (A := A) (B := B) (X := X) (F := N →₀ B)
    rw [torVanishes_succ, ih, torVanishes_succ_iff_right
      (K := BalancedTensorProduct B X (syzygy B N)) (F := BalancedTensorProduct B X (N →₀ B))
      (i := mapLeftLinear (leftInc B N)) (p := mapLeftLinear (cover B N))
      (injective_map_of_projective_left (leftInc_injective N))
      (exact_map_right (exact_leftInc N) (cover_surjective B N))
      (map_surjective Function.surjective_id (cover_surjective B N))]

/-! ### Composites of bimodules -/

/-- A free module tensored with a bimodule that has no higher `Tor` with `N` has none. -/
theorem torVanishes_free_tensor {ι : Type u} {n : ℕ} (h : TorVanishes B X n N) :
    TorVanishes B (BalancedTensorProduct A (ι →₀ Aᵐᵒᵖ) X) n N := by
  let s : BalancedTensorProduct A (ι →₀ Aᵐᵒᵖ) X →ₗ[Bᵐᵒᵖ] (ι →₀ X) :=
    { toFun := freeLeft A X ι
      map_add' := map_add _
      map_smul' := fun b z => DFunLike.congr_fun (addHom_ext
        (φ := (freeLeft A X ι).comp (rightAction b))
        (ψ := (DistribSMul.toAddMonoidHom (ι →₀ X) b).comp (freeLeft A X ι)) fun c x => by
          induction c using Finsupp.induction_linear with
          | zero => simp
          | add a a' ha ha' => simp_all
          | single j r => simp [freeLeft, smul_comm]) z }
  let r : (ι →₀ X) →ₗ[Bᵐᵒᵖ] BalancedTensorProduct A (ι →₀ Aᵐᵒᵖ) X :=
    Finsupp.lsum ℕ fun j =>
      { toFun := fun x => tmulHom A _ X (Finsupp.single j 1) x
        map_add' := fun x y => by simp
        map_smul' := fun b x => rfl }
  refine (h.finsupp_left ι).of_retract_left s r (LinearMap.ext fun z => ?_)
  refine DFunLike.congr_fun (addHom_ext (φ := (r ∘ₗ s).toAddMonoidHom)
    (ψ := AddMonoidHom.id (BalancedTensorProduct A (ι →₀ Aᵐᵒᵖ) X)) fun c x => ?_) z
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp_all
  | single j t =>
    simp [r, s, freeLeft]
    show tmulHom A _ X (Finsupp.single j 1) (t.unop • x) = _
    rw [← tmulHom_balanced, op_unop, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- If `X` and `N` have no higher `Tor` and `M` has none with `X` and with `X ⊗ N`, then `M ⊗ X`
has none with `N`. -/
theorem IsTorAcyclic.tensor (hX : IsTorAcyclic B X N) (h₁ : IsTorAcyclic A M X)
    (h₂ : IsTorAcyclic A M (BalancedTensorProduct B X N)) :
    IsTorAcyclic B (BalancedTensorProduct A M X) N := by
  intro n
  induction n generalizing M with
  | zero =>
    let f := mapRightLinear (B := B) (X := X) (M := syzygy Aᵐᵒᵖ M) (M' := M →₀ Aᵐᵒᵖ) (rightInc A M)
    let g := mapRightLinear (B := B) (X := X) (M := M →₀ Aᵐᵒᵖ) (M' := M) (cover Aᵐᵒᵖ M)
    have hfg : Function.Exact f g :=
      exact_map_left (N := X) (exact_rightInc M) (cover_surjective _ M)
    have hg : Function.Surjective g :=
      map_surjective (cover_surjective _ M) Function.surjective_id
    have h0 := h₂ 0
    have hinj : Function.Injective (map f (LinearMap.id : N →ₗ[B] N)) := fun x y e => by
      refine (tensorAssoc A B _ X N).injective (h0 ?_)
      rw [← tensorAssoc_map_left, ← tensorAssoc_map_left]
      exact congrArg (tensorAssoc A B _ X N) e
    exact torOneVanishes_of_injective hfg hg hinj (torVanishes_free_tensor (hX 0))
  | succ n ih =>
    let f := mapRightLinear (B := B) (X := X) (M := syzygy Aᵐᵒᵖ M) (M' := M →₀ Aᵐᵒᵖ) (rightInc A M)
    let g := mapRightLinear (B := B) (X := X) (M := M →₀ Aᵐᵒᵖ) (M' := M) (cover Aᵐᵒᵖ M)
    have hf : Function.Injective f := h₁ 0
    have hfg : Function.Exact f g :=
      exact_map_left (N := X) (exact_rightInc M) (cover_surjective _ M)
    have hg : Function.Surjective g :=
      map_surjective (cover_surjective _ M) Function.surjective_id
    have h₁' : IsTorAcyclic A (syzygy Aᵐᵒᵖ M) X := fun j =>
      (torVanishes_syzygy_iff j M X).1 (h₁ (j + 1))
    have h₂' : IsTorAcyclic A (syzygy Aᵐᵒᵖ M) (BalancedTensorProduct B X N) := fun j =>
      (torVanishes_syzygy_iff j M _).1 (h₂ (j + 1))
    exact TorVanishes.of_shortExact_right hf hfg hg (ih h₁' h₂')
      (torVanishes_free_tensor (hX (n + 1)))

end FloerLinks.Webster

end
