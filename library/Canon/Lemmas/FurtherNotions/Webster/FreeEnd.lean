/-
Bimodules with a part that is free on one element, and the cohomology of their tensor products.
-/
import Canon.Lemmas.FurtherTheory.Webster.FreeCorner
import Canon.Lemmas.FoamCategories.Webster.CrossingFinite

/-!
# Free ends of bimodules

The part of a bimodule `P` that ends in an idempotent `f` is free over the first algebra on an
element that begins in `e`, when a linear coordinate finds the coefficient of that element. Then
the part of `M ⊗ P` at `f` is the part of `M` at `e`, with the degrees raised by that of the
element.

## Main definitions

* `FurtherNotions.Webster.IsFreeEnd`: the element and its coordinate.

## Main results

* `FurtherNotions.Webster.exists_isFreeEnd`: a coordinate exists if the element generates freely.
* `FurtherNotions.Webster.nonempty_cohomology_tensorWith_iso`: the cohomology of tensor products.
-/

universe u v

open CategoryTheory MulOpposite Limits

noncomputable section

namespace FurtherNotions.Webster

open FoamCat.Webster
open RightGradedModuleCat.GradedBimodule (tmulHom_smul balanced_ext rightAct_tmul)

section FreeEnd

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  {φ : A →ₐ[k] Aᵐᵒᵖ} {hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n}
  {ψ : B →ₐ[k] Bᵐᵒᵖ} {hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n}
  {P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ}

/-- The part `P f` of a bimodule is free over the first algebra on an element that begins in
`e`: a linear coordinate finds the coefficient of that element. -/
structure IsFreeEnd (e : A) (f : B) (x : P.carrier) (ξ : P.carrier →ₗ[A] A) : Prop where
  /-- The element begins in `e`. -/
  left : e • x = x
  /-- The element ends in `f`. -/
  right : op f • x = x
  /-- Its coordinate is `e`. -/
  coord : ξ x = e
  /-- The coordinate gives back the element. -/
  smul_eq (p : P.carrier) : ξ p • x = op f • p

variable {e : A} {f : B} {x : P.carrier} {ξ : P.carrier →ₗ[A] A}

variable (φ hφ ψ hψ ξ) in
/-- The coordinate as a map from a tensor product back to the module. -/
def backMap (M : GradedModuleCatB 𝒜) : (bimoduleFunctor φ hφ ψ hψ P).obj M →+ M.carrier :=
  BalancedTensorProduct.lift (R := A) (M := ((toRight φ hφ).obj M : Type u)) (N := P.carrier)
    (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun p : P.carrier =>
        (unop (φ (ξ p)) • (show M from m) : M.carrier)) fun p q =>
          (congrArg (· • (show M from m)) ((congrArg unop ((congrArg φ (map_add ξ p q)).trans
            (map_add φ _ _))).trans (unop_add _ _))).trans (add_smul _ _ _))
      fun m n => AddMonoidHom.ext fun p => smul_add _ _ _)
    fun m a p => by
      show unop (φ (ξ p)) • unop (φ a) • (show M from m) = unop (φ (ξ (a • p))) • (show M from m)
      rw [map_smul, smul_eq_mul, map_mul, unop_mul, mul_smul]

variable (hinv : ∀ a, unop (φ (unop (φ a))) = a) (hf : ψ f = op f)

include hinv in
/-- The first factor moves an element of the algebra across a tensor. -/
theorem tensorOf_smul (M : GradedModuleCatB 𝒜) (m : M) (a : A) (p : P.carrier) :
    tensorOf φ hφ ψ hψ P M (a • m) p = tensorOf φ hφ ψ hψ P M m (unop (φ a) • p) := by
  refine Eq.trans ?_ (tmulHom_smul (asRight φ hφ M m) (unop (φ a)) p)
  refine congrArg (fun y : M => tensorOf φ hφ ψ hψ P M y p) ?_
  show a • m = unop (φ (unop (φ a))) • m
  rw [hinv]

/-- The second algebra acts on the second factor. -/
theorem smul_tensorOf_right (M : GradedModuleCatB 𝒜) (m : M) (b : B) (p : P.carrier) :
    b • tensorOf φ hφ ψ hψ P M m p = tensorOf φ hφ ψ hψ P M m (ψ b • p) :=
  rightAct_tmul _ _ _

include hinv hf in
/-- Going back and forth cuts with `f`. -/
theorem IsFreeEnd.tensorOf_backMap (h : IsFreeEnd e f x ξ) (M : GradedModuleCatB 𝒜)
    (w : (bimoduleFunctor φ hφ ψ hψ P).obj M) :
    tensorOf φ hφ ψ hψ P M (backMap φ hφ ψ hψ ξ M w) x = f • w := by
  refine DFunLike.congr_fun (balanced_ext
    (f := ((AddMonoidHom.flip (tensorOf φ hφ ψ hψ P M)) x).comp (backMap φ hφ ψ hψ ξ M))
    (g := AddMonoidHom.mk' (fun y => f • (show (bimoduleFunctor φ hφ ψ hψ P).obj M from y))
      (smul_add (A := (bimoduleFunctor φ hφ ψ hψ P).obj M) f)) fun m p => ?_) w
  show tensorOf φ hφ ψ hψ P M (unop (φ (ξ p)) • (show M from m)) x =
    f • tensorOf φ hφ ψ hψ P M (show M from m) p
  rw [tensorOf_smul hinv, hinv, h.smul_eq]
  exact ((smul_tensorOf_right M _ f p).trans
    (congrArg (fun c : Bᵐᵒᵖ => tensorOf φ hφ ψ hψ P M (show M from m) (c • p)) hf)).symm

include hinv in
/-- Cutting the first factor with `e` changes nothing. -/
theorem IsFreeEnd.tensorOf_left (h : IsFreeEnd e f x ξ) (he : unop (φ e) = e)
    (M : GradedModuleCatB 𝒜) (m : M) :
    tensorOf φ hφ ψ hψ P M (e • m) x = tensorOf φ hφ ψ hψ P M m x := by
  rw [tensorOf_smul hinv, he, h.left]

/-- The tensor with the generator determines an element that `e` fixes. -/
theorem IsFreeEnd.eq_zero (h : IsFreeEnd e f x ξ) (he : unop (φ e) = e) (M : GradedModuleCatB 𝒜)
    {m : M} (hm : e • m = m) (h0 : tensorOf φ hφ ψ hψ P M m x = 0) : m = 0 := by
  have h1 : unop (φ (ξ x)) • m = 0 :=
    (congrArg (backMap φ hφ ψ hψ ξ M) h0).trans (map_zero _)
  rwa [h.coord, he, hm] at h1

variable {z : ℤ} (hz : x ∈ P.deg z)

include hz in
/-- Tensoring with an element of degree `z` raises the degree by `z`. -/
theorem component_tensorOf (M : GradedModuleCatB 𝒜) (j : ℤ) (m : M) :
    GradedModule.component ((bimoduleFunctor φ hφ ψ hψ P).obj M).isInternal (j + z)
        (tensorOf φ hφ ψ hψ P M m x) =
      tensorOf φ hφ ψ hψ P M (GradedModule.component M.isInternal j m) x := by
  let N := (bimoduleFunctor φ hφ ψ hψ P).obj M
  let T : M.carrier →+ N.carrier := AddMonoidHom.mk' (fun m => tensorOf φ hφ ψ hψ P M m x)
    fun m m' => tensorOf_add φ hφ ψ hψ P M m m' x
  let F := (GradedModule.component N.isInternal (j + z)).comp T
  let G := T.comp (GradedModule.component M.isInternal j)
  have key : ∀ n, ∀ y ∈ M.deg n, F y = G y := fun n y hy => by
    have hT : T y ∈ N.deg (n + z) := ShortProofs.Webster.tensorOf_mem_deg_add _ _ _ _ P M hy hz
    by_cases hn : n = j
    · subst hn
      exact (GradedModule.component_of_mem _ hT).trans
        (congrArg T (GradedModule.component_of_mem _ hy)).symm
    · exact (GradedModule.component_of_mem_ne _ hT fun h => hn (by omega)).trans
        ((congrArg T (GradedModule.component_of_mem_ne _ hy hn)).trans (map_zero T)).symm
  obtain ⟨S, hS⟩ := GradedModule.exists_sum_component M.isInternal m
  show F m = G m
  rw [← hS, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => key n _ (GradedModule.component_mem _ _ _)

include hinv hf hz in
/-- Every element of the tensor product that `f` fixes is a tensor with the generator. -/
theorem IsFreeEnd.exists_tensorOf_eq (h : IsFreeEnd e f x ξ) (he : unop (φ e) = e)
    (hee : e * e = e) (he0 : e ∈ 𝒜 0) (M : GradedModuleCatB 𝒜) {j : ℤ}
    {w : (bimoduleFunctor φ hφ ψ hψ P).obj M}
    (hw : w ∈ ((bimoduleFunctor φ hφ ψ hψ P).obj M).deg (j + z)) (hfw : f • w = w) :
    ∃ m ∈ M.deg j, e • m = m ∧ tensorOf φ hφ ψ hψ P M m x = w := by
  let m := GradedModule.component M.isInternal j (backMap φ hφ ψ hψ ξ M w)
  refine ⟨e • m, ?_, by rw [← mul_smul, hee], ?_⟩
  · have := M.smul_mem he0 (GradedModule.component_mem M.isInternal j (backMap φ hφ ψ hψ ξ M w))
    rwa [zero_add] at this
  · rw [h.tensorOf_left hinv he, ← component_tensorOf hz, h.tensorOf_backMap hinv hf, hfw]
    exact GradedModule.component_of_mem _ hw

end FreeEnd

section Exists

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  {P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ} {e : A} {f : B} {x : P.carrier}

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- An element that generates `P f` over the first algebra without relations has a coordinate. -/
theorem exists_isFreeEnd (hee : e * e = e) (hff : f * f = f) (hl : e • x = x) (hr : op f • x = x)
    (hinj : ∀ y : A, y * e = y → y • x = 0 → y = 0)
    (hsurj : ∀ p : P.carrier, op f • p = p → ∃ y : A, y • x = p) :
    ∃ ξ : P.carrier →ₗ[A] A, IsFreeEnd e f x ξ := by
  have h : ∀ p : P.carrier, ∃ y : A, y * e = y ∧ y • x = op f • p := fun p => by
    obtain ⟨y, hy⟩ := hsurj (op f • p) (by rw [← mul_smul, ← op_mul, hff])
    exact ⟨y * e, by rw [mul_assoc, hee], by rw [mul_smul, hl, hy]⟩
  choose y hye hyx using h
  have huniq : ∀ a b : A, a * e = a → b * e = b → a • x = b • x → a = b := fun a b ha hb hab =>
    sub_eq_zero.1 (hinj _ (by rw [sub_mul, ha, hb]) (by rw [sub_smul, hab, sub_self]))
  refine ⟨{ toFun := y
            map_add' := fun p q => huniq _ _ (hye _) (by rw [add_mul, hye, hye])
              (by rw [add_smul, hyx, hyx, hyx, smul_add])
            map_smul' := fun a p => huniq _ _ (hye _)
              (by rw [RingHom.id_apply, smul_eq_mul, mul_assoc, hye])
              (by
                rw [RingHom.id_apply, smul_eq_mul, mul_smul, hyx, hyx]
                exact (smul_comm a (op f) p).symm) },
    hl, hr, huniq _ _ (hye _) hee ((hyx x).trans (hr.trans hl.symm)), hyx⟩

end Exists

section Piece

open KLR KLR.CupCap QuantumGroup
open ShortProofs.Webster (tensorOf_mem_deg_add)

variable {I k : Type u} {C : CartanDatum I} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ}
  [Fact (IsParameterPolynomials C Q)] {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}
  {ν ν' : Multiset I} {s : StendhalTriple ls ν} {s' : StendhalTriple ls' ν'}
  {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)] {x : P.carrier}
  {ξ : P.carrier →ₗ[TensorProductAlgebra Q ls ν] TensorProductAlgebra Q ls ν}

variable (h : IsFreeEnd (TensorProductAlgebra.idem Q ls s) (TensorProductAlgebra.idem Q ls' s') x ξ)
  {z : ℤ} (hz : x ∈ P.deg z) (j : ℤ)

include h hz in
/-- The piece of a module at `s` as that of its tensor product at `s'`. -/
def pieceMap (M : Mod C Q D ls ν) : pieceSubspace C Q D ls s j M →ₗ[k]
    pieceSubspace C Q D ls' s' (j + z) ((tensorWith P).obj M) where
  toFun m := ⟨tensorOf (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P M.obj m.1 x,
    tensorOf_mem_deg_add _ _ _ _ P M.obj m.2.1 hz,
    (smul_tensorOf_right M.obj _ _ x).trans (congrArg (fun c : (TensorProductAlgebra Q ls' ν')ᵐᵒᵖ =>
      tensorOf _ _ _ _ P M.obj m.1 (c • x)) (congrArg op (TensorProductAlgebra.flip_idem Q ls' s')))
        |>.trans (congrArg _ h.right)⟩
  map_add' m m' := Subtype.ext (tensorOf_add _ _ _ _ P M.obj m.1 m'.1 x)
  map_smul' r m := Subtype.ext (by
    have h := tensorOf_scalar (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P M.obj r m.1 x
    exact h.1.trans h.2.symm)

/-- It is bijective. -/
theorem pieceMap_bijective (M : Mod C Q D ls ν) : Function.Bijective (pieceMap h hz j M) := by
  have hinv := TensorProductAlgebra.flip_flip Q ls (ν := ν)
  have hf : TensorProductAlgebra.flipHom Q ls' (TensorProductAlgebra.idem Q ls' s') =
      op (TensorProductAlgebra.idem Q ls' s') :=
    congrArg op (TensorProductAlgebra.flip_idem Q ls' s')
  refine ⟨(injective_iff_map_eq_zero _).2 fun m hm => Subtype.ext
    (h.eq_zero (hφ := unop_flipHom_mem C Q D) (hψ := unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flip_idem Q ls s) M.obj m.2.2 (congrArg Subtype.val hm)), fun w => ?_⟩
  obtain ⟨m, hm, hem, hmw⟩ := h.exists_tensorOf_eq (hφ := unop_flipHom_mem C Q D)
    (hψ := unop_flipHom_mem C Q D) hinv hf hz (TensorProductAlgebra.flip_idem Q ls s)
    (TensorProductAlgebra.idem_mul_idem Q ls s)
    (TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q ls s) M.obj w.2.1 w.2.2
  exact ⟨⟨m, hm, hem⟩, Subtype.ext hmw⟩

include h hz in
/-- **A free end.** The cohomology at `s'` of the tensor products of a complex with the bimodule is
that of the complex at `s`, with the degrees raised by `z`. -/
theorem nonempty_cohomology_tensorWith_iso (K : Cplx C Q D ls ν) (p : ℤ) :
    Nonempty ((cohomology C Q D ls s p j).obj ((scaledQuasiIso C Q D ls ν).Q.obj K) ≅
      (cohomology C Q D ls' s' p (j + z)).obj ((scaledQuasiIso C Q D ls' ν').Q.obj
        ((termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj K))) := by
  let e (i : ℤ) := (LinearEquiv.ofBijective (pieceMap h hz j (K.obj.X i))
    (pieceMap_bijective h hz j (K.obj.X i))).toModuleIso
  let Y := (termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj K
  let E : ((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj ≅
      ((piece C Q D ls' s' (j + z)).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y.obj :=
    HomologicalComplex.Hom.isoOfComponents e fun i i' _ => rfl
  exact ⟨(HomologicalComplex.homologyFunctor _ _ p).mapIso E⟩

end Piece

end FurtherNotions.Webster
