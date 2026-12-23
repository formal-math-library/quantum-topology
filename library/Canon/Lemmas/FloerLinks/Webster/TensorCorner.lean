import Canon.Lemmas.FloerLinks.Webster.ProjectiveModules
import Canon.FoamCategories.Webster.DerivedTensor
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# The value of a bimodule on the projective module of a triple

For a bimodule `P` over two blocks the tensor product of the projective module of the triple `t`
with `P` is the part `e(t) P`.  So the graded dimension of `e(s)` in it is that of the corner
`e(t) P e(s)`.

## Main definitions

* `FloerLinks.Webster.bimoduleCorner`: the part `e(t) P_j e(s)`.
* `FloerLinks.Webster.projElem`: the element of the projective module of `t` that is `a e(t)`.

## Main results

* `FloerLinks.Webster.finrank_piece_tensorWith_projObj`
-/

universe u v

open CategoryTheory MulOpposite
open RightGradedModuleCat.GradedBimodule

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

/-- A left module read as a right one through a reflection. -/
noncomputable abbrev rightModule {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] (φ : A →ₐ[k] Aᵐᵒᵖ)
    (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n) (M : GradedModuleCatB 𝒜) :
    RightGradedModuleCat 𝒜 ℤ :=
  (toRight φ hφ).obj M

/-- The left action of a bimodule is associative. -/
theorem mul_smul_carrier {k : Type v} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
    (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) (a b : A) (p : P.carrier) :
    (a * b) • p = a • b • p :=
  mul_smul a b p

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
  (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)

/-- The part `e(t) P_j e(s)` of a bimodule. -/
noncomputable def bimoduleCorner (t : StendhalTriple ls ν) (s : StendhalTriple ls' ν') (j : ℤ) :
    Submodule k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier) where
  carrier := {p | (show P.carrier from p) ∈ P.deg j ∧
    TensorProductAlgebra.idem Q ls t • (show P.carrier from p) = (show P.carrier from p) ∧
    op (TensorProductAlgebra.idem Q ls' s) • (show P.carrier from p) = (show P.carrier from p)}
  zero_mem' := ⟨(P.deg j).zero_mem, smul_zero (A := P.carrier) _, smul_zero (A := P.carrier) _⟩
  add_mem' {p p'} hp hp' := ⟨(P.deg j).add_mem hp.1 hp'.1,
    (smul_add (A := P.carrier) _ _ _).trans (congrArg₂ (· + ·) hp.2.1 hp'.2.1),
    (smul_add (A := P.carrier) _ _ _).trans (congrArg₂ (· + ·) hp.2.2 hp'.2.2)⟩
  smul_mem' r p hp := by
    refine ⟨P.algebraMap_smul_mem r hp.1, ?_, ?_⟩
    · show TensorProductAlgebra.idem Q ls t •
          algebraMap k (TensorProductAlgebra Q ls ν) r • (show P.carrier from p) =
        algebraMap k (TensorProductAlgebra Q ls ν) r • (show P.carrier from p)
      have h : ∀ a b : TensorProductAlgebra Q ls ν, (a * b) • (show P.carrier from p) =
          a • b • (show P.carrier from p) := fun a b => mul_smul_carrier P a b _
      exact (((h _ _).symm.trans (congrArg (fun a : TensorProductAlgebra Q ls ν =>
        a • (show P.carrier from p)) (Algebra.commutes r _).symm)).trans (h _ _)).trans
        (congrArg _ hp.2.1)
    · show op (TensorProductAlgebra.idem Q ls' s) •
          algebraMap k (TensorProductAlgebra Q ls ν) r • (show P.carrier from p) =
        algebraMap k (TensorProductAlgebra Q ls ν) r • (show P.carrier from p)
      exact (smul_comm _ _ _).symm.trans (congrArg _ hp.2.2)

/-- The element `a e(t)` of the projective module of `t`. -/
noncomputable def projElem (t : StendhalTriple ls ν) (a : TensorProductAlgebra Q ls ν) :
    (projObj C Q D t).obj.carrier :=
  show IdemModule.carrier (Matrix.of fun _ _ : Unit => TensorProductAlgebra.idem Q ls t) from
    ⟨fun _ => a * TensorProductAlgebra.idem Q ls t, IdemModule.mem_carrier.2 (funext fun _ =>
      (Fintype.sum_unique (ι := Unit) fun _ =>
        a * TensorProductAlgebra.idem Q ls t * TensorProductAlgebra.idem Q ls t).trans
        ((mul_assoc _ _ _).trans (congrArg _ (TensorProductAlgebra.idem_mul_idem Q ls t))))⟩

/-- The coordinate of an element of the projective module of `t`, as an element of the algebra. -/
noncomputable def projVal {t : StendhalTriple ls ν} (m : (projObj C Q D t).obj.carrier) :
    TensorProductAlgebra Q ls ν :=
  (show IdemModule.carrier (Matrix.of fun _ _ : Unit => TensorProductAlgebra.idem Q ls t)
    from m).1 ()

/-- The coordinate of an element of the projective module of `t` is fixed by `e(t)`. -/
theorem projVal_mul_idem {t : StendhalTriple ls ν} (m : (projObj C Q D t).obj.carrier) :
    projVal m * TensorProductAlgebra.idem Q ls t = projVal m :=
  (Fintype.sum_unique (ι := Unit) fun u =>
    (show IdemModule.carrier (Matrix.of fun _ _ : Unit => TensorProductAlgebra.idem Q ls t)
      from m).1 u * TensorProductAlgebra.idem Q ls t).symm.trans
    (congrFun (IdemModule.mem_carrier.1 (show IdemModule.carrier
      (Matrix.of fun _ _ : Unit => TensorProductAlgebra.idem Q ls t) from m).2) ())

/-- An element of the projective module of `t` is its coordinate times `e(t)`. -/
theorem projElem_projVal {t : StendhalTriple ls ν} (m : (projObj C Q D t).obj.carrier) :
    projElem (C := C) (D := D) t (projVal m) = m :=
  Subtype.ext (funext fun _ => projVal_mul_idem m)

/-- **The value of a bimodule on the projective module of a triple** has in `e(s)` the dimensions
of the corner of the bimodule. -/
theorem finrank_piece_tensorWith_projObj
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    (t : StendhalTriple ls ν) (s : StendhalTriple ls' ν') (j : ℤ) :
    Module.finrank k ((piece C Q D ls' s j).obj ((tensorWith P).obj (projObj C Q D t))) =
      Module.finrank k (bimoduleCorner P t s j) := by
  let A := TensorProductAlgebra Q ls ν
  let et := TensorProductAlgebra.idem Q ls t
  let M :=
    rightModule (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
      (projObj C Q D t).obj
  let val : M.carrier → A := fun m => projVal (C := C) (D := D) (t := t) m
  let act : M.carrier → P.carrier → P.carrier := fun m p =>
    TensorProductAlgebra.flip Q ls (val m) • p
  let fwd : BalancedTensorProduct A M.carrier P.carrier →+ P.carrier :=
    BalancedTensorProduct.lift
      (AddMonoidHom.mk' (fun m : M.carrier => DistribSMul.toAddMonoidHom P.carrier
          (TensorProductAlgebra.flip Q ls (val m)))
        fun m m' => AddMonoidHom.ext fun p => by
          show TensorProductAlgebra.flip Q ls (val m + val m') • p = _
          rw [map_add, add_smul]
          rfl)
      fun m a p => by
        show TensorProductAlgebra.flip Q ls (TensorProductAlgebra.flip Q ls a * val m) • p =
          TensorProductAlgebra.flip Q ls (val m) • a • p
        rw [TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip, mul_smul_carrier P]
  let bwd : P.carrier →+ BalancedTensorProduct A M.carrier P.carrier :=
    tmulHom (show M.carrier from projElem (C := C) (D := D) t 1)
  have hfix : TensorProductAlgebra.flip Q ls et = et := TensorProductAlgebra.flip_idem Q ls t
  have hbf : ∀ x, bwd (fwd x) = x := fun x => DFunLike.congr_fun (balanced_ext (A := A)
    (M := M.carrier) (P := P.carrier) (f := bwd.comp fwd) (g := AddMonoidHom.id _) fun m p => by
      show tmulHom (show M.carrier from projElem (C := C) (D := D) t 1) (act m p) = tmulHom m p
      refine (tmulHom_smul _ _ _).symm.trans (congrArg (fun y => tmulHom y p) ?_)
      refine Subtype.ext (funext fun _ => ?_)
      show TensorProductAlgebra.flip Q ls (TensorProductAlgebra.flip Q ls (val m)) *
        (1 * et) = val m
      rw [TensorProductAlgebra.flip_flip, one_mul]
      exact projVal_mul_idem m) x
  have hdeg : ∀ z, ∀ x ∈ tensorDeg P M z, fwd x ∈ P.deg z ∧ et • fwd x = fwd x := by
    intro z x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hmem =>
      obtain ⟨a, b, m, hm, p, hp, rfl, rfl⟩ := hmem
      refine ⟨?_, ?_⟩
      · have h : val m ∈ grading C Q D ls ν a := by
          have h := hm ()
          rwa [sub_zero] at h
        have h2 := P.smul_mem (TensorProductAlgebra.flip_mem_grading Q ls (form C D)
          (symmetrizer C D) (form_comm C D) h) hp
        rw [Int.cast_id] at h2
        exact h2
      · show et • TensorProductAlgebra.flip Q ls (val m) • p = _
        rw [← mul_smul_carrier P, ← hfix, ← TensorProductAlgebra.flip_mul]
        exact congrArg (fun y => TensorProductAlgebra.flip Q ls y • p) (projVal_mul_idem m)
    | zero => exact ⟨by rw [map_zero]; exact zero_mem _, by rw [map_zero, smul_zero]⟩
    | add x y _ _ hx hy =>
      exact ⟨by rw [map_add]; exact add_mem hx.1 hy.1, by rw [map_add, smul_add, hx.2, hy.2]⟩
    | neg x _ hx => exact ⟨by rw [map_neg]; exact neg_mem hx.1, by rw [map_neg, smul_neg, hx.2]⟩
  have hright : ∀ (b : (TensorProductAlgebra Q ls' ν')ᵐᵒᵖ) x,
      fwd (rightAct b x) = b • fwd x :=
    fun b x => DFunLike.congr_fun (balanced_ext (A := A) (M := M.carrier) (P := P.carrier)
      (f := fwd.comp (rightAct b))
      (g := (DistribSMul.toAddMonoidHom P.carrier b).comp fwd)
      fun m p => smul_comm (TensorProductAlgebra.flip Q ls (val m)) b p) x
  have hes : ∀ x : BalancedTensorProduct A M.carrier P.carrier,
      TensorProductAlgebra.idem Q ls' s •
          (show ((tensorWith P).obj (projObj C Q D t)).obj.carrier from x) =
        rightAct (op (TensorProductAlgebra.idem Q ls' s)) x := fun x => by
    show rightAct (TensorProductAlgebra.flipHom Q ls' (TensorProductAlgebra.idem Q ls' s)) x = _
    rw [show TensorProductAlgebra.flipHom Q ls' (TensorProductAlgebra.idem Q ls' s) =
        op (TensorProductAlgebra.idem Q ls' s) from
      (op_unop _).symm.trans (congrArg op (TensorProductAlgebra.flip_idem Q ls' s))]
  refine LinearEquiv.finrank_eq
    { toFun := fun x => ⟨fwd x.1, (hdeg j x.1 x.2.1).1, (hdeg j x.1 x.2.1).2,
        (hright _ _).symm.trans (congrArg fwd ((hes x.1).symm.trans x.2.2))⟩
      invFun := fun p => ⟨bwd p.1, ⟨AddSubgroup.subset_closure
        ⟨0, j, projElem (C := C) (D := D) t 1, fun _ => by
          show 1 * et ∈ grading C Q D ls ν (0 - 0)
          rw [one_mul, sub_zero]
          exact TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q ls t,
          (show P.carrier from p.1), p.2.1, zero_add j, rfl⟩,
        (hes _).trans ((rightAct_tmul _ _ _).trans (congrArg (tmulHom _) p.2.2.2))⟩⟩
      left_inv := fun x => Subtype.ext (hbf x.1)
      right_inv := fun p => Subtype.ext ?_
      map_add' := fun x y => Subtype.ext (map_add fwd x.1 y.1)
      map_smul' := fun r x => Subtype.ext ?_ }
  · show fwd (rightAct (TensorProductAlgebra.flipHom Q ls' (algebraMap k _ r)) x.1) =
      algebraMap k (TensorProductAlgebra Q ls ν) r • fwd x.1
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply]
    exact (hright _ _).trans (P.central r _).symm
  · show TensorProductAlgebra.flip Q ls (1 * et) • (show P.carrier from p.1) = _
    rw [one_mul, hfix]
    exact p.2.2.1

end FloerLinks.Webster
