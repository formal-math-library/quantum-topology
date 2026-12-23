/-
The projective module of an idempotent of a block, in any internal degree.
-/
import Canon.Lemmas.FloerLinks.Webster.TensorCorner
import Canon.Lemmas.FoamCategories.Webster.FundamentalCupValue

/-!
# The projective module of an idempotent

For an idempotent `f` of degree `0` of a block `T` and a degree `a` the module `T f` with its
generator in degree `a` is a projective object.  Right multiplication by an element of `f T g`
of the degree by which the generators differ is a morphism of these modules.  If `f` acts on a
bimodule as the idempotent of a triple `t` does, tensoring `T f` with it gives the corners at
`t`, moved by `a`; if `f` acts as zero, it gives zero.

## Main definitions

* `KhovanovStudies.WebsterSMove.idemProj`: the module `T f`, generated in degree `a`.
* `KhovanovStudies.WebsterSMove.mulHom`: right multiplication.

## Main results

* `KhovanovStudies.WebsterSMove.finrank_piece_tensorWith_idemProj`
* `KhovanovStudies.WebsterSMove.isZero_tensorWith_idemProj`
-/

universe u v

open CategoryTheory Limits MulOpposite
open RightGradedModuleCat.GradedBimodule

noncomputable section

namespace KhovanovStudies.WebsterSMove

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (projToMod bimoduleCorner rightModule mul_smul_carrier)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
  {f : TensorProductAlgebra Q ls ν}

/-- The module `T f`, with its generator in degree `a`. -/
def idemProj (hf : f * f = f) (hdeg : f ∈ grading C Q D ls ν 0) (a : ℤ) : Mod C Q D ls ν :=
  (projToMod C Q D ls ν).obj
    ⟨IdemModule.gradedModule (grading C Q D ls ν) (fun _ : Unit => a)
        (Matrix.of fun _ _ : Unit => f) (IdemModule.isHomog_single (grading C Q D ls ν) hdeg a),
      IdemModule.finite (IdemModule.single_mul_self hf),
      IdemModule.projective (IdemModule.single_mul_self hf)⟩

variable {hf : f * f = f} {hdeg : f ∈ grading C Q D ls ν 0} {a : ℤ}

/-- The coordinate of an element of `T f`. -/
def idemVal (m : (idemProj (C := C) (D := D) hf hdeg a).obj.carrier) :
    TensorProductAlgebra Q ls ν :=
  (show IdemModule.carrier (Matrix.of fun _ _ : Unit => f) from m).1 ()

variable (hf hdeg a) in
/-- The element `x f` of `T f`. -/
def idemElem (x : TensorProductAlgebra Q ls ν) :
    (idemProj (C := C) (D := D) hf hdeg a).obj.carrier :=
  show IdemModule.carrier (Matrix.of fun _ _ : Unit => f) from
    ⟨fun _ => x * f, IdemModule.mem_carrier.2 (funext fun _ =>
      (Fintype.sum_unique (ι := Unit) fun _ => x * f * f).trans
        ((mul_assoc _ _ _).trans (congrArg _ hf)))⟩

/-- A coordinate is fixed by `f`. -/
theorem idemVal_mul (m : (idemProj (C := C) (D := D) hf hdeg a).obj.carrier) :
    idemVal m * f = idemVal m :=
  (Fintype.sum_unique (ι := Unit) fun u =>
    (show IdemModule.carrier (Matrix.of fun _ _ : Unit => f) from m).1 u * f).symm.trans
    (congrFun (IdemModule.mem_carrier.1
      (show IdemModule.carrier (Matrix.of fun _ _ : Unit => f) from m).2) ())

/-- An element is determined by its coordinate. -/
theorem idemVal_injective :
    Function.Injective (idemVal (C := C) (D := D) (hf := hf) (hdeg := hdeg) (a := a)) :=
  fun _ _ h => Subtype.ext (funext fun _ => h)

/-- An element of degree `n` has a coordinate of degree `n - a`. -/
theorem mem_deg_iff {m : (idemProj (C := C) (D := D) hf hdeg a).obj.carrier} {n : ℤ} :
    m ∈ (idemProj (C := C) (D := D) hf hdeg a).obj.deg n ↔
      idemVal m ∈ grading C Q D ls ν (n - a) :=
  ⟨fun h => h (), fun h _ => h⟩

/-- `T f` is projective. -/
theorem projective_idemProj : Projective (idemProj (C := C) (D := D) hf hdeg a) :=
  (FloerLinks.Webster.projective_iff _).2
    (IdemModule.projective (IdemModule.single_mul_self hf))

variable {g : TensorProductAlgebra Q ls ν}

variable (hf hdeg a) in
/-- Right multiplication by `r = r g` of degree `a - b`. -/
def mulHom (hg : g * g = g) (hgdeg : g ∈ grading C Q D ls ν 0) {b : ℤ}
    {r : TensorProductAlgebra Q ls ν} (hr : r * g = r) (hrdeg : r ∈ grading C Q D ls ν (a - b)) :
    idemProj (C := C) (D := D) hf hdeg a ⟶ idemProj hg hgdeg b :=
  ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
    { toFun := fun m => idemElem hg hgdeg b (idemVal m * r)
      map_add' := fun m m' => idemVal_injective (by
        show (idemVal m + idemVal m') * r * g = idemVal m * r * g + idemVal m' * r * g
        rw [add_mul, add_mul])
      map_smul' := fun x m => idemVal_injective (by
        show x * idemVal m * r * g = x * (idemVal m * r * g)
        rw [mul_assoc, mul_assoc, mul_assoc]) }
    fun n m hm => mem_deg_iff.2 (by
      show idemVal m * r * g ∈ grading C Q D ls ν (n - b)
      rw [mul_assoc, hr]
      have h := SetLike.mul_mem_graded (mem_deg_iff.1 hm) hrdeg
      rwa [sub_add_sub_cancel] at h))

/-- Its value on coordinates. -/
theorem idemVal_mulHom (hg : g * g = g) (hgdeg : g ∈ grading C Q D ls ν 0) {b : ℤ}
    {r : TensorProductAlgebra Q ls ν} (hr : r * g = r) (hrdeg : r ∈ grading C Q D ls ν (a - b))
    (m : (idemProj (C := C) (D := D) hf hdeg a).obj.carrier) :
    idemVal ((mulHom hf hdeg a hg hgdeg hr hrdeg).hom.1 m) = idemVal m * r := by
  show idemVal m * r * g = idemVal m * r
  rw [mul_assoc, hr]

section Tensor

variable (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]

/-- **An idempotent that kills a bimodule kills the tensor product.** -/
theorem isZero_tensorWith_idemProj
    (hflip : TensorProductAlgebra.flip Q ls f = f) (hP : ∀ p : P.carrier, f • p = 0) :
    IsZero ((tensorWith P).obj (idemProj (C := C) (D := D) hf hdeg a)) := by
  let A := TensorProductAlgebra Q ls ν
  let M := rightModule (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
    (idemProj (C := C) (D := D) hf hdeg a).obj
  let val : M.carrier → A := fun m =>
    idemVal (C := C) (D := D) (hf := hf) (hdeg := hdeg) (a := a) m
  have hzero : AddMonoidHom.id (BalancedTensorProduct A M.carrier P.carrier) = 0 :=
    balanced_ext (A := A) (M := M.carrier) (P := P.carrier) fun m p => by
      have h : (show M.carrier from m) =
          op (TensorProductAlgebra.flip Q ls (val m)) •
            (show M.carrier from idemElem (C := C) (D := D) hf hdeg a 1) :=
        idemVal_injective (C := C) (D := D) (hf := hf) (hdeg := hdeg) (a := a) (by
          show val m =
            TensorProductAlgebra.flip Q ls (TensorProductAlgebra.flip Q ls (val m)) * (1 * f)
          rw [TensorProductAlgebra.flip_flip, one_mul]
          exact (idemVal_mul _).symm)
      have h1 : (show M.carrier from idemElem (C := C) (D := D) hf hdeg a 1) =
          op f • (show M.carrier from idemElem (C := C) (D := D) hf hdeg a 1) :=
        idemVal_injective (C := C) (D := D) (hf := hf) (hdeg := hdeg) (a := a) (by
          show 1 * f = TensorProductAlgebra.flip Q ls f * (1 * f)
          rw [hflip, one_mul, hf])
      show tmulHom (show M.carrier from m) p = 0
      rw [h, tmulHom_smul, h1, tmulHom_smul, hP, map_zero]
  refine (IsZero.iff_id_eq_zero _).2
    (ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun x => ?_))
  exact DFunLike.congr_fun hzero x

/-- **An idempotent that acts on a bimodule as that of a triple does.** -/
theorem finrank_piece_tensorWith_idemProj (hflip : TensorProductAlgebra.flip Q ls f = f)
    (t : StendhalTriple ls ν)
    (hP : ∀ p : P.carrier, f • p = TensorProductAlgebra.idem Q ls t • p)
    (s : StendhalTriple ls' ν') (n : ℤ) :
    Module.finrank k ((piece C Q D ls' s n).obj
      ((tensorWith P).obj (idemProj (C := C) (D := D) hf hdeg a))) =
      Module.finrank k (bimoduleCorner P t s (n - a)) := by
  let A := TensorProductAlgebra Q ls ν
  let et := TensorProductAlgebra.idem Q ls t
  let M := rightModule (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
    (idemProj (C := C) (D := D) hf hdeg a).obj
  let val : M.carrier → A := fun m =>
    idemVal (C := C) (D := D) (hf := hf) (hdeg := hdeg) (a := a) m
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
      fun m x p => by
        show TensorProductAlgebra.flip Q ls (TensorProductAlgebra.flip Q ls x * val m) • p =
          TensorProductAlgebra.flip Q ls (val m) • x • p
        rw [TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip, mul_smul_carrier P]
  let gen : M.carrier := idemElem (C := C) (D := D) hf hdeg a 1
  let bwd : P.carrier →+ BalancedTensorProduct A M.carrier P.carrier := tmulHom gen
  have hbf : ∀ x, bwd (fwd x) = x := fun x => DFunLike.congr_fun (balanced_ext (A := A)
    (M := M.carrier) (P := P.carrier) (f := bwd.comp fwd) (g := AddMonoidHom.id _) fun m p => by
      show tmulHom gen (act m p) = tmulHom m p
      refine (tmulHom_smul _ _ _).symm.trans (congrArg (fun y => tmulHom y p) ?_)
      refine idemVal_injective (C := C) (D := D) (hf := hf) (hdeg := hdeg) (a := a) ?_
      show TensorProductAlgebra.flip Q ls (TensorProductAlgebra.flip Q ls (val m)) * (1 * f) =
        val m
      rw [TensorProductAlgebra.flip_flip, one_mul]
      exact idemVal_mul _) x
  have hdegs : ∀ z, ∀ x ∈ tensorDeg P M z, fwd x ∈ P.deg (z - a) ∧ et • fwd x = fwd x := by
    intro z x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hmem =>
      obtain ⟨b, c, m, hm, p, hp, rfl, rfl⟩ := hmem
      refine ⟨?_, ?_⟩
      · have h2 := P.smul_mem (TensorProductAlgebra.flip_mem_grading Q ls (form C D)
          (symmetrizer C D) (form_comm C D)
            ((mem_deg_iff (C := C) (D := D) (hf := hf) (hdeg := hdeg) (a := a)).1 hm)) hp
        rw [Int.cast_id, show b - a + c = b + c - a by ring] at h2
        exact h2
      · show et • TensorProductAlgebra.flip Q ls (val m) • p = _
        refine (hP _).symm.trans ?_
        rw [← mul_smul_carrier P]
        refine congrArg (fun y : A => y • p) ?_
        rw [← hflip, ← TensorProductAlgebra.flip_mul]
        exact congrArg (TensorProductAlgebra.flip Q ls) (idemVal_mul _)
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
          (show ((tensorWith P).obj (idemProj (C := C) (D := D) hf hdeg a)).obj.carrier from x) =
        rightAct (op (TensorProductAlgebra.idem Q ls' s)) x := fun x => by
    show rightAct (TensorProductAlgebra.flipHom Q ls' (TensorProductAlgebra.idem Q ls' s)) x = _
    rw [show TensorProductAlgebra.flipHom Q ls' (TensorProductAlgebra.idem Q ls' s) =
        op (TensorProductAlgebra.idem Q ls' s) from
      (op_unop _).symm.trans (congrArg op (TensorProductAlgebra.flip_idem Q ls' s))]
  refine LinearEquiv.finrank_eq
    { toFun := fun x => ⟨fwd x.1, (hdegs n x.1 x.2.1).1, (hdegs n x.1 x.2.1).2,
        (hright _ _).symm.trans (congrArg fwd ((hes x.1).symm.trans x.2.2))⟩
      invFun := fun p => ⟨bwd p.1, ⟨AddSubgroup.subset_closure
        ⟨a, n - a, gen, (mem_deg_iff (C := C) (D := D) (hf := hf) (hdeg := hdeg) (a := a)).2 (by
            show 1 * f ∈ grading C Q D ls ν (a - a)
            rw [one_mul, sub_self]
            exact hdeg),
          (show P.carrier from p.1), p.2.1, add_sub_cancel a n, rfl⟩,
        (hes _).trans ((rightAct_tmul _ _ _).trans (congrArg (tmulHom _) p.2.2.2))⟩⟩
      left_inv := fun x => Subtype.ext (hbf x.1)
      right_inv := fun p => Subtype.ext ?_
      map_add' := fun x y => Subtype.ext (map_add fwd x.1 y.1)
      map_smul' := fun r x => Subtype.ext ?_ }
  · show fwd (rightAct (TensorProductAlgebra.flipHom Q ls' (algebraMap k _ r)) x.1) =
      algebraMap k (TensorProductAlgebra Q ls ν) r • fwd x.1
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply]
    exact (hright _ _).trans (P.central r _).symm
  · show TensorProductAlgebra.flip Q ls (1 * f) • (show P.carrier from p.1) = _
    rw [one_mul, hflip, hP]
    exact p.2.2.1

end Tensor

end KhovanovStudies.WebsterSMove

end
