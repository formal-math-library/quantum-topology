/-
The cancellation of a matching, by matrices in the proofs and officially.
-/
import Canon.Lemmas.Homology.MatchingHomotopy
import Canon.Published.Homology.EliminationEquiv
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cancellation of a matching in a complex with a finite basis

In the proofs a complex with a finite basis is a square matrix with square zero that acts on row
vectors.  Some pairs of basis elements are matched, and the block of the matrix from the sources of
the pairs to their targets is diagonal with invertible entries.  This is a Gaussian elimination in
the official sense, and all maps of the cancellation are the official ones.

## Main definitions

* `Published2.Links.ComplexMatching.complex A`: the complex of the matrix `A`.
* `Published2.Links.ComplexMatching.elimination`: the official elimination.

## Main results

* `Published2.Links.ComplexMatching.homotopy_eq`: the homotopies agree.
* `Published2.Links.ComplexMatching.projection_eq`: the projections agree.
* `Published2.Links.ComplexMatching.reduced_eq`: the differentials that are left agree.
* `Published2.Links.ComplexMatching.ofMatching_eq`: the homotopy equivalences agree.
-/

noncomputable section

open CategoryTheory Limits Homology Homology.LabelledHtpyEquiv

namespace Published2.Links.ComplexMatching

universe u v

variable {R : Type u} [CommRing R] {G H K U W : Type v} [Fintype G] [Fintype H] [Fintype U]
  [Fintype W]

/-- The linear map of a matrix that acts on row vectors. -/
def lin (M : Matrix G H R) : ModuleCat.of R (G → R) ⟶ ModuleCat.of R (H → R) :=
  ModuleCat.ofHom M.vecMulLinear

omit [Fintype H] in
/-- The linear map of a sum of matrices. -/
theorem lin_add (M N : Matrix G H R) : lin (M + N) = lin M + lin N :=
  ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_add M N v)

omit [Fintype H] in
/-- The linear map of a difference of matrices. -/
theorem lin_sub (M N : Matrix G H R) : lin (M - N) = lin M - lin N :=
  ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_sub M N v)

omit [Fintype H] in
/-- The linear map of the matrix zero. -/
theorem lin_zero : lin (0 : Matrix G H R) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_zero v)

/-- The linear map of a product of matrices. -/
theorem lin_mul (M : Matrix G H R) (N : Matrix H K R) : lin (M * N) = lin M ≫ lin N :=
  ModuleCat.hom_ext (LinearMap.ext fun v => (Matrix.vecMul_vecMul v M N).symm)

variable [DecidableEq G]

/-- The linear map of the identity matrix. -/
theorem lin_one : lin (1 : Matrix G G R) = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_one v)

/-- A matrix with square zero as a complex with one term. -/
def complex (A : Matrix G G R) (hA : A * A = 0) :
    HomologicalComplex (ModuleCat.{max v u} R) (ComplexShape.refl Unit) where
  X _ := ModuleCat.of R (G → R)
  d _ _ := lin A
  shape _ _ h := (h rfl).elim
  d_comp_d' _ _ _ _ _ := by rw [← lin_mul, hA, lin_zero]

/-- The inclusion of the vectors on some of the generators. -/
def incl {X : Type v} [Fintype X] (a : X → G) :
    ModuleCat.of R (X → R) ⟶ ModuleCat.of R (G → R) :=
  lin ((1 : Matrix G G R).submatrix a id)

/-- The projection to the vectors on some of the generators. -/
def proj {X : Type v} (a : X → G) : ModuleCat.of R (G → R) ⟶ ModuleCat.of R (X → R) :=
  lin ((1 : Matrix G G R).submatrix id a)

/-- The inclusion of some generators followed by the projection to others. -/
theorem incl_proj {X Y : Type v} [Fintype X] (a : X → G) (b : Y → G) :
    incl (R := R) a ≫ proj b = lin ((1 : Matrix G G R).submatrix a b) := by
  rw [incl, proj, ← lin_mul]
  congr 1
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Projecting to the included generators gives the identity. -/
theorem incl_proj_self {X : Type v} [Fintype X] {a : X → G} (ha : Function.Injective a) :
    incl (R := R) a ≫ proj a = 𝟙 _ := by
  classical
  rw [incl_proj, Matrix.submatrix_one a ha, lin_one]

/-- Projecting to other generators than the included ones gives zero. -/
theorem incl_proj_of_ne {X Y : Type v} [Fintype X] {a : X → G} {b : Y → G}
    (h : ∀ x y, a x ≠ b y) : incl (R := R) a ≫ proj b = 0 := by
  rw [incl_proj, ← lin_zero]
  congr 1
  ext x y
  exact Matrix.one_apply_ne (h x y)

/-- The vectors on all generators are the sums of vectors on the sources, on the targets and on the
other generators. -/
def split (e : U ⊕ U ⊕ W ≃ G) : ModuleCat.of R (G → R) ≅
    ModuleCat.of R (U → R) ⊞ ModuleCat.of R (U → R) ⊞ ModuleCat.of R (W → R) where
  hom := biprod.lift (proj fun k => e (Sum.inl k)) (biprod.lift
    (proj fun k => e (Sum.inr (Sum.inl k))) (proj fun w => e (Sum.inr (Sum.inr w))))
  inv := biprod.desc (incl fun k => e (Sum.inl k)) (biprod.desc
    (incl fun k => e (Sum.inr (Sum.inl k))) (incl fun w => e (Sum.inr (Sum.inr w))))
  hom_inv_id := by
    classical
    rw [biprod.lift_desc, biprod.lift_desc, ← add_assoc]
    simp only [proj, incl, ← lin_mul, ← lin_add]
    rw [sum_projections, lin_one]
  inv_hom_id := by
    have h₁ : Function.Injective fun k => e (Sum.inl k) := e.injective.comp Sum.inl_injective
    have h₂ : Function.Injective fun k => e (Sum.inr (Sum.inl k)) :=
      e.injective.comp (Sum.inr_injective.comp Sum.inl_injective)
    have h₃ : Function.Injective fun w => e (Sum.inr (Sum.inr w)) :=
      e.injective.comp (Sum.inr_injective.comp Sum.inr_injective)
    refine biprod.hom_ext' _ _ ?_ (biprod.hom_ext' _ _ ?_ ?_)
    all_goals refine biprod.hom_ext _ _ ?_ (biprod.hom_ext _ _ ?_ ?_)
    all_goals simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst,
      biprod.lift_snd, Category.assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
      biprod.inr_snd, Category.comp_id, zero_comp, comp_zero]
    all_goals first
      | exact incl_proj_of_ne fun _ _ h => by simpa using e.injective h
      | exact incl_proj_self (by assumption)

/-- The four maps of the decomposition that the cancellation uses. -/
theorem split_spec (e : U ⊕ U ⊕ W ≃ G) :
    biprod.inl ≫ (split (R := R) e).inv = incl (fun k => e (Sum.inl k)) ∧
      (split (R := R) e).hom ≫ biprod.snd ≫ biprod.fst = proj (fun k => e (Sum.inr (Sum.inl k))) ∧
      biprod.inr ≫ biprod.inr ≫ (split (R := R) e).inv =
        incl (fun w => e (Sum.inr (Sum.inr w))) ∧
      (split (R := R) e).hom ≫ biprod.snd ≫ biprod.snd =
        proj (fun w => e (Sum.inr (Sum.inr w))) := by
  simp [split]

variable [DecidableEq U] {A : Matrix G G R} (hA : A * A = 0) (e : U ⊕ U ⊕ W ≃ G) (ε : U → Rˣ)
  (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = if k = k' then (ε k : R) else 0)

omit [Fintype W] in
include hε in
/-- The block of the differential from the sources to the targets is diagonal. -/
theorem block_eq : incl (fun k => e (Sum.inl k)) ≫ lin A ≫ proj (fun k => e (Sum.inr (Sum.inl k))) =
    lin (Matrix.diagonal fun k => (ε k : R)) := by
  rw [← source_mul_mul_target hε, lin_mul, lin_mul, Category.assoc]
  rfl

omit [Fintype W] in
include hε in
/-- The inverse of the block of the differential from the sources to the targets. -/
theorem block_inverse : (incl (fun k => e (Sum.inl k)) ≫ lin A ≫
    proj fun k => e (Sum.inr (Sum.inl k))) ≫
      lin (Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)) = 𝟙 _ := by
  rw [block_eq e ε hε, ← lin_mul, Matrix.diagonal_mul_diagonal, ← lin_one]
  simp

include hε in
/-- The block of the differential from the sources to the targets is invertible. -/
theorem isIso_block : IsIso (biprod.inl ≫ (split e).inv ≫ lin A ≫ (split e).hom ≫ biprod.snd ≫
    biprod.fst) := by
  rw [← Category.assoc, (split_spec e).1, (split_spec e).2.1]
  refine ⟨_, block_inverse e ε hε, ?_⟩
  rw [block_eq e ε hε, ← lin_mul, Matrix.diagonal_mul_diagonal, ← lin_one]
  simp

/-- **The official elimination** on a complex with matched generators: the sources, the targets and
the other generators, with invertible entries of the differential between matched generators. -/
def elimination : Published.Homology.GaussianElimination (complex A hA) where
  source _ := ModuleCat.of R (U → R)
  target _ := ModuleCat.of R (U → R)
  rest _ := ModuleCat.of R (W → R)
  split _ := split e
  isIso _ _ _ := isIso_block e ε hε
  isZero_source _ h := (h () rfl).elim
  isZero_target _ h := (h () rfl).elim

/-- The inverse of the block of the differential from the sources to the targets is the official
one. -/
theorem phiInv_eq : (elimination hA e ε hε).phiInv () () =
    lin (Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)) := by
  let S := elimination hA e ε hε
  have : IsIso (S.phi () ()) := S.isIso () () rfl
  refine (dif_pos this).trans (IsIso.inv_eq_of_hom_inv_id ?_)
  refine Eq.trans (congrArg (· ≫ _) ?_) (block_inverse e ε hε)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg₂ (· ≫ lin A ≫ ·) (split_spec e).1 (split_spec e).2.1)

/-- The homotopy of a matching in the proofs is the official one, for every matching with
invertible entries: the inverse of the cancelled block. -/
theorem homotopy_eq : (elimination hA e ε hε).projTarget () ≫ (elimination hA e ε hε).phiInv () () ≫
    (elimination hA e ε hε).inclSource () = lin (matchingHtpy e ε) := by
  rw [phiInv_eq, matchingHtpy, lin_mul, lin_mul, Category.assoc]
  exact congrArg₂ (· ≫ lin (Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)) ≫ ·)
    (split_spec e).2.1 (split_spec e).1

/-- The projection of a matching in the proofs is the official one, for every matching with
invertible entries. -/
theorem projection_eq :
    (elimination hA e ε hε).homotopyEquiv.hom.f () = lin (matchingHom A e ε) := by
  let S := elimination hA e ε hε
  have h₁ : S.projTarget () ≫ S.phiInv () () ≫ S.inclSource () = lin (matchingHtpy e ε) :=
    homotopy_eq hA e ε hε
  have h₂ : S.projRest () = proj fun w => e (Sum.inr (Sum.inr w)) := (split_spec e).2.2.2
  have h₃ : S.homotopyEquiv.hom.f () = S.projRest () -
      (S.projTarget () ≫ S.phiInv () () ≫ S.inclSource ()) ≫ lin A ≫ S.projRest () := by
    simp only [Category.assoc]
    exact congrArg (fun m => S.projRest () - S.projTarget () ≫ S.phiInv () () ≫ m) (S.mu_eq () ())
  refine h₃.trans ?_
  rw [h₁, h₂, matchingHom, lin_mul, lin_sub, lin_mul, lin_one, Preadditive.sub_comp,
    Category.id_comp, Category.assoc]
  rfl

/-- The inclusion of a matching in the proofs is the official one, for every matching with
invertible entries. -/
theorem inclusion_eq :
    (elimination hA e ε hε).homotopyEquiv.inv.f () = lin (matchingInv A e ε) := by
  let S := elimination hA e ε hε
  have h₁ : S.projTarget () ≫ S.phiInv () () ≫ S.inclSource () = lin (matchingHtpy e ε) :=
    homotopy_eq hA e ε hε
  have h₂ : S.inclRest () = incl fun w => e (Sum.inr (Sum.inr w)) := (split_spec e).2.2.1
  have h₃ : S.homotopyEquiv.inv.f () = S.inclRest () -
      S.inclRest () ≫ lin A ≫ S.projTarget () ≫ S.phiInv () () ≫ S.inclSource () := by
    refine (congrArg (fun l => S.inclRest () - l ≫ S.phiInv () () ≫ S.inclSource ())
      (S.lam_eq () ())).trans ?_
    simp only [Category.assoc]
    rfl
  refine h₃.trans ((congrArg₂ (fun (h : ModuleCat.of R (G → R) ⟶ ModuleCat.of R (G → R))
    (r : ModuleCat.of R (W → R) ⟶ ModuleCat.of R (G → R)) => r - r ≫ lin A ≫ h) h₁ h₂).trans ?_)
  rw [matchingInv, lin_mul, lin_sub, lin_mul, lin_one, Preadditive.comp_sub, Category.comp_id]
  rfl

variable {B : Matrix W W R}
  (hB : ∀ w w', B w w' = A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
    ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * (((ε k)⁻¹ : Rˣ) : R) *
      A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))))

include hB in
/-- What is left of the differential in the proofs is the differential of the official reduced
complex. -/
theorem reduced_eq : (elimination hA e ε hε).reducedComplex.d () () = lin B := by
  classical
  let F := (elimination hA e ε hε).homotopyEquiv
  have h₁ : F.inv.f () ≫ (complex A hA).d () () ≫ F.hom.f () =
      (elimination hA e ε hε).reducedComplex.d () () := by
    rw [← Category.assoc, F.inv.comm, Category.assoc]
    exact (congrArg (_ ≫ ·) ((elimination hA e ε hε).contraction.incl_proj ())).trans
      (Category.comp_id _)
  rw [← h₁, eq_matchingInv_mul_mul hε hB, lin_mul, lin_mul, Category.assoc]
  exact congrArg₂ (fun (i : ModuleCat.of R (W → R) ⟶ ModuleCat.of R (G → R))
    (p : ModuleCat.of R (G → R) ⟶ ModuleCat.of R (W → R)) => i ≫ lin A ≫ p)
    (inclusion_eq hA e ε hε) (projection_eq hA e ε hε)

/-- **Cancellation of a matching.**  The homotopy equivalence of the proofs, for every complex with
a finite basis and every matching with invertible entries, is the official one: the chain maps in
both directions and the two homotopies agree, up to the conventional sign of the homotopies. -/
theorem ofMatching_eq [Nontrivial R] [DecidableEq W] {L : Type*} {lab : G → L} {ht : G → ℤ}
    (hAs : Supported A fun g g' => lab g = lab g' ∧ ht g' = ht g + 1) {labW : W → L} {htW : W → ℤ}
    (hlab : ∀ w, lab (e (Sum.inr (Sum.inr w))) = labW w)
    (hht : ∀ w, ht (e (Sum.inr (Sum.inr w))) = htW w) :
    let E := ofMatching hA hAs e ε hε B hB hlab hht
    let F := (elimination hA e ε hε).homotopyEquiv
    F.hom.f () = lin E.hom ∧ F.inv.f () = lin E.inv ∧
      F.homotopyHomInvId.hom () () = -lin E.htpy ∧ F.homotopyInvHomId.hom () () = -lin E.htpy' := by
  refine ⟨projection_eq hA e ε hε, inclusion_eq hA e ε hε,
    congrArg Neg.neg (homotopy_eq hA e ε hε), ?_⟩
  exact (neg_zero.symm.trans (congrArg Neg.neg lin_zero.symm) :
    (0 : ModuleCat.of R (W → R) ⟶ ModuleCat.of R (W → R)) = -lin (0 : Matrix W W R))

end Published2.Links.ComplexMatching
