/-
The block of the other strands and the Alexander module of the link without a component.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.MultiFoxCyclic
import Canon.Lemmas.FurtherProofs.RationalSurgery.Burau.TrivialComponent

/-!
# The block of the other strands of a component of colour one

With the notation of `Canon.Lemmas.Burau.TrivialComponent`, let `G'` be the group presented by
the kept generators and the images of the Artin relators, with a surjection `ψ'` onto `A` that
gives the colours back.  Then the principal cofactor of the block of the other strands is
`ψ' x_q - 1` times an order of the Alexander module of `(G', ψ')` when two of the `ψ' x_b - 1` are
relatively prime (`Burau.associated_adjugate_submatrix_of_isRelPrime`), and it is such an order
when `ψ' x_q` generates `A` (`Burau.isOrder_adjugate_submatrix_of_generator`).
-/

open AddMonoidAlgebra

namespace FurtherProofs.RationalSurgery.Alexander

variable {α : Type*} [DecidableEq α] {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The free differentials are natural in the group of the colours. -/
theorem multiRow_comp (F : A →+ B) (χ : FreeGroup α →* Multiplicative A) (w : FreeGroup α)
    (j : α) :
    multiRow ((AddMonoidHom.toMultiplicative F).comp χ) w j =
      mapDomainRingHom ℤ F (multiRow χ w j) := by
  change multiHom ((AddMonoidHom.toMultiplicative F).comp χ) _ = mapDomainRingHom ℤ F (multiHom χ _)
  induction FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w) using
    MonoidAlgebra.induction_on with
  | of g =>
    rw [multiHom_of, multiHom_of, mapDomainRingHom_apply, mapDomain_single]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_zsmul, hx]

end FurtherProofs.RationalSurgery.Alexander

namespace FurtherProofs.RationalSurgery.Burau

open _root_.Alexander FurtherProofs.RationalSurgery.Alexander

variable {n o : ℕ} {A : Type*} [AddCommGroup A]

/-- The matrix of a braid word is natural in the group of the colours. -/
theorem foxMatrix_comp {B : Type*} [AddCommGroup B] (F : A →+ B)
    (w : List (Fin (n - 1) × Bool)) (χ : FreeGroup (Fin n) →* Multiplicative A) :
    foxMatrix w ((AddMonoidHom.toMultiplicative F).comp χ) =
      (mapDomainRingHom ℤ F).mapMatrix (foxMatrix w χ) :=
  Matrix.ext fun _ _ => multiRow_comp F χ _ _

variable (w : List (Fin (n - 1) × Bool)) (χ : FreeGroup (Fin n) →* Multiplicative A)
  {e : Fin o → Fin n} {G' : Type*} [Group G'] (π' : FreeGroup (Fin o) →* G')
  (ψ' : G' →* Multiplicative A) (hπ' : Function.Surjective π')
  (hker' : π'.ker = Subgroup.normalClosure
    (Set.range fun k => keepGen e (Braid.artinRelator w k)))
  (hψ' : Function.Surjective ψ') (hcomp : (ψ'.comp π').comp (keepGen e) = χ)
  (hχ : ∀ k, χ (Braid.artinRelator w k) = 1) (he : Function.Injective e)
  (hstable : ∀ k ∉ Set.range e, Braid.strandPerm w k ∉ Set.range e)

include hcomp in
/-- A generator outside the range has colour one. -/
theorem apply_eq_one_of_notMem {k : Fin n} (hk : k ∉ Set.range e) :
    χ (FreeGroup.of k) = 1 := by
  rw [← hcomp, MonoidHom.comp_apply, keepGen_of_notMem hk, map_one]

include hπ' hker' hcomp hχ he hstable in
/-- **The block of the other strands, several variables.**  If `ψ' x_b₀ - 1` and `ψ' x_b₁ - 1`
are relatively prime, the principal cofactor of the block at `b₀` is `ψ' x_b₀ - 1` times an order
of the Alexander module of `(G', ψ')`. -/
theorem associated_adjugate_submatrix_of_isRelPrime [IsDomain (AddMonoidAlgebra ℤ A)]
    [IsGCDMonoid (AddMonoidAlgebra ℤ A)] [IsNoetherianRing (AddMonoidAlgebra ℤ A)]
    {Δ : AddMonoidAlgebra ℤ A}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ A) (MultiModule ψ' hψ') Δ) (b₀ b₁ : Fin o)
    (hrel : IsRelPrime
      (single (ψ' (π' (FreeGroup.of b₀))).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ A)
      (single (ψ' (π' (FreeGroup.of b₁))).toAdd (1 : ℤ) - 1)) :
    Associated (((1 - foxMatrix w χ).submatrix e e).adjugate b₀ b₀)
      ((single (ψ' (π' (FreeGroup.of b₀))).toAdd (1 : ℤ) - 1) * Δ) := by
  obtain ⟨hd, hd'⟩ := (isOrder_multiModule_iff_of_isRelPrime _ π' ψ' hπ' hker' hψ'
    (FreeGroup.of b₀) (FreeGroup.of b₁) hrel Δ).1 hΔ
  have hspan := multiRel_keepGen_artinRelator w χ (ψ'.comp π') hcomp hχ he hstable
  unfold multiRel at hspan
  have hE : (multiMatrix (fun k => keepGen e (Braid.artinRelator w k))
        (ψ'.comp π')).elementaryIdeal 1 =
      ((1 - foxMatrix w χ).submatrix e e).elementaryIdeal 1 :=
    Matrix.elementaryIdeal_eq_of_linearEquiv _ _ (Submodule.quotEquivOfEq _ _ hspan) 1
  rw [hE] at hd hd'
  have haug : ∀ b, augVec (ψ'.comp π') b = augVec χ (e b) := fun b => by
    change (single ((ψ'.comp π') (FreeGroup.of b)).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ A) = _
    rw [← keepGen_of_apply he b, ← MonoidHom.comp_apply (ψ'.comp π'), hcomp]
    rfl
  have hs : Matrix.mulVec ((1 - foxMatrix w χ).submatrix e e) (augVec (ψ'.comp π')) = 0 := by
    funext c
    refine Eq.trans ?_ (congrFun (one_sub_foxMatrix_mulVec_augVec w χ hχ) (e c))
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, haug]
    refine Finset.sum_bij_ne_zero (fun b _ _ => e b) (fun _ _ _ => Finset.mem_univ _)
      (fun a _ _ a' _ _ h => he h) (fun k _ hk => ?_) (fun _ _ _ => rfl)
    by_cases hr : k ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hr
      exact ⟨b, Finset.mem_univ _, hk, rfl⟩
    · refine absurd ?_ hk
      have h1 : augVec χ k = 0 := by
        change (single (χ (FreeGroup.of k)).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ A) = 0
        rw [apply_eq_one_of_notMem χ π' ψ' hcomp hr, toAdd_one, ← one_def, sub_self]
      rw [h1, mul_zero]
  obtain _ | o := o
  · exact b₀.elim0
  · exact Matrix.associated_adjugate_of_isRelPrime _
      (fun b => multiRow χ (Braid.initialProd n n) (e b)) (augVec (ψ'.comp π'))
      (vecMul_submatrix_one_sub_foxMatrix w χ hχ he
        (fun _ hk => apply_eq_one_of_notMem χ π' ψ' hcomp hk) hstable)
      hs b₀ b₁ ((multiRow_initialProd χ n (e b₀)).1 (e b₀).isLt) hrel hd hd'

include hπ' hker' hcomp hχ he hstable in
/-- **The block of the other strands, one variable.**  If `ψ' x_b₀` generates `A` and is not
neutral, the principal cofactor of the block at `b₀` is an order of the Alexander module of
`(G', ψ')`. -/
theorem isOrder_adjugate_submatrix_of_generator [IsDomain (AddMonoidAlgebra ℤ A)] (b₀ : Fin o)
    (hgen : ∀ a : A, ∃ k : ℤ, a = k • (ψ' (π' (FreeGroup.of b₀))).toAdd)
    (hne : (single (ψ' (π' (FreeGroup.of b₀))).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ A) ≠ 0) :
    Module.IsOrderB (AddMonoidAlgebra ℤ A) (MultiModule ψ' hψ')
      (((1 - foxMatrix w χ).submatrix e e).adjugate b₀ b₀) :=
  isOrder_adjugate_of_generator _ π' ψ' hπ' hker' hψ' _
    (multiRel_keepGen_artinRelator w χ (ψ'.comp π') hcomp hχ he hstable) _
    (vecMul_submatrix_one_sub_foxMatrix w χ hχ he
      (fun _ hk => apply_eq_one_of_notMem χ π' ψ' hcomp hk) hstable)
    b₀ ((multiRow_initialProd χ n (e b₀)).1 (e b₀).isLt) hgen hne

end FurtherProofs.RationalSurgery.Burau
