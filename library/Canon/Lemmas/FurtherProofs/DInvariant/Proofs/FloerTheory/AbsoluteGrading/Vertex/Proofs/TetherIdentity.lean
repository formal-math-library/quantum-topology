import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.LinkingExponents
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.FrameTerm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.PlanarValue

/-!
# The term of a pure planar frame

A planar element that fixes every side moves the tether from the first sides by a cycle whose
class `z` is that of its words at these sides.  The number of this change is their diagonal
exponents less their exponents of the second sides.  The term of the element is the change of
the centred value by this change of tether, whichever framing is used.

## Main definitions

* `FloerTheory.AbsoluteGrading.tetherClass U`, `FloerTheory.AbsoluteGrading.tetherNumber U`: the
  class and the number.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.frameTerm_eq_tetherTerm`: the identity.
-/

open FreeGroup hiding map_mul map_inv map_one

open Braid FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore Matrix

open FurtherProofs.DInvariant.Surface.Johnson (genA genB wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {g : ℕ}

/-- The class of the change of tether with the words `U`. -/
def tetherClass (U : Fin (g * 2) → FreeGroup (Fin (g * 2))) : Vec g :=
  ∑ i, cl (sideHom g (U (sideA i)))

/-- The number of the change of tether with the words `U`. -/
def tetherNumber (U : Fin (g * 2) → FreeGroup (Fin (g * 2))) : ℤ :=
  (∑ i, letterExp (U (sideA i)) (sideA i)) - ∑ i, ∑ j, letterExp (U (sideA i)) (sideB j)

/-- A sum over the sides. -/
theorem sum_sides {M : Type*} [AddCommMonoid M] (f : Fin (g * 2) → M) :
    ∑ k, f k = (∑ i, f (sideA i)) + ∑ i, f (sideB i) := by
  rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  exact Finset.sum_add_distrib

/-- The class of a word in the sides. -/
theorem cl_sideHom_inl (u : FreeGroup (Fin (g * 2))) (i : Fin g) :
    cl (sideHom g u) (.inl i) = letterExp u (sideA i) - letterExp u (sideB i) := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of k =>
    obtain ⟨j, rfl | rfl⟩ := exists_eq_sideA_or_sideB k <;>
      simp [genA, genB, Pi.single_apply, sideA_injective.eq_iff, sideB_injective.eq_iff,
        sideA_ne_sideB, (sideA_ne_sideB _ _).symm, apply_ite Neg.neg]
  | inv_of k hk =>
    simp only [map_inv, cl_inv, Pi.neg_apply, hk, letterExp_inv]
    ring
  | mul u v hu hv =>
    simp only [map_mul, cl_mul, Pi.add_apply, hu, hv, letterExp_mul]
    ring

/-- The total exponent is the sum of the exponents. -/
theorem sideDegree_eq_sum (u : FreeGroup (Fin (g * 2))) :
    sideDegree u = ∑ q, letterExp u q := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of k => simp
  | inv_of k hk =>
    simp only [sideDegree, freeClass_inv, letterExp_inv, Finset.sum_neg_distrib] at hk ⊢
    rw [hk]
  | mul u v hu hv =>
    simp only [sideDegree, freeClass_mul, letterExp_mul, Finset.sum_add_distrib] at hu hv ⊢
    rw [hu, hv]

/-- The function of a word in the sides that the shifted homomorphism pairs with is its degree. -/
theorem formFun_sub_omega_sideHom (u : FreeGroup (Fin (g * 2))) :
    formFun (sideHom g u) - omega (fieldShift g) (cl (sideHom g u)) = sideDegree u := by
  induction u using FreeGroup.induction_on with
  | C1 => simp [formFun]
  | of k =>
    simpa [sideDegree] using formFun_sub_omega_conj (1 : FreeGroup (Fin (g * 2))) k
  | inv_of k hk =>
    simp only [sideDegree, map_inv, cl_inv, map_neg, freeClass_inv, formFun, quadraticLift_inv]
      at hk ⊢
    rw [← cl, omega_self, ← hk]
    ring
  | mul u v hu hv =>
    simp only [sideDegree, map_mul, formFun_mul, cl_mul, map_add, freeClass_mul,
      omega_cl_sideHom] at hu hv ⊢
    linear_combination hu + hv

/-- **The term of a pure planar frame is the change by its tether.** -/
theorem frameTerm_eq_tetherTerm {d : wordStabilizer g → ℚ} (hd : IsCoreFun 3 d)
    (hd₀ : ∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1))
    {x : planarStabilizer g} (hx : planarPerm g x = 1)
    {U : Fin (g * 2) → FreeGroup (Fin (g * 2))} (hU : IsFraming x U) :
    frameTerm d (x : wordStabilizer g) = tetherTerm (-fieldShift g)
      (frameWinding (x : wordStabilizer g) + fieldShift g) (tetherClass U) (tetherNumber U) := by
  set α : wordStabilizer g := (x : wordStabilizer g) with hα
  have hp : BraidGroup.toPerm (g * 2) (planarBraid g x) = 1 := hx
  have hc : IsConjugator (planarBraid g x) U := fun p => hU.artin_eq p
  have hsymm : ∀ p q, p ≠ q → letterExp (U p) q = letterExp (U q) p := fun p q hpq => by
    have := letterExp_sub_swap hc hpq
    simp only [hp, Equiv.Perm.one_apply, sub_self] at this
    omega
  -- the image of a second generator
  have hb : ∀ i, (α : Aut g) (genB i) =
      sideHom g (U (sideB i)) * genB i * (sideHom g (U (sideA i)))⁻¹ := fun i => by
    have := hU.conn_eq (sideB i)
    rwa [hx, Equiv.Perm.one_apply, sideConn_sideB, sideFlip_sideB] at this
  have hv : classMatrix (α : Aut g) *ᵥ fieldShift g = fieldShift g +
      ∑ i, (cl (sideHom g (U (sideB i))) - cl (sideHom g (U (sideA i)))) := by
    have hsum : fieldShift g = ∑ i : Fin g, (Pi.single (Sum.inr i) 1 : Vec g) := by
      funext p
      rcases p with j | j <;> simp [fieldShift, Pi.single_apply]
    rw [hsum, mulVec_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← cl_of, ← cl_apply, ← genB, hb]
    simp only [cl_mul, cl_inv]
    abel
  have hk : ∀ i, omega (windingCrossed α) (Pi.single (.inr i) 1) =
      sideDegree (U (sideB i)) - sideDegree (U (sideA i)) +
        omega (cl (sideHom g (U (sideB i)))) (Pi.single (.inr i) 1) +
        omega (cl (sideHom g (U (sideA i)))) (Pi.single (.inr i) 1) := fun i => by
    have hL : ∀ u, omega (windingCrossed α) (cl (sideHom g u)) = 0 := fun u => by
      have hm := (mem_vertexStabilizer_of_planar x).2
      rw [omega_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := hm j
      simp only [realVec, Int.cast_eq_zero] at this
      simp [cl_sideHom_inr, hα, this]
    have h := omega_windingCrossed α ((α : Aut g) (genB i))
    rw [MulAut.inv_apply_self, hb] at h
    have hinv : formFun (sideHom g (U (sideA i)))⁻¹ = -formFun (sideHom g (U (sideA i))) := by
      simp [formFun, quadraticLift_inv]
    rw [formFun_mul, formFun_mul, hinv] at h
    simp only [cl_mul, cl_inv, map_add, map_neg, LinearMap.add_apply, hL, omega_cl_sideHom,
      omega_swap (cl (sideHom g (U (sideA i)))) (cl (genB i))] at h
    have e1 := formFun_sub_omega_sideHom (U (sideB i))
    have e2 := formFun_sub_omega_sideHom (U (sideA i))
    simp only [genB, cl_of, formFun, quadraticLift_of] at h e1 e2 ⊢
    linarith
  -- everything in exponents
  have hA : ∀ u : FreeGroup (Fin (g * 2)), omega (cl (sideHom g u)) (fieldShift g) =
      (∑ j, letterExp u (sideA j)) - ∑ j, letterExp u (sideB j) := fun u => by
    simp [omega_apply, fieldShift, cl_sideHom_inr, cl_sideHom_inl, Finset.sum_sub_distrib]
  have hdeg : ∀ u : FreeGroup (Fin (g * 2)), sideDegree u =
      (∑ j, letterExp u (sideA j)) + ∑ j, letterExp u (sideB j) := fun u => by
    rw [sideDegree_eq_sum, sum_sides]
  have hm : (∑ i, ∑ j, letterExp (U (sideB i)) (sideA j)) =
      ∑ i, ∑ j, letterExp (U (sideA i)) (sideB j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      hsymm _ _ (sideA_ne_sideB _ _).symm
  have hd' : (∑ i, letterExp (U (sideB i)) (sideA i)) = ∑ i, letterExp (U (sideA i)) (sideB i) :=
    Finset.sum_congr rfl fun i _ => hsymm _ _ (sideA_ne_sideB _ _).symm
  have hkv : omega (windingCrossed α) (fieldShift g) =
      ∑ i, omega (windingCrossed α) (Pi.single (.inr i) 1) := by
    simp [omega_apply, fieldShift, Pi.single_apply]
  have hkx : omega (windingCrossed α) (classMatrix (α : Aut g) *ᵥ fieldShift g) =
      omega (windingCrossed α) (fieldShift g) := by
    have hm := (mem_vertexStabilizer_of_planar x).2
    rw [hv, map_add, add_eq_left, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [omega_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := hm j
    simp only [realVec, Int.cast_eq_zero] at this
    simp [cl_sideHom_inr, hα, this]
  have hz : omega (frameWinding α + fieldShift g) (tetherClass U) = 0 := by
    have hm := (mem_vertexStabilizer_of_planar x).2
    rw [omega_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := hm j
    simp only [realVec, Int.cast_eq_zero] at this
    rw [← hα] at this
    simp [tetherClass, frameWinding, hv, Finset.sum_apply, cl_sideHom_inr, this]
  have he : Multiplicative.toAdd (BraidGroup.exponentSum _ (planarBraid g x)) =
      (∑ p, sideDegree (U p)) - ∑ p, letterExp (U p) p := by
    rw [← sum_letterExp_eq_exponentSum hc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hite : ∀ q, (if p = q then 0 else letterExp (U p) q) =
        letterExp (U p) q - if p = q then letterExp (U p) q else 0 := fun q => by
      split_ifs <;> simp
    simp [hp, hite, sideDegree_eq_sum, Finset.sum_sub_distrib]
  rw [tetherTerm, frameTerm, hkx, vertexFun_eq_planarValue hd hd₀, planarValue_eq hU, he, hz]
  simp only [tetherClass, frameWinding, tetherNumber, hv, map_sum, map_add, map_sub, map_neg,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.coe_sum,
    Finset.sum_apply, omega_self, hkv, hk, hA, omega_single_inr, cl_sideHom_inl, hdeg, sum_sides,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hm, hd']
  push_cast
  ring

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
