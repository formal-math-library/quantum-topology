/-
Complexes on some strands with the variables of the other strands added.
-/
import Canon.Lemmas.Soergel.ExtendTensor
import Canon.Lemmas.Soergel.RightFreeTensor

/-!
# Crossings away from a block

Split the variables by a bijection `e : Fin r ⊕ Fin s ≃ Fin N`. A complex over `N` variables
extends one over the `s` variables of the right summand when it consists of polynomials in the
other `r` variables, each of which acts alike from both sides, with coefficients in the small
complex. The Rouquier complex of a word whose crossings all lie among those `s` strands is, up to
homotopy equivalence, such an extension of a complex that is free on the right.

## Main definitions

* `FoamCat.VariableExtension`: an extension by variables.

## Main results

* `FoamCat.VariableExtension.expand_comm`: maps are compared on the coefficients.
* `FoamCat.exists_variableExtension_rouquierEH`: words away from a block.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {r s N : ℕ}

/-- A property of exponents that holds at zero and survives raising one exponent by one holds for
all exponents. -/
theorem exponent_induction {p : (Fin r →₀ ℕ) → Prop} (h0 : p 0)
    (hs : ∀ l β, p β → p (β + Finsupp.single l 1)) (β : Fin r →₀ ℕ) : p β := by
  induction β using Finsupp.induction with
  | zero => exact h0
  | single_add a b f _ _ ih =>
    suffices h : ∀ b, p (Finsupp.single a b + f) from h b
    intro b
    induction b with
    | zero => simpa using ih
    | succ b ih' =>
      rw [Finsupp.single_add, add_right_comm]
      exact hs a _ ih'

/-- The complex `A` over `N` variables consists of the polynomials, with coefficients in the
complex `A'` over the variables of the right summand of `e`, in the variables of the left
summand, which act alike from both sides. -/
structure VariableExtension (e : Fin r ⊕ Fin s ≃ Fin N) (A' : BimoduleComplex k s)
    (A : BimoduleComplex k N) where
  /-- The polynomials with coefficients in `A'` as elements of `A`. -/
  expand : ((Fin r →₀ ℕ) →₀ A'.carrier) ≃ₗ[k] A.carrier
  /-- Raising an exponent is the right action of the variable. -/
  expand_add : ∀ l β a, expand (Finsupp.single (β + Finsupp.single l 1) a) =
    A.xr (e (Sum.inl l)) (expand (Finsupp.single β a))
  /-- The variables of the left summand act alike from both sides. -/
  xl_eq_xr : ∀ l x, A.xl (e (Sum.inl l)) x = A.xr (e (Sum.inl l)) x
  /-- The left actions on the constants. -/
  expand_xl : ∀ q a, expand (Finsupp.single 0 (A'.xl q a)) =
    A.xl (e (Sum.inr q)) (expand (Finsupp.single 0 a))
  /-- The right actions on the constants. -/
  expand_xr : ∀ q a, expand (Finsupp.single 0 (A'.xr q a)) =
    A.xr (e (Sum.inr q)) (expand (Finsupp.single 0 a))
  /-- The differential on the constants. -/
  expand_d : ∀ a, expand (Finsupp.single 0 (A'.d a)) = A.d (expand (Finsupp.single 0 a))
  /-- The bidegrees of the constants. -/
  expand_mem : ∀ p q a, a ∈ A'.piece p q → expand (Finsupp.single 0 a) ∈ A.piece p q

namespace VariableExtension

variable {e : Fin r ⊕ Fin s ≃ Fin N} {A' : BimoduleComplex k s} {A : BimoduleComplex k N}
  (E : VariableExtension e A' A)

/-- An element of `A'` as a constant in `A`. -/
def incl : A'.carrier →ₗ[k] A.carrier :=
  E.expand.toLinearMap ∘ₗ Finsupp.lsingle 0

/-- A map of `A` that commutes with the added variables is known on every monomial from its
values on the constants. -/
theorem expand_comm {F : Module.End k A'.carrier} {G : Module.End k A.carrier}
    (h0 : ∀ a, E.incl (F a) = G (E.incl a))
    (hG : ∀ l x, G (A.xr (e (Sum.inl l)) x) = A.xr (e (Sum.inl l)) (G x)) (β : Fin r →₀ ℕ)
    (a : A'.carrier) :
    E.expand (Finsupp.single β (F a)) = G (E.expand (Finsupp.single β a)) := by
  induction β using exponent_induction with
  | h0 => exact h0 a
  | hs l β ih => rw [E.expand_add, E.expand_add, hG, ih]

/-- Two linear maps out of `A` that agree on the monomials are equal. -/
theorem hom_ext {V : Type*} [AddCommGroup V] [Module k V] {f g : A.carrier →ₗ[k] V}
    (h : ∀ β a, f (E.expand (Finsupp.single β a)) = g (E.expand (Finsupp.single β a))) : f = g :=
  (LinearMap.cancel_right E.expand.surjective).mp (Finsupp.lhom_ext h)

/-- The constants keep the sign of the homological degree. -/
theorem incl_sign (a : A'.carrier) : E.incl (A'.sign a) = A.sign (E.incl a) := by
  refine LinearMap.congr_fun (f := E.incl ∘ₗ A'.sign) (g := A.sign ∘ₗ E.incl)
    (Internal.ext_of_isInternal (fun p : ℤ × ℤ => A'.piece p.1 p.2) A'.isInternal ?_) a
  rintro ⟨p, q⟩ a ha
  show E.incl (A'.sign a) = A.sign (E.incl a)
  rw [A'.sign_of_mem ha, map_smul]
  exact (A.sign_of_mem (E.expand_mem p q a ha)).symm

end VariableExtension

section Exponents

variable (e : Fin r ⊕ Fin s ≃ Fin N)

/-- Exponents of all variables as pairs of exponents of the two summands. -/
def splitExponents : (Fin r →₀ ℕ) × (Fin s →₀ ℕ) ≃ (Fin N →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.domCongr e).toEquiv

theorem splitExponents_apply_inl (p : (Fin r →₀ ℕ) × (Fin s →₀ ℕ)) (l : Fin r) :
    splitExponents e p (e (Sum.inl l)) = p.1 l := by
  simp [splitExponents]

theorem splitExponents_apply_inr (p : (Fin r →₀ ℕ) × (Fin s →₀ ℕ)) (q : Fin s) :
    splitExponents e p (e (Sum.inr q)) = p.2 q := by
  simp [splitExponents]

theorem splitExponents_add (p p' : (Fin r →₀ ℕ) × (Fin s →₀ ℕ)) :
    splitExponents e (p + p') = splitExponents e p + splitExponents e p' := by
  ext i
  obtain ⟨i, rfl⟩ := e.surjective i
  rcases i with l | q <;>
    simp [splitExponents_apply_inl, splitExponents_apply_inr]

theorem splitExponents_single_inl (l : Fin r) :
    splitExponents e (Finsupp.single l 1, 0) = Finsupp.single (e (Sum.inl l)) 1 := by
  ext i
  obtain ⟨i, rfl⟩ := e.surjective i
  rcases i with l' | q
  · rw [splitExponents_apply_inl]
    simp [Finsupp.single_apply]
  · rw [splitExponents_apply_inr]
    simp

theorem splitExponents_single_inr (q : Fin s) :
    splitExponents e (0, Finsupp.single q 1) = Finsupp.single (e (Sum.inr q)) 1 := by
  ext i
  obtain ⟨i, rfl⟩ := e.surjective i
  rcases i with l | q'
  · rw [splitExponents_apply_inl]
    simp
  · rw [splitExponents_apply_inr]
    simp [Finsupp.single_apply]

end Exponents

variable (k) in
/-- Polynomials in all variables as polynomials in those of the left summand with coefficients
polynomials in the others. -/
def splitPolynomials (e : Fin r ⊕ Fin s ≃ Fin N) :
    ((Fin r →₀ ℕ) →₀ MvPolynomial (Fin s) k) ≃ₗ[k] MvPolynomial (Fin N) k :=
  ((Finsupp.mapRange.linearEquiv (AddMonoidAlgebra.coeffLinearEquiv k)).trans
    ((Finsupp.curryLinearEquiv k).symm.trans (Finsupp.domLCongr (splitExponents e)))).trans
      (AddMonoidAlgebra.coeffLinearEquiv k).symm

theorem splitPolynomials_single (e : Fin r ⊕ Fin s ≃ Fin N) (β : Fin r →₀ ℕ) (α : Fin s →₀ ℕ)
    (c : k) : splitPolynomials k e (Finsupp.single β (MvPolynomial.monomial α c)) =
      MvPolynomial.monomial (splitExponents e (β, α)) c := by
  simp [splitPolynomials, MvPolynomial.monomial]

theorem splitPolynomials_add_single (e : Fin r ⊕ Fin s ≃ Fin N) (l : Fin r) (β : Fin r →₀ ℕ)
    (a : MvPolynomial (Fin s) k) :
    splitPolynomials k e (Finsupp.single (β + Finsupp.single l 1) a) =
      MvPolynomial.X (e (Sum.inl l)) * splitPolynomials k e (Finsupp.single β a) := by
  induction a using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [splitPolynomials_single, splitPolynomials_single, MvPolynomial.X,
      MvPolynomial.monomial_mul, one_mul, ← splitExponents_single_inl e, ← splitExponents_add]
    simp [add_comm]
  | add x y hx hy => simp only [Finsupp.single_add, map_add, hx, hy, mul_add]

theorem splitPolynomials_X_mul (e : Fin r ⊕ Fin s ≃ Fin N) (q : Fin s) (β : Fin r →₀ ℕ)
    (a : MvPolynomial (Fin s) k) :
    splitPolynomials k e (Finsupp.single β (MvPolynomial.X q * a)) =
      MvPolynomial.X (e (Sum.inr q)) * splitPolynomials k e (Finsupp.single β a) := by
  induction a using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, splitPolynomials_single,
      splitPolynomials_single, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
      ← splitExponents_single_inr e, ← splitExponents_add]
    simp
  | add x y hx hy => simp only [mul_add, Finsupp.single_add, map_add, hx, hy]

theorem splitPolynomials_rename (e : Fin r ⊕ Fin s ≃ Fin N) (a : MvPolynomial (Fin s) k) :
    splitPolynomials k e (Finsupp.single 0 a) = MvPolynomial.rename (e ∘ Sum.inr) a := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_apply, splitPolynomials_single, MvPolynomial.rename_monomial]
    congr 2
    ext i
    obtain ⟨i, rfl⟩ := e.surjective i
    rcases i with l | q <;> simp [splitExponents_apply_inl, splitExponents_apply_inr]
  | add x y hx hy => simp only [Finsupp.single_add, map_add, hx, hy]
  | mul_X x q hx =>
    rw [mul_comm, splitPolynomials_X_mul, hx, map_mul, MvPolynomial.rename_X]
    rfl

variable (k) in
/-- The regular bimodule over all variables extends the one over some of them. -/
def regularExtension (e : Fin r ⊕ Fin s ≃ Fin N) :
    VariableExtension e (regular k s) (regular k N) where
  expand := splitPolynomials k e
  expand_add l β a := splitPolynomials_add_single e l β a
  xl_eq_xr _ _ := rfl
  expand_xl q a := splitPolynomials_X_mul e q 0 a
  expand_xr q a := splitPolynomials_X_mul e q 0 a
  expand_d a := (congrArg _ (Finsupp.single_zero 0)).trans (map_zero (splitPolynomials k e))
  expand_mem p q a ha := by
    show splitPolynomials k e (Finsupp.single 0 a) ∈ if q = 0 then polyPiece k N p else ⊥
    change a ∈ if q = 0 then polyPiece k s p else ⊥ at ha
    split_ifs with h
    · rw [if_pos h] at ha
      refine (congrArg (· ∈ polyPiece k N p) (splitPolynomials_rename e a)).mpr ?_
      intro d hd
      obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
      rw [← ha hu]
      simp [Finsupp.weight, Finsupp.linearCombination_mapDomain, Function.comp_def]
    · rw [if_neg h] at ha
      obtain rfl : a = 0 := ha
      exact (congrArg _ (Finsupp.single_zero 0)).trans (map_zero (splitPolynomials k e))

variable {e : Fin r ⊕ Fin s ≃ Fin N}

/-- The coefficient of a difference of two derivatives does not change when variables are
added. -/
theorem eps_inr (i j q : Fin s) :
    eps k (e (Sum.inr i)) (e (Sum.inr j)) (e (Sum.inr q)) = eps k i j q := by
  simp [eps]

theorem eps_inl (i j : Fin s) (l : Fin r) :
    eps k (e (Sum.inr i)) (e (Sum.inr j)) (e (Sum.inl l)) = 0 :=
  eps_of_ne (by simp) (by simp)

namespace VariableExtension

variable {A' : BimoduleComplex k s} {A : BimoduleComplex k N} (E : VariableExtension e A' A)
  (i j : Fin s)

/-- The polynomials with coefficients triples as triples of elements. -/
def expandTriple : ((Fin r →₀ ℕ) →₀ (A'.carrier × A'.carrier) × A'.carrier) ≃ₗ[k]
    (A.carrier × A.carrier) × A.carrier :=
  (finsuppPairEquiv k (Fin r →₀ ℕ) (A'.carrier × A'.carrier) A'.carrier).symm.trans
    (((finsuppPairEquiv k (Fin r →₀ ℕ) A'.carrier A'.carrier).symm.trans
      (E.expand.prodCongr E.expand)).prodCongr E.expand)

theorem expandTriple_single (β : Fin r →₀ ℕ) (u : (A'.carrier × A'.carrier) × A'.carrier) :
    E.expandTriple (Finsupp.single β u) = ((E.expand (Finsupp.single β u.1.1),
      E.expand (Finsupp.single β u.1.2)), E.expand (Finsupp.single β u.2)) := by
  simp [expandTriple, finsuppPairEquiv]

/-- The model of a positive crossing of two of the variables of the right summand keeps an
extension. -/
def fp : VariableExtension e (Fp i j A') (Fp (e (Sum.inr i)) (e (Sum.inr j)) A) where
  expand := E.expandTriple
  expand_add l β u := by
    refine (E.expandTriple_single _ u).trans (Eq.trans ?_
      (congrArg ((Fp _ _ A).xr _) (E.expandTriple_single β u)).symm)
    rw [E.expand_add, E.expand_add, E.expand_add]
    rfl
  xl_eq_xr l u := by
    refine Fp.ext ?_ ?_ ?_
    · rw [Fp.p0_xl, Fp.p0_xr, eps_inl, zero_smul, add_zero, E.xl_eq_xr]
    · rw [Fp.p1_xl, Fp.p1_xr, eps_inl, zero_smul, add_zero, E.xl_eq_xr]
    · rw [Fp.p2_xl, Fp.p2_xr, E.xl_eq_xr]
  expand_xl q u := by
    refine (E.expandTriple_single 0 _).trans (Eq.trans ?_
      (congrArg ((Fp _ _ A).xl _) (E.expandTriple_single 0 u)).symm)
    refine Fp.ext ?_ ?_ ?_
    · refine Eq.trans ?_ (Fp.p0_xl _ _ _ _).symm
      show E.incl (Fp.p0 i j ((Fp i j A').xl q u)) = _
      rw [Fp.p0_xl, eps_inr, map_add, map_smul, map_sub, map_neg]
      simp only [incl, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
        E.expand_xl]
      rfl
    · refine Eq.trans ?_ (Fp.p1_xl _ _ _ _).symm
      show E.incl (Fp.p1 i j ((Fp i j A').xl q u)) = _
      rw [Fp.p1_xl, eps_inr, map_add, map_smul, map_add]
      simp only [incl, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
        E.expand_xl]
      rfl
    · exact E.expand_xl q _
  expand_xr q u := by
    refine (E.expandTriple_single 0 _).trans (Eq.trans ?_
      (congrArg ((Fp _ _ A).xr _) (E.expandTriple_single 0 u)).symm)
    exact Fp.ext (E.expand_xr q _) (E.expand_xr q _) (E.expand_xr q _)
  expand_d u := by
    refine (E.expandTriple_single 0 _).trans (Eq.trans ?_
      (congrArg (Fp _ _ A).d (E.expandTriple_single 0 u)).symm)
    refine Fp.ext (E.expand_d _) (E.expand_d _) ?_
    refine Eq.trans ?_ (Fp.p2_d _ _ _).symm
    show E.incl (Fp.p2 i j ((Fp i j A').d u)) = _
    rw [Fp.p2_d, map_sub, map_add]
    simp only [incl, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, E.expand_d,
      E.expand_xl]
    rfl
  expand_mem p q u hu := by
    refine (congrArg (· ∈ (Fp _ _ A).piece p q) (E.expandTriple_single 0 u)).mpr ?_
    have hu := (Fp.mem_piece_iff _ _ _ _ _).mp hu
    refine (Fp.mem_piece_iff _ _ _ _ _).mpr ?_
    exact ⟨E.expand_mem _ _ _ hu.1, E.expand_mem _ _ _ hu.2.1, E.expand_mem _ _ _ hu.2.2⟩

/-- The polynomials with coefficients triples, bracketed the other way, as triples of
elements. -/
def expandTriple' : ((Fin r →₀ ℕ) →₀ A'.carrier × A'.carrier × A'.carrier) ≃ₗ[k]
    A.carrier × A.carrier × A.carrier :=
  (finsuppPairEquiv k (Fin r →₀ ℕ) A'.carrier (A'.carrier × A'.carrier)).symm.trans
    (E.expand.prodCongr ((finsuppPairEquiv k (Fin r →₀ ℕ) A'.carrier A'.carrier).symm.trans
      (E.expand.prodCongr E.expand)))

theorem expandTriple'_single (β : Fin r →₀ ℕ) (u : A'.carrier × A'.carrier × A'.carrier) :
    E.expandTriple' (Finsupp.single β u) = (E.expand (Finsupp.single β u.1),
      E.expand (Finsupp.single β u.2.1), E.expand (Finsupp.single β u.2.2)) := by
  simp [expandTriple', finsuppPairEquiv]

/-- The model of a negative crossing of two of the variables of the right summand keeps an
extension. -/
def fm : VariableExtension e (Fm i j A') (Fm (e (Sum.inr i)) (e (Sum.inr j)) A) where
  expand := E.expandTriple'
  expand_add l β u := by
    refine (E.expandTriple'_single _ u).trans (Eq.trans ?_
      (congrArg ((Fm _ _ A).xr _) (E.expandTriple'_single β u)).symm)
    rw [E.expand_add, E.expand_add, E.expand_add]
    rfl
  xl_eq_xr l u := by
    refine Fm.ext ?_ ?_ ?_
    · rw [Fm.p0_xl, Fm.p0_xr, E.xl_eq_xr]
    · rw [Fm.p1_xl, Fm.p1_xr, eps_inl, zero_smul, add_zero, E.xl_eq_xr]
    · rw [Fm.p2_xl, Fm.p2_xr, eps_inl, zero_smul, add_zero, E.xl_eq_xr]
  expand_xl q u := by
    refine (E.expandTriple'_single 0 _).trans (Eq.trans ?_
      (congrArg ((Fm _ _ A).xl _) (E.expandTriple'_single 0 u)).symm)
    refine Fm.ext (E.expand_xl q _) ?_ ?_
    · refine Eq.trans ?_ (Fm.p1_xl _ _ _ _).symm
      show E.incl (Fm.p1 i j ((Fm i j A').xl q u)) = _
      rw [Fm.p1_xl, eps_inr, map_add, map_smul, map_sub, map_neg]
      simp only [incl, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
        E.expand_xl]
      rfl
    · refine Eq.trans ?_ (Fm.p2_xl _ _ _ _).symm
      show E.incl (Fm.p2 i j ((Fm i j A').xl q u)) = _
      rw [Fm.p2_xl, eps_inr, map_add, map_smul, map_add]
      simp only [incl, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
        E.expand_xl]
      rfl
  expand_xr q u := by
    refine (E.expandTriple'_single 0 _).trans (Eq.trans ?_
      (congrArg ((Fm _ _ A).xr _) (E.expandTriple'_single 0 u)).symm)
    exact Fm.ext (E.expand_xr q _) (E.expand_xr q _) (E.expand_xr q _)
  expand_d u := by
    refine (E.expandTriple'_single 0 _).trans (Eq.trans ?_
      (congrArg (Fm _ _ A).d (E.expandTriple'_single 0 u)).symm)
    refine Fm.ext ?_ ?_ ?_
    · refine Eq.trans ?_ (Fm.p0_d _ _ _).symm
      show E.incl (Fm.p0 i j ((Fm i j A').d u)) = _
      rw [Fm.p0_d, map_neg]
      exact congrArg Neg.neg (E.expand_d _)
    · refine Eq.trans ?_ (Fm.p1_d _ _ _).symm
      show E.incl (Fm.p1 i j ((Fm i j A').d u)) = _
      rw [Fm.p1_d, map_add, map_neg]
      simp only [incl, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, E.expand_d,
        E.expand_xl]
      rfl
    · refine Eq.trans ?_ (Fm.p2_d _ _ _).symm
      show E.incl (Fm.p2 i j ((Fm i j A').d u)) = _
      rw [Fm.p2_d, map_add]
      simp only [incl, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, E.expand_d]
      rfl
  expand_mem p q u hu := by
    refine (congrArg (· ∈ (Fm _ _ A).piece p q) (E.expandTriple'_single 0 u)).mpr ?_
    have hu := (Fm.mem_piece_iff _ _ _ _ _).mp hu
    refine (Fm.mem_piece_iff _ _ _ _ _).mpr ?_
    exact ⟨E.expand_mem _ _ _ hu.1, E.expand_mem _ _ _ hu.2.1, E.expand_mem _ _ _ hu.2.2⟩

end VariableExtension

/-- **Words away from a block.** The complex of a word whose crossings join strands of the right
summand, in their order, is up to homotopy equivalence an extension, by the variables of the left
summand, of a complex that is free on the right. -/
theorem exists_variableExtension_rouquierEH (e : Fin r ⊕ Fin s ≃ Fin N) :
    ∀ w : List (Fin (N - 1) × Bool),
      (∀ x ∈ w, ∃ i j : Fin s, lo N x.1 = e (Sum.inr i) ∧ hi N x.1 = e (Sum.inr j)) →
      ∃ (A' : BimoduleComplex k s) (A : BimoduleComplex k N), A'.RightFree ∧
        HtpyEquiv (rouquierEH k N w) A ∧ Nonempty (VariableExtension e A' A)
  | [], _ => ⟨_, _, RightFree.regular, HtpyEquiv.refl _, ⟨regularExtension k e⟩⟩
  | (x, b) :: w, h => by
    obtain ⟨A', A, hA, hw, ⟨E⟩⟩ := exists_variableExtension_rouquierEH e w
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨i, j, hi', hj'⟩ := h (x, b) List.mem_cons_self
    cases b
    · refine ⟨Fm i j A', Fm (lo N x) (hi N x) A, hA.Fm i j,
        htpyEquiv_negativeEH_tensor_of x hw, ?_⟩
      rw [hi', hj']
      exact ⟨E.fm i j⟩
    · refine ⟨Fp i j A', Fp (lo N x) (hi N x) A, hA.Fp i j,
        htpyEquiv_positiveEH_tensor_of x hw, ?_⟩
      rw [hi', hj']
      exact ⟨E.fp i j⟩

end FoamCat

end
