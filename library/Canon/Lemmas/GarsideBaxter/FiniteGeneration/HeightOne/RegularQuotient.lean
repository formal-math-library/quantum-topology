/-
Quotients of `U(gl)` by the central family have finite cohomology over its classes.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Change
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HeightOne.PowerFamily
import Canon.Lemmas.Algebra.LeadingKoszul.Complex
import Canon.Lemmas.Homology.FiniteExt
import Canon.Lemmas.RingTheory.ExtAlgebra.RegularQuotient
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.DFinsupp.WellFounded

/-!
# Finiteness over the classes of the central family

The monomials in the elementary matrices are a leading basis of `U(gl)`, so each of its characters
has finite `Ext`.  For a Hopf algebra that is the quotient of `U(gl)` by the central family, every
finite-dimensional module is then finite over the classes of the members.

## Main definitions

* `GarsideBaxter.FiniteGeneration.glLeadingPBW`: the leading basis.
* `GarsideBaxter.FiniteGeneration.glMemberClass`: the classes of the members.

## Main results

* `GarsideBaxter.FiniteGeneration.hasFiniteExt_gl`: every character has finite `Ext`.
* `GarsideBaxter.FiniteGeneration.isFiniteOver_glMemberClass`: finiteness.
-/

noncomputable section

universe u

open MvPolynomial CategoryTheory Abelian CentralRegular Finsupp
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration

variable {k : Type u} [Field k] {m : Type} [Fintype m] [DecidableEq m]

/-- An element of an exponent acts on `1` by its monomial. -/
theorem glValue_glMonomial (a : (m × m) →₀ ℕ) :
    glValue k m (glMonomial k m a) = monomial a 1 :=
  (glValueEquiv k m).apply_symm_apply _

section Leading

variable {σ : Type u} [Fintype σ] [LinearOrder σ] (e : σ ≃ m × m)

/-- The exponent of a function on the names of the entries. -/
def entryExponent (α : σ → ℕ) : (m × m) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => α (e.symm v)

omit [DecidableEq m] [LinearOrder σ] in
/-- The degree of an exponent read on the entries. -/
theorem degree_entryExponent (α : σ → ℕ) : (entryExponent e α).degree = ∑ s, α s := by
  rw [Finsupp.degree_eq_sum]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- **The monomials in the elementary matrices are a leading basis.** -/
def glLeadingPBW : LeadingPBW k (UniversalEnvelopingAlgebra k (Matrix m m k)) σ PEmpty.{u + 1}
    (ℕ ×ₗ Lex (σ → ℕ)) where
  ord :=
    { toFun := fun α => toLex (∑ s, α s, toLex α)
      map_zero' := by simp
      map_add' := fun α β => by simp [Finset.sum_add_distrib]; rfl }
  ord_injective _ _ h := toLex.injective (congrArg Prod.snd (toLex.injective h))
  ord_zero_le α := by
    show toLex ((∑ s, (0 : σ → ℕ) s), toLex (0 : σ → ℕ)) ≤ toLex (∑ s, α s, toLex α)
    rcases eq_or_ne α 0 with rfl | hα
    · exact le_rfl
    · refine (Prod.Lex.toLex_lt_toLex.2 (.inl ?_)).le
      obtain ⟨s, hs⟩ := Function.ne_iff.1 hα
      simpa using Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨s, Finset.mem_univ s, Nat.pos_of_ne_zero hs⟩
  wellFounded := InvImage.wf _ (wellFounded_lt (α := ℕ ×ₗ Lex (σ → ℕ)))
  x α := glMonomial k m (entryExponent e α)
  K := 1
  twist _ _ := 1
  x_zero := by
    apply (glValueEquiv k m).injective
    rw [glMonomial, LinearEquiv.apply_symm_apply, glValueEquiv_apply, glValue_one]
    rw [show entryExponent e (0 : σ → ℕ) = 0 by ext; simp [entryExponent]]
    simp
  K_mul_x _ _ := by simp
  basis := ((basisMonomials (m × m) k).map (glValueEquiv k m).symm).reindex
    (((Finsupp.equivFunOnFinite.trans (Equiv.arrowCongr e.symm (Equiv.refl ℕ)))).trans
      (Equiv.prodUnique (σ → ℕ) (PEmpty.{u + 1} → ℤ)).symm)
  basis_apply p := by
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply, MonoidHom.one_apply, mul_one]
    rw [glMonomial, coe_basisMonomials]
    rfl
  x_mul α β := by
    classical
    refine ⟨1, one_ne_zero, ?_⟩
    have h := (leadsTo_glMonomial (k := k) (entryExponent e α)).mul
      (leadsTo_glMonomial (k := k) (entryExponent e β))
    have hadd : entryExponent e α + entryExponent e β = entryExponent e (α + β) := by
      ext v
      simp [entryExponent]
    rw [monomial_mul, mul_one, hadd, degree_entryExponent, degree_entryExponent,
      ← Finset.sum_add_distrib] at h
    rw [one_smul, (Module.Basis.mem_span_image _)]
    intro q hq
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Module.Basis.repr_reindex,
      Finsupp.mapDomain_equiv_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm, map_sub, glValueEquiv_apply, glValueEquiv_apply,
      glValue_glMonomial (entryExponent e (α + β))] at hq
    have hdeg := h.1 (show _ ∈ (glValue k m _ - monomial (entryExponent e (α + β)) 1).support from
      MvPolynomial.mem_support_iff.2 (by rw [MvPolynomial.coeff_sub]; exact hq))
    show toLex (∑ s, q.1 s, toLex q.1) < toLex (∑ s, (α + β) s, toLex (α + β))
    refine Prod.Lex.toLex_lt_toLex.2 (.inl ?_)
    show ∑ s, q.1 s < ∑ s, (α s + β s)
    rw [← degree_entryExponent e]
    exact hdeg

end Leading

/-- Every character of `U(gl)` has finite `Ext`. -/
theorem hasFiniteExt_gl (ε : UniversalEnvelopingAlgebra k (Matrix m m k) →ₐ[k] k) :
    ModuleCat.HasFiniteExt k ε.augmentationModule :=
  (glLeadingPBW (σ := ULift.{u} (Fin (Fintype.card (m × m))))
    (Equiv.ulift.trans (Fintype.equivFin (m × m)).symm)).hasFiniteExt_augmentationModule ε
      fun _ => map_one ε

variable {H : Type u} [Ring H] [HopfAlgebra k H] {p : ℕ} [Fact p.Prime] [CharP k p]
  {π : UniversalEnvelopingAlgebra k (Matrix m m k) →ₐ[k] H} (hπ : IsQuotientBy
      (glCentralFamily k m p) π Finset.univ)

/-- The augmentation as a map to the trivial module. -/
def counitHom : ModuleCat.of H H ⟶ Bialgebra.trivialModule k H :=
  ModuleCat.ofHom (X := H) (Y := Bialgebra.trivialModule k H)
    (Bialgebra.counitAlgHom k H).augmentationLinearMap

/-- The counit onto the trivial module is an epimorphism. -/
instance : Epi (counitHom (k := k) (H := H)) :=
  (ModuleCat.epi_iff_surjective _).2 fun c =>
    ⟨algebraMap k H (Bialgebra.trivialModuleEquiv k H c),
      (Bialgebra.counitAlgHom k H).commutes (Bialgebra.trivialModuleEquiv k H c)⟩

/-- The class of a member of the central family. -/
def glMemberClass (v : m × m) : EvenClass k H :=
  ⟨2, even_two, memberClass (s := Finset.univ) counitHom (isRegularFamily_glCentralFamily p) hπ
    (Finset.mem_univ v)⟩

/-- **Every finite-dimensional module is finite over the classes of the members.** -/
theorem isFiniteOver_glMemberClass (V : ModuleCat.{u} H) [FiniteDimensional k V] :
    IsFiniteOver (glMemberClass hπ) V := by
  have hA : ModuleCat.HasFiniteExt k
      ((ModuleCat.restrictScalars π.toRingHom).obj (Bialgebra.trivialModule k H)) :=
    (hasFiniteExt_gl ((Bialgebra.counitAlgHom k H).comp π)).of_iso (Iso.refl _)
  have := Bialgebra.finiteDimensional_restrictScalars π V
  obtain ⟨hfin, N, hN⟩ := hA _ this
  have hcomm : ∀ i j (hi : i ∈ Finset.univ) (hj : j ∈ Finset.univ),
      (memberClass counitHom (isRegularFamily_glCentralFamily p) hπ hi).comp
          (memberClass counitHom (isRegularFamily_glCentralFamily p) hπ hj) (rfl : 2 + 2 = 4) =
        (memberClass counitHom (isRegularFamily_glCentralFamily p) hπ hj).comp
          (memberClass counitHom (isRegularFamily_glCentralFamily p) hπ hi) rfl := fun i j _ _ =>
    (glMemberClass hπ i).comp_comm (glMemberClass hπ j)
  have h := extFiniteUnder_memberClass counitHom (isRegularFamily_glCentralFamily p) hπ hcomm
    (V := V) (.of_finite _ N hfin fun n hn x => @Subsingleton.elim _ (hN n hn) x 0)
  obtain ⟨n, d, g, hg⟩ := h
  exact isFiniteOver_of_extFiniteUnder ⟨n, d, g, fun P h₁ h₂ h₃ h₄ h₅ =>
    hg P h₁ h₂ h₃ h₄ fun i => h₅ i.1⟩

end GarsideBaxter.FiniteGeneration

end
