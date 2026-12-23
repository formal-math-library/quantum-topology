import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Change
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.NormalQuotient.Main

/-!
# Finite cohomology of a quotient by normal elements

The classes that a regular family of normal elements gives have even degree, so the quotient has
finite cohomology over them.

## Main results

* `GarsideBaxter.FiniteGeneration.Pointed.hasFiniteCohomology_of_normalQuotient`.
-/

noncomputable section

universe u

open CategoryTheory Abelian Bialgebra
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k A H : Type u} [Field k] [Ring A] [Algebra k A] [Ring H] [HopfAlgebra k H]

/-- Graded finiteness under classes of even degree is finiteness over these classes. -/
theorem isFiniteOver_of_isGradedFinite {κ : Type*} {D : ℕ} (hD : Even D)
    {c : κ → Ext.{u} (trivialModule k H) (trivialModule k H) D} {V : ModuleCat.{u} H}
    (h : IsGradedFinite (classShift k (V := V) c)) :
    IsFiniteOver (fun i => (⟨D, hD, c i⟩ : EvenClass k H)) V := by
  obtain ⟨T, hTfin, hT⟩ := h
  let χ : κ → EvenClass k H := fun i => ⟨D, hD, c i⟩
  let f : (Σ n, Ext.{u} (trivialModule k H) V n) → ExtModule χ V :=
    fun x => ExtModule.of x.1 x.2
  let S := Submodule.span (MvPolynomial κ k) (f '' T)
  have hof : ∀ n (x : Ext.{u} (trivialModule k H) V n), ExtModule.of n x ∈ S := by
    refine hT (fun n => (S.restrictScalars k).comap (ExtModule.of n))
      (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) fun j n m hm x hx => ?_
    have hs := S.smul_mem (MvPolynomial.X j : MvPolynomial κ k) hx
    rw [ExtModule.X_smul_of] at hs
    change ExtModule.of m ((c j).comp x (show D + n = m by omega)) ∈ S
    rwa [show ExtModule.of (χ := χ) m ((c j).comp x (show D + n = m by omega)) =
      ExtModule.of (D + n) ((c j).comp x rfl) from of_comp_congr _ _ _ _]
  refine Module.finite_def.2 ⟨(hTfin.image f).toFinset, eq_top_iff.2 fun x _ => ?_⟩
  rw [Set.Finite.coe_toFinset]
  induction x using ExtModule.induction_on with
  | h0 => exact zero_mem _
  | hadd a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | hof n y => exact hof n y

/-- **A quotient by a regular family of normal elements has finite cohomology.** -/
theorem hasFiniteCohomology_of_normalQuotient [FiniteDimensional k H] {ι : Type*} [Fintype ι]
    (z : ι → A) (hz : IsRegularNormalFamily z) (π : A →ₐ[k] H)
    (hπ : IsQuotientByFamily z π Finset.univ)
    (hbase : ∀ η : H →ₐ[k] k, ModuleCat.HasFiniteExt k (η.comp π).augmentationModule) :
    HasFiniteCohomology k H := by
  classical
  obtain ⟨D, c, hD, hc⟩ := exists_classes hz hπ hbase
  have := Fintype.ofFinite (H →ₐ[k] k)
  let e := Fintype.equivFin (ι × (H →ₐ[k] k))
  refine ⟨_, fun i => ⟨D, hD, c (e.symm i)⟩, fun V hV => ?_⟩
  exact IsFiniteOver.mono (fun i => ⟨e i, by simp⟩)
    (isFiniteOver_of_isGradedFinite hD (hc V hV))

end GarsideBaxter.FiniteGeneration.Pointed

end
