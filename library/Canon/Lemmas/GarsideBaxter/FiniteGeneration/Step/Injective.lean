/-
Kernel modules make modules injective over a subalgebra.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Families
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.HomTensor
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Restrict
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.SimpleTest

/-!
# Reduction to modules injective over a subalgebra

Let `j : K → H` be a map of finite-dimensional Hopf algebras along which projective modules stay
projective, and `ψ` classes of `H` over whose pullbacks the cohomology of `K` is finite.  After
tensoring with their kernel modules every finite-dimensional module becomes injective over `K`,
so finiteness over classes `χ` for those modules gives finiteness over `χ` and `ψ` for all.

## Main results

* `GarsideBaxter.FiniteGeneration.injective_of_isFiniteOver_empty`.
* `GarsideBaxter.FiniteGeneration.isFiniteOver_sumElim_of_injective`.
-/

noncomputable section

universe u v w

open CategoryTheory Abelian Limits Bialgebra
open Coalgebra (comul)
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k K H : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring H] [HopfAlgebra k H]

/-- The internal hom is functorial in isomorphisms of its second argument. -/
def homObjCongr (X : ModuleCat.{u} K) {W W' : ModuleCat.{u} K} (e : W ≅ W') :
    homObj k X W ≅ homObj k X W' :=
  let φ : W ≃ₗ[k] W' := e.toLinearEquiv.restrictScalars k
  let E : homObj k X W ≃ₗ[K] homObj k X W' :=
    { ((homObjEquiv (k := k) X W).trans
        (((LinearEquiv.refl k X).arrowCongr φ).trans (homObjEquiv X W').symm)).toAddEquiv with
      map_smul' := fun a f => (homObjEquiv (k := k) X W').injective (LinearMap.ext fun x => by
        show φ (homTwist X W (comul a) (homObjEquiv X W f) x) =
          homTwist X W' (comul a) (φ.toLinearMap ∘ₗ homObjEquiv X W f) x
        generalize comul (R := k) a = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t t' h h' => simp only [map_add, LinearMap.add_apply, h, h']
        | tmul b c =>
          rw [homTwist_tmul_apply, homTwist_tmul_apply]
          exact e.toLinearEquiv.map_smul b _) }
  E.toModuleIso

variable [FiniteDimensional k K]

/-- **A module all whose twists have finite cohomology over no class is injective.** -/
theorem injective_of_isFiniteOver_empty {κ : Type w} [IsEmpty κ] (χ : κ → EvenClass k K)
    (M : ModuleCat.{u} K)
    (h : ∀ X : ModuleCat.{u} K, FiniteDimensional k X → IsFiniteOver χ (homObj k X M)) :
    Injective M := by
  classical
  obtain ⟨X₀, hX₀, htest⟩ := exists_test_module k K
  obtain ⟨G, hG⟩ := Module.finite_def.1 (h X₀ hX₀)
  let S := G.biUnion fun g => DFinsupp.support (g : ExtModule χ (homObj k X₀ M))
  refine injective_of_forall_ext_eq_zero (k := k) M (S.sup id + 1) fun n hn => htest M n fun x => ?_
  obtain ⟨y, rfl⟩ := extOfHomClass_surjective (k := k) n x
  suffices y = 0 by rw [this, map_zero]
  have hall : ∀ z ∈ Submodule.span (MvPolynomial κ k) (G : Set (ExtModule χ (homObj k X₀ M))),
      ExtModule.component n z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | mem g hg =>
      refine DFinsupp.notMem_support_iff.1 fun hmem => ?_
      have hle := Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨g, hg, hmem⟩ : n ∈ S)
      exact absurd hn (by simp only [id] at hle; lia)
    | smul p z _ hz =>
      rw [MvPolynomial.eq_C_of_isEmpty p, ← MvPolynomial.algebraMap_eq, algebraMap_smul, map_smul,
        hz, smul_zero]
  have := hall (ExtModule.of n y) (hG.symm ▸ Submodule.mem_top)
  rwa [ExtModule.component_of_self] at this

variable [FiniteDimensional k H]

/-- **The kernel-module induction.** If the cohomology of `K` is finite over the pullbacks of
classes `ψ` of positive degree of `H`, and that of `H` with values in modules injective over `K`
is finite over `χ`, then that of `H` with any finite-dimensional coefficients is finite over `χ`
and `ψ`. -/
theorem isFiniteOver_sumElim_of_injective (j : K →ₐc[k] H)
    (hproj : ∀ P : ModuleCat.{u} H, Projective P →
      Projective ((ModuleCat.restrictScalars (ringHomOf j)).obj P))
    {ι : Type v} [Finite ι] (χ : ι → EvenClass k H)
    (hinj : ∀ M : ModuleCat.{u} H, FiniteDimensional k M →
      Injective ((ModuleCat.restrictScalars (ringHomOf j)).obj M) → IsFiniteOver χ M)
    {s : ℕ} (ψ : Fin s → EvenClass k H) (hd : ∀ i, 0 < (ψ i).degree)
    (hK : ∀ W : ModuleCat.{u} K, FiniteDimensional k W → IsFiniteOver (fun i => (ψ i).comap j) W)
    (M : ModuleCat.{u} H) [FiniteDimensional k M] : IsFiniteOver (Sum.elim χ ψ) M := by
  suffices h : ∀ (M : ModuleCat.{u} H), FiniteDimensional k M →
      (∀ X : ModuleCat.{u} K, FiniteDimensional k X → IsFiniteOver (fun i => (ψ i).comap j)
        (homObj k X ((ModuleCat.restrictScalars (ringHomOf j)).obj M))) →
      IsFiniteOver (Sum.elim χ ψ) M from
    h M inferInstance fun X hX => hK _ inferInstance
  clear hK
  clear! M
  induction s with
  | zero =>
    intro M hM hA
    exact (hinj M hM (injective_of_isFiniteOver_empty _ _ hA)).mono fun i => ⟨.inl i, rfl⟩
  | succ s ih =>
    intro M hM hA
    obtain ⟨L, hL⟩ := exists_isClassKernel (ψ 0) (hd 0)
    have := hL.finiteDimensional
    have hLM : FiniteDimensional k ((tensorRightFunctor k M).obj L) :=
      finiteDimensional_tensorObj L M
    have htail : IsFiniteOver (Sum.elim χ fun i : Fin s => ψ i.succ)
        ((tensorRightFunctor k M).obj L) := by
      refine ih (fun i => ψ i.succ) (fun i => hd i.succ) _ hLM fun X hX => ?_
      have hfin : FiniteDimensional k
          (homObj k X ((ModuleCat.restrictScalars (ringHomOf j)).obj M)) := inferInstance
      refine ((hL.comap j hproj).isFiniteOver_drop
        (χ' := fun i : Fin s => (ψ i.succ).comap j) (show 0 < ((ψ 0).comap j).degree from hd 0)
        (fun i => ?_) (hA X hX)).of_iso
        (homTensorIso k _ X _ ≪≫ homObjCongr X (restrictTensorIso j L M).symm)
      cases i using Fin.cases with
      | zero => exact Or.inr rfl
      | succ i => exact Or.inl ⟨i, rfl⟩
    refine IsClassKernel.isFiniteOver_of_tensorObj (i := Sum.inr 0) hL (hd 0) (htail.mono ?_)
    rintro (i | i)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr i.succ, rfl⟩

end GarsideBaxter.FiniteGeneration
