/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FoamCategories.Webster.DerivedCategory

/-!
# The pieces of the cohomology are cut from the cohomology

`FoamCat.Webster.cohomology` cuts the piece `(e(s) -)_j` from a complex of graded modules and takes
the cohomology of what is left.  As this piece is an exact functor, that is the piece
`(e(s) H^i X)_j` of the cohomology of the complex, a graded module.

## Main results

* `FoamCat.Webster.nonempty_cohomology_iso`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace GradedModuleCatB

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜]

/-- A sequence of graded modules that is exact in their category is exact. -/
theorem exists_apply_eq_of_exact {S : ShortComplex (GradedModuleCatB 𝒜)} (hS : S.Exact) {x : S.X₂}
    (hx : S.g.1 x = 0) : ∃ y, S.f.1 y = x := by
  obtain ⟨M, π, _, y, h⟩ := S.exact_iff_exact_up_to_refinements.1 hS (kernelι S.g)
    (kernelι_comp S.g)
  obtain ⟨z, hz⟩ := surjective_of_epi_hom π ⟨x, hx⟩
  refine ⟨y.1 z, ?_⟩
  have h := congrArg (fun f : M ⟶ S.X₂ => f.1 z) h
  exact h.symm.trans (congrArg (kernelι S.g).1 hz)

variable (k 𝒜) in
/-- A graded module with its structure of a vector space. -/
def toVector : GradedModuleCatB 𝒜 ⥤ ModuleCat.{u} k :=
  { obj := fun M => ModuleCat.of A M, map := fun f => ModuleCat.ofHom f.1 : GradedModuleCatB 𝒜 ⥤
      ModuleCat.{u} A } ⋙ ModuleCat.restrictScalars (algebraMap k A)

/-- The degree `j` part of `e M`, for an idempotent `e` of the algebra and a graded module `M`. -/
def cutSubspace (e : A) (j : ℤ) (M : GradedModuleCatB 𝒜) : Submodule k ((toVector k 𝒜).obj M) where
  carrier := {x : M | x ∈ M.deg j ∧ e • x = x}
  zero_mem' := ⟨(M.deg j).zero_mem, smul_zero (A := M) _⟩
  add_mem' {x y} hx hy := ⟨(M.deg j).add_mem hx.1 hy.1,
    (smul_add (A := M) _ _ _).trans (congrArg₂ (· + ·) hx.2 hy.2)⟩
  smul_mem' r x hx := by
    refine ⟨?_, ?_⟩
    · have h := M.smul_mem (SetLike.algebraMap_mem_graded 𝒜 r) hx.1
      rwa [zero_add] at h
    · exact (smul_algebraMap_smul M r e x).trans (congrArg (algebraMap k A r • ·) hx.2)

variable (k 𝒜) in
/-- The functor that cuts the degree `j` part of `e M` from a graded module `M`. -/
def cut (e : A) (j : ℤ) : GradedModuleCatB 𝒜 ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k (cutSubspace e j M)
  map f := ModuleCat.ofHom (((toVector k 𝒜).map f).hom.restrict fun _ hx =>
    ⟨f.2 j _ hx.1, (map_smul f.1 _ _).symm.trans (congrArg f.1 hx.2)⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (e : A) (j : ℤ) : (cut k 𝒜 e j).Additive where
  map_add := rfl

/-- The cut by an idempotent of degree zero is exact. -/
theorem preservesHomology_cut {e : A} (he : IsIdempotentElem e) (he0 : e ∈ 𝒜 0) (j : ℤ) :
    (cut k 𝒜 e j).PreservesHomology :=
  ((Functor.exact_tfae (cut k 𝒜 e j)).out 1 2).1 fun S hS => by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y, hy⟩ := exists_apply_eq_of_exact hS (x := x.1) (congrArg Subtype.val hx)
    refine ⟨⟨(e • GradedModule.component S.X₁.isInternal j y : S.X₁), ?_, ?_⟩, Subtype.ext ?_⟩
    · have h := S.X₁.smul_mem he0 (GradedModule.component_mem S.X₁.isInternal j y)
      rwa [zero_add] at h
    · exact smul_smul_of_isIdempotentElem S.X₁ he _
    · refine (map_smul S.f.1 _ _).trans ?_
      rw [map_component, hy, GradedModule.component_of_mem S.X₂.isInternal x.2.1]
      exact x.2.2

end GradedModuleCatB

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) {ν : Multiset I}

/-- **The space `(e(s) H^i X)_j`** is the degree `j` part, cut by `e(s)`, of the cohomology of the
complex of graded modules, naturally in the complex. -/
theorem nonempty_cohomology_iso (s : StendhalTriple ls ν) (i j : ℤ) :
    Nonempty ((scaledQuasiIso C Q D ls ν).Q ⋙ cohomology C Q D ls s i j ≅
      (scaledComplexes C Q D ls ν).ι ⋙
        (TensorProductAlgebra.finiteModules (form C D) (symmetrizer C D) Q ls
          ν).ι.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i ⋙
          GradedModuleCatB.cut k _ (TensorProductAlgebra.idem Q ls s) j) := by
  have := GradedModuleCatB.preservesHomology_cut (k := k)
    (𝒜 := TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν)
    (TensorProductAlgebra.idem_mul_idem Q ls s)
    (Submodule.mem_map_of_mem (f := (TensorProductAlgebra.mk Q ls).toLinearMap)
      (StendhalAlgebra.idem_mem_grading Q ls (form C D) (symmetrizer C D) s)) j
  refine ⟨eqToIso (Localization.Construction.fac _ _) ≪≫
    NatIso.ofComponents (fun K => ShortComplex.mapHomologyIso
      ((((TensorProductAlgebra.finiteModules (form C D) (symmetrizer C D) Q ls
        ν).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj).sc i)
      (GradedModuleCatB.cut k _ (TensorProductAlgebra.idem Q ls s) j)) fun f =>
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℤ) i).map
        (((TensorProductAlgebra.finiteModules (form C D) (symmetrizer C D) Q ls
          ν).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom))
      (GradedModuleCatB.cut k _ (TensorProductAlgebra.idem Q ls s) j)⟩

end FoamCat.Webster
