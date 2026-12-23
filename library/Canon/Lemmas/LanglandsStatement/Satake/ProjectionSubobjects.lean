/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.Satake.Category
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.ProductChart
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Subobject
import Canon.Lemmas.LanglandsStatement.Satake.JetActionPoints
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.AffineGroup.MatrixEmbedding

/-!
# Equivariance on the lattice ambient passes to submodules and quotients

On a standard chart the ambient over a smooth domain with a rational point is the chart times the
spectrum of the domain, so submodules of inverse images along the projection come from the base.
The jet of the trivial arc gives a section of the action and the projection, so modules
equivariant for the jets have equivariant submodules and quotients.

## Main results

* `MatrixRealisation.generatesSubmodulesFromBase_ambientProjection`
* `MatrixRealisation.isInvariantAlong_of_mono`, `MatrixRealisation.isInvariantAlong_of_epi`
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite TopologicalSpace

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] sectionsAlgebra MvPolynomial.algebraMvPolynomial

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- Submodules of inverse images along the projection from the ambient over a smooth domain with
a rational point come from the base. -/
theorem generatesSubmodulesFromBase_ambientProjection [CharZero k] (K : Type u) [CommRing K]
    [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k) :
    GeneratesSubmodulesFromBase (ρ.ambientProjection N K) := by
  intro x
  have := ρ.smooth_latticeAmbient N k
  have := ρ.smooth_latticeAmbient_of_smooth N K
  obtain ⟨d, J, hJ, hx⟩ := ρ.exists_mem_range_standardChart N k x
  have := ρ.isOpenImmersion_standardChart N k hJ
  have := ρ.isOpenImmersion_standardChart N K hJ
  have hrange : (ρ.ambientProjection N K).left ⁻¹ᵁ (ρ.standardChart N k hJ).opensRange =
      (ρ.standardChart N K hJ).opensRange :=
    SetLike.coe_injective (Set.ext fun y => by
      rw [Scheme.Hom.coe_preimage, Set.mem_preimage, Scheme.Hom.coe_opensRange,
        Scheme.Hom.coe_opensRange, ambientProjection_left_eq_ambientMap]
      exact ρ.projection_mem_range_standardChart N k hJ y)
  refine ⟨_, hx, isAffineOpen_opensRange _, hrange ▸ isAffineOpen_opensRange _, ?_⟩
  intro M N' L ψ hM hψ g hg z hz
  refine mem_span_of_productChart (R₀ := MvPolynomial (Grassmannian.ProductVariables J) k)
    (B₀ := MvPolynomial (Grassmannian.ProductVariables J) K) ε (ρ.standardChart N k hJ)
    (ρ.standardChart_hom N k hJ) (ρ.standardChart N K hJ) ?_
    (ρ.standardChart_projection N K hJ) hrange hM hψ g hz
  change ρ.standardChart N K hJ ≫ (ρ.latticeAmbient N K).hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap k K)) = _
  rw [← Category.assoc, standardChart_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The matrices of the jets of the trivial arc are the identity. -/
theorem jetValue_one (j : Fin ρ.count) :
    ρ.jetValue N (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N)) j = 1 := by
  ext ⟨b, s'⟩ ⟨a, t⟩
  simp only [jetValue, Matrix.map_apply, jetMatrix, Matrix.of_apply]
  have h1 : (1 : ArcGroup k H k).val.ofConv (ρ.coeff j a b) =
      (1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (PowerSeries k)) a b :=
    congrFun (congrFun (HopfAlgebra.map_comatrix_convOne (R := PowerSeries k) (ρ.isComatrix j)) a) b
  split_ifs with h
  · rw [ArcGroup.jetPoint_coordinate _ (by omega), h1, Matrix.one_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have h' : (s' : ℕ) ≤ (t : ℕ) := h
      simp [PowerSeries.coeff_one, Fin.ext_iff]
      refine if_congr ?_ rfl rfl
      omega
    · rw [if_neg hab, map_zero, if_neg]
      simp [Ne.symm hab]
  · rw [map_zero, Matrix.one_apply_ne]
    simp only [ne_eq, ULift.up_inj, Prod.mk.injEq, not_and]
    rintro - rfl
    exact h le_rfl

/-- The jet of the trivial arc is a section of the action. -/
theorem jetSlice_one_action :
    ρ.jetSlice N (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N)) ≫ ρ.ambientAction N = 𝟙 _ := by
  rw [jetSlice_action]
  refine Over.OverMorphism.ext ?_
  exact (ρ.ambientMap_congr N rfl (funext (ρ.jetValue_one N)) _ fun j => ⟨1, mul_one 1⟩).trans
    (ρ.ambientMap_one N fun j => ⟨1, mul_one 1⟩)

variable [IsAlgClosed k] [CharZero k] [IsDomain H] [Algebra.Smooth k H]
  {M T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

/-- A quasi-coherent submodule of a module equivariant for the jets is equivariant. -/
theorem isInvariantAlong_of_mono (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    (hT : isQuasicoherentDModule (ρ.latticeAmbient N k) T) (ι : T ⟶ M) [Mono ι]
    (h : IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M) :
    IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) T := by
  have : ((forgetAction (ρ.latticeAmbient N k)).obj M).IsQuasicoherent := hM
  have := ρ.smooth_latticeAmbient N k
  have := ρ.smooth_latticeAmbient_jets N
  have := ρ.smooth_ambientAction N
  have := ρ.smooth_ambientProjection N
  have := JetAlgebra.isDomain_of_smooth k H (2 * N)
  have := JetAlgebra.smooth k H (2 * N)
  have := ρ.isClosedImmersion_jetSlice N (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))
  exact IsInvariantAlong.of_mono (ρ.jetSlice_projection N _) (ρ.jetSlice_one_action N)
    (ρ.generatesSubmodulesFromBase_ambientProjection N _
      (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))) hT ι h

/-- A quasi-coherent quotient of a module equivariant for the jets is equivariant. -/
theorem isInvariantAlong_of_epi (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    (hT : isQuasicoherentDModule (ρ.latticeAmbient N k) T) (π : M ⟶ T) [Epi π]
    (h : IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M) :
    IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) T := by
  have : ((forgetAction (ρ.latticeAmbient N k)).obj M).IsQuasicoherent := hM
  have := ρ.smooth_latticeAmbient N k
  have := ρ.smooth_latticeAmbient_jets N
  have := ρ.smooth_ambientAction N
  have := ρ.smooth_ambientProjection N
  have := JetAlgebra.isDomain_of_smooth k H (2 * N)
  have := JetAlgebra.smooth k H (2 * N)
  have := ρ.isClosedImmersion_jetSlice N (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))
  exact IsInvariantAlong.of_epi (ρ.jetSlice_projection N _) (ρ.jetSlice_one_action N)
    (ρ.generatesSubmodulesFromBase_ambientProjection N _
      (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))) hT π h

end LanglandsStatement.MatrixRealisation

end
