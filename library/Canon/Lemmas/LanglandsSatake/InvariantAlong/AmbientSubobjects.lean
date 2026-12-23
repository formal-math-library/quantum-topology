import Canon.LanglandsStatement.Satake.Category
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Subobject
import Canon.Lemmas.LanglandsSatake.InvariantAlong.ProjectionChart
import Canon.Lemmas.LanglandsStatement.Satake.JetActionPoints
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation

/-!
# Equivariance on the lattice ambient passes to submodules and quotients

Over a standard chart the ambient over a smooth domain with a rational point is a product, and the
jet of the trivial arc is a section of the action, so quasi-coherent submodules and quotients of
modules equivariant for the jets are equivariant.  The statements are those of
`LanglandsStatement.Satake.ProjectionSubobjects`, from the chart lemma of this library.

## Main results

* `LanglandsSatake.generatesSubmodules_ambientProjection`
* `LanglandsSatake.jetSlice_unitArc_action`
* `LanglandsSatake.isInvariantAlong_submodule`, `LanglandsSatake.isInvariantAlong_quotient`
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  Opposite TopologicalSpace

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra MvPolynomial.algebraMvPolynomial

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- Submodules of inverse images along the projection from the ambient over a smooth domain with
a rational point come from the base. -/
theorem generatesSubmodules_ambientProjection [CharZero k] (K : Type u) [CommRing K]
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
        Scheme.Hom.coe_opensRange, MatrixRealisation.ambientProjection_left_eq_ambientMap]
      exact ρ.projection_mem_range_standardChart N k hJ y)
  refine ⟨_, hx, isAffineOpen_opensRange _, hrange ▸ isAffineOpen_opensRange _, ?_⟩
  intro M N' L ψ hM hψ g hg z hz
  have hc : ρ.standardChart N K hJ ≫ (ρ.latticeAmbient N K).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K)) =
        Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial (Grassmannian.ProductVariables J) K))) := by
    rw [← Category.assoc, MatrixRealisation.standardChart_hom, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    rfl
  refine Submodule.span_mono ?_ (mem_span_of_chart
    (R₀ := MvPolynomial (Grassmannian.ProductVariables J) k)
    (B₀ := MvPolynomial (Grassmannian.ProductVariables J) K) ε (ρ.standardChart N k hJ)
    (ρ.standardChart_hom N k hJ) (ρ.standardChart N K hJ) hc
    (ρ.standardChart_projection N K hJ) hrange le_rfl hM hψ g hz)
  rintro _ ⟨hy, m, rfl⟩
  exact ⟨hy, m, (ConcreteCategory.congr_hom (N'.val.presheaf.map_id _) _).symm⟩

/-- The matrices of the jets of the trivial arc are the identity. -/
theorem jetValue_unitArc (j : Fin ρ.count) :
    ρ.jetValue N (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N)) j = 1 := by
  ext ⟨b, s'⟩ ⟨a, t⟩
  simp only [MatrixRealisation.jetValue, MatrixRealisation.jetMatrix, Matrix.map_apply,
    Matrix.of_apply]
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
theorem jetSlice_unitArc_action :
    ρ.jetSlice N (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N)) ≫ ρ.ambientAction N = 𝟙 _ := by
  rw [MatrixRealisation.jetSlice_action]
  exact Over.OverMorphism.ext
    ((ρ.ambientMap_congr N rfl (funext (jetValue_unitArc ρ N)) _ fun j => ⟨1, mul_one 1⟩).trans
      (ρ.ambientMap_one N fun j => ⟨1, mul_one 1⟩))

variable [IsAlgClosed k] [CharZero k] [IsDomain H] [Algebra.Smooth k H]
  {M T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

/-- A quasi-coherent submodule of a module equivariant for the jets is equivariant. -/
theorem isInvariantAlong_submodule (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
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
  exact IsInvariantAlong.of_mono (ρ.jetSlice_projection N _) (jetSlice_unitArc_action ρ N)
    (generatesSubmodules_ambientProjection ρ N _
      (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))) hT ι h

/-- A quasi-coherent quotient of a module equivariant for the jets is equivariant. -/
theorem isInvariantAlong_quotient (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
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
  exact IsInvariantAlong.of_epi (ρ.jetSlice_projection N _) (jetSlice_unitArc_action ρ N)
    (generatesSubmodules_ambientProjection ρ N _
      (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))) hT π h

end LanglandsSatake

end
