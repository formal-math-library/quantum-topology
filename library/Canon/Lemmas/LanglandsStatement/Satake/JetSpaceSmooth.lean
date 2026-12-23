import Canon.LanglandsStatement.Satake.AmbientMaps
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.ArcDensity
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.LanglandsStatement.Satake.AmbientCharts

/-!
# The source of the action of the jets is smooth

For a smooth group the ambient over the coordinate ring of the jets is smooth over the ground
field: the jets are smooth and the ambient is covered by affine spaces over them.

## Main results

* `MatrixRealisation.smooth_latticeAmbient_of_smooth`,
  `MatrixRealisation.smooth_latticeAmbient_jets`.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.JetAlgebra

/-- The jets of a smooth algebra over a field are smooth. -/
theorem smooth (k H : Type u) [Field k] [CommRing H] [Algebra k H] [Algebra.Smooth k H] (m : ℕ) :
    Algebra.Smooth k (JetAlgebra k H m) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have hb : Function.Bijective (algebraMap k (JetAlgebra k H 0)) := by
      have h : Ideal.span (jetRelations k H 0) = ⊥ :=
        Ideal.span_eq_bot.2 fun p ⟨n, hn, _⟩ => absurd hn n.not_lt_zero
      exact ((Ideal.Quotient.mk_bijective_iff_eq_bot _).2 h).comp
        (MvPolynomial.C_injective _ _ |> fun h' => ⟨h', MvPolynomial.C_surjective _⟩)
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective (Algebra.ofId k _) hb)
  · have := formallySmooth (k := k) (H := H) hm
    have := finiteType (k := k) (H := H) (m := m)
    exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩

end AlgebraicGeometry.JetAlgebra

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

attribute [local instance] AlgebraicGeometry.isZariskiLocalAtSource_smooth

/-- The ambient over a smooth algebra is smooth over the ground field. -/
theorem smooth_latticeAmbient_of_smooth (N : ℕ) (K' : Type u) [CommRing K'] [Algebra k K']
    [Algebra.Smooth k K'] :
    Smooth ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K')))).obj
      (ρ.latticeAmbient N K')).hom := by
  let ι := Σ (d : ρ.AmbientDim N), {J : ∀ j, Fin (d j) → ρ.Slots j N //
    ∀ j, Function.Injective (J j)}
  let U : ι → (ρ.latticeAmbient N K').left.Opens := fun i =>
    haveI := ρ.isOpenImmersion_standardChart N K' i.2.2
    (ρ.standardChart N K' i.2.2).opensRange
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth.{u}) U
    (top_le_iff.1 fun x _ => ?_)).2 fun i => ?_
  · obtain ⟨d, J, hJ, hx⟩ := ρ.exists_mem_range_standardChart N K' x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨d, J, hJ⟩, hx⟩
  · have := ρ.isOpenImmersion_standardChart N K' i.2.2
    change Smooth ((U i).ι ≫ (ρ.latticeAmbient N K').hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K')))
    rw [← (ρ.standardChart N K' i.2.2).isoOpensRange_inv_comp, Category.assoc,
      ← Category.assoc (ρ.standardChart N K' i.2.2), standardChart_hom, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    have : Algebra.Smooth K' (MvPolynomial (Grassmannian.ProductVariables i.2.1) K') :=
      ⟨inferInstance, inferInstance⟩
    have : Algebra.Smooth k (MvPolynomial (Grassmannian.ProductVariables i.2.1) K') :=
      Algebra.Smooth.comp k K' _
    have hs : Smooth (Spec.map (CommRingCat.ofHom (S := MvPolynomial
        (Grassmannian.ProductVariables i.2.1) K') (algebraMap k
          (MvPolynomial (Grassmannian.ProductVariables i.2.1) K')))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Smooth.{u})]
      exact RingHom.smooth_algebraMap.2 this
    exact @smooth_comp _ _ _ _ _ inferInstance hs

/-- The ambient over the coordinate ring of the jets is smooth over the ground field. -/
theorem smooth_latticeAmbient_jets [Algebra.Smooth k H] (N : ℕ) :
    Smooth ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * N)))))).obj
      (ρ.latticeAmbient N (JetAlgebra k H (2 * N)))).hom :=
  have := JetAlgebra.smooth k H (2 * N)
  ρ.smooth_latticeAmbient_of_smooth N _

end LanglandsStatement.MatrixRealisation

end
