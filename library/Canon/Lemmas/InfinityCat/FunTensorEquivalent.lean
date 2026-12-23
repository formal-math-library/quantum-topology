import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LinearConservative
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# Equivalent symmetric monoidal functors

A natural equivalence over pointed finite sets between two symmetric monoidal functors is an
invertible edge of the infinity-category of symmetric monoidal functors.

## Main results

* `InfinityCat.homVertexEquiv_mem_funTensor`: a symmetric monoidal functor is a vertex of that
  infinity-category.
* `InfinityCat.exists_invertible_edge_funTensor`: equivalent symmetric monoidal functors are
  joined by an invertible edge of it.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D : SSet.{u}} {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}}

/-- A symmetric monoidal functor is a vertex of the simplicial set of symmetric monoidal
functors. -/
theorem homVertexEquiv_mem_funTensor {F : C ⟶ D} (hF : IsSymMonFunctor p q F) :
    homVertexEquiv C D F ∈ (FunTensor p q).obj (op ⦋0⦌) := by
  refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
  · rw [vertex_mem_fibre_iff]
    apply (homVertexEquiv C NFin.{u}).symm.injective
    rw [Equiv.symm_apply_apply]
    exact (congrArg (· ≫ q) (Equiv.symm_apply_apply (homVertexEquiv C D) F)).trans hF.1
  · change IsSymMonFunctor p q ((homVertexEquiv C D).symm (homVertexEquiv C D F))
    rwa [Equiv.symm_apply_apply]

/-- A natural equivalence over pointed finite sets between two symmetric monoidal functors is an
invertible edge of the infinity-category of symmetric monoidal functors. -/
theorem exists_edge_funTensor_of_transformation [InnerFibration q]
    {x y : (FunTensor p q : SSet.{u}) _⦋0⦌} {H : C ⊗ Δ[1] ⟶ D}
    (h₀ : ι₀ ≫ H = (homVertexEquiv C D).symm x.1) (h₁ : ι₁ ≫ H = (homVertexEquiv C D).symm y.1)
    (hq : H ≫ q = fst C Δ[1] ≫ (homVertexEquiv C D).symm x.1 ≫ q)
    (hH : IsInvertibleTransformation H) :
    ∃ e : Edge x y, e.edge.1 = SSet.yonedaEquiv (MonoidalClosed.curry H) ∧ IsInvertibleEdge e := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory D := quasicategory_of_innerFibration q
  have hx : (homVertexEquiv C D).symm x.1 ≫ q = p :=
    ((vertex_mem_fullSubcomplex_iff _).1 x.2.2).1
  have hend : ∀ (i : Fin 2), (homVertexEquiv C D).symm
      ((MonoidalClosed.curry H).app _ (stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H := fun i => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  set g : ((ihom C).obj D) _⦋1⦌ := SSet.yonedaEquiv (MonoidalClosed.curry H) with hg
  have hs : ((ihom C).obj D).δ 1 g = x.1 := by
    rw [hg, δ_one_yonedaEquiv]
    apply (homVertexEquiv C D).symm.injective
    rw [hend, ← h₀]
    rfl
  have ht : ((ihom C).obj D).δ 0 g = y.1 := by
    rw [hg, δ_zero_yonedaEquiv]
    apply (homVertexEquiv C D).symm.injective
    rw [hend, ← h₁]
    rfl
  obtain ⟨I⟩ := hH.isInvertibleEdge_curry
  have hf : IsInvertibleEdge (Edge.mk' (X := (ihom C).obj D) g) :=
    isInvertibleEdge_of_edge_eq rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  have hover : ((ihom C).map q).app _ g = ((ihom C).obj NFin.{u}).σ 0
      (homVertexEquiv C NFin.{u} p) := by
    rw [hg, ← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right, hq, hx]
    change SSet.yonedaEquiv (MonoidalClosed.curry (fst C Δ[1] ≫ p)) = _
    rw [← const_app_one (A := (Δ[1] : SSet.{u})) (homVertexEquiv C NFin.{u} p)
      (SSet.yonedaEquiv (𝟙 _)), ← SSet.yonedaEquiv_comp, Category.id_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rfl
  obtain ⟨e₁, he₁, hi₁⟩ := exists_invertible_fibre_edge hf hover
  have hmem : g ∈ (FunTensor p q).obj (op ⦋1⦌) := by
    refine ⟨?_, mem_fullSubcomplex_of_edge (Edge.mk g hs ht)
      ((vertex_mem_fullSubcomplex_iff _).1 x.2.2) ((vertex_mem_fullSubcomplex_iff _).1 y.2.2)⟩
    have he : e₁.1 = g := he₁
    exact he ▸ e₁.2
  let g' : (FunTensor p q : SSet.{u}) _⦋1⦌ := ⟨g, hmem⟩
  refine ⟨Edge.mk g' (Subtype.ext hs) (Subtype.ext ht), rfl,
    isInvertibleEdge_of_edge_eq (f := Edge.mk' g') rfl
      (isInvertibleEdge_inf_fullSubcomplex g' ?_)⟩
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e₁) (Subtype.ext he₁) hi₁

/-- Two symmetric monoidal functors that are naturally equivalent over pointed finite sets are
joined by an invertible edge of the infinity-category of symmetric monoidal functors. -/
theorem exists_invertible_edge_funTensor {x y : (FunTensor p q : SSet.{u}) _⦋0⦌}
    (h : AreNaturallyEquivalentOver q ((homVertexEquiv C D).symm x.1)
      ((homVertexEquiv C D).symm y.1)) :
    ∃ e : Edge x y, IsInvertibleEdge e :=
  have := h.innerFibration
  have ⟨_, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  (exists_edge_funTensor_of_transformation h₀ h₁ hq hH).imp fun _ h => h.2

end InfinityCat
