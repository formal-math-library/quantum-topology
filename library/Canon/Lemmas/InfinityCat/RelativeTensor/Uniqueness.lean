import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction

/-!
# Uniqueness of relative tensor products

If `P` exhibits `T` as a relative tensor product, every balanced functor into a presentable
stable infinity-category factors through `P` by a colimit-preserving functor, and that functor is
unique up to natural equivalence.  Hence any two relative tensor products are equivalent by an
equivalence that commutes with their universal functors.

## Main results

* `InfinityCat.IsStableRelativeTensor.exists_factor`: factorisation through the universal
  balanced functor.
* `InfinityCat.IsStableRelativeTensor.areNaturallyEquivalent`: uniqueness of the factor.
* `InfinityCat.IsStableRelativeTensor.exists_isEquivalence`: uniqueness of the tensor product.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- Maps into a quasicategory are naturally equivalent exactly when their vertices are
isomorphic in the homotopy category of the simplicial set of maps. -/
theorem areNaturallyEquivalent_iff_vertexIso {K D : SSet.{u}} [Quasicategory D] {f g : K ⟶ D} :
    AreNaturallyEquivalent f g ↔
      ((ihom K).obj D).VertexIso (homVertexEquiv K D f) (homVertexEquiv K D g) :=
  areNaturallyEquivalent_iff_nonempty_iso

/-- The value of restriction along `P` at a colimit-preserving functor is the composite. -/
theorem balancedRestriction_app_vertex {T E : SSet.{u}} {P : pullback r l ⟶ T}
    (hP : IsBalancedCocontinuous.{w} p r l P)
    (x : (cocontinuousFunctors.{w} T E : SSet.{u}) _⦋0⦌) :
    ((balancedRestriction hP E).app _ x).1 =
      homVertexEquiv (pullback r l) E (P ≫ (homVertexEquiv T E).symm x.1) :=
  congrArg (((MonoidalClosed.pre P).app E).app _) ((homVertexEquiv T E).apply_symm_apply x.1).symm

namespace IsStableRelativeTensor

variable {T E : SSet.{u}} {P : pullback r l ⟶ T}

/-- A balanced functor into a presentable stable infinity-category factors, up to natural
equivalence, through the universal one by a colimit-preserving functor. -/
theorem exists_factor (hP : IsStableRelativeTensor.{w} p r l P) [Quasicategory E]
    (hEp : IsPresentable.{w} E) (hEs : SSet.IsStableCategory E) {G : pullback r l ⟶ E}
    (hG : IsBalancedCocontinuous.{w} p r l G) :
    ∃ φ : T ⟶ E, SSet.PreservesSmallColimits.{w} φ ∧ AreNaturallyEquivalent (P ≫ φ) G := by
  obtain ⟨-, -, hR⟩ := (isStableRelativeTensor_iff hP.2.2.1).1 hP
  obtain ⟨-, -, S, -, hS⟩ := hR E inferInstance hEp hEs
  let v : (balancedFunctors.{w} p r l E : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv (pullback r l) E G, (vertex_mem_fullSubcomplex_iff _).2
      (show IsBalancedCocontinuous.{w} p r l _ by rwa [Equiv.symm_apply_apply])⟩
  refine ⟨(homVertexEquiv T E).symm (S.app _ v).1,
    (mem_cocontinuousFunctors_iff _).1 (S.app _ v).2, ?_⟩
  rw [areNaturallyEquivalent_iff_vertexIso, ← balancedRestriction_app_vertex hP.2.2.1]
  exact nonempty_hoIso_map (balancedFunctors.{w} p r l E).ι
    (vertexIso_app_of_areNaturallyEquivalent hS v)

/-- Two colimit-preserving functors out of a relative tensor product with naturally equivalent
restrictions along the universal balanced functor are naturally equivalent. -/
theorem areNaturallyEquivalent (hP : IsStableRelativeTensor.{w} p r l P) [Quasicategory E]
    (hEp : IsPresentable.{w} E) (hEs : SSet.IsStableCategory E) {φ ψ : T ⟶ E}
    (hφ : SSet.PreservesSmallColimits.{w} φ) (hψ : SSet.PreservesSmallColimits.{w} ψ)
    (h : AreNaturallyEquivalent (P ≫ φ) (P ≫ ψ)) : AreNaturallyEquivalent φ ψ := by
  obtain ⟨-, -, hR⟩ := (isStableRelativeTensor_iff hP.2.2.1).1 hP
  obtain ⟨-, -, S, hS, -⟩ := hR E inferInstance hEp hEs
  let v : ∀ χ : T ⟶ E, SSet.PreservesSmallColimits.{w} χ →
      (cocontinuousFunctors.{w} T E : SSet.{u}) _⦋0⦌ := fun χ hχ =>
    ⟨homVertexEquiv T E χ, (mem_cocontinuousFunctors_iff _).2
      (by rwa [Equiv.symm_apply_apply])⟩
  have h' : ((ihom (pullback r l)).obj E).VertexIso
      ((balancedRestriction hP.2.2.1 E).app _ (v φ hφ)).1
      ((balancedRestriction hP.2.2.1 E).app _ (v ψ hψ)).1 := by
    rw [balancedRestriction_app_vertex, balancedRestriction_app_vertex]
    simpa [v] using areNaturallyEquivalent_iff_vertexIso.1 h
  obtain ⟨m⟩ := nonempty_hoIso_map S (vertexIso_fullSubcomplex h')
  obtain ⟨a⟩ := vertexIso_app_of_areNaturallyEquivalent hS (v φ hφ)
  obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent hS (v ψ hψ)
  exact areNaturallyEquivalent_iff_vertexIso.2
    (nonempty_hoIso_map (cocontinuousFunctors.{w} T E).ι ⟨a ≪≫ m ≪≫ b.symm⟩)

/-- Two relative tensor products are equivalent by a colimit-preserving equivalence that
carries one universal balanced functor to the other. -/
theorem exists_isEquivalence (hP : IsStableRelativeTensor.{w} p r l P) {T' : SSet.{u}}
    {P' : pullback r l ⟶ T'} (hP' : IsStableRelativeTensor.{w} p r l P') :
    ∃ φ : T ⟶ T', SSet.PreservesSmallColimits.{w} φ ∧ IsEquivalence φ ∧
      AreNaturallyEquivalent (P ≫ φ) P' := by
  obtain ⟨⟨hT, hTp⟩, hTs, hPb, -⟩ := id hP
  obtain ⟨⟨hT', hTp'⟩, hTs', hPb', -⟩ := id hP'
  obtain ⟨φ, hφ, e⟩ := hP.exists_factor hTp' hTs' hPb'
  obtain ⟨ψ, hψ, e'⟩ := hP'.exists_factor hTp hTs hPb
  refine ⟨φ, hφ, ⟨hT, hT', ψ, ?_, ?_⟩, e⟩
  · refine hP.areNaturallyEquivalent hTp hTs (PresentableObj.preservesSmallColimits_id T)
      (PresentableObj.preservesSmallColimits_comp hφ hψ) ?_
    rw [Category.comp_id, ← Category.assoc]
    obtain ⟨a⟩ := areNaturallyEquivalent_iff_vertexIso.1 (e.comp_right ψ)
    obtain ⟨b⟩ := areNaturallyEquivalent_iff_vertexIso.1 e'
    exact areNaturallyEquivalent_iff_vertexIso.2 ⟨(a ≪≫ b).symm⟩
  · refine hP'.areNaturallyEquivalent hTp' hTs'
      (PresentableObj.preservesSmallColimits_comp hψ hφ)
      (PresentableObj.preservesSmallColimits_id T') ?_
    rw [Category.comp_id, ← Category.assoc]
    obtain ⟨a⟩ := areNaturallyEquivalent_iff_vertexIso.1 (e'.comp_right φ)
    obtain ⟨b⟩ := areNaturallyEquivalent_iff_vertexIso.1 e
    exact areNaturallyEquivalent_iff_vertexIso.2 ⟨a ≪≫ b⟩

end IsStableRelativeTensor

end InfinityCat
