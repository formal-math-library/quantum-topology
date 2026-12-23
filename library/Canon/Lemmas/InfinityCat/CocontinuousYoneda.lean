import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness

/-!
# A colimit-preserving functor that induces equivalences on colimit-preserving functors

Let `j : C ⟶ T` preserve small colimits and suppose that restriction along `j` is an equivalence
`Fun^L(T, E) ⟶ Fun^L(C, E)` for `E = C` and for `E = T`.  Then `j` is an equivalence: the identity
of `C` extends to some `r` along `j`, and `r` followed by `j` agrees with the identity of `T`
after restriction, hence before.

This is the Yoneda argument inside presentable stable infinity-categories by which tensoring a
stable category with spectra does nothing.

## Main results

* `InfinityCat.CocontinuousRestriction.exists_factor`
* `InfinityCat.CocontinuousRestriction.areNaturallyEquivalent`
* `InfinityCat.isEquivalence_of_cocontinuousRestriction`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace CocontinuousRestriction

variable {T E K : SSet.{u}} {Q : Set (((ihom K).obj E) _⦋0⦌)} {j : K ⟶ T}
  {R : (cocontinuousFunctors.{w} T E : SSet.{u}) ⟶ fullSubcomplex ((ihom K).obj E) Q}
  (hR : R ≫ (fullSubcomplex ((ihom K).obj E) Q).ι =
    (cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre j).app E)

include hR in
/-- Restriction along `j` sends a colimit-preserving functor to its composite with `j`. -/
theorem app_vertex (x : (cocontinuousFunctors.{w} T E : SSet.{u}) _⦋0⦌) :
    (R.app _ x).1 = homVertexEquiv K E (j ≫ (homVertexEquiv T E).symm x.1) := by
  refine Eq.trans (ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) x :) ?_
  exact (congrArg (((MonoidalClosed.pre j).app E).app _)
    ((homVertexEquiv T E).apply_symm_apply x.1).symm :)

variable [Quasicategory E]

include hR in
/-- A functor out of `K` in the image of the restriction extends along `j`, up to natural
equivalence. -/
theorem exists_factor (he : IsEquivalence R) {G : K ⟶ E}
    (hG : homVertexEquiv K E G ∈ (fullSubcomplex ((ihom K).obj E) Q).obj (op ⦋0⦌)) :
    ∃ φ : T ⟶ E, SSet.PreservesSmallColimits.{w} φ ∧ AreNaturallyEquivalent (j ≫ φ) G := by
  obtain ⟨-, -, S, -, hS⟩ := he
  let v : (fullSubcomplex ((ihom K).obj E) Q : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv K E G, hG⟩
  refine ⟨(homVertexEquiv T E).symm (S.app _ v).1,
    (mem_cocontinuousFunctors_iff _).1 (S.app _ v).2, ?_⟩
  rw [areNaturallyEquivalent_iff_vertexIso, ← app_vertex hR]
  exact nonempty_hoIso_map (fullSubcomplex ((ihom K).obj E) Q).ι
    (vertexIso_app_of_areNaturallyEquivalent hS v)

include hR in
/-- Two colimit-preserving functors out of `T` that agree on `K` agree. -/
theorem areNaturallyEquivalent (he : IsEquivalence R) {φ ψ : T ⟶ E}
    (hφ : SSet.PreservesSmallColimits.{w} φ) (hψ : SSet.PreservesSmallColimits.{w} ψ)
    (h : AreNaturallyEquivalent (j ≫ φ) (j ≫ ψ)) : AreNaturallyEquivalent φ ψ := by
  obtain ⟨-, -, S, hS, -⟩ := he
  let v : ∀ χ : T ⟶ E, SSet.PreservesSmallColimits.{w} χ →
      (cocontinuousFunctors.{w} T E : SSet.{u}) _⦋0⦌ := fun χ hχ =>
    ⟨homVertexEquiv T E χ, (mem_cocontinuousFunctors_iff _).2
      (by rwa [Equiv.symm_apply_apply])⟩
  have h' : ((ihom K).obj E).VertexIso (R.app _ (v φ hφ)).1 (R.app _ (v ψ hψ)).1 := by
    rw [app_vertex hR, app_vertex hR]
    simpa [v] using areNaturallyEquivalent_iff_vertexIso.1 h
  obtain ⟨m⟩ := nonempty_hoIso_map S (vertexIso_fullSubcomplex h')
  obtain ⟨a⟩ := vertexIso_app_of_areNaturallyEquivalent hS (v φ hφ)
  obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent hS (v ψ hψ)
  exact areNaturallyEquivalent_iff_vertexIso.2
    (nonempty_hoIso_map (cocontinuousFunctors.{w} T E).ι ⟨a ≪≫ m ≪≫ b.symm⟩)

end CocontinuousRestriction

/-- **Yoneda for colimit-preserving functors.**  A colimit-preserving `j : C ⟶ T` is an
equivalence if restriction along it gives equivalences `Fun^L(T, E) ⟶ Fun^L(C, E)` for `E = C`
and for `E = T`. -/
theorem isEquivalence_of_cocontinuousRestriction {C T : SSet.{u}} [Quasicategory C]
    [Quasicategory T] {j : C ⟶ T} (hj : SSet.PreservesSmallColimits.{w} j)
    {R : (cocontinuousFunctors.{w} T C : SSet.{u}) ⟶ cocontinuousFunctors.{w} C C}
    (hR : R ≫ (cocontinuousFunctors.{w} C C).ι =
      (cocontinuousFunctors.{w} T C).ι ≫ (MonoidalClosed.pre j).app C)
    (he : IsEquivalence R)
    {R' : (cocontinuousFunctors.{w} T T : SSet.{u}) ⟶ cocontinuousFunctors.{w} C T}
    (hR' : R' ≫ (cocontinuousFunctors.{w} C T).ι =
      (cocontinuousFunctors.{w} T T).ι ≫ (MonoidalClosed.pre j).app T)
    (he' : IsEquivalence R') : IsEquivalence j := by
  obtain ⟨r, hr, e⟩ := CocontinuousRestriction.exists_factor hR he (G := 𝟙 C)
    ((mem_cocontinuousFunctors_iff _).2 (by
      rw [Equiv.symm_apply_apply]
      exact PresentableObj.preservesSmallColimits_id C))
  refine ⟨inferInstance, inferInstance, r, e.symm, ?_⟩
  refine CocontinuousRestriction.areNaturallyEquivalent hR' he'
    (PresentableObj.preservesSmallColimits_comp hr hj) (PresentableObj.preservesSmallColimits_id T)
    ?_
  rw [Category.comp_id, ← Category.assoc]
  simpa using e.comp_right j

end InfinityCat
