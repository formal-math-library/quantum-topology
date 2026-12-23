/-
Every twisted group category has a cover whose graph detects the regular bimodule category.
-/
import Canon.Lemmas.FusionFieldTheory.Cocycle.Functor
import Canon.Lemmas.FusionFieldTheory.Pivotal.GraphComposite

/-!
# A detecting cover

Over an algebraically closed field every `Vec_G^ω` receives a tensor functor from the category of
a finite group `E` with trivial associator whose graph is fixed, on composition from the right,
by no bimodule category other than the regular one.

* `FusionFieldTheory.exists_cover_detects_regular`: the cover.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w} [Group G] [Finite G]

/-- There is a tensor functor from `Vec_E` onto `Vec_G^ω` such that a bimodule category over
`Vec_G^ω` fixing its graph is the regular one. -/
theorem exists_cover_detects_regular (ω : groupCohomology.mulCocycles₃ G kˣ) :
    ∃ (E : Type w) (_ : Group E) (_ : Finite E) (p : E →* G)
      (F : (VecG.finTensorCat k (1 : groupCohomology.mulCocycles₃ E kˣ)).carrier ⥤
        (VecG.finTensorCat k ω).carrier) (_ : F.Monoidal) (hF : IsRightExactLinear k F),
      Function.Surjective p ∧ IsTensorFunctor k F ∧ F.EssSurj ∧
      (∀ a, Nonempty (F.obj (VecG.single k (1 : groupCohomology.mulCocycles₃ E kˣ) a) ≅
        VecG.single k ω (p a))) ∧
      ∀ (Z : FinBimodCat k (VecG.finTensorCat k ω) (VecG.finTensorCat k ω))
        (P : FinBimodCat k (VecG.finTensorCat k (1 : groupCohomology.mulCocycles₃ E kˣ))
          (VecG.finTensorCat k ω)),
        Composite (graphBimod F hF) Z P → Bicategory.Equivalence P (graphBimod F hF) →
          Nonempty (Bicategory.Equivalence (regular (VecG.finTensorCat k ω)) Z) := by
  obtain ⟨E, hE, hfin, p, F, hm, hp, hT, hess, hobj, hinf, -, -⟩ :=
    exists_surjective_isTensorFunctor_vecG ω
  have hsingle : ∀ a, F.obj (VecG.single k (1 : groupCohomology.mulCocycles₃ E kˣ) a) =
      VecG.single k ω (p a) := fun a => hobj _
  let F' : (VecG.finTensorCat k (1 : groupCohomology.mulCocycles₃ E kˣ)).carrier ⥤
    (VecG.finTensorCat k ω).carrier := F
  let hm' : F'.Monoidal := hm
  exact ⟨E, hE, hfin, p, F', hm', ⟨hT.1, hT.2.1, hT.2.2.2.2⟩, hp, hT, hess,
    fun a => ⟨eqToIso (hsingle a)⟩, fun Z P c a =>
      nonempty_equivalence_regular_of_graph_composite (F := F') p hp hinf
        (fun a => eqToIso (hsingle a)) c a⟩

end FusionFieldTheory
