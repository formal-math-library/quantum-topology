import Canon.Lemmas.InfinityCat.EvaluationExtension

/-!
# Extending functors of two variables in one of them

Let restriction along `j : X ⟶ A` be an equivalence from the maps `A ⟶ E` in a class `P` to the
maps `X ⟶ E` in a class `Q`, as for an Ind-completion with `P` the maps that preserve colimits and
`Q` those that are right exact.  Then every functor `Y × X ⟶ E` with rows in `Q` has an extension
to `Y × A` with rows in `P`, unique up to natural equivalence.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.10.

## Main results

* `InfinityCat.exists_rowExtension`: existence.
* `InfinityCat.areNaturallyEquivalent_of_rowRestriction`: uniqueness.
* `InfinityCat.diagramVertex_mem_cocontinuousMaps_iff`: membership, for maps preserving colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)

namespace InfinityCat

variable {A X E : SSet.{u}} [Quasicategory E] {j : X ⟶ A} {P : Set (((ihom A).obj E) _⦋0⦌)}
  {Q : Set (((ihom X).obj E) _⦋0⦌)} {R : (fullSubcomplex _ P : SSet.{u}) ⟶ fullSubcomplex _ Q}

omit [Quasicategory E] in
/-- The vertex of a map has its rows in `P` when the map has. -/
theorem diagramVertex_mem_rowFunctors {Y : SSet.{u}} {F : Y ⊗ A ⟶ E}
    (hF : ∀ y : Y _⦋0⦌, SSet.diagramVertex (lift (SSet.const y) (𝟙 A) ≫ F) ∈ P) :
    SSet.diagramVertex F ∈ rowFunctors P Y := fun y => by
  rw [SSet.homOfVertex_diagramVertex_eq]
  exact hF y

/-- **Existence.**  A functor of two variables with rows in `Q` extends to one with rows in
`P`. -/
theorem exists_rowExtension
    (hR : R ≫ (fullSubcomplex _ Q).ι = (fullSubcomplex _ P).ι ≫ (pre j).app E)
    (hRe : IsEquivalence R) {Y : SSet.{u}} (G : Y ⊗ X ⟶ E)
    (hG : ∀ y : Y _⦋0⦌, SSet.diagramVertex (lift (SSet.const y) (𝟙 X) ≫ G) ∈ Q) :
    ∃ F : Y ⊗ A ⟶ E,
      (∀ y : Y _⦋0⦌, SSet.diagramVertex (lift (SSet.const y) (𝟙 A) ≫ F) ∈ P) ∧
        AreNaturallyEquivalent ((Y ◁ j) ≫ F) G := by
  obtain ⟨R', hR', hRe'⟩ := exists_isEquivalence_rowFunctors hR hRe Y
  obtain ⟨-, -, T, -, hT⟩ := hRe'
  let v : (fullSubcomplex _ (rowFunctors Q Y) : SSet.{u}) _⦋0⦌ :=
    ⟨SSet.diagramVertex G, (vertex_mem_fullSubcomplex_iff _).2 (diagramVertex_mem_rowFunctors hG)⟩
  refine ⟨homOfVertex (T.app _ v).1, (vertex_mem_fullSubcomplex_iff _).1 (T.app _ v).2, ?_⟩
  rw [areNaturallyEquivalent_iff_vertexIso]
  have hv := nonempty_hoIso_map (fullSubcomplex _ (rowFunctors Q Y)).ι
    (vertexIso_app_of_areNaturallyEquivalent hT v)
  have e : (fullSubcomplex _ (rowFunctors Q Y)).ι.app _ (R'.app _ (T.app _ v)) =
      homVertexEquiv (Y ⊗ X) E ((Y ◁ j) ≫ homOfVertex (T.app _ v).1) := by
    rw [← NatTrans.comp_app_apply, hR', NatTrans.comp_app_apply,
      ← SSet.homOfVertex_pre_app_vertex]
    exact (SSet.diagramVertex_homOfVertex_eq _).symm
  exact e ▸ hv

/-- **Uniqueness.**  Functors with rows in `P` that have naturally equivalent restrictions along
`j` are naturally equivalent. -/
theorem areNaturallyEquivalent_of_rowRestriction
    (hR : R ≫ (fullSubcomplex _ Q).ι = (fullSubcomplex _ P).ι ≫ (pre j).app E)
    (hRe : IsEquivalence R) {Y : SSet.{u}} {F F' : Y ⊗ A ⟶ E}
    (hF : ∀ y : Y _⦋0⦌, SSet.diagramVertex (lift (SSet.const y) (𝟙 A) ≫ F) ∈ P)
    (hF' : ∀ y : Y _⦋0⦌, SSet.diagramVertex (lift (SSet.const y) (𝟙 A) ≫ F') ∈ P)
    (e : AreNaturallyEquivalent ((Y ◁ j) ≫ F) ((Y ◁ j) ≫ F')) :
    AreNaturallyEquivalent F F' := by
  obtain ⟨R', hR', hRe'⟩ := exists_isEquivalence_rowFunctors hR hRe Y
  obtain ⟨-, -, T, hT, -⟩ := hRe'
  let v : ∀ G : Y ⊗ A ⟶ E,
      (∀ y : Y _⦋0⦌, SSet.diagramVertex (lift (SSet.const y) (𝟙 A) ≫ G) ∈ P) →
      (fullSubcomplex _ (rowFunctors P Y) : SSet.{u}) _⦋0⦌ := fun G hG =>
    ⟨SSet.diagramVertex G, (vertex_mem_fullSubcomplex_iff _).2 (diagramVertex_mem_rowFunctors hG)⟩
  have hv : ∀ G hG, (R'.app _ (v G hG)).1 = homVertexEquiv (Y ⊗ X) E ((Y ◁ j) ≫ G) :=
    fun G hG => by
      change ((fullSubcomplex _ _).ι.app _ (R'.app _ (v G hG))) = _
      rw [← NatTrans.comp_app_apply, hR', NatTrans.comp_app_apply]
      exact SSet.pre_app_diagramVertex _ G
  have h' : ((ihom (Y ⊗ X)).obj E).VertexIso (R'.app _ (v F hF)).1 (R'.app _ (v F' hF')).1 := by
    rw [hv F hF, hv F' hF']
    exact areNaturallyEquivalent_iff_vertexIso.1 e
  obtain ⟨m⟩ := nonempty_hoIso_map T (vertexIso_fullSubcomplex h')
  obtain ⟨a⟩ := vertexIso_app_of_areNaturallyEquivalent hT (v F hF)
  obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent hT (v F' hF')
  exact areNaturallyEquivalent_iff_vertexIso.2
    (nonempty_hoIso_map (fullSubcomplex _ _).ι ⟨a ≪≫ m ≪≫ b.symm⟩)

omit [Quasicategory E] in
/-- The vertex of a map is among those preserving small colimits exactly when the map is. -/
theorem diagramVertex_mem_cocontinuousMaps_iff (F : A ⟶ E) :
    SSet.diagramVertex F ∈ cocontinuousMaps.{w} A E ↔ SSet.PreservesSmallColimits.{w} F := by
  change SSet.PreservesSmallColimits.{w} _ ↔ _
  rw [SSet.homOfVertex_diagramVertex_eq]

end InfinityCat
