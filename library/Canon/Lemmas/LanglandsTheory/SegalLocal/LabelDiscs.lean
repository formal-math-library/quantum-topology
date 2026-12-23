import Canon.Lemmas.LanglandsTheory.SegalLocal.CutBundles
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OpenPair
import Canon.Lemmas.ClassicalLanglands.DiscSubtuple

/-!
# The disc around all labels punctured at some of them

Points of labels in different clusters have disjoint graphs.  So for a union `C` of clusters the
disc around all labels punctured at `J` is covered by those punctured at `J ∪ C` and at `J ∪ Cᶜ`,
which meet where all labels are punctured.

## Main definitions

* `LanglandsTheory.labelsDisc`, `LanglandsTheory.labelsHom`: these discs and their restrictions.

## Main results

* `LanglandsTheory.isOpenPair_labels`, `LanglandsTheory.isPullback_labels`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement
open BeilinsonDrinfeldGrassmannian (IsOpenPair isPullback_of_preimage)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))

/-- The disc around all labels punctured at the given ones. -/
@[reducible] def labelsDisc (J : Set (FactorisationOperation.Label ρ)) : PuncturedDiscData X :=
  ⟨R, ChainNode.pointsAt x Set.univ, ChainNode.pointsAt x J, fun q hq => by
    rw [ChainNode.mem_pointsAt] at hq ⊢
    exact hq.imp fun i h => ⟨Set.mem_univ i, h.2⟩⟩

/-- Puncturing at more labels. -/
abbrev labelsHom {J J' : Set (FactorisationOperation.Label ρ)} (h : J ⊆ J') :
    labelsDisc x J ⟶ labelsDisc x J' where
  map := 𝟙 R
  exists_eq q hq := ⟨q, hq, by simp [testHom]⟩
  mem_punctured q hq := Or.inl (by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact (ChainNode.mem_pointsAt _).2 ⟨i, h hi, by simp [testHom]⟩)

variable {x}

section Proper

variable [IsProper X.hom]

/-- Puncturing at more labels composes. -/
theorem labelsHom_comp {J J' J'' : Set (FactorisationOperation.Label ρ)} (h : J ⊆ J')
    (h' : J' ⊆ J'') :
    functionsTestHom X (labelsHom x h') ≫ functionsTestHom X (labelsHom x h) =
      functionsTestHom X (labelsHom x (h.trans h')) :=
  ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _)

/-- Puncturing at the same labels changes nothing. -/
theorem labelsHom_refl {J : Set (FactorisationOperation.Label ρ)} (h : J ⊆ J) :
    functionsTestHom X (labelsHom x h) = 𝟙 _ :=
  (ChainPoint.functionsTestHom_congr (f := labelsHom x h) (g := 𝟙 (labelsDisc x J)) rfl).trans
    ((congrArg testHom (PuncturedDiscData.functionsFunctor.map_id (labelsDisc x J))).trans
      (PuncturedDiscData.testHom_id _))

end Proper

/-- Points of labels in different clusters have disjoint graphs. -/
theorem disjoint_graphs [IsSeparated X.hom]
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    {i j : FactorisationOperation.Label ρ}
    (h : ¬ (FactorisationOperation.colour ρ).cluster i j) :
    Disjoint
      (Set.range (pullback.lift (x i).left (𝟙 (testScheme R).left) (by simp) :
        (testScheme R).left ⟶ pullback X.hom (testScheme R).hom))
      (Set.range (pullback.lift (x j).left (𝟙 (testScheme R).left) (by simp) :
        (testScheme R).left ⟶ pullback X.hom (testScheme R).hom)) := by
  have := LiesOffGraphs.disjoint_range (x' := fun _ : PUnit.{1} => x i) (p := x j) (hx i j h)
  rw [support_graphsIdeal] at this
  exact this.mono_left (Set.subset_iUnion_of_subset PUnit.unit subset_rfl)

/-- A composite of maps over the base, applied to a point. -/
theorem left_apply_of_comp_eq {S : Scheme.{u}} {A B C : Over S} {f : A ⟶ B} {g : B ⟶ C}
    {h : A ⟶ C} (e : f ≫ g = h) (y : A.left) : g.left (f.left y) = h.left y := by
  rw [← e, Over.comp_left, Scheme.Hom.comp_apply]

section Opens

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {i : Spec (discRing (labelsDisc x (∅ : Set (FactorisationOperation.Label ρ))).tuple) ⟶
    pullback X.hom (testScheme R).hom}
  (hi : IsDiscInclusion (labelsDisc x (∅ : Set (FactorisationOperation.Label ρ))).tuple i)

include hi in
/-- A point of the disc is off the punctures when it is off their graphs. -/
theorem mem_range_toDisc_labels (J : Set (FactorisationOperation.Label ρ))
    (z : Spec (discRing (labelsDisc x (∅ : Set (FactorisationOperation.Label ρ))).tuple)) :
    z ∈ Set.range (PuncturedDiscData.toDisc (D := labelsDisc x J) hi).left ↔
      ∀ l ∈ J, i z ∉ Set.range (pullback.lift (x l).left (𝟙 (testScheme R).left) (by simp) :
        (testScheme R).left ⟶ pullback X.hom (testScheme R).hom) := by
  have hq := (labelsDisc x J).punctured_subset
  have e := PuncturedDiscData.opensRange_toDisc (D := labelsDisc x J) hi
  have hpre := hi.preimage_graphsComplementOpens
    (fun q : {q // q ∈ ChainNode.pointsAt x J} =>
      (⟨q.1, hq q.2⟩ : {q // q ∈ ChainNode.pointsAt x Set.univ}))
  change z ∈ (PuncturedDiscData.toDisc (D := labelsDisc x J) hi).left.opensRange ↔ _
  rw [e, show puncturedAt _ _ = _ from
    (congrArg (puncturedAt (labelsDisc x J).tuple) range_puncturedLabels.symm).trans hpre.symm]
  change i z ∈ graphsComplementOpens _ ↔ _
  rw [mem_graphsComplementOpens]
  constructor
  · intro h l hl
    exact h ⟨x l, (ChainNode.mem_pointsAt _).2 ⟨l, hl, rfl⟩⟩
  · rintro h ⟨q, hq'⟩
    obtain ⟨l, hl, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq'
    exact h l hl

end Opens

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- Puncturing at more labels is an open immersion. -/
theorem isOpenImmersion_labelsHom {J J' : Set (FactorisationOperation.Label ρ)} (h : J ⊆ J') :
    IsOpenImmersion (functionsTestHom X (labelsHom x h)).left :=
  isOpenImmersion_functionsTestHom (labelsHom x h) rfl

variable (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
  (J : Set (FactorisationOperation.Label ρ)) {C : Set (FactorisationOperation.Label ρ)}
  (hC : ∀ i j, (FactorisationOperation.colour ρ).cluster i j → i ∈ C → j ∈ C)

include hx hC in
/-- **The disc punctured at some labels is covered by those punctured also at a union of clusters
and at the other clusters.** -/
theorem isOpenPair_labels :
    IsOpenPair (functionsTestHom X (labelsHom x (Set.subset_union_left : J ⊆ J ∪ C)))
      (functionsTestHom X (labelsHom x (Set.subset_union_left : J ⊆ J ∪ Cᶜ))) := by
  refine ⟨isOpenImmersion_labelsHom _, isOpenImmersion_labelsHom _, fun y => ?_⟩
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve
    (labelsDisc x (∅ : Set (FactorisationOperation.Label ρ))).tuple
  let p : _ ⟶ discTupleOver i := PuncturedDiscData.toDisc (D := labelsDisc x J) hi
  have hy := (mem_range_toDisc_labels hi J _).1 ⟨y, rfl⟩
  have key : ∀ {J' : Set (FactorisationOperation.Label ρ)} (h : J ⊆ J'),
      p.left y ∈ Set.range (PuncturedDiscData.toDisc (D := labelsDisc x J') hi).left →
        ∃ y', (functionsTestHom X (labelsHom x h)).left y' = y := fun h ⟨y', hy'⟩ => by
    refine ⟨y', p.left.isOpenEmbedding.injective (Eq.trans ?_ hy')⟩
    exact left_apply_of_comp_eq (functionsTestHom_samePoints (X := X) (labelsHom x h) rfl hi) y'
  by_cases hmem : ∀ l ∈ C, i (p.left y) ∉ Set.range (pullback.lift (x l).left
      (𝟙 (testScheme R).left) (by simp) : (testScheme R).left ⟶ pullback X.hom (testScheme R).hom)
  · exact Or.inl (key _ ((mem_range_toDisc_labels hi _ _).2 fun l hl =>
      hl.elim (hy l) (hmem l)))
  · simp only [not_forall, not_not] at hmem
    obtain ⟨l, hl, hz⟩ := hmem
    refine Or.inr (key _ ((mem_range_toDisc_labels hi _ _).2 fun l' hl' => hl'.elim (hy l') ?_))
    exact fun hl' => Set.disjoint_left.1 (disjoint_graphs hx fun hc => hl' (hC _ _ hc hl)) hz

/-- **These meet where all labels are punctured.** -/
theorem isPullback_labels :
    IsPullback (functionsTestHom X (labelsHom x (Set.subset_univ (J ∪ C))))
      (functionsTestHom X (labelsHom x (Set.subset_univ (J ∪ Cᶜ))))
      (functionsTestHom X (labelsHom x (Set.subset_union_left : J ⊆ J ∪ C)))
      (functionsTestHom X (labelsHom x (Set.subset_union_left : J ⊆ J ∪ Cᶜ))) := by
  have := isOpenImmersion_labelsHom (x := x) (Set.subset_univ (J ∪ C))
  have := isOpenImmersion_labelsHom (x := x) (Set.subset_union_left : J ⊆ J ∪ Cᶜ)
  refine isPullback_of_preimage ((labelsHom_comp _ _).trans (labelsHom_comp _ _).symm)
    fun z y hzy => ?_
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve
    (labelsDisc x (∅ : Set (FactorisationOperation.Label ρ))).tuple
  have hc : ∀ {J₁ J₂ : Set (FactorisationOperation.Label ρ)} (h : J₁ ⊆ J₂) (y),
      (PuncturedDiscData.toDisc (D := labelsDisc x J₁) hi).left
          ((functionsTestHom X (labelsHom x h)).left y) =
        (PuncturedDiscData.toDisc (D := labelsDisc x J₂) hi).left y := fun h y =>
    left_apply_of_comp_eq (functionsTestHom_samePoints (X := X) (labelsHom x h) rfl hi) y
  let p : _ ⟶ discTupleOver i := PuncturedDiscData.toDisc (D := labelsDisc x (J ∪ C)) hi
  have h₁ := (mem_range_toDisc_labels hi _ _).1 ⟨z, rfl⟩
  have h₂ := (mem_range_toDisc_labels hi _ _).1 ⟨y, rfl⟩
  rw [← hc Set.subset_union_left, hzy, hc] at h₂
  obtain ⟨z', hz'⟩ := (mem_range_toDisc_labels hi Set.univ (p.left z)).2 fun l _ => by
    by_cases hl : l ∈ C
    · exact h₁ l (Or.inr hl)
    · exact h₂ l (Or.inr hl)
  exact ⟨z', p.left.isOpenEmbedding.injective
    ((hc (Set.subset_univ (J ∪ C)) z').trans hz')⟩

end LanglandsTheory

end
