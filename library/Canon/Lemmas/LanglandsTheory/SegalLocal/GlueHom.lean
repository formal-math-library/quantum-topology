import Canon.Lemmas.LanglandsTheory.SegalLocal.Frames
import Canon.Lemmas.LanglandsTheory.SegalLocal.PieceCharts
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts
import Canon.Lemmas.LanglandsStatement.Hecke.PartialGlue

/-!
# Maps of bundles at nodes that extend a map off all labels

Let a map be given of the bundles of two chains on discs at the node where all labels are
punctured, over maps of operations and algebras.  It extends to a node around all labels as soon
as it does on the pieces of each cluster, and inside a cluster as soon as it does off some labels
and on the disc around them.  A morphism to a part that agrees with it off all labels gives an
extension at every node equivalent to a lift of one of the part.

## Main definitions

* `LanglandsTheory.ExtendsTop`: the map off all labels extends to a node.
* `LanglandsTheory.CarriesPart`: a map at a node carries one morphism to a part to another.

## Main results

* `LanglandsTheory.ExtendsTop.of_clusters`, `LanglandsTheory.ExtendsTop.of_disc`
* `LanglandsTheory.extendsTop_of_part`, `LanglandsTheory.CarriesPart.agree`
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.Hecke (topNode le_topNode restrict_liftDiscHom)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {A B U : ChainPoint.{u, w} X (hopfGroup k H)}
  {h' : (FactorisationOperation.colour B.operation).isHecke = true}
  {o : A.operation ⟶ B.operation} {φ : A.algebra ⟶ B.algebra}
  {hp : ∀ i, B.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap o i)}

/-- The maps of the bundles of two chains at a node. -/
abbrev NodeTorsorMap (o : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap o i))
    (n : ChainNode B.operation) : Type u :=
  MapOver (functionsTestHom X (ChainPoint.liftDiscHom o φ hp n)) (B.torsor n)
    (A.torsor (n.lift o))

variable (top : NodeTorsorMap o φ hp (topNode h'))

/-- The map off all labels extends to a node around all labels. -/
def ExtendsTop (n : ChainNode B.operation) (J : Set (FactorisationOperation.Label B.operation)) :
    Prop :=
  ∃ t : NodeTorsorMap o φ hp (aroundAll n J),
    (B.restrict (le_topNode h' n J)).hom ≫ t.hom =
      top.hom ≫ (A.restrict (ChainNode.lift_monotone o (le_topNode h' n J))).hom

variable (u : B ⟶ U) (g : A ⟶ U)
  (hgo : o ≫ ChainPoint.Hom.operation u = ChainPoint.Hom.operation g)

include hgo in
/-- The lift of a node along the morphism out of the first chain is the lift of its lift. -/
theorem lift_le_lift_part {m : ChainNode B.operation} {y : ChainNode U.operation}
    (h : m ≤ y.lift (ChainPoint.Hom.operation u)) :
    m.lift o ≤ y.lift (ChainPoint.Hom.operation g) := by
  rw [← hgo]
  exact (ChainNode.lift_monotone o h).trans (ChainNode.lift_comp_le _ _ _).2

/-- A map at a node carries one morphism to a part to the other at a node of the part. -/
def CarriesPart {m : ChainNode B.operation} (t : NodeTorsorMap o φ hp m)
    (y : ChainNode U.operation) : Prop :=
  ∃ hm : m ≤ y.lift (ChainPoint.Hom.operation u),
    (ChainPoint.Hom.torsor u y).hom ≫ (B.restrict hm).hom ≫ t.hom =
      (ChainPoint.Hom.torsor g y).hom ≫ (A.restrict (lift_le_lift_part u g hgo hm)).hom

end

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B U : ChainPoint.{u, w} X (hopfGroup k H)}
  {h' : (FactorisationOperation.colour B.operation).isHecke = true}
  {o : A.operation ⟶ B.operation} {φ : A.algebra ⟶ B.algebra}
  {hp : ∀ i, B.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap o i)}
  {top : NodeTorsorMap o φ hp (topNode h')}

omit [IsAlgClosed k] in
/-- An extension passes to every node around all labels to which the node restricts. -/
theorem ExtendsTop.mono {n n' : ChainNode B.operation}
    {J J' : Set (FactorisationOperation.Label B.operation)}
    (h : ExtendsTop top n J) (hle : aroundAll n J ≤ aroundAll n' J') : ExtendsTop top n' J' := by
  obtain ⟨t, ht⟩ := h
  refine ⟨(A.restrict (ChainNode.lift_monotone o hle)).lift
    ((B.restrict hle).compOver t (restrict_liftDiscHom o φ hp hle)) _ rfl, ?_⟩
  refine hom_comp_eq_of_comp (A.restrict (ChainNode.lift_monotone o hle)) (B.restrict _) _
    (top.compOver (A.restrict _) rfl)
    (restrict_liftDiscHom o φ hp (le_topNode h' n' J')) ?_
  show _ = (top.hom ≫ _) ≫ _
  rw [MapOver.lift_hom_fst]
  show _ ≫ (B.restrict hle).hom ≫ t.hom = _
  rw [← Category.assoc, B.restrict_trans, Category.assoc, A.restrict_trans]
  exact ht

/-- **An extension may be given on a union of clusters and on the others.** -/
theorem ExtendsTop.of_pieces {n : ChainNode B.operation}
    {J C : Set (FactorisationOperation.Label B.operation)}
    (hC : ∀ i j, (FactorisationOperation.colour B.operation).cluster i j → i ∈ C → j ∈ C)
    (h₁ : ExtendsTop top n (J ∪ C)) (h₂ : ExtendsTop top n (J ∪ Cᶜ)) : ExtendsTop top n J := by
  obtain ⟨t₁, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  have l₁ : aroundAll n J ≤ aroundAll n (J ∪ C) := aroundAll_mono n Set.subset_union_left
  have l₂ : aroundAll n J ≤ aroundAll n (J ∪ Cᶜ) := aroundAll_mono n Set.subset_union_left
  have lU : ∀ J', aroundAll n J' ≤ aroundAll n Set.univ := fun J' =>
    aroundAll_mono n (Set.subset_univ J')
  have lT : aroundAll n Set.univ ≤ topNode h' := le_topNode h' n Set.univ
  let e₁ := (B.restrict (lU (J ∪ C)))
  let e₂ := (B.restrict (lU (J ∪ Cᶜ)))
  have hsplit : (B.restrict lT).hom ≫ e₁.hom ≫ t₁.hom ≫
        (A.restrict (ChainNode.lift_monotone o l₁)).hom =
      (B.restrict lT).hom ≫ e₂.hom ≫ t₂.hom ≫
        (A.restrict (ChainNode.lift_monotone o l₂)).hom := by
    rw [← Category.assoc, B.restrict_trans, ← Category.assoc (B.restrict _).hom, ht₁,
      Category.assoc, A.restrict_trans, ← Category.assoc (B.restrict lT).hom, B.restrict_trans,
      ← Category.assoc (B.restrict _).hom, ht₂, Category.assoc, A.restrict_trans]
  have : IsIso (B.restrict lT).hom := ⟨⟨(B.restrict (show topNode h' ≤ aroundAll n Set.univ from
      ⟨subset_rfl, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩)).hom,
    (B.restrict_trans _ _).trans (B.restrict_refl _),
    (B.restrict_trans _ _).trans (B.restrict_refl _)⟩⟩
  let d₀ := functionsTestHom X (ChainPoint.liftDiscHom o φ hp (aroundAll n J))
  let p₁ := functionsTestHom X (ChainNode.discHom B.disjoint l₁)
  let p₂ := functionsTestHom X (ChainNode.discHom B.disjoint l₂)
  have eq₁ : p₁ = functionsTestHom X (labelsHom B.points (Set.subset_union_left : J ⊆ J ∪ C)) :=
    ChainPoint.functionsTestHom_congr rfl
  have eq₂ : p₂ = functionsTestHom X (labelsHom B.points (Set.subset_union_left : J ⊆ J ∪ Cᶜ)) :=
    ChainPoint.functionsTestHom_congr rfl
  have eu₁ : functionsTestHom X (ChainNode.discHom B.disjoint (lU (J ∪ C))) =
      functionsTestHom X (labelsHom B.points (Set.subset_univ (J ∪ C))) :=
    ChainPoint.functionsTestHom_congr rfl
  have eu₂ : functionsTestHom X (ChainNode.discHom B.disjoint (lU (J ∪ Cᶜ))) =
      functionsTestHom X (labelsHom B.points (Set.subset_univ (J ∪ Cᶜ))) :=
    ChainPoint.functionsTestHom_congr rfl
  have hD : IsPullback (functionsTestHom X (ChainNode.discHom B.disjoint (lU (J ∪ C))))
      (functionsTestHom X (ChainNode.discHom B.disjoint (lU (J ∪ Cᶜ)))) p₁ p₂ := by
    rw [eq₁, eq₂, eu₁, eu₂]
    exact isPullback_labels (x := B.points) J
  have hV : BeilinsonDrinfeldGrassmannian.IsOpenPair p₁ p₂ := by
    rw [eq₁, eq₂]
    exact isOpenPair_labels (x := B.points) B.disjoint J hC
  let f₁ := t₁.compOver (A.restrict (ChainNode.lift_monotone o l₁))
    (restrict_liftDiscHom o φ hp l₁).symm
  let f₂ := t₂.compOver (A.restrict (ChainNode.lift_monotone o l₂))
    (restrict_liftDiscHom o φ hp l₂).symm
  obtain ⟨t, ht⟩ := exists_mapOver_openPair hD hV (g := d₀) (g₁ := p₁ ≫ d₀) (g₂ := p₂ ≫ d₀)
    rfl rfl (B.restrict l₁) (B.restrict l₂) e₁ e₂
    ((B.restrict_trans l₁ (lU _)).trans (B.restrict_trans l₂ (lU _)).symm)
    f₁ f₂ ((cancel_epi (B.restrict lT).hom).1 hsplit)
  refine ⟨t, ?_⟩
  have e : (B.restrict (le_topNode h' n (J ∪ C))).hom ≫ (B.restrict l₁).hom =
      (B.restrict (le_topNode h' n J)).hom := B.restrict_trans _ _
  rw [← e, Category.assoc, ht]
  show _ ≫ t₁.hom ≫ _ = _
  rw [← Category.assoc, ht₁, Category.assoc, A.restrict_trans]

/-- **An extension may be given cluster by cluster.** -/
theorem ExtendsTop.of_clusters {n : ChainNode B.operation}
    {J : Set (FactorisationOperation.Label B.operation)}
    (h : ∀ i, ExtendsTop top n
      (J ∪ {j | ¬ (FactorisationOperation.colour B.operation).cluster i j}))
    (htop : ExtendsTop top n Set.univ) : ExtendsTop top n J := by
  classical
  have key : ∀ s : Finset (FactorisationOperation.Label B.operation), ExtendsTop top n
      (J ∪ {j | ∀ i ∈ s, ¬ (FactorisationOperation.colour B.operation).cluster i j}) := by
    intro s
    induction s using Finset.induction with
    | empty => exact htop.mono (aroundAll_mono n fun j _ => Or.inr (by simp))
    | @insert i s _ ih =>
      refine ExtendsTop.of_pieces
        (C := {j | (FactorisationOperation.colour B.operation).cluster i j}) (fun a b hab ha =>
          (FactorisationOperation.colour B.operation).cluster.trans ha hab)
        (ih.mono (aroundAll_mono n ?_)) ((h i).mono (aroundAll_mono n ?_))
      · rintro j (hj | hj)
        · exact Or.inl (Or.inl hj)
        · by_cases hc : (FactorisationOperation.colour B.operation).cluster i j
          · exact Or.inr hc
          · exact Or.inl (Or.inr (Finset.forall_mem_insert _ _ _ |>.2 ⟨hc, hj⟩))
      · rintro j (hj | hj)
        exacts [Or.inl (Or.inl hj), Or.inr hj]
  refine (key Finset.univ).mono (aroundAll_mono n ?_)
  rintro j (hj | hj)
  · exact hj
  · exact absurd ((FactorisationOperation.colour B.operation).cluster.refl j)
      (hj j (Finset.mem_univ j))

omit [IsAlgClosed k] in
/-- Restriction between nodes that restrict to each other is invertible. -/
theorem isIso_restrict_of_le_of_le {n n' : ChainNode B.operation} (h : n ≤ n') (h₁ : n' ≤ n) :
    IsIso (B.restrict h).hom :=
  ⟨⟨(B.restrict h₁).hom, (B.restrict_trans _ _).trans (B.restrict_refl _),
    (B.restrict_trans _ _).trans (B.restrict_refl _)⟩⟩

omit [IsAlgClosed k] in
/-- Nodes that restrict to each other have one punctured disc. -/
theorem isIso_discHom_of_le_of_le {n n' : ChainNode B.operation} (h : n ≤ n') (h₁ : n' ≤ n) :
    IsIso (functionsTestHom X (ChainNode.discHom B.disjoint h)) :=
  ⟨⟨functionsTestHom X (ChainNode.discHom B.disjoint h₁),
    (nodeHom_comp B.disjoint h₁ h).trans (nodeHom_refl B.disjoint _),
    (nodeHom_comp B.disjoint h h₁).trans (nodeHom_refl B.disjoint _)⟩⟩

variable (u : B ⟶ U) (g : A ⟶ U)
  (hgo : o ≫ ChainPoint.Hom.operation u = ChainPoint.Hom.operation g)

variable [IsIso (ChainPoint.Hom.map u)]
  (hgm : φ ≫ ChainPoint.Hom.map u = ChainPoint.Hom.map g)

include hgo hgm in
omit [IsAlgClosed k] in
/-- A morphism to a part gives a map at a node equivalent to a lift of one of the part. -/
theorem exists_nodeTorsorMap_of_part {m : ChainNode B.operation} {y : ChainNode U.operation}
    (hm : m ≤ y.lift (ChainPoint.Hom.operation u))
    (hm' : y.lift (ChainPoint.Hom.operation u) ≤ m) :
    ∃ t : NodeTorsorMap o φ hp m,
      (ChainPoint.Hom.torsor u y).hom ≫ (B.restrict hm).hom ≫ t.hom =
        (ChainPoint.Hom.torsor g y).hom ≫ (A.restrict (lift_le_lift_part u g hgo hm)).hom := by
  let d : m.disc B.points ⟶ y.disc U.points :=
    ChainNode.discHom B.disjoint hm ≫ ChainPoint.liftDiscHom (ChainPoint.Hom.operation u)
      (ChainPoint.Hom.map u) (ChainPoint.Hom.points_eq u) y
  have hd : functionsTestHom X (ChainPoint.liftDiscHom (ChainPoint.Hom.operation u)
      (ChainPoint.Hom.map u) (ChainPoint.Hom.points_eq u) y) ≫
        functionsTestHom X (ChainNode.discHom B.disjoint hm) = functionsTestHom X d :=
    ChainPoint.functionsTestHom_comp _ _ _ rfl
  have := LanglandsSpectral.isIso_liftDiscHom (ChainPoint.Hom.operation u) (ChainPoint.Hom.map u)
    (ChainPoint.Hom.points_eq u) y
  have : IsIso (functionsTestHom X (ChainPoint.liftDiscHom (ChainPoint.Hom.operation u)
      (ChainPoint.Hom.map u) (ChainPoint.Hom.points_eq u) y)) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map
      ((PuncturedDiscData.functionsFunctor.map _).op)))
  have := isIso_discHom_of_le_of_le hm hm'
  have : IsIso (functionsTestHom X d) := by
    rw [← hd]
    infer_instance
  let q := (ChainPoint.Hom.torsor u y).compOver (B.restrict hm) hd
  let v := q.lift (MapOver.idMap (B.torsor m) rfl) (inv (functionsTestHom X d))
    (IsIso.inv_hom_id _)
  have hv : v.hom ≫ q.hom = 𝟙 _ := MapOver.lift_hom_fst q _ _ _
  have : IsIso q.hom := q.isPullback.isIso_fst_of_isIso
  have hv' : q.hom ≫ v.hom = 𝟙 _ := by rw [← cancel_mono q.hom, Category.assoc, hv]; simp
  let r := A.restrict (lift_le_lift_part u g hgo hm)
  refine ⟨v.compOver ((ChainPoint.Hom.torsor g y).compOver r rfl) ?_, ?_⟩
  · rw [IsIso.inv_comp_eq, ← hd, Category.assoc,
      ChainPoint.functionsTestHom_comp (ChainPoint.liftDiscHom o φ hp m)
        (ChainNode.discHom B.disjoint hm) (ChainPoint.liftDiscHom o φ hp m ≫
          ChainNode.discHom B.disjoint hm) rfl,
      ChainPoint.functionsTestHom_comp (ChainPoint.liftDiscHom o φ hp m ≫
          ChainNode.discHom B.disjoint hm) _
        ((ChainPoint.liftDiscHom o φ hp m ≫ ChainNode.discHom B.disjoint hm) ≫
          ChainPoint.liftDiscHom (ChainPoint.Hom.operation u) (ChainPoint.Hom.map u)
            (ChainPoint.Hom.points_eq u) y) rfl,
      ChainPoint.functionsTestHom_comp (ChainNode.discHom A.disjoint _) _
        (ChainNode.discHom A.disjoint _ ≫ ChainPoint.liftDiscHom (ChainPoint.Hom.operation g)
          (ChainPoint.Hom.map g) (ChainPoint.Hom.points_eq g) y) rfl]
    refine ChainPoint.functionsTestHom_congr ?_
    show 𝟙 _ ≫ ChainPoint.Hom.map g = (φ ≫ 𝟙 _) ≫ ChainPoint.Hom.map u
    rw [Category.id_comp, Category.comp_id, hgm]
  · show _ ≫ _ ≫ v.hom ≫ _ ≫ r.hom = _
    have e : (ChainPoint.Hom.torsor u y).hom ≫ (B.restrict hm).hom ≫ v.hom = 𝟙 _ :=
      (Category.assoc _ _ _).symm.trans hv'
    rw [reassoc_of% e]

variable {u g hgo}

omit [IsAlgClosed k] in
/-- Maps carried from nodes of the part agree. -/
theorem CarriesPart.agree {m m' mid : ChainNode B.operation} {y e : ChainNode U.operation}
    {t : NodeTorsorMap o φ hp m} {t' : NodeTorsorMap o φ hp m'}
    (ht : CarriesPart u g hgo t y) (ht' : CarriesPart u g hgo t' e) (hye : y ≤ e)
    (he : e.lift (ChainPoint.Hom.operation u) ≤ m') (hle : m ≤ m') (l : mid ≤ m) :
    (B.restrict hle).hom ≫ t.hom ≫ (A.restrict (ChainNode.lift_monotone o l)).hom =
      t'.hom ≫ (A.restrict (ChainNode.lift_monotone o (l.trans hle))).hom := by
  obtain ⟨hm, ht⟩ := ht
  obtain ⟨hm', ht'⟩ := ht'
  have := LanglandsSpectral.isIso_chainTorsor_hom u e
  have := isIso_restrict_of_le_of_le hm' he
  refine (cancel_epi ((ChainPoint.Hom.torsor u e).hom ≫ (B.restrict hm').hom)).1 ?_
  have e₁ : (ChainPoint.Hom.torsor u e).hom ≫ (B.restrict hm').hom ≫ (B.restrict hle).hom =
      (U.restrict hye).hom ≫ (ChainPoint.Hom.torsor u y).hom ≫ (B.restrict hm).hom := by
    rw [B.restrict_trans, ← Category.assoc, ChainPoint.Hom.naturality u hye, Category.assoc,
      B.restrict_trans]
  simp only [Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% ht, ← Category.assoc (U.restrict hye).hom,
    ChainPoint.Hom.naturality g hye, reassoc_of% ht']
  simp only [Category.assoc, A.restrict_trans]

omit [IsAlgClosed k] [IsIso (ChainPoint.Hom.map u)] in
/-- What is carried to a part is carried to its parts. -/
theorem CarriesPart.comp {V : ChainPoint.{u, w} X (hopfGroup k H)} (p : U ⟶ V)
    {m : ChainNode B.operation} {t : NodeTorsorMap o φ hp m} {E : ChainNode V.operation}
    (h : CarriesPart u g hgo t (E.lift (ChainPoint.Hom.operation p)))
    (hop : o ≫ ChainPoint.Hom.operation (u ≫ p) = ChainPoint.Hom.operation (g ≫ p)) :
    CarriesPart (u ≫ p) (g ≫ p) hop t E := by
  obtain ⟨hm, ht⟩ := h
  refine ⟨hm.trans (ChainNode.lift_comp_le _ _ _).2, ?_⟩
  show (((ChainPoint.Hom.torsor p E).hom ≫ (ChainPoint.Hom.torsor u _).hom) ≫ _) ≫ _ ≫ _ =
    (((ChainPoint.Hom.torsor p E).hom ≫ (ChainPoint.Hom.torsor g _).hom) ≫ _) ≫ _
  simp only [Category.assoc]
  rw [← Category.assoc (B.restrict _).hom, B.restrict_trans, ht, A.restrict_trans]

omit [IsAlgClosed k] in
/-- One map at most is carried from a node whose lift is the node. -/
theorem CarriesPart.unique {m : ChainNode B.operation} {t t' : NodeTorsorMap o φ hp m}
    {y : ChainNode U.operation} (h : CarriesPart u g hgo t y) (h₁ : CarriesPart u g hgo t' y)
    (hy : y.lift (ChainPoint.Hom.operation u) ≤ m) : t = t' := by
  have e := h.agree h₁ (le_refl y) hy (le_refl m) (le_refl m)
  rw [B.restrict_refl, Category.id_comp, A.restrict_refl, Category.comp_id] at e
  exact MapOver.ext (e.trans (Category.comp_id _))

include hgm in
omit [IsAlgClosed k] in
/-- **A morphism to a part extends the map off all labels** to a node around all labels
equivalent to a lift. -/
theorem extendsTop_of_part {n : ChainNode B.operation}
    {J : Set (FactorisationOperation.Label B.operation)} {y e : ChainNode U.operation}
    (he : CarriesPart u g hgo top e) (hye : y ≤ e)
    (het : e.lift (ChainPoint.Hom.operation u) ≤ topNode h')
    (hm : aroundAll n J ≤ y.lift (ChainPoint.Hom.operation u))
    (hm' : y.lift (ChainPoint.Hom.operation u) ≤ aroundAll n J) :
    ∃ t : NodeTorsorMap o φ hp (aroundAll n J), CarriesPart u g hgo t y ∧
      (B.restrict (le_topNode h' n J)).hom ≫ t.hom =
        top.hom ≫ (A.restrict (ChainNode.lift_monotone o (le_topNode h' n J))).hom := by
  obtain ⟨t, ht⟩ := exists_nodeTorsorMap_of_part u g hgo hgm (hp := hp) hm hm'
  refine ⟨t, ⟨hm, ht⟩, ?_⟩
  have h := CarriesPart.agree ⟨hm, ht⟩ he hye het (le_topNode h' n J) (le_refl _)
  rwa [A.restrict_refl, Category.comp_id] at h

omit [IsIso (ChainPoint.Hom.map u)] in
/-- **An extension may be given off some labels and on the disc around them.** -/
theorem ExtendsTop.of_disc {n : ChainNode B.operation}
    {J Q : Set (FactorisationOperation.Label B.operation)} {m mp : ChainNode B.operation}
    (hs : m.support = Q) (hp0 : m.punctured = ∅) (hmp : mp.support = Q) (hmpp : mp.punctured = Q)
    (l₂ : aroundAll n J ≤ m) (hle : m ≤ mp) (t₁ : NodeTorsorMap o φ hp (aroundAll n (J ∪ Q)))
    (ht₁ : (B.restrict (le_topNode h' n (J ∪ Q))).hom ≫ t₁.hom =
      top.hom ≫ (A.restrict (ChainNode.lift_monotone o (le_topNode h' n (J ∪ Q)))).hom)
    (t₂ : NodeTorsorMap o φ hp m) (hmid : aroundAll n (J ∪ Q) ≤ mp)
    (h₂ : (B.restrict hle).hom ≫ t₂.hom ≫ (A.restrict (ChainNode.lift_monotone o l₂)).hom =
      (B.restrict hmid).hom ≫ t₁.hom ≫ (A.restrict (ChainNode.lift_monotone o
        (aroundAll_mono n (Set.subset_union_left : J ⊆ J ∪ Q)))).hom) :
    ExtendsTop top n J := by
  obtain ⟨ms, mq, mi, mh, hms, hmi, hmc⟩ := m
  obtain ⟨ps, pq, pi, ph, hps, hpi, hpc⟩ := mp
  dsimp only at hs hp0 hmp hmpp
  obtain rfl : Q = ms := hs.symm
  obtain rfl : Q = ps := hmp.symm
  subst hp0
  subst pq
  have l₁ : aroundAll n J ≤ aroundAll n (J ∪ Q) := aroundAll_mono n Set.subset_union_left
  have hemp : ChainNode.pointsAt B.points (∅ : Set (FactorisationOperation.Label B.operation)) =
      ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi
  have eq₁ : functionsTestHom X (ChainNode.discHom B.disjoint l₁) =
      functionsTestHom X (labelsHom B.points (Set.subset_union_left : J ⊆ J ∪ Q)) :=
    ChainPoint.functionsTestHom_congr rfl
  have hc : BeilinsonDrinfeldGrassmannian.HasGlueCharts
      (functionsTestHom X (ChainNode.discHom B.disjoint l₁))
      (functionsTestHom X (ChainNode.discHom B.disjoint l₂)) := by
    rw [eq₁]
    exact hasGlueCharts_labelsPiece (x := B.points) (J := J) (Q := Q)
      (ChainNode.discHom B.disjoint l₂) rfl hemp
  have hD : IsPullback (functionsTestHom X (ChainNode.discHom B.disjoint hmid))
      (functionsTestHom X (ChainNode.discHom B.disjoint hle))
      (functionsTestHom X (ChainNode.discHom B.disjoint l₁))
      (functionsTestHom X (ChainNode.discHom B.disjoint l₂)) := by
    rw [eq₁]
    exact isPullback_labelsPiece (x := B.points) (J := J) (Q := Q)
      (ChainNode.discHom B.disjoint l₂) rfl hemp (ChainNode.discHom B.disjoint hmid)
      (ChainNode.discHom B.disjoint hle) rfl rfl
  let a₀ := t₁.compOver (A.restrict (ChainNode.lift_monotone o l₁))
    (restrict_liftDiscHom o φ hp l₁).symm
  let b₀ := t₂.compOver (A.restrict (ChainNode.lift_monotone o l₂))
    (restrict_liftDiscHom o φ hp l₂).symm
  obtain ⟨t, ht, -⟩ := hc.exists_mapOver hD (B.restrict hmid) (B.restrict hle) (B.restrict l₁)
    (B.restrict l₂) ((B.restrict_trans _ _).trans (B.restrict_trans _ _).symm)
    (f := functionsTestHom X (ChainPoint.liftDiscHom o φ hp (aroundAll n J))) rfl rfl a₀ b₀ (by
      show _ ≫ t₁.hom ≫ _ = _ ≫ t₂.hom ≫ _
      exact h₂.symm)
  refine ⟨t, ?_⟩
  have e : (B.restrict (le_topNode h' n (J ∪ Q))).hom ≫ (B.restrict l₁).hom =
      (B.restrict (le_topNode h' n J)).hom := B.restrict_trans _ _
  rw [← e, Category.assoc, ht]
  show _ ≫ t₁.hom ≫ _ = _
  rw [← Category.assoc, ht₁, Category.assoc, A.restrict_trans]

end LanglandsTheory

end
