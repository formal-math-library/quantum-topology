import Canon.Lemmas.LanglandsTheory.SegalLocal.DiscRestrict
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport

/-!
# A chain on discs from its bundles at the cuts

A cut of an operation is a node around all labels with none punctured.  Bundles at the cuts with
identifications off all labels make a chain on discs as soon as they are identified, compatibly
with these, off the labels where a node lets two cuts differ: restriction of nodes around fewer
labels factors through nodes around all labels, where maps are determined off all labels.

## Main definitions

* `LanglandsTheory.CutBundles`, `LanglandsTheory.CutBundles.toChain`

## Main results

* `LanglandsTheory.CutBundles.restrictCut_eq`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Nodes

variable {ρ : FactorisationOperation.{w}}

/-- The node around all labels with given punctures and the inputs of a node. -/
@[reducible] def aroundAll (n : ChainNode ρ) (J : Set (FactorisationOperation.Label ρ)) :
    ChainNode ρ where
  support := Set.univ
  punctured := J
  inputs := n.inputs
  isHecke := n.isHecke
  punctured_subset := Set.subset_univ J
  inputs_subset := n.inputs_subset
  mem_of_precedes := n.mem_of_precedes

/-- The labels reached by the inputs in exactly one of the sets of two nodes. -/
def changedLabels (n n' : ChainNode ρ) : Set (FactorisationOperation.Label ρ) :=
  {j | ∃ a, ¬ (a ∈ n.inputs ↔ a ∈ n'.inputs) ∧ FactorisationOperation.Reaches ρ a j}

/-- Enlarging the punctures restricts nodes around all labels. -/
theorem aroundAll_mono (n : ChainNode ρ) {J J' : Set (FactorisationOperation.Label ρ)}
    (h : J ⊆ J') : aroundAll n J ≤ aroundAll n J' :=
  ⟨subset_rfl, fun _ hj _ => h hj, fun _ ha => absurd Iff.rfl ha⟩

/-- A node around all labels restricts to the node when its punctures near it are punctured. -/
theorem aroundAll_le {n : ChainNode ρ} {J : Set (FactorisationOperation.Label ρ)}
    (h : ∀ j ∈ J, FactorisationOperation.Near ρ n.support j → j ∈ n.punctured) :
    aroundAll n J ≤ n :=
  ⟨Set.subset_univ _, h, fun _ ha => absurd Iff.rfl ha⟩

/-- A cut restricts to a node around all labels with the labels of their difference punctured. -/
theorem aroundAll_empty_le (n : ChainNode ρ) {n' : ChainNode ρ}
    {J : Set (FactorisationOperation.Label ρ)} (h : changedLabels n n' ⊆ J) :
    aroundAll n ∅ ≤ aroundAll n' J :=
  ⟨subset_rfl, fun _ hj => absurd hj (Set.notMem_empty _),
    fun a ha _ hj _ => h ⟨a, ha, hj⟩⟩

/-- The cut of a node restricts to it. -/
theorem cut_le (n : ChainNode ρ) : aroundAll n ∅ ≤ n :=
  aroundAll_le fun _ hj => absurd hj (Set.notMem_empty _)

/-- The labels where a restriction of nodes changes inputs are punctured near the smaller disc. -/
theorem mem_punctured_of_changed {n n' : ChainNode ρ} (h : n ≤ n')
    {j : FactorisationOperation.Label ρ} (hj : j ∈ changedLabels n n')
    (hn : FactorisationOperation.Near ρ n'.support j) : j ∈ n'.punctured := by
  obtain ⟨a, ha, hr⟩ := hj
  exact h.2.2 a ha j hr hn

end Nodes

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  {x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)}
  (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)

variable (x) in
/-- The disc around all labels with all of them punctured. -/
abbrev topDisc : PuncturedDiscData X :=
  ⟨R, ChainNode.pointsAt x Set.univ, ChainNode.pointsAt x Set.univ, subset_rfl⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
variable (x) in
/-- A node around all labels restricts to the disc with all of them punctured. -/
abbrev toTopDisc (n : ChainNode ρ) (J : Set (FactorisationOperation.Label ρ)) :
    (aroundAll n J).disc x ⟶ topDisc x where
  map := 𝟙 R
  exists_eq q hq := ⟨q, hq, by simp [testHom]⟩
  mem_punctured q hq := Or.inl (by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact (ChainNode.mem_pointsAt _).2 ⟨i, Set.mem_univ _, by simp [testHom]⟩)

omit [IsAlgClosed k] in
/-- Restrictions of the discs of nodes compose. -/
theorem nodeHom_comp {n n' n'' : ChainNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    functionsTestHom X (ChainNode.discHom hx h') ≫ functionsTestHom X (ChainNode.discHom hx h) =
      functionsTestHom X (ChainNode.discHom hx (h.trans h')) :=
  ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _)

omit [IsAlgClosed k] in
/-- Restriction to the disc with all labels punctured factors through nodes around all labels. -/
theorem topHom_comp {n n' : ChainNode ρ} {J J' : Set (FactorisationOperation.Label ρ)}
    (h : aroundAll n J ≤ aroundAll n' J') :
    functionsTestHom X (toTopDisc x n' J') ≫ functionsTestHom X (ChainNode.discHom hx h) =
      functionsTestHom X (toTopDisc x n J) :=
  ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _)

omit [IsAlgClosed k] in
/-- The restriction of a node to itself is the identity. -/
theorem nodeHom_refl (n : ChainNode ρ) :
    functionsTestHom X (ChainNode.discHom hx (le_refl n)) = 𝟙 _ :=
  (ChainPoint.functionsTestHom_congr (f := ChainNode.discHom hx (le_refl n)) (g := 𝟙 _) rfl).trans
    ((congrArg testHom (PuncturedDiscData.functionsFunctor.map_id (n.disc x))).trans
      (PuncturedDiscData.testHom_id _))

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A composite of maps of bundles over a map of bases is the map it becomes after a further
map. -/
theorem hom_comp_eq_of_comp {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y} {a : Z ⟶ Y''} {b : Y'' ⟶ Y'}
    {c : Z ⟶ Y'} {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {Q' : SchemeTorsor G Y''}
    {S : SchemeTorsor G Z} (q : MapOver f Q P) (t : MapOver a S Q') (r : MapOver b Q' Q)
    (s : MapOver c S Q) (w : a ≫ b = c)
    (e : t.hom ≫ r.hom ≫ q.hom = s.hom ≫ q.hom) : t.hom ≫ r.hom = s.hom :=
  congrArg MapOver.hom (MapOver.hom_ext_of_comp q (m := t.compOver r w) (m' := s)
    ((Category.assoc _ _ _).trans e))

/-- A chain on discs from its bundles at nodes and their restrictions. -/
def chainOfNodes
    (t : ∀ n : ChainNode ρ, SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))))
    (r : ∀ {n n' : ChainNode ρ} (h : n ≤ n'),
      MapOver (functionsTestHom X (ChainNode.discHom hx h)) (t n') (t n))
    (hr : ∀ n, (r (le_refl n)).hom = 𝟙 _)
    (hrt : ∀ {n n' n'' : ChainNode ρ} (h : n ≤ n') (h' : n' ≤ n''),
      (r h').hom ≫ (r h).hom = (r (h.trans h')).hom) :
    ChainPoint.{u, w} X (hopfGroup k H) where
  operation := ρ
  algebra := R
  points := x
  disjoint := hx
  torsor := t
  restrict := r
  restrict_refl := hr
  restrict_trans := hrt

/-- Bundles at the cuts with their restrictions to the disc with all labels punctured. -/
structure CutBundles (H : Type u) [CommRing H] [HopfAlgebra k H] (ρ : FactorisationOperation.{w})
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)) where
  /-- The bundle off all labels. -/
  top : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (topDisc x)))
  /-- The bundle at a cut. -/
  bundle (c : ChainNode ρ) : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj ((aroundAll c ∅).disc x)))
  /-- It depends on the inputs alone. -/
  bundle_congr {c c' : ChainNode ρ} (h : c.inputs = c'.inputs) : HEq (bundle c) (bundle c')
  /-- Its restriction off all labels. -/
  toBundle (c : ChainNode ρ) : MapOver (functionsTestHom X (toTopDisc x c ∅)) top (bundle c)
  /-- The restriction depends on the inputs alone. -/
  toBundle_congr {c c' : ChainNode ρ} (h : c.inputs = c'.inputs) :
    HEq (toBundle c).hom (toBundle c').hom

namespace CutBundles

variable (T : CutBundles H ρ x)

/-- The bundle at a node: that of its cut on its punctured disc. -/
def nodeTorsor (n : ChainNode ρ) :
    SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))) :=
  (T.bundle n).pullback (functionsTestHom X (ChainNode.discHom hx (cut_le n)))

/-- The bundle at a node as a restriction of that of its cut. -/
def fromNode (n : ChainNode ρ) :
    MapOver (functionsTestHom X (ChainNode.discHom hx (cut_le n))) (T.nodeTorsor hx n)
      (T.bundle n) :=
  MapOver.ofPullback _ _

omit [IsAlgClosed k] in
/-- The cut of a node around all labels is that of the node. -/
theorem exists_fromAround (n : ChainNode ρ) (J : Set (FactorisationOperation.Label ρ)) :
    ∃ (e : MapOver (functionsTestHom X (ChainNode.discHom hx
      (aroundAll_mono n (Set.empty_subset J)))) (T.nodeTorsor hx (aroundAll n J)) (T.bundle n))
      (t : MapOver (functionsTestHom X (toTopDisc x n J)) T.top (T.nodeTorsor hx (aroundAll n J))),
      t.hom ≫ e.hom = (T.toBundle n).hom := by
  have key : ∀ (B : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj ((aroundAll n ∅).disc x))))
      (b : MapOver (functionsTestHom X (toTopDisc x n ∅)) T.top B),
      HEq (T.bundle n) B → HEq (T.toBundle n).hom b.hom →
      ∃ (e : MapOver (functionsTestHom X (ChainNode.discHom hx
        (aroundAll_mono n (Set.empty_subset J))))
          (B.pullback (functionsTestHom X (ChainNode.discHom hx (cut_le (aroundAll n J)))))
          (T.bundle n))
        (t : MapOver (functionsTestHom X (toTopDisc x n J)) T.top
          (B.pullback (functionsTestHom X (ChainNode.discHom hx (cut_le (aroundAll n J)))))),
        t.hom ≫ e.hom = (T.toBundle n).hom := by
    intro B b hB hb
    obtain rfl := eq_of_heq hB
    obtain rfl := MapOver.ext (eq_of_heq hb)
    exact ⟨MapOver.ofPullback _ _, (MapOver.ofPullback _ _).lift (T.toBundle n) _ (topHom_comp hx _),
      MapOver.lift_hom_fst _ _ _ _⟩
  exact key (T.bundle (aroundAll n J)) (T.toBundle (aroundAll n J)) (T.bundle_congr rfl)
    (T.toBundle_congr rfl)

/-- The bundle at a node around all labels as a restriction of that of the node's cut. -/
def fromAround (n : ChainNode ρ) (J : Set (FactorisationOperation.Label ρ)) :
    MapOver (functionsTestHom X (ChainNode.discHom hx (aroundAll_mono n (Set.empty_subset J))))
      (T.nodeTorsor hx (aroundAll n J)) (T.bundle n) :=
  (T.exists_fromAround hx n J).choose

/-- The restriction of the bundle at a node around all labels off all labels. -/
def topMap (n : ChainNode ρ) (J : Set (FactorisationOperation.Label ρ)) :
    MapOver (functionsTestHom X (toTopDisc x n J)) T.top (T.nodeTorsor hx (aroundAll n J)) :=
  (T.exists_fromAround hx n J).choose_spec.choose

omit [IsAlgClosed k] in
/-- It is the restriction of the bundle of the cut. -/
theorem topMap_fromAround (n : ChainNode ρ) (J : Set (FactorisationOperation.Label ρ)) :
    (T.topMap hx n J).hom ≫ (T.fromAround hx n J).hom = (T.toBundle n).hom :=
  (T.exists_fromAround hx n J).choose_spec.choose_spec

/-- Maps out of a bundle around all labels are determined off all labels. -/
theorem hom_eq {n : ChainNode ρ} {J : Set (FactorisationOperation.Label ρ)}
    {Y : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor (hopfGroup k H) Y}
    {f : testScheme (PuncturedDiscData.functionsFunctor.obj ((aroundAll n J).disc x)) ⟶ Y}
    {m m' : MapOver f (T.nodeTorsor hx (aroundAll n J)) P}
    (h : (T.topMap hx n J).hom ≫ m.hom = (T.topMap hx n J).hom ≫ m'.hom) : m = m' :=
  mapOver_eq_of_puncture (toTopDisc x n J) rfl (T.topMap hx n J) h

/-- Composites out of a bundle around all labels are determined off all labels. -/
theorem comp_hom_eq {n : ChainNode ρ} {J : Set (FactorisationOperation.Label ρ)}
    {Y Y₁ Y₂ : Over (Spec (CommRingCat.of k))}
    {a₁ : testScheme (PuncturedDiscData.functionsFunctor.obj ((aroundAll n J).disc x)) ⟶ Y₁}
    {a₂ : testScheme (PuncturedDiscData.functionsFunctor.obj ((aroundAll n J).disc x)) ⟶ Y₂}
    {b₁ : Y₁ ⟶ Y} {b₂ : Y₂ ⟶ Y} {P : SchemeTorsor (hopfGroup k H) Y}
    {Q₁ : SchemeTorsor (hopfGroup k H) Y₁} {Q₂ : SchemeTorsor (hopfGroup k H) Y₂}
    (m₁ : MapOver a₁ (T.nodeTorsor hx (aroundAll n J)) Q₁) (r₁ : MapOver b₁ Q₁ P)
    (m₂ : MapOver a₂ (T.nodeTorsor hx (aroundAll n J)) Q₂) (r₂ : MapOver b₂ Q₂ P)
    (w : a₁ ≫ b₁ = a₂ ≫ b₂)
    (e : (T.topMap hx n J).hom ≫ m₁.hom ≫ r₁.hom = (T.topMap hx n J).hom ≫ m₂.hom ≫ r₂.hom) :
    m₁.hom ≫ r₁.hom = m₂.hom ≫ r₂.hom :=
  congrArg MapOver.hom (T.hom_eq hx (m := m₁.compOver r₁ w) (m' := m₂.compOver r₂ rfl) e)

/-- The bundles at a cut and at a node around all labels are identified compatibly with the
identifications off all labels. -/
def Restricts {c n : ChainNode ρ} {J : Set (FactorisationOperation.Label ρ)}
    (h : aroundAll c ∅ ≤ aroundAll n J) : Prop :=
  ∃ r : MapOver (functionsTestHom X (ChainNode.discHom hx h))
    (T.nodeTorsor hx (aroundAll n J)) (T.bundle c),
    (T.topMap hx n J).hom ≫ r.hom = (T.toBundle c).hom

/-- The map from the bundle at a node to that at the node around all labels with fewer
punctures near it. -/
def toAround {n : ChainNode ρ} {J : Set (FactorisationOperation.Label ρ)}
    (h : aroundAll n J ≤ n) :
    MapOver (functionsTestHom X (ChainNode.discHom hx h)) (T.nodeTorsor hx n)
      (T.nodeTorsor hx (aroundAll n J)) :=
  (T.fromAround hx n J).lift (T.fromNode hx n) _ (nodeHom_comp hx _ _)

omit [IsAlgClosed k] in
/-- It is over the bundle of the cut. -/
theorem toAround_fromAround {n : ChainNode ρ} {J : Set (FactorisationOperation.Label ρ)}
    (h : aroundAll n J ≤ n) :
    (T.toAround hx h).hom ≫ (T.fromAround hx n J).hom = (T.fromNode hx n).hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- The map between bundles at nodes around all labels that differ in punctures. -/
def morePunctured (n : ChainNode ρ) {J J' : Set (FactorisationOperation.Label ρ)} (h : J ⊆ J') :
    MapOver (functionsTestHom X (ChainNode.discHom hx (aroundAll_mono n h)))
      (T.nodeTorsor hx (aroundAll n J')) (T.nodeTorsor hx (aroundAll n J)) :=
  (T.fromAround hx n J).lift (T.fromAround hx n J') _ (nodeHom_comp hx _ _)

omit [IsAlgClosed k] in
/-- It is over the bundle of the cut. -/
theorem morePunctured_fromAround (n : ChainNode ρ) {J J' : Set (FactorisationOperation.Label ρ)}
    (h : J ⊆ J') :
    (T.morePunctured hx n h).hom ≫ (T.fromAround hx n J).hom = (T.fromAround hx n J').hom :=
  MapOver.lift_hom_fst _ _ _ _

omit [IsAlgClosed k] in
/-- It keeps the identifications off all labels. -/
theorem topMap_morePunctured (n : ChainNode ρ) {J J' : Set (FactorisationOperation.Label ρ)}
    (h : J ⊆ J') :
    (T.topMap hx n J').hom ≫ (T.morePunctured hx n h).hom = (T.topMap hx n J).hom := by
  refine hom_comp_eq_of_comp (T.fromAround hx n J) _ _ _ (topHom_comp hx (aroundAll_mono n h)) ?_
  rw [T.morePunctured_fromAround hx n h, T.topMap_fromAround, T.topMap_fromAround]

omit [IsAlgClosed k] in
/-- It commutes with the maps from the node. -/
theorem toAround_morePunctured {n : ChainNode ρ} {J J' : Set (FactorisationOperation.Label ρ)}
    (h : J ⊆ J') (h' : aroundAll n J' ≤ n) :
    (T.toAround hx h').hom ≫ (T.morePunctured hx n h).hom =
      (T.toAround hx ((aroundAll_mono n h).trans h')).hom := by
  refine hom_comp_eq_of_comp (T.fromAround hx n J) _ _ _
    (nodeHom_comp hx (aroundAll_mono n h) h') ?_
  rw [T.morePunctured_fromAround hx n h, T.toAround_fromAround, T.toAround_fromAround]

variable (hres : ∀ (c n : ChainNode ρ) (J : Set (FactorisationOperation.Label ρ))
  (h : aroundAll c ∅ ≤ aroundAll n J), T.Restricts hx h)
include hres

/-- The map from the bundle at a node to that of a cut restricting to it, through the node
around all labels with the labels of their difference punctured. -/
def restrictCut {c n : ChainNode ρ} (h : aroundAll c ∅ ≤ n) :
    MapOver (functionsTestHom X (ChainNode.discHom hx h)) (T.nodeTorsor hx n) (T.bundle c) :=
  (T.toAround hx (aroundAll_le fun _ hj hn => mem_punctured_of_changed h hj hn :
      aroundAll n (changedLabels c n) ≤ n)).compOver
    (hres c n _ (aroundAll_empty_le c subset_rfl)).choose (nodeHom_comp hx _ _)

omit [IsAlgClosed k] in
/-- It is the composite through that node. -/
theorem restrictCut_hom {c n : ChainNode ρ} (h : aroundAll c ∅ ≤ n) :
    (T.restrictCut hx hres h).hom =
      (T.toAround hx (aroundAll_le fun _ hj hn => mem_punctured_of_changed h hj hn :
        aroundAll n (changedLabels c n) ≤ n)).hom ≫
        (hres c n _ (aroundAll_empty_le c subset_rfl)).choose.hom :=
  rfl

/-- It may be computed through every node around all labels between them. -/
theorem restrictCut_eq {c n : ChainNode ρ} {J : Set (FactorisationOperation.Label ρ)}
    (h : aroundAll c ∅ ≤ aroundAll n J) (h' : aroundAll n J ≤ n)
    {r : MapOver (functionsTestHom X (ChainNode.discHom hx h))
      (T.nodeTorsor hx (aroundAll n J)) (T.bundle c)}
    (hr : (T.topMap hx n J).hom ≫ r.hom = (T.toBundle c).hom) :
    (T.restrictCut hx hres (h.trans h')).hom = (T.toAround hx h').hom ≫ r.hom := by
  have hK : aroundAll c ∅ ≤ aroundAll n (changedLabels c n) := aroundAll_empty_le c subset_rfl
  have hM : aroundAll n (J ∪ changedLabels c n) ≤ n := aroundAll_le fun j hj hn => hj.elim
    (fun hj => h'.2.1 j hj hn) fun hj => mem_punctured_of_changed (h.trans h') hj hn
  have hl : J ⊆ J ∪ changedLabels c n := Set.subset_union_left
  have hrt : changedLabels c n ⊆ J ∪ changedLabels c n := Set.subset_union_right
  have hr₀ := (hres c n _ hK).choose_spec
  have e : (T.morePunctured hx n hrt).hom ≫ (hres c n _ hK).choose.hom =
      (T.morePunctured hx n hl).hom ≫ r.hom := by
    refine T.comp_hom_eq hx _ _ _ _
      ((nodeHom_comp hx hK (aroundAll_mono n hrt)).trans
        (nodeHom_comp hx h (aroundAll_mono n hl)).symm) ?_
    rw [← Category.assoc, T.topMap_morePunctured, hr₀, ← Category.assoc, T.topMap_morePunctured, hr]
  rw [T.restrictCut_hom, ← T.toAround_morePunctured hx hrt hM, Category.assoc, e, ← Category.assoc,
    T.toAround_morePunctured hx hl hM]

/-- The restriction of bundles at nodes. -/
def restrictMap {n n' : ChainNode ρ} (h : n ≤ n') :
    MapOver (functionsTestHom X (ChainNode.discHom hx h)) (T.nodeTorsor hx n')
      (T.nodeTorsor hx n) :=
  (T.fromNode hx n).lift (T.restrictCut hx hres ((cut_le n).trans h)) _ (nodeHom_comp hx _ _)

omit [IsAlgClosed k] in
/-- It is over the bundle of the cut. -/
theorem restrictMap_fromNode {n n' : ChainNode ρ} (h : n ≤ n') :
    (T.restrictMap hx hres h).hom ≫ (T.fromNode hx n).hom =
      (T.restrictCut hx hres ((cut_le n).trans h)).hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- It is the identity at a node. -/
theorem restrictMap_refl (n : ChainNode ρ) :
    (T.restrictMap hx hres (le_refl n)).hom = 𝟙 _ := by
  have e : (T.restrictCut hx hres ((cut_le n).trans (le_refl n))).hom = (T.fromNode hx n).hom :=
    (T.restrictCut_eq hx hres (aroundAll_empty_le n fun j ⟨a, ha, _⟩ => absurd Iff.rfl ha)
      (cut_le n) (r := T.fromAround hx n ∅) (T.topMap_fromAround hx n ∅)).trans
      (T.toAround_fromAround hx (cut_le n))
  exact congrArg MapOver.hom (MapOver.hom_ext_of_comp (T.fromNode hx n)
    (m := T.restrictMap hx hres (le_refl n)) (m' := MapOver.idMap _ (nodeHom_refl hx n))
    ((T.restrictMap_fromNode hx hres _).trans (e.trans (Category.id_comp _).symm)))

/-- Restrictions to cuts compose, computed through nodes around all labels. -/
theorem restrictMap_comp_restrictCut {c n' n'' : ChainNode ρ}
    {J₁ J₂ : Set (FactorisationOperation.Label ρ)} (h' : n' ≤ n'')
    (hc : aroundAll c ∅ ≤ aroundAll n' J₁) (hn₁ : aroundAll n' J₁ ≤ n')
    (hc₂ : aroundAll n' ∅ ≤ aroundAll n'' J₂) (hM : aroundAll n'' J₂ ≤ n'')
    (hle : aroundAll n' J₁ ≤ aroundAll n'' J₂)
    (hcn : aroundAll c ∅ ≤ n') (hcn' : aroundAll c ∅ ≤ n'')
    (r₁ : MapOver (functionsTestHom X (ChainNode.discHom hx hc))
      (T.nodeTorsor hx (aroundAll n' J₁)) (T.bundle c))
    (hr₁ : (T.topMap hx n' J₁).hom ≫ r₁.hom = (T.toBundle c).hom)
    (r₂ : MapOver (functionsTestHom X (ChainNode.discHom hx hc₂))
      (T.nodeTorsor hx (aroundAll n'' J₂)) (T.bundle n'))
    (hr₂ : (T.topMap hx n'' J₂).hom ≫ r₂.hom = (T.toBundle n').hom)
    (q : MapOver (functionsTestHom X (ChainNode.discHom hx hle))
      (T.nodeTorsor hx (aroundAll n'' J₂)) (T.nodeTorsor hx (aroundAll n' J₁)))
    (hq : q.hom ≫ (T.fromAround hx n' J₁).hom = r₂.hom) :
    (T.restrictMap hx hres h').hom ≫ (T.restrictCut hx hres hcn).hom =
      (T.restrictCut hx hres hcn').hom := by
  have top_q : (T.topMap hx n'' J₂).hom ≫ q.hom = (T.topMap hx n' J₁).hom := by
    refine hom_comp_eq_of_comp (T.fromAround hx n' J₁) _ _ _ (topHom_comp hx hle) ?_
    rw [hq, hr₂, T.topMap_fromAround]
  have e₀ : (T.restrictCut hx hres (hc₂.trans hM)).hom = (T.toAround hx hM).hom ≫ r₂.hom :=
    T.restrictCut_eq hx hres hc₂ hM hr₂
  have e₂ : (T.restrictMap hx hres h').hom ≫ (T.toAround hx hn₁).hom =
      (T.toAround hx hM).hom ≫ q.hom := by
    refine hom_comp_eq_of_comp (T.fromAround hx n' J₁) _ _
      ((T.toAround hx hM).compOver q (nodeHom_comp hx hle hM)) (nodeHom_comp hx hn₁ h') ?_
    show _ = ((T.toAround hx hM).hom ≫ q.hom) ≫ _
    rw [T.toAround_fromAround, T.restrictMap_fromNode, e₀, Category.assoc, hq]
  have e₃ : (T.restrictCut hx hres hcn').hom =
      (T.toAround hx hM).hom ≫ q.hom ≫ r₁.hom :=
    T.restrictCut_eq hx hres (hc.trans hle) hM (r := q.compOver r₁ (nodeHom_comp hx hc hle))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r₁.hom) top_q).trans hr₁))
  have e₁ : (T.restrictCut hx hres hcn).hom = (T.toAround hx hn₁).hom ≫ r₁.hom :=
    T.restrictCut_eq hx hres hc hn₁ hr₁
  rw [e₁, ← Category.assoc, e₂, Category.assoc, e₃]

/-- It composes. -/
theorem restrictMap_trans {n n' n'' : ChainNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    (T.restrictMap hx hres h').hom ≫ (T.restrictMap hx hres h).hom =
      (T.restrictMap hx hres (h.trans h')).hom := by
  have hnear : ∀ j, FactorisationOperation.Near ρ n''.support j →
      FactorisationOperation.Near ρ n'.support j := fun j ⟨i, hi, hj⟩ => ⟨i, h'.1 hi, hj⟩
  have hle : aroundAll n' (changedLabels n n') ≤
      aroundAll n'' (changedLabels n n' ∪ changedLabels n' n'') :=
    ⟨subset_rfl, fun _ hj _ => Or.inl hj, fun a ha _ hj _ => Or.inr ⟨a, ha, hj⟩⟩
  have hM : aroundAll n'' (changedLabels n n' ∪ changedLabels n' n'') ≤ n'' :=
    aroundAll_le fun j hj hn => hj.elim
      (fun hj => h'.2.1 j (mem_punctured_of_changed h hj (hnear j hn)) hn)
      fun hj => mem_punctured_of_changed h' hj hn
  have hn₁ : aroundAll n' (changedLabels n n') ≤ n' :=
    aroundAll_le fun _ hj hn => mem_punctured_of_changed h hj hn
  have hc := aroundAll_empty_le n (n' := n') (subset_refl (changedLabels n n'))
  have hc₂ : aroundAll n' ∅ ≤ aroundAll n'' (changedLabels n n' ∪ changedLabels n' n'') :=
    aroundAll_empty_le n' Set.subset_union_right
  obtain ⟨r₁, hr₁⟩ := hres n n' _ hc
  obtain ⟨r₂, hr₂⟩ := hres n' n'' _ hc₂
  refine hom_comp_eq_of_comp (T.fromNode hx n) (T.restrictMap hx hres h') (T.restrictMap hx hres h)
    (T.restrictMap hx hres (h.trans h')) (nodeHom_comp hx h h') ?_
  refine ((congrArg ((T.restrictMap hx hres h').hom ≫ ·) (T.restrictMap_fromNode hx hres h)).trans
    ?_).trans (T.restrictMap_fromNode hx hres (h.trans h')).symm
  obtain ⟨q, hq⟩ : ∃ q : MapOver (functionsTestHom X (ChainNode.discHom hx hle))
      (T.nodeTorsor hx (aroundAll n'' (changedLabels n n' ∪ changedLabels n' n'')))
      (T.nodeTorsor hx (aroundAll n' (changedLabels n n'))),
      q.hom ≫ (T.fromAround hx n' (changedLabels n n')).hom = r₂.hom :=
    ⟨(T.fromAround hx n' (changedLabels n n')).lift r₂ _
      (nodeHom_comp hx (aroundAll_mono n' (Set.empty_subset _)) hle), MapOver.lift_hom_fst _ _ _ _⟩
  exact T.restrictMap_comp_restrictCut hx hres (c := n) h' hc hn₁ hc₂ hM hle ((cut_le n).trans h)
    ((cut_le n).trans (h.trans h')) r₁ hr₁ r₂ hr₂ q hq

/-- The chain of the bundles at the cuts. -/
def toChain : ChainPoint.{u, w} X (hopfGroup k H) :=
  chainOfNodes hx (T.nodeTorsor hx) (@restrictMap _ _ _ _ _ _ _ _ _ x hx T hres)
    (T.restrictMap_refl hx hres)
    (@restrictMap_trans _ _ _ _ _ _ _ _ _ _ x hx T hres)

end CutBundles

end LanglandsTheory

end
