import Canon.Lemmas.LanglandsTheory.Hecke.KeptParts.BijectiveParts
import Canon.Lemmas.LanglandsSpectral.HK.ChainPointPush

/-!
# Chains lift backwards along parts with the same nodes

Along a map to a part with the same labels, nodes and runs a chain over the part comes from one
over the whole: the points are the same and the bundle at a node is the one at a node of the part
over it.  Morphisms to the chain over the map factor uniquely through it.

## Main definitions

* `LanglandsTheory.Hecke.homOfMaps`: morphisms out of a chain given by bundles and restrictions.
* `LanglandsTheory.Hecke.IsBijectivePart.back`, `LanglandsTheory.Hecke.IsBijectivePart.fromBack`.

## Main results

* `LanglandsTheory.Hecke.IsBijectivePart.existsUnique_toBack`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation

namespace LanglandsTheory.Hecke

/-- A map of torsors over an equal map of bases. -/
def castMap {S' : Scheme.{u}} {G' : Over S'} [GrpObj G'] {Y Y' : Over S'} {f g : Y' ⟶ Y}
    {P : SchemeTorsor G' Y} {Q : SchemeTorsor G' Y'} (e : SchemeTorsor.MapOver f Q P)
    (h : f = g) : SchemeTorsor.MapOver g Q P :=
  ⟨e.hom, h ▸ e.isPullback, e.act_hom⟩

/-- It has the same map of total spaces. -/
theorem castMap_hom {S' : Scheme.{u}} {G' : Over S'} [GrpObj G'] {Y Y' : Over S'} {f g : Y' ⟶ Y}
    {P : SchemeTorsor G' Y} {Q : SchemeTorsor G' Y'} (e : SchemeTorsor.MapOver f Q P)
    (h : f = g) : (castMap e h).hom = e.hom :=
  rfl

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {σ : FactorisationOperation.{w}}
  {S : CommAlgCat.{u} k} {x : Label σ → (testScheme S ⟶ X)}
  {hx : IsClusterDisjoint X (colour σ) x}
  {t : (n : ChainNode σ) →
    SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)))}
  {r : ∀ (n n' : ChainNode σ) (h : n ≤ n'),
    SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom hx h)) (t n') (t n)}
  {hr : ∀ n, (r n n (le_refl n)).hom = 𝟙 _}
  {ht : ∀ (n n' n'' : ChainNode σ) (h : n ≤ n') (h' : n' ≤ n''),
    (r n' n'' h').hom ≫ (r n n' h).hom = (r n n'' (h.trans h')).hom}
  {D : ChainPoint.{u, w} X G}

/-- A morphism out of a chain given by its bundles and restrictions, from maps over the discs. -/
def homOfMaps (o : σ ⟶ D.operation) (φ : S ⟶ D.algebra)
    (hp : ∀ i, D.points i = testHom φ ≫ x (labelMap o i))
    {d : ∀ m : ChainNode D.operation, (m.lift o).disc x ⟶ m.disc D.points}
    (hd : ∀ m, (d m).map = φ)
    (T : ∀ m, SchemeTorsor.MapOver (functionsTestHom X (d m)) (D.torsor m) (t (m.lift o)))
    (hT : ∀ {m m' : ChainNode D.operation} (h : m ≤ m'),
      (D.restrict h).hom ≫ (T m).hom =
        (T m').hom ≫ (r _ _ (ChainNode.lift_monotone o h)).hom) :
    ChainPoint.Hom (LanglandsSpectral.ChainPoint.ofRestrictions x hx t r hr ht) D where
  operation := o
  map := φ
  points_eq := hp
  torsor m := castMap (T m) (ChainPoint.functionsTestHom_congr (hd m))
  naturality {m m'} h := (congrArg (fun z => (D.restrict h).hom ≫ z) (castMap_hom (T m) _)).trans
    ((hT h).trans (congrArg (fun z => z ≫ (r _ _ (ChainNode.lift_monotone o h)).hom)
      (castMap_hom (T m') _).symm))

namespace IsBijectivePart

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {B : ChainPoint.{u, w} X G}
  {ρ : FactorisationOperation.{w}} {o : ρ ⟶ B.operation} (ho : IsBijectivePart o)

/-- The node of the part under a node. -/
def under (n : ChainNode ρ) : ChainNode B.operation :=
  (ho.exists_lift n).choose

/-- It lifts to the node. -/
theorem lift_under (n : ChainNode ρ) : (ho.under n).lift o = n :=
  (ho.exists_lift n).choose_spec

/-- Restriction of nodes restricts those under them. -/
theorem under_mono {n n' : ChainNode ρ} (h : n ≤ n') : ho.under n ≤ ho.under n' :=
  ho.le_of_lift_le (by rwa [lift_under, lift_under])

/-- A node under the lift of one is it, up to restriction. -/
theorem under_lift_le (m : ChainNode B.operation) :
    ho.under (m.lift o) ≤ m ∧ m ≤ ho.under (m.lift o) :=
  ⟨ho.le_of_lift_le (ho.lift_under _).le, ho.le_of_lift_le (ho.lift_under _).ge⟩

/-- The points of the backward lift. -/
def backPoints (i : Label ρ) : testScheme B.algebra ⟶ X :=
  B.points ((Equiv.ofBijective _ ho.bijective_labelMap).symm i)

/-- They are those of the part at its labels. -/
theorem backPoints_labelMap (i : Label B.operation) :
    ho.backPoints (labelMap o i) = B.points i :=
  congrArg B.points ((Equiv.ofBijective _ ho.bijective_labelMap).symm_apply_apply i)

/-- Different clusters stay disjoint. -/
theorem backPoints_disjoint : IsClusterDisjoint X (colour ρ) ho.backPoints := fun i j h => by
  obtain ⟨i, rfl⟩ := ho.bijective_labelMap.2 i
  obtain ⟨j, rfl⟩ := ho.bijective_labelMap.2 j
  rw [backPoints_labelMap, backPoints_labelMap]
  exact B.disjoint i j fun hc => h (ho.cluster i j hc)

/-- The points of a node are those of the node under it. -/
theorem points_under (n : ChainNode ρ) (q : testScheme B.algebra ⟶ X) :
    (q ∈ ((ho.under n).disc B.points).points ↔ q ∈ (n.disc ho.backPoints).points) ∧
      (q ∈ ((ho.under n).disc B.points).punctured ↔ q ∈ (n.disc ho.backPoints).punctured) := by
  have key : ∀ (s : Set (Label B.operation)) (s' : Set (Label ρ)), labelMap o '' s = s' →
      (q ∈ ChainNode.pointsAt B.points s ↔ q ∈ ChainNode.pointsAt ho.backPoints s') := by
    rintro s _ rfl
    simp only [ChainNode.mem_pointsAt, Set.exists_mem_image, backPoints_labelMap]
  exact ⟨key _ _ (congrArg ChainNode.support (ho.lift_under n)),
    key _ _ (congrArg ChainNode.punctured (ho.lift_under n))⟩

/-- The discs of a node and of the node under it are the same. -/
def underDisc (n : ChainNode ρ) : (ho.under n).disc B.points ⟶ n.disc ho.backPoints where
  map := 𝟙 B.algebra
  exists_eq q hq := ⟨q, (ho.points_under n q).1.2 hq,
    (congrArg (· ≫ q) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)⟩
  mem_punctured p hp := by
    refine Or.inl ?_
    erw [show testHom (𝟙 B.algebra) ≫ p = p from
      (congrArg (· ≫ p) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)]
    exact (ho.points_under n p).2.1 hp

/-- The bundle of a node of the part goes back to the node. -/
theorem exists_backTorsor (n : ChainNode ρ) :
    ∃ P : SchemeTorsor G
        (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc ho.backPoints))),
      Nonempty (SchemeTorsor.MapOver (functionsTestHom X (ho.underDisc n)) P
        (B.torsor (ho.under n))) :=
  ⟨_, ⟨SchemeTorsor.MapOver.ofPullback _ _⟩⟩

/-- The bundle of the backward lift at a node. -/
def backTorsor (n : ChainNode ρ) :
    SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc ho.backPoints))) :=
  (ho.exists_backTorsor n).choose

/-- Its map to the bundle of the part. -/
def backMap (n : ChainNode ρ) : SchemeTorsor.MapOver (functionsTestHom X (ho.underDisc n))
    (ho.backTorsor n) (B.torsor (ho.under n)) :=
  (ho.exists_backTorsor n).choose_spec.some

/-- The restriction of the bundles. -/
def backRestrict (n n' : ChainNode ρ) (h : n ≤ n') :
    SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom ho.backPoints_disjoint h))
      (ho.backTorsor n') (ho.backTorsor n) :=
  (ho.backMap n).lift ((ho.backMap n').comp (B.restrict (ho.under_mono h))) _
    ((ChainPoint.functionsTestHom_comp (ho.underDisc n)
        (ChainNode.discHom ho.backPoints_disjoint h)
        (ho.underDisc n ≫ ChainNode.discHom ho.backPoints_disjoint h) rfl).trans
      (ChainPoint.functionsTestHom_comp (ChainNode.discHom B.disjoint _)
        (ho.underDisc n') _ rfl).symm)

/-- The restriction is that of the part. -/
theorem backRestrict_fst {n n' : ChainNode ρ} (h : n ≤ n') :
    (ho.backRestrict n n' h).hom ≫ (ho.backMap n).hom =
      (ho.backMap n').hom ≫ (B.restrict (ho.under_mono h)).hom :=
  SchemeTorsor.MapOver.lift_hom_fst (ho.backMap n) _ _ _

/-- The restriction along a reflexive step is the identity. -/
theorem backRestrict_refl (n : ChainNode ρ) :
    (ho.backRestrict n n (le_refl n)).hom = 𝟙 _ := by
  apply (ho.backMap n).isPullback.hom_ext
  · rw [backRestrict_fst, B.restrict_refl, Category.comp_id, Category.id_comp]
  · refine ((ho.backRestrict n n (le_refl n)).isPullback.w).trans ?_
    rw [Category.id_comp, functionsTestHom,
      show ChainNode.discHom ho.backPoints_disjoint (le_refl n) = 𝟙 _ from
        PuncturedDiscData.Hom.ext rfl,
      CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id, Category.comp_id]

/-- The restrictions compose. -/
theorem backRestrict_trans (n n' n'' : ChainNode ρ) (h : n ≤ n') (h' : n' ≤ n'') :
    (ho.backRestrict n' n'' h').hom ≫ (ho.backRestrict n n' h).hom =
      (ho.backRestrict n n'' (h.trans h')).hom := by
  apply (ho.backMap n).isPullback.hom_ext
  · rw [Category.assoc, backRestrict_fst, ← Category.assoc, backRestrict_fst,
      Category.assoc, B.restrict_trans, backRestrict_fst]
  · refine Eq.trans ?_ (ho.backRestrict n n'' (h.trans h')).isPullback.w.symm
    rw [Category.assoc, (ho.backRestrict n n' h).isPullback.w, ← Category.assoc,
      (ho.backRestrict n' n'' h').isPullback.w, Category.assoc]
    exact congrArg (_ ≫ ·) (ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _))

/-- The points of a part are those of the backward lift at their images. -/
theorem points_backPoints (i : Label B.operation) :
    B.points i = testHom (𝟙 B.algebra) ≫ ho.backPoints (labelMap o i) :=
  ((congrArg (· ≫ _) (PuncturedDiscData.testHom_id _)).trans
    ((Category.id_comp _).trans (ho.backPoints_labelMap i))).symm

/-- The disc of the lift of a node is that of the node. -/
def fromBackDisc (m : ChainNode B.operation) :
    (m.lift o).disc ho.backPoints ⟶ m.disc B.points where
  map := 𝟙 B.algebra
  exists_eq q hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩, (ho.points_backPoints i).symm⟩
  mem_punctured p hp := by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, hi, ho.points_backPoints i⟩)

/-- The map of bundles at a node of the part. -/
def fromBackTorsor (m : ChainNode B.operation) :
    SchemeTorsor.MapOver (functionsTestHom X (ho.fromBackDisc m))
      (B.torsor m) (ho.backTorsor (m.lift o)) :=
  (ho.backMap (m.lift o)).lift (B.restrict (ho.under_lift_le m).1) _
    (ChainPoint.functionsTestHom_comp (ho.underDisc _) (ho.fromBackDisc m) _
      (Category.id_comp _))

/-- It restricts the bundle of the part. -/
theorem fromBackTorsor_fst (m : ChainNode B.operation) :
    (ho.fromBackTorsor m).hom ≫ (ho.backMap (m.lift o)).hom =
      (B.restrict (ho.under_lift_le m).1).hom :=
  SchemeTorsor.MapOver.lift_hom_fst (ho.backMap (m.lift o)) _ _ _

/-- The maps of bundles commute with restriction. -/
theorem fromBackTorsor_naturality {m m' : ChainNode B.operation} (h : m ≤ m') :
    (B.restrict h).hom ≫ (ho.fromBackTorsor m).hom =
      (ho.fromBackTorsor m').hom ≫
        (ho.backRestrict _ _ (ChainNode.lift_monotone o h)).hom := by
  apply (ho.backMap (m.lift o)).isPullback.hom_ext
  · rw [Category.assoc, fromBackTorsor_fst, Category.assoc, backRestrict_fst,
      ← Category.assoc (ho.fromBackTorsor m').hom, fromBackTorsor_fst, B.restrict_trans,
      B.restrict_trans]
  · rw [Category.assoc, (ho.fromBackTorsor m).isPullback.w, Category.assoc,
      (ho.backRestrict _ _ (ChainNode.lift_monotone o h)).isPullback.w, ← Category.assoc,
      (B.restrict h).isPullback.w, ← Category.assoc (ho.fromBackTorsor m').hom,
      (ho.fromBackTorsor m').isPullback.w, Category.assoc, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    exact (ChainPoint.functionsTestHom_comp _ _
        (ho.fromBackDisc m ≫ ChainNode.discHom B.disjoint h) rfl).trans
      (ChainPoint.functionsTestHom_comp
        (ChainNode.discHom ho.backPoints_disjoint (ChainNode.lift_monotone o h)) _ _ rfl).symm

/-- **The backward lift** of a chain along a map to a part with the same nodes. -/
def back : ChainPoint.{u, w} X G :=
  LanglandsSpectral.ChainPoint.ofRestrictions ho.backPoints ho.backPoints_disjoint ho.backTorsor
    ho.backRestrict ho.backRestrict_refl ho.backRestrict_trans

/-- The morphism from the backward lift. -/
def fromBack : ChainPoint.Hom ho.back B :=
  homOfMaps o (𝟙 B.algebra) ho.points_backPoints (fun _ => rfl) ho.fromBackTorsor
    ho.fromBackTorsor_naturality

/-- The maps of total spaces of the morphism from the backward lift. -/
theorem fromBack_torsor_hom (m : ChainNode B.operation) :
    (ho.fromBack.torsor m).hom = (ho.fromBackTorsor m).hom :=
  castMap_hom (ho.fromBackTorsor m) (g := functionsTestHom X (ho.fromBackDisc m)) rfl

variable {A : ChainPoint.{u, w} X G} (l : ChainPoint.Hom A B) (g : A.operation ⟶ ρ)
  (hg : l.operation = g ≫ o)

include hg in
/-- The lift of a node along a factor restricts to that of the node under it. -/
theorem lift_le_lift_under (n : ChainNode ρ) :
    n.lift g ≤ (ho.under n).lift l.operation := by
  have h := (ChainNode.lift_comp_le g o (ho.under n)).2
  rw [lift_under, ← hg] at h
  exact h

include hg in
/-- The points of a morphism to the part go to those of the backward lift. -/
theorem points_toBack (i : Label ρ) :
    ho.backPoints i = testHom l.map ≫ A.points (labelMap g i) := by
  obtain ⟨i, rfl⟩ := ho.bijective_labelMap.2 i
  refine (ho.backPoints_labelMap i).trans ((l.points_eq i).trans ?_)
  rw [hg, labelMap_comp]

/-- The map of the disc of the lift of a node along the factor to that of the node. -/
def toBackDisc (n : ChainNode ρ) : (n.lift g).disc A.points ⟶ n.disc ho.backPoints where
  map := l.map
  exists_eq q hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩,
      (ho.points_toBack l g hg i).symm⟩
  mem_punctured p hp := by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, hi, ho.points_toBack l g hg i⟩)

/-- The map of bundles of the factor through the backward lift at a node. -/
def toBackTorsor (n : ChainNode ρ) :
    SchemeTorsor.MapOver (functionsTestHom X (ho.toBackDisc l g hg n))
      (ho.backTorsor n) (A.torsor (n.lift g)) :=
  ((ho.backMap n).compOver (l.torsor (ho.under n)) rfl).compOver
    (A.restrict (ho.lift_le_lift_under l g hg n))
    ((congrArg (· ≫ _) (ChainPoint.functionsTestHom_comp
        (ChainPoint.liftDiscHom l.operation l.map l.points_eq (ho.under n)) (ho.underDisc n)
        (ChainPoint.liftDiscHom l.operation l.map l.points_eq (ho.under n) ≫ ho.underDisc n)
        rfl)).trans
      (ChainPoint.functionsTestHom_comp _ _ _ ((Category.id_comp _).trans (Category.comp_id _))))

/-- The maps of bundles of the factor commute with restriction. -/
theorem toBackTorsor_naturality {n n' : ChainNode ρ} (h : n ≤ n') :
    (ho.backRestrict n n' h).hom ≫ (ho.toBackTorsor l g hg n).hom =
      (ho.toBackTorsor l g hg n').hom ≫
        (A.restrict (ChainNode.lift_monotone g h)).hom := by
  change (ho.backRestrict n n' h).hom ≫ ((ho.backMap n).hom ≫ (l.torsor _).hom) ≫
      (A.restrict _).hom =
    (((ho.backMap n').hom ≫ (l.torsor _).hom) ≫ (A.restrict _).hom) ≫ (A.restrict _).hom
  rw [Category.assoc, ← Category.assoc (ho.backRestrict n n' h).hom, backRestrict_fst,
    Category.assoc, ← Category.assoc (B.restrict _).hom, l.naturality, Category.assoc,
    A.restrict_trans, Category.assoc, Category.assoc, A.restrict_trans]

/-- The factor through the backward lift. -/
def toBack : ChainPoint.Hom A ho.back where
  operation := g
  map := l.map
  points_eq := ho.points_toBack l g hg
  torsor := ho.toBackTorsor l g hg
  naturality {n n'} h := ho.toBackTorsor_naturality l g hg (n := n) (n' := n') h

/-- The maps of bundles of the two factors compose to those of the morphism. -/
theorem fromBackTorsor_toBackTorsor (m : ChainNode B.operation)
    (h : m.lift l.operation ≤ (m.lift o).lift g) :
    ((ho.fromBackTorsor m).hom ≫ (ho.toBackTorsor l g hg (m.lift o)).hom) ≫ (A.restrict h).hom =
      (l.torsor m).hom := by
  change ((ho.fromBackTorsor m).hom ≫ ((ho.backMap (m.lift o)).hom ≫
    (l.torsor (ho.under (m.lift o))).hom) ≫ (A.restrict _).hom) ≫ (A.restrict h).hom = _
  rw [← Category.assoc (ho.fromBackTorsor m).hom, ← Category.assoc (ho.fromBackTorsor m).hom,
    fromBackTorsor_fst, l.naturality]
  exact (ChainPoint.comp_restrict _ _ _).trans ((ChainPoint.comp_restrict _ _ _).trans
    (ChainPoint.comp_restrict_self _ _))

include hg in
/-- The factor through the backward lift composes to the morphism. -/
theorem toBack_comp_fromBack : ChainPoint.Hom.comp (ho.toBack l g hg) ho.fromBack = l :=
  ChainPoint.Hom.ext' hg.symm (Category.comp_id _) fun m =>
    (ChainPoint.comp_restrict
      ((ho.fromBack.torsor m).hom ≫ ((ho.toBack l g hg).torsor (m.lift o)).hom) _ _).trans
    ((congrArg (fun z => (z ≫ (ho.toBackTorsor l g hg (m.lift o)).hom) ≫ (A.restrict _).hom)
      (ho.fromBack_torsor_hom m)).trans
      (ho.fromBackTorsor_toBackTorsor l g hg m
        ((hg ▸ (ChainNode.lift_comp_le g o m).1 :
          m.lift l.operation ≤ (m.lift o).lift g))))

include hg in
/-- Compatible maps of bundles out of those of the backward lift that compose to those of the
morphism are those of the factor. -/
theorem eq_toBackTorsor_hom
    (t : ∀ n : ChainNode ρ, (ho.backTorsor n).tot ⟶ (A.torsor (n.lift g)).tot)
    (nat : ∀ {n n' : ChainNode ρ} (h : n ≤ n'), (ho.backRestrict n n' h).hom ≫ t n =
      t n' ≫ (A.restrict (ChainNode.lift_monotone g h)).hom)
    (e : ∀ (m : ChainNode B.operation) (h : m.lift l.operation ≤ (m.lift o).lift g),
      ((ho.fromBackTorsor m).hom ≫ t (m.lift o)) ≫ (A.restrict h).hom = (l.torsor m).hom)
    (n : ChainNode ρ) : t n = (ho.toBackTorsor l g hg n).hom := by
  have hle : (ho.under n).lift l.operation ≤ ((ho.under n).lift o).lift g :=
    hg ▸ (ChainNode.lift_comp_le g o (ho.under n)).1
  have em : (ho.backMap n).hom ≫ (ho.fromBackTorsor (ho.under n)).hom =
      (ho.backRestrict _ _ (ho.lift_under n).le).hom := by
    apply (ho.backMap _).isPullback.hom_ext
    · rw [Category.assoc, fromBackTorsor_fst]
      exact (ho.backRestrict_fst _).symm
    · rw [Category.assoc, (ho.fromBackTorsor _).isPullback.w, ← Category.assoc,
        (ho.backMap n).isPullback.w, Category.assoc]
      exact (congrArg (_ ≫ ·) (ChainPoint.functionsTestHom_comp _ _ _ (Category.comp_id _))).trans
        (ho.backRestrict _ _ _).isPullback.w.symm
  change t n = ((ho.backMap n).hom ≫ (l.torsor (ho.under n)).hom) ≫ (A.restrict _).hom
  rw [← e (ho.under n) hle]
  simp only [← Category.assoc]
  rw [em, nat]
  exact ((ChainPoint.comp_restrict _ _ _).trans ((ChainPoint.comp_restrict _ _ _).trans
    (ChainPoint.comp_restrict_self _ _))).symm

include hg in
/-- A factor through the backward lift is the chosen one. -/
theorem eq_toBack (χ : ChainPoint.Hom A ho.back) (h₁ : χ.operation = g) (h₂ : χ.map = l.map)
    (h₃ : ChainPoint.Hom.comp χ ho.fromBack = l) : χ = ho.toBack l g hg := by
  obtain ⟨χo, χφ, χp, χt, χn⟩ := χ
  dsimp only at h₁ h₂
  subst h₁ h₂
  refine ChainPoint.Hom.ext' rfl rfl fun n => (ChainPoint.comp_restrict_self _ _).trans ?_
  refine ho.eq_toBackTorsor_hom l χo hg (fun n => (χt n).hom) (fun h => χn h) (fun m h => ?_) n
  have e := LanglandsSpectral.ChainPoint.torsor_hom_congr h₃ m
    (hg ▸ le_rfl : m.lift l.operation ≤ m.lift (χo ≫ o))
  exact (congrArg (fun z => (z ≫ (χt (m.lift o)).hom) ≫ (A.restrict h).hom)
    (ho.fromBack_torsor_hom m).symm).trans
      ((ChainPoint.comp_restrict ((ho.fromBack.torsor m).hom ≫ (χt (m.lift o)).hom) _ _).symm.trans
        e)

include hg in
/-- **Morphisms to a chain over a map to a part with the same nodes factor uniquely** through the
backward lift. -/
theorem existsUnique_toBack :
    ∃! χ : ChainPoint.Hom A ho.back,
      χ.operation = g ∧ χ.map = l.map ∧ ChainPoint.Hom.comp χ ho.fromBack = l :=
  ⟨ho.toBack l g hg, ⟨rfl, rfl, ho.toBack_comp_fromBack l g hg⟩,
    fun χ h => ho.eq_toBack l g hg χ h.1 h.2.1 h.2.2⟩

end IsBijectivePart

end LanglandsTheory.Hecke
