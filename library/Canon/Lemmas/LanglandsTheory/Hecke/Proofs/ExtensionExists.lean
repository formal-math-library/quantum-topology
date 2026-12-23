import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ExtensionHom
import Canon.Lemmas.LanglandsTheory.Hecke.Segal.ChainOfCuts

/-!
# Chains that extend a chain on a part

Along a node extension a chain on the part, together with a bundle at each cut outside the part
into which the least node over it maps, gives a chain on the whole over the same algebra.

## Main definitions

* `LanglandsTheory.Hecke.OutsideData`: a bundle at a cut outside the part.
* `LanglandsTheory.Hecke.extensionChain`, `LanglandsTheory.Hecke.extensionHom`: the chain and its map.

## Main results

* `LanglandsTheory.Hecke.exists_outside_bunHom`: the bundle given at a cut outside the part.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.ModuleOperation LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsTheory.Hecke

open Segal

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {U : GlobalChain.{u, u + 1} X (hopfGroup k H)} {ρ : ModuleOperation.{u + 1}}

/-- Composition as a definition of its own, so that composites read in two forms are compared
through their factors. -/
def glue {C : Type*} [Category C] {a b c : C} (f : a ⟶ b) (g : b ⟶ c) : a ⟶ c :=
  f ≫ g

/-- An equation of composites, in the form of `glue`. -/
theorem glue_of_comp {C : Type*} [Category C] {a b c : C} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    (e : f ≫ g = h) : glue f g = h :=
  e

/-- Composites that cancel in pairs. -/
theorem glue_cancel {C : Type*} [Category C] {a₀ a₁ a₂ a₃ a₄ : C} {t : a₀ ⟶ a₁} {r : a₁ ⟶ a₂}
    {i : a₂ ⟶ a₃} {q : a₃ ⟶ a₂} {σ : a₂ ⟶ a₄} {L : a₁ ⟶ a₀} {b : a₀ ⟶ a₄}
    (hi : glue i q = 𝟙 a₂) (hL : glue t L = 𝟙 a₀) (hk : glue r σ = glue L b) :
    ((t ≫ r) ≫ i) ≫ q ≫ σ = b := by
  simp only [glue] at hi hL hk
  simp [reassoc_of% hi, hk, reassoc_of% hL]

/-- A morphism of chains from maps of bundles whose composites with restriction agree. -/
def homMk {A B : GlobalChain.{u, u + 1} X (hopfGroup k H)} (o : A.operation ⟶ B.operation)
    (φ : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (labelMap o i))
    (t : ∀ n : GlobalNode B.operation,
      MapOver (GlobalChain.liftDomain o φ hp n) (B.torsor n) (A.torsor (n.lift o)))
    (hn : ∀ {n n' : GlobalNode B.operation} (h : n ≤ n'),
      glue (B.restrict h).hom (t n).hom =
        glue (t n').hom (A.restrict (GlobalNode.lift_monotone o h)).hom) :
    GlobalChain.Hom A B where
  operation := o
  map := φ
  points_eq := hp
  torsor := t
  naturality h := hn h

/-- A bundle for a cut outside the part: the least node of the part over the cut maps into it. -/
structure OutsideData (o : ρ ⟶ U.operation) (c : GlobalCut ρ)
    (C : BunPoint X (hopfGroup k H)) where
  /-- The least node of the part over the cut. -/
  node : GlobalNode U.operation
  le_lift : c.1 ≤ node.lift o
  le_of_le : ∀ m : GlobalNode U.operation, c.1 ≤ m.lift o → node ≤ m
  /-- The map of algebras. -/
  map : C.algebra ⟶ U.algebra
  /-- The map into the bundle. -/
  toBun : MapOver (domainι U.points node ≫ X ◁ (algSpec (CommRingCat.of k)).map map.op :
    node.domain U.points ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op C.algebra))
    (U.torsor node) C.torsor

variable {o : ρ ⟶ U.operation} (hA : IsNodeExtension o)

/-- The points of the whole: those of the part. -/
def extPoints (i : Fin ρ.tgt.size) : testScheme U.algebra ⟶ X :=
  U.points ((Equiv.ofBijective _ hA.label_bijective).symm i)

/-- At a label of the part they are its points. -/
theorem extPoints_labelMap (i : Fin U.operation.tgt.size) :
    extPoints hA (labelMap o i) = U.points i :=
  congrArg U.points ((Equiv.ofBijective _ hA.label_bijective).symm_apply_apply i)

/-- The part of the curve of a node over a node of the part, in that of the latter. -/
def toPart (m : GlobalNode U.operation) (n : GlobalNode ρ) (h : m.lift o ≤ n) :
    n.domain (extPoints hA) ⟶ m.domain U.points :=
  GlobalNode.domainHom U.points m n (𝟙 U.algebra) fun p hp => by
    obtain ⟨i, hi, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (GlobalNode.mem_puncturedPoints _).2
      ⟨labelMap o i, h.1 ⟨i, hi, rfl⟩, by rw [extPoints_labelMap]; simp [testHom]⟩

/-- It lies over the curve. -/
theorem toPart_ι (m : GlobalNode U.operation) (n : GlobalNode ρ) (h : m.lift o ≤ n) :
    toPart hA m n h ≫ domainι U.points m = domainι (extPoints hA) n := by
  rw [toPart, GlobalNode.domainHom_ι]
  simp [testHom]

/-- It commutes with restriction. -/
theorem restrictDomain_toPart {m m' : GlobalNode U.operation} {n n' : GlobalNode ρ}
    (hm : m ≤ m') (hn : n ≤ n') (h : m.lift o ≤ n) (h' : m'.lift o ≤ n') :
    GlobalNode.restrictDomain (extPoints hA) hn ≫ toPart hA m n h =
      toPart hA m' n' h' ≫ GlobalNode.restrictDomain U.points hm :=
  graphsComplement.hom_ext (by
    simp only [Category.assoc, toPart_ι, restrictDomain_domainι])

/-- The bundle with all labels punctured. -/
def extTop : SchemeTorsor (hopfGroup k H) ((wholeNode ρ).domain (extPoints hA)) :=
  (U.torsor (wholeNode U.operation)).pullback
    (toPart hA (wholeNode U.operation) (wholeNode ρ) (le_wholeNode _))

/-- It maps to every bundle of the part. -/
def topTo (m : GlobalNode U.operation) :
    MapOver (toPart hA m (wholeNode ρ) (le_wholeNode _)) (extTop hA) (U.torsor m) :=
  (MapOver.ofPullback _ _).compOver (U.restrict (le_wholeNode m)) (graphsComplement.hom_ext (by
    simp only [Category.assoc, toPart_ι, restrictDomain_domainι]))

/-- These maps commute with restriction. -/
theorem topTo_restrict {m m' : GlobalNode U.operation} (h : m ≤ m') :
    (topTo hA m').hom ≫ (U.restrict h).hom = (topTo hA m).hom := by
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (_ ≫ ·) (U.restrict_trans h (le_wholeNode m'))

variable (C : ∀ c : GlobalCut ρ, (∀ m : GlobalNode U.operation, m.lift o ≠ c.1) →
    BunPoint X (hopfGroup k H)) (D : ∀ c hc, OutsideData o c (C c hc))

/-- The map of the part of the curve of a cut outside to the curve of its bundle. -/
abbrev outBase (c : GlobalCut ρ) (hc : ∀ m : GlobalNode U.operation, m.lift o ≠ c.1) :
    c.1.domain (extPoints hA) ⟶
      X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op (C c hc).algebra) :=
  domainι (extPoints hA) c.1 ≫ X ◁ (algSpec (CommRingCat.of k)).map (D c hc).map.op

/-- The parts of the curve under the least node. -/
theorem restrictDomain_outBase (c : GlobalCut ρ)
    (hc : ∀ m : GlobalNode U.operation, m.lift o ≠ c.1) {n : GlobalNode ρ} (hn : c.1 ≤ n)
    (h : (D c hc).node.lift o ≤ n) :
    GlobalNode.restrictDomain (extPoints hA) hn ≫ outBase hA C D c hc =
      toPart hA (D c hc).node n h ≫
        domainι U.points (D c hc).node ≫ X ◁ (algSpec (CommRingCat.of k)).map (D c hc).map.op := by
  rw [← Category.assoc, restrictDomain_domainι, ← Category.assoc, toPart_ι]

open scoped Classical in
/-- The bundle at a cut with its restriction off all labels: that of the part, or the given one. -/
def cutData (c : GlobalCut ρ) :
    (S : SchemeTorsor (hopfGroup k H) (c.1.domain (extPoints hA))) ×
      MapOver (GlobalNode.restrictDomain (extPoints hA) (le_wholeNode c.1)) (extTop hA) S :=
  if h : ∃ m : GlobalNode U.operation, m.lift o = c.1 then
    ⟨(U.torsor h.choose).pullback (toPart hA h.choose c.1 h.choose_spec.le),
      (MapOver.ofPullback _ _).lift (topTo hA h.choose) _ (graphsComplement.hom_ext (by
        simp only [Category.assoc, toPart_ι, restrictDomain_domainι]))⟩
  else
    ⟨(C c (not_exists.1 h)).torsor.pullback (outBase hA C D c (not_exists.1 h)),
      (MapOver.ofPullback _ _).lift
        ((topTo hA (D c (not_exists.1 h)).node).comp (D c (not_exists.1 h)).toBun) _
        (restrictDomain_outBase hA C D c (not_exists.1 h) (le_wholeNode c.1) (le_wholeNode _))⟩

/-- The bundles at the cuts. -/
def extBundles : CutBundles X (hopfGroup k H) ρ U.algebra (extPoints hA) where
  top := extTop hA
  bundle c := (cutData hA C D c).1
  toBundle c := (cutData hA C D c).2

/-- The maps from the bundle off all labels to those of the part. -/
def topToPart (m : GlobalNode U.operation) :
    MapOver (toPart hA m (wholeNode ρ) (le_wholeNode _)) (extBundles hA C D).top (U.torsor m) :=
  topTo hA m

/-- They commute with restriction. -/
theorem topToPart_restrict {m m' : GlobalNode U.operation} (h : m ≤ m') :
    (topToPart hA C D m').hom ≫ (U.restrict h).hom = (topToPart hA C D m).hom :=
  topTo_restrict hA h

/-- The bundle at a cut of the part maps to that of the part. -/
theorem exists_cutToPart (c : GlobalCut ρ) (m : GlobalNode U.operation) (h : m.lift o = c.1) :
    ∃ σ : MapOver (toPart hA m c.1 h.le) ((extBundles hA C D).bundle c) (U.torsor m),
      ((extBundles hA C D).toBundle c).hom ≫ σ.hom = (topToPart hA C D m).hom := by
  show ∃ σ : MapOver (toPart hA m c.1 h.le) (cutData hA C D c).1 (U.torsor m),
    (cutData hA C D c).2.hom ≫ σ.hom = (topTo hA m).hom
  have hex : ∃ m : GlobalNode U.operation, m.lift o = c.1 := ⟨m, h⟩
  rw [cutData, dif_pos hex]
  obtain rfl : m = hex.choose := hA.lift_injective (h.trans hex.choose_spec.symm)
  refine ⟨MapOver.ofPullback (U.torsor hex.choose)
    (toPart hA hex.choose c.1 hex.choose_spec.le), ?_⟩
  dsimp only
  exact MapOver.lift_hom_fst ..

/-- The bundle at a cut outside the part maps to the given one. -/
theorem exists_cutToOutside (c : GlobalCut ρ)
    (hc : ∀ m : GlobalNode U.operation, m.lift o ≠ c.1) :
    ∃ σ : MapOver (outBase hA C D c hc) ((extBundles hA C D).bundle c) (C c hc).torsor,
      ((extBundles hA C D).toBundle c).hom ≫ σ.hom =
        (topToPart hA C D (D c hc).node).hom ≫ (D c hc).toBun.hom := by
  show ∃ σ : MapOver (outBase hA C D c hc) (cutData hA C D c).1 (C c hc).torsor,
    (cutData hA C D c).2.hom ≫ σ.hom = (topTo hA (D c hc).node).hom ≫ (D c hc).toBun.hom
  rw [cutData, dif_neg (not_exists.2 hc)]
  refine ⟨MapOver.ofPullback (C c hc).torsor (outBase hA C D c hc), ?_⟩
  dsimp only
  exact MapOver.lift_hom_fst ..

/-- The bundle at a node over a node of the part maps to that of the part. -/
theorem exists_nodeToPart (n : GlobalNode ρ) (m : GlobalNode U.operation) (h : m.lift o = n) :
    ∃ σ : MapOver (toPart hA m n h.le) ((extBundles hA C D).nodeTorsor n) (U.torsor m),
      ((extBundles hA C D).topMap n).hom ≫ σ.hom = (topToPart hA C D m).hom := by
  obtain ⟨m₁, hm₁⟩ := hA.exists_lift_eq (cutUnder n) m
    (congrArg GlobalNode.inputs h).symm
  have hle : m₁ ≤ m := hA.le_of_lift_le (hm₁.le.trans ((cutUnder_le n).trans h.ge))
  obtain ⟨σ₁, hσ₁⟩ := exists_cutToPart hA C D ⟨cutUnder n, rfl⟩ m₁ hm₁
  exact exists_mapOver_lift (U.restrict hle) (((extBundles hA C D).fromNode n).comp σ₁)
    (toPart hA m n h.le) (restrictDomain_toPart hA hle (cutUnder_le n) hm₁.le h.le).symm
    ((extBundles hA C D).topMap n) (topToPart hA C D m)
    (graphsComplement.hom_ext (by simp only [Category.assoc, toPart_ι, restrictDomain_domainι]))
    (((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((extBundles hA C D).topMap_fromNode n)).trans hσ₁)).trans
        (topToPart_restrict hA C D hle).symm)

/-- The bundle at a node that is a cut outside the part maps to the given one. -/
theorem exists_nodeToOutside (c : GlobalCut ρ)
    (hc : ∀ m : GlobalNode U.operation, m.lift o ≠ c.1) :
    ∃ σ : MapOver (outBase hA C D c hc) ((extBundles hA C D).nodeTorsor c.1) (C c hc).torsor,
      ((extBundles hA C D).topMap c.1).hom ≫ σ.hom =
        (topToPart hA C D (D c hc).node).hom ≫ (D c hc).toBun.hom := by
  obtain ⟨σ, hσ⟩ := exists_cutToOutside hA C D c hc
  have key : ∀ (d : GlobalCut ρ) (hd : d.1 ≤ c.1)
      (r : MapOver (GlobalNode.restrictDomain (extPoints hA) hd)
        ((extBundles hA C D).nodeTorsor c.1) ((extBundles hA C D).bundle d)),
      ((extBundles hA C D).topMap c.1).hom ≫ r.hom = ((extBundles hA C D).toBundle d).hom →
      d = c → ∃ σ : MapOver (outBase hA C D c hc) ((extBundles hA C D).nodeTorsor c.1)
          (C c hc).torsor, ((extBundles hA C D).topMap c.1).hom ≫ σ.hom =
        (topToPart hA C D (D c hc).node).hom ≫ (D c hc).toBun.hom := by
    rintro d hd r hr rfl
    exact ⟨r.compOver σ (by rw [← Category.assoc, restrictDomain_domainι]),
      by rw [compOver_hom, ← Category.assoc, hr, hσ]⟩
  exact key ⟨cutUnder c.1, rfl⟩ (cutUnder_le c.1) _ ((extBundles hA C D).topMap_fromNode c.1)
    (Subtype.ext (GlobalNode.ext rfl c.2.symm))

/-- A cut outside the part restricts to the nodes of the part over it. -/
theorem restricts_outside (c : GlobalCut ρ) (hc : ∀ m : GlobalNode U.operation, m.lift o ≠ c.1)
    {n : GlobalNode ρ} (h : c.1 ≤ n) (m : GlobalNode U.operation) (hm : m.lift o = n) :
    (extBundles hA C D).Restricts h := by
  obtain ⟨σn, hσn⟩ := exists_nodeToPart hA C D n m hm
  obtain ⟨σc, hσc⟩ := exists_nodeToOutside hA C D c hc
  have hle : (D c hc).node ≤ m := (D c hc).le_of_le m (h.trans hm.ge)
  refine ⟨exists_mapOver_lift σc ((σn.comp (U.restrict hle)).comp (D c hc).toBun)
    (GlobalNode.restrictDomain (extPoints hA) h) ?_ ((extBundles hA C D).topMap n)
    ((extBundles hA C D).topMap c.1) (restrictDomain_comp _ _ _) ?_⟩
  · rw [← Category.assoc, restrictDomain_domainι, Category.assoc,
      ← Category.assoc (GlobalNode.restrictDomain U.points hle), restrictDomain_domainι,
      ← Category.assoc, toPart_ι]
  · rw [comp_hom, comp_hom, ← Category.assoc, ← Category.assoc, hσn, topToPart_restrict, hσc]

/-- Each step of the whole restricts the bundles. -/
theorem extBundles_step (c n : GlobalNode ρ) (h : c ≤ n) (a : Fin ρ.src.points.index.card)
    (hc : c.punctured = ∅) (_ : a ∉ c.inputs) (hn : n.inputs = insert a c.inputs)
    (_ : n.punctured = {j | ModuleOperation.Reaches ρ a j}) :
    (extBundles hA C D).Restricts h := by
  obtain ⟨m, hm⟩ : ∃ m : GlobalNode U.operation, m.lift o = n := by
    by_contra hne
    rw [not_exists] at hne
    exact (Set.insert_nonempty a c.inputs).ne_empty (hn.symm.trans (hA.inputs_eq_empty n hne))
  obtain ⟨σn, hσn⟩ := exists_nodeToPart hA C D n m hm
  by_cases him : ∃ m₀ : GlobalNode U.operation, m₀.lift o = c
  · obtain ⟨m₀, hm₀⟩ := him
    have hle : m₀ ≤ m := hA.le_of_lift_le (hm₀.le.trans (h.trans hm.ge))
    obtain ⟨σc, hσc⟩ := exists_nodeToPart hA C D c m₀ hm₀
    exact ⟨exists_mapOver_lift σc (σn.comp (U.restrict hle))
      (GlobalNode.restrictDomain (extPoints hA) h)
      (restrictDomain_toPart hA hle h hm₀.le hm.le) ((extBundles hA C D).topMap n)
      ((extBundles hA C D).topMap c) (restrictDomain_comp _ _ _)
      (((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hσn).trans (topToPart_restrict hA C D hle))).trans hσc.symm)⟩
  · rw [not_exists] at him
    exact restricts_outside hA C D ⟨c, hc⟩ him h m hm

/-- The points of the part in the whole. -/
theorem points_eq_extPoints (i : Fin U.operation.tgt.size) :
    U.points i = testHom (𝟙 U.algebra) ≫ extPoints hA (labelMap o i) := by
  rw [extPoints_labelMap]
  simp [testHom]

/-- The part of the curve of a node of the part in that of its lift. -/
def fromPart (m : GlobalNode U.operation) :
    m.domain U.points ⟶ (m.lift o).domain (extPoints hA) :=
  GlobalNode.domainHom (extPoints hA) (m.lift o) m (𝟙 U.algebra) fun p hp => by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (GlobalNode.mem_puncturedPoints _).2 ⟨i, hi, points_eq_extPoints hA i⟩

/-- It lies over the curve. -/
theorem fromPart_ι (m : GlobalNode U.operation) :
    fromPart hA m ≫ domainι (extPoints hA) (m.lift o) = domainι U.points m := by
  rw [fromPart, GlobalNode.domainHom_ι]
  simp [testHom]

/-- It is inverse to the map to the part. -/
theorem fromPart_toPart (m : GlobalNode U.operation) :
    fromPart hA m ≫ toPart hA m (m.lift o) le_rfl = 𝟙 _ :=
  graphsComplement.hom_ext (by rw [Category.assoc, toPart_ι, fromPart_ι, Category.id_comp])

/-- The bundle at a lift, sent to that of the part. -/
def liftToPart (m : GlobalNode U.operation) :
    MapOver (toPart hA m (m.lift o) le_rfl) ((extBundles hA C D).nodeTorsor (m.lift o))
      (U.torsor m) :=
  (exists_nodeToPart hA C D (m.lift o) m rfl).choose

/-- It is compatible with the maps off all labels. -/
theorem topMap_liftToPart (m : GlobalNode U.operation) :
    ((extBundles hA C D).topMap (m.lift o)).hom ≫ (liftToPart hA C D m).hom =
      (topToPart hA C D m).hom :=
  (exists_nodeToPart hA C D (m.lift o) m rfl).choose_spec

/-- The bundle of the part in that of the whole at the lift. -/
def extensionTorsor (m : GlobalNode U.operation) :
    MapOver (fromPart hA m) (U.torsor m) ((extBundles hA C D).nodeTorsor (m.lift o)) :=
  (liftToPart hA C D m).lift (MapOver.idMap (U.torsor m) (f := 𝟙 _) rfl) _ (fromPart_toPart hA m)

/-- It is inverse to the map to the part. -/
theorem extensionTorsor_comp (m : GlobalNode U.operation) :
    (extensionTorsor hA C D m).hom ≫ (liftToPart hA C D m).hom = 𝟙 _ :=
  MapOver.lift_hom_fst _ _ _ _

variable [IsAlgClosed k]

/-- The chain on the whole. -/
abbrev extensionChain : GlobalChain.{u, u + 1} X (hopfGroup k H) :=
  (extBundles hA C D).toChain (extBundles_step hA C D)

/-- Restriction of the whole is that of the part. -/
theorem restrictMap_toPart {m m' : GlobalNode U.operation} (h : m ≤ m') :
    ((extBundles hA C D).restrictMap (extBundles_step hA C D)
        (GlobalNode.lift_monotone o h)).hom ≫ (liftToPart hA C D m).hom =
      (liftToPart hA C D m').hom ≫ (U.restrict h).hom := by
  refine congrArg MapOver.hom (mapOver_eq_of_restrictDomain (extPoints hA)
    (le_wholeNode (m'.lift o)) ((extBundles hA C D).topMap (m'.lift o))
    (m := ((extBundles hA C D).restrictMap (extBundles_step hA C D)
        (GlobalNode.lift_monotone o h)).compOver (liftToPart hA C D m)
        (restrictDomain_toPart hA h (GlobalNode.lift_monotone o h) le_rfl le_rfl))
    (m' := (liftToPart hA C D m').comp (U.restrict h)) ?_)
  rw [compOver_hom, comp_hom, ← Category.assoc, CutBundles.topMap_restrictMap, ← Category.assoc,
    topMap_liftToPart, topMap_liftToPart, topToPart_restrict]

/-- The maps of bundles of the part commute with restriction. -/
theorem restrict_extensionTorsor {m m' : GlobalNode U.operation} (h : m ≤ m') :
    glue (U.restrict h).hom (extensionTorsor hA C D m).hom =
      glue (extensionTorsor hA C D m').hom ((extBundles hA C D).restrictMap
        (extBundles_step hA C D) (GlobalNode.lift_monotone o h)).hom := by
  refine congrArg MapOver.hom (MapOver.hom_ext_of_comp (liftToPart hA C D m)
    (m := (U.restrict h).comp (extensionTorsor hA C D m))
    (m' := (extensionTorsor hA C D m').compOver ((extBundles hA C D).restrictMap
      (extBundles_step hA C D) (GlobalNode.lift_monotone o h))
      (graphsComplement.hom_ext (by
        simp only [Category.assoc, fromPart_ι, restrictDomain_domainι]))) ?_)
  rw [comp_hom, compOver_hom, Category.assoc, extensionTorsor_comp, Category.comp_id,
    Category.assoc, restrictMap_toPart hA C D h, ← Category.assoc, extensionTorsor_comp,
    Category.id_comp]

/-- **The chain on the whole maps to the chain on the part.** -/
def extensionHom : GlobalChain.Hom (extensionChain hA C D) U :=
  homMk (A := extensionChain hA C D) o (𝟙 U.algebra) (points_eq_extPoints hA)
    (extensionTorsor hA C D) fun h => restrict_extensionTorsor hA C D h

/-- **The bundle given at a cut outside the part is that of the whole there**, compatibly with
the least node over it. -/
theorem exists_outside_bunHom (c : GlobalCut ρ)
    (hc : ∀ m : GlobalNode U.operation, m.lift o ≠ c.1) :
    ∃ b : C c hc ⟶ (extensionChain hA C D).cutBundle c.1 c.2,
      BunPoint.Hom.map b = (D c hc).map ∧
        (sourceMap (extensionHom hA C D) c (D c hc).node (D c hc).le_lift).hom ≫
          (BunPoint.Hom.torsor b).hom = (D c hc).toBun.hom := by
  obtain ⟨σ, hσ⟩ := exists_nodeToOutside hA C D c hc
  have hb : cutInv (extensionChain hA C D) c ≫ outBase hA C D c hc =
      X ◁ (algSpec (CommRingCat.of k)).map (D c hc).map.op :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (GlobalNode.wholeCurve_ι (extPoints hA) c.1 c.2)).trans
        (Category.id_comp _))
  let b : C c hc ⟶ (extensionChain hA C D).cutBundle c.1 c.2 :=
    ⟨(D c hc).map, (cutFst (extensionChain hA C D) c).compOver σ hb⟩
  refine ⟨b, rfl, ?_⟩
  have key : ((extBundles hA C D).restrictMap (extBundles_step hA C D) (D c hc).le_lift).hom ≫
      σ.hom = (liftToPart hA C D (D c hc).node).hom ≫ (D c hc).toBun.hom := by
    refine congrArg MapOver.hom (mapOver_eq_of_restrictDomain (extPoints hA)
      (le_wholeNode ((D c hc).node.lift o)) ((extBundles hA C D).topMap _)
      (m := ((extBundles hA C D).restrictMap (extBundles_step hA C D) (D c hc).le_lift).compOver σ
        (restrictDomain_outBase hA C D c hc (D c hc).le_lift le_rfl))
      (m' := (liftToPart hA C D (D c hc).node).comp (D c hc).toBun) ?_)
    rw [compOver_hom, comp_hom, ← Category.assoc, CutBundles.topMap_restrictMap, hσ,
      ← Category.assoc, topMap_liftToPart]
  refine (congrArg (· ≫ _) (sourceMap_hom _ _ _ _)).trans ?_
  have h₁ := glue_of_comp (toCutBundle_cutFst (extensionChain hA C D) c)
  have h₂ := glue_of_comp (extensionTorsor_comp hA C D (D c hc).node)
  have h₃ := glue_of_comp key
  exact glue_cancel h₁ h₂ (h₃.trans rfl)

end LanglandsTheory.Hecke

end
