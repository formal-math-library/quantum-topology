import Canon.LanglandsStatement.GlobalCut
import Canon.LanglandsStatement.StackLine
import Canon.Lemmas.LanglandsStatement.SurfaceBundles.TorsorExtension

/-!
# The bundles of a chain at its cuts, where bundles extend over graphs

The bundles at two cuts of a chain of modifications agree off the graphs of its points.  Where maps
of bundles extend uniquely over graphs, as for a finite group on a surface, they are isomorphic, and
these isomorphisms compose and commute with maps of chains.

## Main definitions

* `LanglandsStatement.ExtendsOverGraphs X`: functions extend over the graphs of points of `X`.
* `LanglandsStatement.GlobalChain.compare c c'`: the isomorphism of the bundles at two cuts.

## Main results

* `LanglandsStatement.GlobalChain.map_compare_compare`, `map_compare_cutMap`: on values of lines,
  the isomorphisms compose and commute with maps of chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor

namespace LanglandsStatement

/-- Over every algebra functions extend uniquely over the graphs of points: off them the product is
its own normalisation. -/
class ExtendsOverGraphs {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) : Prop where
  quasiCompact {R : CommAlgCat.{u} k} {ι : Type u} [Fintype ι] (x : ι → (testScheme R ⟶ X)) :
    QuasiCompact (graphsComplementι x).left
  isIso {R : CommAlgCat.{u} k} {ι : Type u} [Fintype ι] (x : ι → (testScheme R ⟶ X)) :
    haveI := quasiCompact x
    IsIso (Scheme.Hom.fromNormalization (graphsComplementι x).left)

section Category

variable {C : Type*} [Category C] {U V E P P' Q Q' : C}

theorem comp_eq_comp_of_restrict {r : U ⟶ E} {a' : E ⟶ P'} {a : E ⟶ P} {b' : U ⟶ P'} {b : U ⟶ P}
    {n n' : P' ⟶ P} (h₁ : r ≫ a' = b') (h₂ : r ≫ a = b) (h₃ : a' ≫ n = a) (h₄ : b' ≫ n' = b) :
    b' ≫ n = b' ≫ n' := by
  rw [h₄, ← h₁, Category.assoc, h₃, h₂]

theorem comp_eq_comp_of_square {t' : U ⟶ Q'} {t : U ⟶ Q} {m' : Q' ⟶ P'} {m : Q ⟶ P} {r : U ⟶ V}
    {a' : V ⟶ P'} {a : V ⟶ P} {n : P' ⟶ P} {l : Q' ⟶ Q} (h₁ : t' ≫ m' = r ≫ a')
    (h₂ : a' ≫ n = a) (h₃ : t' ≫ l = t) (h₄ : t ≫ m = r ≫ a) :
    t' ≫ m' ≫ n = t' ≫ l ≫ m := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, h₃, h₄]

end Category

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

section Square

variable {R S : CommAlgCat.{u} k} {P P' P'' : SchemeTorsor G (X ⊗ testScheme R)}
  {Q Q' : SchemeTorsor G (X ⊗ testScheme S)} (L : StackLine (bunStack X G))

/-- A map of bundles as a morphism of points. -/
def bunHom (φ : R ⟶ S) (n : MapOver (X ◁ testHom φ) Q P) : (⟨R, P⟩ : BunPoint X G) ⟶ ⟨S, Q⟩ :=
  ⟨φ, n⟩

/-- The maps of a line along a square of maps of bundles. -/
theorem map_bunHom_square (φ : R ⟶ S) {a : MapOver (X ◁ testHom (𝟙 R)) P' P}
    {b : MapOver (X ◁ testHom (𝟙 S)) Q' Q} {m : MapOver (X ◁ testHom φ) Q P}
    {m' : MapOver (X ◁ testHom φ) Q' P'} (h : m'.hom ≫ a.hom = b.hom ≫ m.hom)
    (x : L.module (⟨R, P⟩ : BunPoint X G)) :
    L.map (bunHom φ m') (L.map (bunHom (𝟙 R) a) x) =
      L.map (bunHom (𝟙 S) b) (L.map (bunHom φ m) x) := by
  have e : bunHom (𝟙 R) a ≫ bunHom φ m' = bunHom φ m ≫ bunHom (𝟙 S) b :=
    BunPoint.Hom.ext ((Category.id_comp φ).trans (Category.comp_id φ).symm) h
  exact (L.map_comp _ _ x).symm.trans ((congrArg (fun z => L.map z x) e).trans (L.map_comp _ _ x))

/-- The maps of a line along composites. -/
theorem map_bunHom_comp {a : MapOver (X ◁ testHom (𝟙 R)) P' P}
    {b : MapOver (X ◁ testHom (𝟙 R)) P'' P'} {c : MapOver (X ◁ testHom (𝟙 R)) P'' P}
    (h : b.hom ≫ a.hom = c.hom) (x : L.module (⟨R, P⟩ : BunPoint X G)) :
    L.map (bunHom (𝟙 R) b) (L.map (bunHom (𝟙 R) a) x) = L.map (bunHom (𝟙 R) c) x := by
  have e : bunHom (𝟙 R) a ≫ bunHom (𝟙 R) b = bunHom (𝟙 R) c :=
    BunPoint.Hom.ext (Category.id_comp _) h
  exact (L.map_comp _ _ x).symm.trans (congrArg (fun z => L.map z x) e)

end Square

variable [IsProper X.hom]

namespace GlobalNode

variable {ρ ρ' : ModuleOperation.{w}} {R R' : CommAlgCat.{u} k}

/-- The node at which one looks off all labels. -/
def top (ρ : ModuleOperation.{w}) : GlobalNode ρ where
  inputs := ∅
  punctured := Set.univ
  inputs_subset := Set.empty_subset _
  mem_of_before _ _ _ h := h

lemma le_top (n : GlobalNode ρ) : n ≤ top ρ :=
  ⟨Set.subset_univ _, fun _ _ _ _ => trivial⟩

/-- The inclusion of the part of the curve of a node. -/
def incl (n : GlobalNode ρ) (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) :
    n.domain x ⟶ X ⊗ testScheme R :=
  graphsComplementι _

theorem domainHom_incl (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    {x' : Fin ρ'.tgt.size → (testScheme R' ⟶ X)} (n : GlobalNode ρ) (n' : GlobalNode ρ')
    (φ : R ⟶ R') (h : ∀ p ∈ n.puncturedPoints x, testHom φ ≫ p ∈ n'.puncturedPoints x') :
    domainHom x n n' φ h ≫ n.incl x = n'.incl x' ≫ X ◁ testHom φ :=
  domainHom_ι x n n' φ h

theorem restrictDomain_incl (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n n' : GlobalNode ρ}
    (h : n ≤ n') : restrictDomain x h ≫ n.incl x = n'.incl x := by
  rw [restrictDomain, domainHom_incl]
  simp [testHom]

theorem incl_wholeCurve (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n n' : GlobalNode ρ}
    (hn : n.punctured = ∅) (h : n ≤ n') :
    n'.incl x ≫ n.wholeCurve x hn = restrictDomain x h := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, GlobalNode.wholeCurve_ι, Category.comp_id]
  exact (restrictDomain_incl x h).symm

end GlobalNode

namespace GlobalChain

variable (A : GlobalChain.{u, w} X G) {B C : GlobalChain.{u, w} X G}

/-- The bundle at a cut. -/
def cutTorsor (c : GlobalCut A.operation) : SchemeTorsor G (X ⊗ testScheme A.algebra) :=
  (A.torsor c.1).pullback (c.1.wholeCurve A.points c.2)

/-- The bundle at a cut, read at its node. -/
def fromCut (c : GlobalCut A.operation) :
    MapOver (c.1.wholeCurve A.points c.2) (A.cutTorsor c) (A.torsor c.1) :=
  MapOver.ofPullback (A.torsor c.1) _

/-- The bundle at a node above a cut is the restriction of that at the cut. -/
def toCut {m : GlobalNode A.operation} (c : GlobalCut A.operation) (h : c.1 ≤ m) :
    MapOver (m.incl A.points) (A.torsor m) (A.cutTorsor c) :=
  (A.fromCut c).lift (A.restrict h) (m.incl A.points) (GlobalNode.incl_wholeCurve A.points c.2 h)

theorem toCut_fromCut {m : GlobalNode A.operation} (c : GlobalCut A.operation) (h : c.1 ≤ m) :
    (A.toCut c h).hom ≫ (A.fromCut c).hom = (A.restrict h).hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- Restriction to a further node. -/
theorem restrict_toCut {m m' : GlobalNode A.operation} (c : GlobalCut A.operation) (h : c.1 ≤ m)
    (h' : m ≤ m') : (A.restrict h').hom ≫ (A.toCut c h).hom = (A.toCut c (h.trans h')).hom := by
  refine (A.fromCut c).isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, toCut_fromCut, toCut_fromCut, A.restrict_trans]
  · rw [Category.assoc, (A.toCut c h).isPullback.w, (A.toCut c (h.trans h')).isPullback.w,
      ← Category.assoc, (A.restrict h').isPullback.w, Category.assoc,
      GlobalNode.restrictDomain_incl]

/-- The bundle off all labels is the restriction of that at a cut. -/
def topCut (c : GlobalCut A.operation) :
    MapOver ((GlobalNode.top A.operation).incl A.points) (A.torsor (GlobalNode.top A.operation))
      (A.cutTorsor c) :=
  A.toCut c (GlobalNode.le_top _)

/-- The restriction of the bundle at a node to the bundle off all labels. -/
def topRestrict (m : GlobalNode A.operation) :
    MapOver (GlobalNode.restrictDomain A.points (GlobalNode.le_top m))
      (A.torsor (GlobalNode.top A.operation)) (A.torsor m) :=
  A.restrict (GlobalNode.le_top m)

theorem topRestrict_toCut {m : GlobalNode A.operation} (c : GlobalCut A.operation) (h : c.1 ≤ m) :
    (A.topRestrict m).hom ≫ (A.toCut c h).hom = (A.topCut c).hom :=
  A.restrict_toCut c h (GlobalNode.le_top m)

/-- The map of bundles at cuts of a map of chains. -/
def cutMapOver (f : Hom A B) {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation) :
    MapOver (X ◁ testHom f.map) (B.cutTorsor c) (A.cutTorsor D) :=
  (A.fromCut D).lift ((B.fromCut c).comp ((f.torsor c.1).compOver (A.restrict h) rfl))
    (X ◁ testHom f.map) (fromCurve_cutMap f h)

variable {A}

theorem cutMapOver_fromCut (f : Hom A B) {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation) :
    (A.cutMapOver f h).hom ≫ (A.fromCut D).hom =
      (B.fromCut c).hom ≫ (f.torsor c.1).hom ≫ (A.restrict h).hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- Maps of chains commute with restriction. -/
theorem toCut_cutMapOver (f : Hom A B) {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation) {m : GlobalNode B.operation} (hm : c.1 ≤ m)
    (hD : D.1 ≤ m.lift f.operation) :
    (B.toCut c hm).hom ≫ (A.cutMapOver f h).hom = (f.torsor m).hom ≫ (A.toCut D hD).hom := by
  obtain rfl : hD = h.trans (GlobalNode.lift_monotone f.operation hm) := rfl
  refine (A.fromCut D).isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, toCut_fromCut, cutMapOver_fromCut, ← Category.assoc,
      toCut_fromCut, ← Category.assoc, f.naturality hm, Category.assoc, A.restrict_trans]
  · rw [Category.assoc, (A.cutMapOver f h).isPullback.w, Category.assoc,
      (A.toCut D _).isPullback.w, ← Category.assoc, (B.toCut c hm).isPullback.w,
      ← Category.assoc (f.torsor m).hom, (f.torsor m).isPullback.w, Category.assoc, Category.assoc,
      liftDomain, GlobalNode.domainHom_incl]

/-- The map of the bundles off all labels of the part. -/
theorem topCut_cutMapOver (f : Hom A B) {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation)
    (hD : D.1 ≤ (GlobalNode.top B.operation).lift f.operation) :
    (B.topCut c).hom ≫ (A.cutMapOver f h).hom =
      (f.torsor (GlobalNode.top B.operation)).hom ≫ (A.toCut D hD).hom :=
  have e : (B.topCut c).hom = (B.toCut c (GlobalNode.le_top _)).hom := rfl
  (congrArg (· ≫ (A.cutMapOver f h).hom) e).trans (toCut_cutMapOver f h (GlobalNode.le_top _) hD)

/-- The map of the bundles at two cuts extends the identity off all labels. -/
def IsComparison (c c' : GlobalCut A.operation)
    (n : MapOver (X ◁ testHom (𝟙 A.algebra)) (A.cutTorsor c') (A.cutTorsor c)) : Prop :=
  (A.topCut c').hom ≫ n.hom = (A.topCut c).hom

theorem IsComparison.eq {c c' : GlobalCut A.operation}
    {n : MapOver (X ◁ testHom (𝟙 A.algebra)) (A.cutTorsor c') (A.cutTorsor c)}
    (h : IsComparison c c' n) : (A.topCut c').hom ≫ n.hom = (A.topCut c).hom :=
  h

theorem proj_comp_whisker (c : GlobalCut A.operation) :
    (A.cutTorsor c).proj ≫ X ◁ testHom (𝟙 A.algebra) = (A.cutTorsor c).proj := by
  simp [testHom]

variable [ExtendsOverGraphs X]

instance (m : GlobalNode A.operation) : QuasiCompact (m.incl A.points).left :=
  ExtendsOverGraphs.quasiCompact _

instance (m : GlobalNode A.operation) : QuasiSeparated (m.incl A.points).left :=
  inferInstanceAs (QuasiSeparated (graphsComplementι _).left)

instance (m : GlobalNode A.operation) :
    IsIso (Scheme.Hom.fromNormalization (m.incl A.points).left) :=
  ExtendsOverGraphs.isIso _

variable [IsIntegralHom G.hom] [Smooth G.hom]

theorem exists_isComparison (c c' : GlobalCut A.operation) : ∃ n, IsComparison c c' n :=
  exists_mapOver_of_normal _ _ (by simp [testHom])

variable (A) in
/-- The isomorphism of the bundles at two cuts. -/
def compareMap (c c' : GlobalCut A.operation) :
    MapOver (X ◁ testHom (𝟙 A.algebra)) (A.cutTorsor c') (A.cutTorsor c) :=
  (exists_isComparison c c').choose

theorem isComparison_compareMap (c c' : GlobalCut A.operation) :
    IsComparison c c' (A.compareMap c c') :=
  (exists_isComparison c c').choose_spec

theorem topCut_compareMap (c c' : GlobalCut A.operation) :
    (A.topCut c').hom ≫ (A.compareMap c c').hom = (A.topCut c).hom :=
  (isComparison_compareMap c c').eq

theorem compareMap_proj (c c' : GlobalCut A.operation) :
    (A.compareMap c c').hom ≫ (A.cutTorsor c).proj = (A.cutTorsor c').proj :=
  (A.compareMap c c').isPullback.w.trans (proj_comp_whisker c')

theorem toCut_compareMap (c c' : GlobalCut A.operation) {m : GlobalNode A.operation} (h : c.1 ≤ m)
    (h' : c'.1 ≤ m) : (A.toCut c' h').hom ≫ (A.compareMap c c').hom = (A.toCut c h).hom := by
  obtain ⟨n, hn⟩ : ∃ n : MapOver (X ◁ testHom (𝟙 A.algebra)) (A.cutTorsor c') (A.cutTorsor c),
      (A.toCut c' h').hom ≫ n.hom = (A.toCut c h).hom :=
    exists_mapOver_of_normal _ _ (by simp [testHom])
  have e : n.hom = (A.compareMap c c').hom := by
    exact hom_ext_of_normal (A.topCut c') (comp_eq_comp_of_restrict (A.topRestrict_toCut c' h')
      (A.topRestrict_toCut c h) hn (topCut_compareMap c c')) (n.isPullback.w.trans
        (A.compareMap c c').isPullback.w.symm)
  rw [← e, hn]

theorem compareMap_comp (c c' c'' : GlobalCut A.operation) :
    (A.compareMap c' c'').hom ≫ (A.compareMap c c').hom = (A.compareMap c c'').hom := by
  refine hom_ext_of_normal (A.topCut c'') ?_ ?_
  · rw [← Category.assoc, topCut_compareMap, topCut_compareMap, topCut_compareMap]
  · rw [Category.assoc, compareMap_proj, compareMap_proj, compareMap_proj]

theorem compareMap_cutMapOver (f : Hom A B) {D D' : GlobalCut A.operation}
    {c c' : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation)
    (h' : D'.1 ≤ c'.1.lift f.operation) :
    (A.cutMapOver f h').hom ≫ (A.compareMap D D').hom =
      (B.compareMap c c').hom ≫ (A.cutMapOver f h).hom := by
  have hD := h.trans (GlobalNode.lift_monotone f.operation (GlobalNode.le_top c.1))
  have hD' := h'.trans (GlobalNode.lift_monotone f.operation (GlobalNode.le_top c'.1))
  refine hom_ext_of_normal (B.topCut c') ?_ ?_
  · exact comp_eq_comp_of_square (topCut_cutMapOver f h' hD') (toCut_compareMap D D' hD hD')
      (topCut_compareMap c c') (topCut_cutMapOver f h hD)
  · rw [Category.assoc, compareMap_proj, (A.cutMapOver f h').isPullback.w, Category.assoc,
      (A.cutMapOver f h).isPullback.w, ← Category.assoc, compareMap_proj]


variable (A) in
/-- The isomorphism of the bundles at two cuts. -/
def compare (c c' : GlobalCut A.operation) : A.cutBundle c.1 c.2 ⟶ A.cutBundle c'.1 c'.2 :=
  bunHom (𝟙 A.algebra) (A.compareMap c c')

variable (L : StackLine (bunStack X G))

/-- On the values of a line the isomorphisms compose. -/
theorem map_compare_compare (c c' c'' : GlobalCut A.operation)
    (x : L.module (A.cutBundle c.1 c.2)) :
    L.map (A.compare c' c'') (L.map (A.compare c c') x) = L.map (A.compare c c'') x :=
  map_bunHom_comp L (compareMap_comp c c' c'') x

/-- On the values of a line the isomorphisms commute with maps of chains. -/
theorem map_compare_cutMap (f : Hom A B) {D D' : GlobalCut A.operation}
    {c c' : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation)
    (h' : D'.1 ≤ c'.1.lift f.operation) (x : L.module (A.cutBundle D.1 D.2)) :
    L.map (cutMap f h') (L.map (A.compare D D') x) =
      L.map (B.compare c c') (L.map (cutMap f h) x) :=
  map_bunHom_square L f.map (compareMap_cutMapOver f h h') x

end GlobalChain

end LanglandsStatement

end
