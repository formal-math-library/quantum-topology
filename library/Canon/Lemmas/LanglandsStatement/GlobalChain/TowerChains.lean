import Canon.LanglandsStatement.GlobalCut
import Canon.Lemmas.LanglandsTheory.ColourChains.GlobalMorphisms
import Canon.Lemmas.LanglandsStatement.GlobalChain.Cocartesian
import Canon.Lemmas.LanglandsStatement.GlobalChain.Steps
import Canon.Lemmas.LanglandsStatement.GlobalChain.Towers
import Canon.Lemmas.SatakeTheory.HeckeKernel.CommonRestriction
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Chains are iterated modifications

Let the Hecke colours that act be `a 0, …, a (m - 1)`, in this order.  A chain has a bundle on the
whole curve before and after each modification, and every other bundle of the chain is a restriction
of these, compatibly with the modifications.  So the chains over the operation are the towers of `m`
modifications at the points of the labels of the colours.

## Main definitions

* `LanglandsStatement.TowerChains.Frame`: the torsor of a chain at a node.
* `LanglandsStatement.TowerChains.toFibre`: the functor from towers to chains over the operation.

## Main results

* `LanglandsStatement.TowerChains.isEquivalence_toFibre`: this functor is an equivalence.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsTheory.ColourChains (nodeι restrictDomain_nodeι liftDomain_nodeι)
open LanglandsStatement.ChainSteps (IsSteps)
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsStatement.TowerChains

section Spans

variable {C : Type*} [Category C] {M P Q M' P' Q' T T' : C}

/-- Two maps out of one object agree along a span when they factor together through it. -/
def Agree (p : M ⟶ P) (q : M ⟶ Q) (a : T ⟶ P) (b : T ⟶ Q) : Prop :=
  ∃ u : T ⟶ M, u ≫ p = a ∧ u ≫ q = b

theorem Agree.symm {p : M ⟶ P} {q : M ⟶ Q} {a : T ⟶ P} {b : T ⟶ Q} (h : Agree p q a b) :
    Agree q p b a :=
  h.imp fun _ => And.symm

/-- A map that commutes with the first legs commutes with the second ones. -/
theorem Agree.comp_eq {p : M ⟶ P} {q : M ⟶ Q} [Mono p] {p' : M' ⟶ P'} {q' : M' ⟶ Q'}
    {s : P' ⟶ P} {t : Q' ⟶ Q} {μ : M' ⟶ M} (hp : μ ≫ p = p' ≫ s) (hq : μ ≫ q = q' ≫ t)
    {a : T ⟶ P} {b : T ⟶ Q} (h : Agree p q a b) {a' : T' ⟶ P'} {b' : T' ⟶ Q'}
    (h' : Agree p' q' a' b') {f : T' ⟶ T} (hf : f ≫ a = a' ≫ s) : f ≫ b = b' ≫ t := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨u', rfl, rfl⟩ := h'
  have hu : f ≫ u = u' ≫ μ := (cancel_mono p).1 (by simpa [hp] using hf)
  rw [← Category.assoc, hu, Category.assoc, hq, Category.assoc]

/-- The maps of the second legs commute when those of the first do and a map onto the middle of one
span commutes with both. -/
theorem leg_comm {p : M ⟶ P} {q : M ⟶ Q} [Mono p] {p' : M' ⟶ P'} {q' : M' ⟶ Q'} {s : P' ⟶ P}
    {t : Q' ⟶ Q} {μ : M' ⟶ M} (hp : μ ≫ p = p' ≫ s) {u : T ⟶ M} {u' : T' ⟶ M'} [Epi u']
    {f : T' ⟶ T} (hs : f ≫ u ≫ p = (u' ≫ p') ≫ s) (ht : f ≫ u ≫ q = (u' ≫ q') ≫ t) :
    q' ≫ t = μ ≫ q := by
  have key : f ≫ u = u' ≫ μ := (cancel_mono p).1 (by simpa [hp] using hs)
  rw [← cancel_epi u', ← Category.assoc, ← ht, ← Category.assoc, key, Category.assoc]

end Spans

/-- Maps of torsors over open inclusions are inclusions. -/
theorem mono_hom {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B} {f : Y' ⟶ Y} [Mono f]
    {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y} (e : MapOver f Q P) : Mono e.hom :=
  e.isPullback.mono_fst_of_mono

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

section Legs

variable {ι : Type u} [Fintype ι] (H : HeckePoint (k := CommRingCat.of k) X G ι)

/-- The part of the first bundle off the graphs. -/
abbrev overlap : Over (Spec (CommRingCat.of k)) :=
  (H.source.pullback (graphsComplementι H.points)).tot

/-- Its inclusion in the first bundle. -/
abbrev toSource : overlap H ⟶ H.source.tot :=
  H.source.pullbackFst (graphsComplementι H.points)

/-- Its inclusion in the second bundle, by the modification. -/
abbrev toTarget : overlap H ⟶ H.target.tot :=
  H.modification.hom.hom ≫ H.target.pullbackFst (graphsComplementι H.points)

instance mono_toSource : Mono (toSource H) :=
  mono_hom (MapOver.ofPullback H.source (graphsComplementι H.points))

instance mono_toTarget : Mono (toTarget H) :=
  mono_hom ((MapOver.ofIso H.modification).compOver
    (MapOver.ofPullback H.target (graphsComplementι H.points)) (Category.id_comp _))

omit [IsProper X.hom] in
/-- A restriction of the first bundle off the graphs is one of the second. -/
theorem exists_target {D : Over (Spec (CommRingCat.of k))} {b : D ⟶ X ⊗ testScheme H.algebra}
    {Q : SchemeTorsor G D} (e : MapOver b Q H.source) (c : D ⟶ graphsComplement H.points)
    (hc : c ≫ graphsComplementι H.points = b) :
    ∃ e' : MapOver b Q H.target, Agree (toSource H) (toTarget H) e.hom e'.hom :=
  let v := (MapOver.ofPullback H.source (graphsComplementι H.points)).lift e c hc
  ⟨v.compOver ((MapOver.ofIso H.modification).compOver
    (MapOver.ofPullback H.target (graphsComplementι H.points)) (Category.id_comp _)) hc,
    v.hom, MapOver.lift_hom_fst _ _ _ _, rfl⟩

variable {H} {H' : HeckePoint (k := CommRingCat.of k) X G ι}

/-- A morphism of points of the Hecke stack maps the parts off the graphs. -/
def overlapMap (f : HeckePoint.Hom H H') : overlap H' ⟶ overlap H :=
  (f.source.restrict (graphsComplementMap _ H.points H'.points f.points_eq)
    (graphsComplementMap_ι _ H.points H'.points f.points_eq)).hom

theorem overlapMap_toSource (f : HeckePoint.Hom H H') :
    overlapMap f ≫ toSource H = toSource H' ≫ f.source.hom :=
  MapOver.restrict_hom_fst _ _ _

theorem overlapMap_toTarget (f : HeckePoint.Hom H H') :
    overlapMap f ≫ toTarget H = toTarget H' ≫ f.target.hom :=
  f.modification_comm.symm.trans (Category.assoc _ _ _).symm

end Legs

variable {ρ : ModuleOperation.{w}}

section Complement

variable {ι : Type u} [Fintype ι] {R : CommAlgCat.{u} k} (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
  {l : ι → Fin ρ.tgt.size} {n : GlobalNode ρ} (hn : Set.range l ⊆ n.punctured)

/-- The part of the curve of a node that punctures some labels is off their graphs. -/
def toComplement : n.domain x ⟶ graphsComplement fun t => x (l t) :=
  graphsComplementRelabel (fun t => (⟨x (l t), (GlobalNode.mem_puncturedPoints _).2
    ⟨l t, hn ⟨t, rfl⟩, rfl⟩⟩ : {p // p ∈ n.puncturedPoints x})) fun p => p.1

theorem toComplement_ι : toComplement x hn ≫ graphsComplementι (fun t => x (l t)) = nodeι x n :=
  graphsComplementRelabel_ι _ _

/-- It is all of the complement when no other labels are punctured. -/
theorem isIso_toComplement (hn' : n.punctured ⊆ Set.range l) : IsIso (toComplement x hn) := by
  have h (p : {p // p ∈ n.puncturedPoints x}) : ∃ t, x (l t) = p.1 := by
    obtain ⟨j, hj, hp⟩ := (GlobalNode.mem_puncturedPoints _).1 p.2
    obtain ⟨t, rfl⟩ := hn' hj
    exact ⟨t, hp⟩
  let j : graphsComplement (fun t => x (l t)) ⟶ n.domain x :=
    graphsComplementRelabel (fun p => (h p).choose) _ ≫
      graphsComplementMap (𝟙 _) _ _ fun p => (h p).choose_spec.trans (Category.id_comp _).symm
  have hj : j ≫ nodeι x n = graphsComplementι fun t => x (l t) := by
    rw [Category.assoc, graphsComplementMap_ι, MonoidalCategory.whiskerLeft_id]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (graphsComplementRelabel_ι _ _)
  refine ⟨j, graphsComplement.hom_ext ?_, graphsComplement.hom_ext ?_⟩
  · rw [Category.assoc, hj, toComplement_ι, Category.id_comp]
  · rw [Category.assoc, toComplement_ι, hj, Category.id_comp]

end Complement

variable {m : ℕ} {a : Fin m → Fin ρ.src.points.index.card} (ha : IsSteps a) {ι : Fin m → Type u}
  [∀ i, Fintype (ι i)] {l : ∀ i, ι i → Fin ρ.tgt.size}

variable (l) in
/-- The labels of the modifications are those of the colours. -/
def HasLabels (a : Fin m → Fin ρ.src.points.index.card) : Prop :=
  ∀ i, Set.range (l i) = {j | ModuleOperation.Reaches ρ (a i) j}

/-- A torsor at a node that restricts the bundles of a tower that it can. -/
structure Frame (T : BundleTower X G l) (n : GlobalNode ρ) where
  /-- The torsor. -/
  torsor : SchemeTorsor G (n.domain T.points)
  /-- It restricts a bundle where that is possible. -/
  bundle (i : Fin (m + 1)) (h : ha.cut i ≤ n) : MapOver (nodeι T.points n) torsor (T.bundle i)
  /-- The restrictions agree. -/
  agree (i : Fin m) (h : ha.cut i.castSucc ≤ n) (h' : ha.cut i.succ ≤ n) :
    Agree (toSource (T.step i)) (toTarget (T.step i)) (bundle _ h).hom (bundle _ h').hom

theorem nonempty_frame (hl : HasLabels l a) (T : BundleTower X G l) (n : GlobalNode ρ) :
    Nonempty (Frame ha T n) := by
  obtain ⟨p, hp, hmin⟩ := wellFounded_lt.has_min {i | ha.cut i ≤ n} (ha.exists_cut_le n)
  obtain ⟨Q, ⟨q⟩⟩ : ∃ Q, Nonempty (MapOver (nodeι T.points n) Q (T.bundle p)) :=
    ⟨_, ⟨MapOver.ofPullback _ _⟩⟩
  have next (i : Fin m) (h : ha.cut i.castSucc ≤ n) (h' : ha.cut i.succ ≤ n)
      (e : MapOver (nodeι T.points n) Q (T.bundle i.castSucc)) :
      ∃ e' : MapOver (nodeι T.points n) Q (T.bundle i.succ),
        Agree (toSource (T.step i)) (toTarget (T.step i)) e.hom e'.hom :=
    exists_target (T.step i) e
      (toComplement T.points ((hl i).le.trans (ha.stepNode_le h h').1)) (toComplement_ι _ _)
  have first (i : Fin m) (h : ¬ ha.cut i.castSucc ≤ n) (h' : ha.cut i.succ ≤ n) : p = i.succ :=
    (not_lt.1 (hmin i.succ h')).eq_or_lt.resolve_right fun hlt => h
      (ha.cut_le_of_le hp h' (Fin.le_castSucc_iff.2 hlt) Fin.castSucc_lt_succ.le)
  classical
  let b : ∀ i, ha.cut i ≤ n → MapOver (nodeι T.points n) Q (T.bundle i) :=
    Fin.induction (fun h => (Fin.le_zero_iff.1 (not_lt.1 (hmin 0 h)) : p = 0) ▸ q) fun i e h' =>
      if h : ha.cut i.castSucc ≤ n then (next i h h' (e h)).choose else first i h h' ▸ q
  refine ⟨⟨Q, b, fun i h h' => ?_⟩⟩
  have e : b i.succ h' = (next i h h' (b i.castSucc h)).choose := dif_pos h
  exact e ▸ (next i h h' (b i.castSucc h)).choose_spec

section Maps

variable {ha} {T T' : BundleTower X G l}

/-- A morphism of towers maps the torsors at nodes. -/
theorem exists_map (f : T ⟶ T') {N n : GlobalNode ρ} (h : N ≤ n) (E : Frame ha T N)
    (E' : Frame ha T' n) {g : n.domain T'.points ⟶ N.domain T.points}
    (hg : g ≫ nodeι T.points N = nodeι T'.points n ≫ X ◁ testHom (BundleTower.Hom.map f)) :
    ∃ t : MapOver g E'.torsor E.torsor, ∀ i hi, t.hom ≫ (E.bundle i hi).hom =
      (E'.bundle i (hi.trans h)).hom ≫ (BundleTower.Hom.bundle f i).hom := by
  obtain ⟨p, hp⟩ := ha.exists_cut_le N
  have ht := MapOver.lift_hom_fst (E.bundle p hp)
    ((E'.bundle p (hp.trans h)).compOver (BundleTower.Hom.bundle f p) rfl) g hg
  refine ⟨_, fun i hi => ha.forall_of_step hp (C := fun i => ∀ hi, _ ≫ (E.bundle i hi).hom =
    (E'.bundle i (hi.trans h)).hom ≫ (BundleTower.Hom.bundle f i).hom) (fun _ => ht)
    (fun i h₀ h₁ => ?_) i hi hi⟩
  have := mono_toSource (T.step i)
  have := mono_toTarget (T.step i)
  have hs := (overlapMap_toSource (BundleTower.stepMap f i)).trans
    (congrArg (_ ≫ ·) (BundleTower.stepMap_source f i))
  have ht := (overlapMap_toTarget (BundleTower.stepMap f i)).trans
    (congrArg (_ ≫ ·) (BundleTower.stepMap_target f i))
  exact ⟨fun h₂ _ => (E.agree i h₀ h₁).comp_eq hs ht (E'.agree i _ _) (h₂ h₀),
    fun h₂ _ => (E.agree i h₀ h₁).symm.comp_eq ht hs (E'.agree i _ _).symm (h₂ h₁)⟩

omit [IsProper X.hom] in
/-- Maps to the torsor at a node are equal when their composites to the bundles are. -/
theorem Frame.hom_ext {N : GlobalNode ρ} (E : Frame ha T N)
    {Y : Over (Spec (CommRingCat.of k))} {f g : Y ⟶ E.torsor.tot}
    (h : ∀ i hi, f ≫ (E.bundle i hi).hom = g ≫ (E.bundle i hi).hom) : f = g := by
  obtain ⟨p, hp⟩ := ha.exists_cut_le N
  have := mono_hom (E.bundle p hp)
  exact (cancel_mono _).1 (h p hp)

end Maps

/-- Equal morphisms have equal maps of torsors. -/
theorem torsor_congr {A B : GlobalChain.{u, w} X G} {f g : GlobalChain.Hom A B} (e : f = g)
    (n : GlobalNode B.operation) (h : n.lift g.operation ≤ n.lift f.operation) :
    (f.torsor n).hom ≫ (A.restrict h).hom = (g.torsor n).hom := by
  subst e
  exact GlobalChain.comp_restrict_self _ _

omit [IsProper X.hom] in
/-- A map out of a torsor on all of the curve is one out of the bundle that it restricts. -/
theorem exists_descend {Y Y' Y'' : Over (Spec (CommRingCat.of k))} {i : Y' ⟶ Y} [IsIso i]
    {T : SchemeTorsor G Y'} {S : SchemeTorsor G Y} {P : SchemeTorsor G Y''} (e : MapOver i T S)
    {g : Y ⟶ Y''} {g' : Y' ⟶ Y''} (a : MapOver g' T P) (h : i ≫ g = g') :
    ∃ s : MapOver g S P, e.hom ≫ s.hom = a.hom := by
  let v := e.lift (MapOver.idMap S rfl) (inv i) (IsIso.inv_hom_id i)
  have hv : v.hom ≫ e.hom = 𝟙 _ := MapOver.lift_hom_fst _ _ _ _
  have hv' : e.hom ≫ v.hom = 𝟙 _ := by
    have := mono_hom e
    rw [← cancel_mono e.hom, Category.assoc, hv, Category.comp_id, Category.id_comp]
  refine ⟨v.compOver a (by rw [← h, IsIso.inv_hom_id_assoc]), ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.hom) hv').trans (Category.id_comp _))

open SatakeTheory.HeckeKernel (commonIso commonIso_hom toCommon toCommon_hom) in
/-- Two torsors with a common restriction to a part are isomorphic on it. -/
theorem exists_iso_agree {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y U D : Over B} {j : U ⟶ Y}
    {b : D ⟶ Y} [Mono b] {T : SchemeTorsor G D} {S Q : SchemeTorsor G Y} (s : MapOver b T S)
    (q : MapOver b T Q) (c : D ⟶ U) [IsIso c] (h : c ≫ j = b) :
    ∃ β : S.pullback j ≅ Q.pullback j,
      Agree (S.pullbackFst j) (β.hom.hom ≫ Q.pullbackFst j) s.hom q.hom := by
  have h' : inv c ≫ b = j := (IsIso.inv_comp_eq c).2 h.symm
  have hu := MapOver.lift_hom_fst (MapOver.ofPullback S j) s c h
  refine ⟨commonIso s q h' h', ((MapOver.ofPullback S j).lift s c h).hom, hu, ?_⟩
  rw [commonIso_hom, ← Category.assoc]
  have := mono_hom s
  refine (congrArg (· ≫ q.hom) ((cancel_mono s.hom).1 ?_)).trans (Category.id_comp _)
  rw [Category.assoc, toCommon_hom, Category.id_comp]
  exact hu

/-- The torsor at a node without punctured labels restricts a bundle on the curve. -/
theorem exists_bundle {R : CommAlgCat.{u} k} {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}
    (T : ∀ n : GlobalNode ρ, SchemeTorsor G (n.domain x)) {n : GlobalNode ρ}
    (hn : n.punctured = ∅) :
    ∃ P : SchemeTorsor G (X ⊗ testScheme R), Nonempty (MapOver (nodeι x n) (T n) P) :=
  have := GlobalNode.isIso_ι x hn
  ⟨(T n).pullback (inv (nodeι x n)), ⟨(MapOver.ofPullback (T n) (inv (nodeι x n))).lift
    (MapOver.idMap (T n) rfl) (nodeι x n) (IsIso.hom_inv_id _)⟩⟩

section Chains

variable {ha} {T T' T'' : BundleTower X G l} (E : ∀ n, Frame ha T n) (E' : ∀ n, Frame ha T' n)
  (E'' : ∀ n, Frame ha T'' n)

theorem exists_restrict {n n' : GlobalNode ρ} (h : n ≤ n') :
    ∃ t : MapOver (GlobalNode.restrictDomain T.points h) (E n').torsor (E n).torsor,
      ∀ i hi, t.hom ≫ ((E n).bundle i hi).hom = ((E n').bundle i (hi.trans h)).hom := by
  obtain ⟨t, ht⟩ := exists_map (𝟙 T) h (E n) (E n') (g := GlobalNode.restrictDomain T.points h)
    ((restrictDomain_nodeι _ h).trans (show _ = _ ≫ X ◁ testHom (𝟙 T.algebra) by simp [testHom]))
  exact ⟨t, fun i hi => (ht i hi).trans (Category.comp_id _)⟩

/-- The restriction of the torsors at nodes. -/
def restrict {n n' : GlobalNode ρ} (h : n ≤ n') :
    MapOver (GlobalNode.restrictDomain T.points h) (E n').torsor (E n).torsor :=
  (exists_restrict E h).choose

theorem restrict_bundle {n n' : GlobalNode ρ} (h : n ≤ n') (i : Fin (m + 1)) (hi : ha.cut i ≤ n) :
    (restrict E h).hom ≫ ((E n).bundle i hi).hom = ((E n').bundle i (hi.trans h)).hom :=
  (exists_restrict E h).choose_spec i hi

/-- The chain of a tower. -/
def chain : GlobalChain.{u, w} X G where
  operation := ρ
  algebra := T.algebra
  points := T.points
  torsor n := (E n).torsor
  restrict := restrict E
  restrict_refl n := (E n).hom_ext fun i hi =>
    (restrict_bundle E _ i hi).trans (Category.id_comp _).symm
  restrict_trans h h' := (E _).hom_ext fun i hi => by
    rw [Category.assoc, restrict_bundle, restrict_bundle, restrict_bundle]

/-- A chain whose restrictions are those of the bundles is the one of the tower. -/
theorem eq_chain (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      MapOver (GlobalNode.restrictDomain T.points h) (E n').torsor (E n).torsor)
    (hr : ∀ n, (r (le_refl n)).hom = 𝟙 _)
    (hr' : ∀ {n n' n'' : GlobalNode ρ} (h : n ≤ n') (h' : n' ≤ n''),
      (r h').hom ≫ (r h).hom = (r (h.trans h')).hom)
    (hb : ∀ {n n' : GlobalNode ρ} (h : n ≤ n') (i : Fin (m + 1)) (hi : ha.cut i ≤ n),
      (r h).hom ≫ ((E n).bundle i hi).hom = ((E n').bundle i (hi.trans h)).hom) :
    (⟨ρ, T.algebra, T.points, fun n => (E n).torsor, fun h => r h, hr, fun h h' => hr' h h'⟩ :
      GlobalChain.{u, w} X G) = chain E := by
  obtain rfl : @r = @restrict k _ X _ G _ ρ m a ha ι _ l T E := by
    funext n n' h
    exact MapOver.ext ((E n).hom_ext fun i hi => (hb h i hi).trans (restrict_bundle E h i hi).symm)
  rfl

/-- The parts of the curve of the nodes map to one another. -/
abbrev nodeMap (f : T ⟶ T') (n : GlobalNode ρ) :
    n.domain T'.points ⟶ (n.lift (𝟙 ρ)).domain T.points :=
  GlobalNode.domainHom T.points (n.lift (𝟙 ρ)) n (BundleTower.Hom.map f) fun p hp => by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (GlobalNode.mem_puncturedPoints _).2 ⟨i, hi, BundleTower.Hom.points_eq f i⟩

theorem exists_torsorMap (f : T ⟶ T') (n : GlobalNode ρ) :
    ∃ t : MapOver (nodeMap f n) (E' n).torsor (E (n.lift (𝟙 ρ))).torsor,
      ∀ i hi, t.hom ≫ ((E (n.lift (𝟙 ρ))).bundle i hi).hom =
        ((E' n).bundle i (hi.trans n.lift_id.le)).hom ≫ (BundleTower.Hom.bundle f i).hom :=
  exists_map f n.lift_id.le _ _ (GlobalNode.domainHom_ι _ _ _ _ _)

/-- The map of the torsors at a node of a morphism of towers. -/
def torsorMap (f : T ⟶ T') (n : GlobalNode ρ) :
    MapOver (nodeMap f n) (E' n).torsor (E (n.lift (𝟙 ρ))).torsor :=
  (exists_torsorMap E E' f n).choose

theorem torsorMap_bundle (f : T ⟶ T') (n : GlobalNode ρ) (i : Fin (m + 1))
    (hi : ha.cut i ≤ n.lift (𝟙 ρ)) :
    (torsorMap E E' f n).hom ≫ ((E (n.lift (𝟙 ρ))).bundle i hi).hom =
      ((E' n).bundle i (hi.trans n.lift_id.le)).hom ≫ (BundleTower.Hom.bundle f i).hom :=
  (exists_torsorMap E E' f n).choose_spec i hi

theorem torsorMap_naturality (f : T ⟶ T') {n n' : GlobalNode ρ} (h : n ≤ n') :
    (restrict E' h).hom ≫ (torsorMap E E' f n).hom =
      (torsorMap E E' f n').hom ≫ (restrict E (GlobalNode.lift_monotone (𝟙 ρ) h)).hom :=
  (E (n.lift (𝟙 ρ))).hom_ext fun i hi => by
    rw [Category.assoc, torsorMap_bundle, ← Category.assoc, restrict_bundle, Category.assoc,
      restrict_bundle, torsorMap_bundle]

/-- The morphism of chains of a morphism of towers. -/
def chainMap (f : T ⟶ T') : chain E ⟶ chain E' where
  operation := 𝟙 ρ
  map := BundleTower.Hom.map f
  points_eq := BundleTower.Hom.points_eq f
  torsor := torsorMap E E' f
  naturality := torsorMap_naturality E E' f

variable {E} in
/-- Morphisms out of the chain of a tower are equal when their composites to the bundles are. -/
theorem chain_hom_ext {A : GlobalChain.{u, w} X G} {f g : chain E ⟶ A}
    (ho : GlobalChain.Hom.operation f = GlobalChain.Hom.operation g)
    (hm : GlobalChain.Hom.map f = GlobalChain.Hom.map g)
    (h : ∀ n i hf hg, (GlobalChain.Hom.torsor f n).hom ≫ ((E _).bundle i hf).hom =
      (GlobalChain.Hom.torsor g n).hom ≫ ((E _).bundle i hg).hom) : f = g := by
  obtain ⟨o, φ, hp, t, hn⟩ := f
  obtain ⟨o', φ', hp', t', hn'⟩ := g
  dsimp only at ho hm h
  subst ho hm
  obtain rfl : t = t' := funext fun n => MapOver.ext ((E _).hom_ext fun i hi => h n i hi hi)
  rfl

theorem chainMap_id : chainMap E E (𝟙 T) = 𝟙 (chain E) :=
  chain_hom_ext rfl rfl fun n i _ _ => (torsorMap_bundle E E _ n i _).trans
    ((Category.comp_id _).trans (restrict_bundle E n.lift_id.le i _).symm)

theorem torsorMap_comp_bundle (f : T ⟶ T') (g : T' ⟶ T'') (n : GlobalNode ρ) (i : Fin (m + 1))
    (h : ha.cut i ≤ n.lift (𝟙 ρ ≫ 𝟙 ρ)) :
    (((torsorMap E' E'' g n).hom ≫ (torsorMap E E' f (n.lift (𝟙 ρ))).hom) ≫
        (restrict E (GlobalNode.lift_comp (𝟙 ρ) (𝟙 ρ) n).le).hom) ≫
          ((E (n.lift (𝟙 ρ ≫ 𝟙 ρ))).bundle i h).hom =
      ((E'' n).bundle i (h.trans ((Category.comp_id (𝟙 ρ)).symm ▸ n.lift_id.le))).hom ≫
        (BundleTower.Hom.bundle g i).hom ≫ (BundleTower.Hom.bundle f i).hom := by
  rw [Category.assoc, restrict_bundle, Category.assoc, torsorMap_bundle, ← Category.assoc,
    torsorMap_bundle, Category.assoc]

theorem chainMap_comp (f : T ⟶ T') (g : T' ⟶ T'') :
    chainMap E E'' (f ≫ g) = chainMap E E' f ≫ chainMap E' E'' g :=
  chain_hom_ext (Category.comp_id _).symm rfl fun n i _ h =>
    (torsorMap_bundle E E'' _ n i _).trans (torsorMap_comp_bundle E E' E'' f g n i h).symm

/-- The bundles of the chain on the whole curve are those of the tower. -/
theorem isIso_bundle_cut (i : Fin (m + 1)) : IsIso ((E (ha.cut i)).bundle i le_rfl).hom :=
  have := GlobalNode.isIso_ι T.points (n := ha.cut i) rfl
  ((E (ha.cut i)).bundle i le_rfl).isPullback.isIso_fst_of_isIso

/-- The bundles of the chain on the whole curve, as points of the stack of bundles. -/
theorem nonempty_cutBundle_iso (i : Fin (m + 1)) (n : GlobalNode ρ) (hn : n.punctured = ∅)
    (hi : n.inputs = (ha.cut i).inputs) :
    Nonempty ((chain E).cutBundle n hn ≅
      (⟨T.algebra, T.bundle i⟩ : BunPoint (k := CommRingCat.of k) X G)) := by
  obtain rfl : n = ha.cut i := GlobalNode.ext hi hn
  let f : (⟨T.algebra, T.bundle i⟩ : BunPoint (k := CommRingCat.of k) X G) ⟶
      (chain E).cutBundle (ha.cut i) hn :=
    { map := 𝟙 T.algebra
      torsor := (MapOver.ofPullback (E (ha.cut i)).torsor _).compOver ((E _).bundle i le_rfl)
        ((GlobalNode.wholeCurve_ι _ _ _).trans
          ((congrArg (X ◁ ·) (PuncturedDiscData.testHom_id T.algebra)).trans
            (MonoidalCategory.whiskerLeft_id _ _)).symm) }
  have := BunPoint.isStronglyCocartesian f
  have : IsIso ((BunPoint.toAlgebra X G).map f) := inferInstanceAs (IsIso (𝟙 T.algebra))
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (BunPoint.toAlgebra X G)
    ((BunPoint.toAlgebra X G).map f) f
  exact ⟨(asIso f).symm⟩

/-- Different morphisms of towers give different ones of chains. -/
theorem chainMap_injective : Function.Injective (chainMap E E') := fun f g e => by
  have h (n : GlobalNode ρ) : (torsorMap E E' f n).hom = (torsorMap E E' g n).hom :=
    (GlobalChain.comp_restrict_self (A := chain E) _ _).symm.trans (torsor_congr e n le_rfl)
  refine BundleTower.Hom.ext' (congrArg GlobalChain.Hom.map e) fun i => ?_
  have := isIso_bundle_cut E' i
  have hi : ha.cut i ≤ (ha.cut i).lift (𝟙 ρ) := (ha.cut i).lift_id.ge
  exact (cancel_epi ((E' (ha.cut i)).bundle i le_rfl).hom).1
    ((torsorMap_bundle E E' f _ i hi).symm.trans
      ((congrArg (· ≫ _) (h _)).trans (torsorMap_bundle E E' g _ i hi)))

section Full

variable {φ : T.algebra ⟶ T'.algebra}
  {g : ∀ n : GlobalNode ρ, n.domain T'.points ⟶ (n.lift (𝟙 ρ)).domain T.points}
  (hg : ∀ n, g n ≫ nodeι T.points _ = nodeι T'.points n ≫ X ◁ testHom φ)
  (t : ∀ n, MapOver (g n) (E' n).torsor (E (n.lift (𝟙 ρ))).torsor)
  (ht : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'), (restrict E' h).hom ≫ (t n).hom =
    (t n').hom ≫ (restrict E (GlobalNode.lift_monotone (𝟙 ρ) h)).hom)
include hg ht

theorem exists_bundleMap (i : Fin (m + 1)) :
    ∃ s : MapOver (X ◁ testHom φ) (T'.bundle i) (T.bundle i), ∀ (n : GlobalNode ρ) h h',
      (t n).hom ≫ ((E (n.lift (𝟙 ρ))).bundle i h).hom = ((E' n).bundle i h').hom ≫ s.hom := by
  have := GlobalNode.isIso_ι T'.points (n := ha.cut i) rfl
  have hi : ha.cut i ≤ (ha.cut i).lift (𝟙 ρ) := (ha.cut i).lift_id.ge
  obtain ⟨s, hs⟩ := exists_descend ((E' (ha.cut i)).bundle i le_rfl)
    ((t (ha.cut i)).comp ((E _).bundle i hi)) (hg (ha.cut i)).symm
  refine ⟨s, fun n h h' => ?_⟩
  rw [← restrict_bundle E' h' i le_rfl, Category.assoc, hs]
  change _ = _ ≫ (t (ha.cut i)).hom ≫ _
  rw [← Category.assoc, ht h', Category.assoc, restrict_bundle]

omit hg ht in
/-- The maps of the bundles commute with the modifications. -/
theorem modification_comm (hl : HasLabels l a) (i : Fin m)
    {s : MapOver (X ◁ testHom φ) (T'.bundle i.castSucc) (T.bundle i.castSucc)}
    {q : MapOver (X ◁ testHom φ) (T'.bundle i.succ) (T.bundle i.succ)}
    (hs : ∀ (n : GlobalNode ρ) h h', (t n).hom ≫ ((E (n.lift (𝟙 ρ))).bundle _ h).hom =
      ((E' n).bundle _ h').hom ≫ s.hom)
    (hq : ∀ (n : GlobalNode ρ) h h', (t n).hom ≫ ((E (n.lift (𝟙 ρ))).bundle _ h).hom =
      ((E' n).bundle _ h').hom ≫ q.hom)
    (hx : ∀ t, (T'.step i).points t = testHom φ ≫ (T.step i).points t) :
    toTarget (T'.step i) ≫ q.hom =
      (s.restrict (graphsComplementMap _ (T.step i).points (T'.step i).points hx)
        (graphsComplementMap_ι _ (T.step i).points (T'.step i).points hx)).hom ≫
          toTarget (T.step i) := by
  have hN := ha.castSucc_le_stepNode i
  have hN' := ha.succ_le_stepNode i
  have hL : ha.cut i.castSucc ≤ (ha.stepNode i).lift (𝟙 ρ) := hN.trans (ha.stepNode i).lift_id.ge
  have hL' : ha.cut i.succ ≤ (ha.stepNode i).lift (𝟙 ρ) := hN'.trans (ha.stepNode i).lift_id.ge
  obtain ⟨u', hu', hv'⟩ := (E' (ha.stepNode i)).agree i hN hN'
  obtain ⟨u, hu, hv⟩ := (E ((ha.stepNode i).lift (𝟙 ρ))).agree i hL hL'
  have := mono_toSource (T.step i)
  have := mono_toSource (T'.step i)
  have hi : IsIso u' := by
    let e := (MapOver.ofPullback (T'.step i).source (graphsComplementι (T'.step i).points)).lift
      ((E' (ha.stepNode i)).bundle _ hN) (toComplement T'.points (hl i).le)
      (toComplement_ι T'.points _)
    have he : e.hom = u' := (cancel_mono (toSource (T'.step i))).1
      ((MapOver.lift_hom_fst _ _ _ _).trans hu'.symm)
    have := isIso_toComplement T'.points (n := ha.stepNode i) (hl i).le (hl i).ge
    exact he ▸ e.isPullback.isIso_fst_of_isIso
  exact leg_comm (MapOver.restrict_hom_fst s _ _)
    ((congrArg (_ ≫ ·) hu).trans ((hs _ hL hN).trans (congrArg (· ≫ s.hom) hu'.symm)))
    ((congrArg (_ ≫ ·) hv).trans ((hq _ hL' hN').trans (congrArg (· ≫ q.hom) hv'.symm)))

end Full

/-- **Every morphism of chains over the identity** of the operation is one of towers. -/
theorem exists_chainMap_eq (hl : HasLabels l a) (f : chain E ⟶ chain E')
    (hf : GlobalChain.Hom.operation f = 𝟙 ρ) : ∃ g : T ⟶ T', chainMap E E' g = f := by
  obtain ⟨o, φ, hp, t, ht⟩ := f
  dsimp only at hf
  subst hf
  have hg := liftDomain_nodeι (A := chain E) (B := chain E') (𝟙 ρ) φ hp
  choose s hs using exists_bundleMap E E' hg t ht
  refine ⟨⟨φ, hp, s, fun i => ⟨⟨φ, fun t => hp (l i t), s _, s _, ?_⟩, rfl, rfl, rfl⟩⟩, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      (modification_comm E E' t hl i (hs _) (hs _) fun t => hp (l i t))
  · exact chain_hom_ext rfl rfl fun n i _ h =>
      (torsorMap_bundle E E' _ n i _).trans (hs i n h _).symm

omit T T' T'' E E' E'' in
/-- A chain whose torsors restrict bundles with modifications is that of a tower. -/
theorem exists_eq_chain_of_maps {R : CommAlgCat.{u} k} {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}
    {Q : ∀ n : GlobalNode ρ, SchemeTorsor G (n.domain x)}
    (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      MapOver (GlobalNode.restrictDomain x h) (Q n') (Q n))
    (hr : ∀ n, (r (le_refl n)).hom = 𝟙 _)
    (hr' : ∀ {n n' n'' : GlobalNode ρ} (h : n ≤ n') (h' : n' ≤ n''),
      (r h').hom ≫ (r h).hom = (r (h.trans h')).hom)
    {P : Fin (m + 1) → SchemeTorsor G (X ⊗ testScheme R)}
    (β : ∀ i : Fin m, (P i.castSucc).pullback (graphsComplementι fun t => x (l i t)) ≅
      (P i.succ).pullback (graphsComplementι fun t => x (l i t)))
    (b : ∀ (n : GlobalNode ρ) (i : Fin (m + 1)), ha.cut i ≤ n → MapOver (nodeι x n) (Q n) (P i))
    (hβ : ∀ n i h h', Agree ((P i.castSucc).pullbackFst (graphsComplementι fun t => x (l i t)))
      ((β i).hom.hom ≫ (P i.succ).pullbackFst (graphsComplementι fun t => x (l i t)))
      (b n _ h).hom (b n _ h').hom)
    (hb : ∀ {n n' : GlobalNode ρ} (h : n ≤ n') (i : Fin (m + 1)) (hi : ha.cut i ≤ n),
      (r h).hom ≫ (b n i hi).hom = (b n' i (hi.trans h)).hom) :
    ∃ (T : BundleTower X G l) (E : ∀ n, Frame ha T n),
      (⟨ρ, R, x, Q, fun h => r h, hr, fun h h' => hr' h h'⟩ : GlobalChain.{u, w} X G) = chain E :=
  ⟨⟨R, x, P, β⟩, fun n => ⟨Q n, b n, hβ n⟩,
    eq_chain (T := ⟨R, x, P, β⟩) (fun n => ⟨Q n, b n, hβ n⟩) (fun h => r h) hr hr' hb⟩

omit T T' T'' E E' E'' in
variable (ha) in
/-- **Every chain over the operation is that of a tower.** -/
theorem exists_eq_chain (hl : HasLabels l a) (A : GlobalChain.{u, w} X G) (hA : A.operation = ρ) :
    ∃ (T : BundleTower X G l) (E : ∀ n, Frame ha T n), A = chain E := by
  obtain ⟨ρ', R, x, Q, r, hr, hr'⟩ := A
  dsimp only at hA
  subst hA
  choose P p using fun i => exists_bundle Q (n := ha.cut i) rfl
  let b (n : GlobalNode ρ') (i : Fin (m + 1)) (h : ha.cut i ≤ n) :
      MapOver (nodeι x n) (Q n) (P i) :=
    (r h).compOver (p i).some (restrictDomain_nodeι x h)
  have hb {n n' : GlobalNode ρ'} (h : n ≤ n') (i : Fin (m + 1)) (hi : ha.cut i ≤ n) :
      (r h).hom ≫ (b n i hi).hom = (b n' i (hi.trans h)).hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (p i).some.hom) (hr' _ h))
  have hβ (i : Fin m) := have := isIso_toComplement x (n := ha.stepNode i) (hl i).le (hl i).ge
    exists_iso_agree (b _ _ (ha.castSucc_le_stepNode i)) (b _ _ (ha.succ_le_stepNode i))
      (toComplement x (n := ha.stepNode i) (hl i).le) (toComplement_ι x _)
  choose β u hu hv using hβ
  refine exists_eq_chain_of_maps r hr hr' β b (fun n i h h' => ?_) hb
  have hN := ha.stepNode_le h h'
  exact ⟨(r hN).hom ≫ u i,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hu i)).trans (hb hN _ _)),
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hv i)).trans (hb hN _ _))⟩

end Chains

section Equivalence

variable (hl : HasLabels l a)

/-- The torsors of the chain of a tower. -/
def frame (T : BundleTower X G l) (n : GlobalNode ρ) : Frame ha T n :=
  Classical.choice (nonempty_frame ha hl T n)

variable (X G) in
/-- The chains of towers. -/
def chainFunctor : BundleTower X G l ⥤ GlobalChain.{u, w} X G where
  obj T := chain (frame ha hl T)
  map f := chainMap _ _ f
  map_id _ := chainMap_id _
  map_comp f g := chainMap_comp _ _ _ f g

variable (X G) in
/-- The chains of towers, over the operation. -/
abbrev toFibre : BundleTower X G l ⥤ (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ :=
  Functor.Fiber.inducedFunctor (F := chainFunctor X G ha hl) rfl

instance : (toFibre X G ha hl).Faithful where
  map_injective e := chainMap_injective _ _ (congrArg Subtype.val e)

instance : (toFibre X G ha hl).Full where
  map_surjective {T T'} f := by
    have hf : GlobalChain.toOperation.IsHomLift (𝟙 (GlobalChain.toOperation.obj
      (chain (frame ha hl T)))) f.1 := f.2
    obtain ⟨g, hg⟩ := exists_chainMap_eq _ _ hl f.1
      (@IsHomLift.eq_of_isHomLift _ _ _ _ _ _ (chain (frame ha hl T')) _ _ hf).symm
    exact ⟨g, Subtype.ext hg⟩

instance : (toFibre X G ha hl).EssSurj where
  mem_essImage := by
    rintro ⟨A, hA⟩
    obtain ⟨T, E, rfl⟩ := exists_eq_chain ha hl A hA
    have h {E E' : ∀ n, Frame ha T n} : chainMap E E' (𝟙 T) ≫ chainMap E' E (𝟙 T) = 𝟙 _ :=
      (chainMap_comp E E' E _ _).symm.trans
        ((congrArg (chainMap E E) (Category.id_comp (𝟙 T))).trans (chainMap_id E))
    have hf {E E' : ∀ n, Frame ha T n} : GlobalChain.toOperation.IsHomLift (𝟙 ρ)
        (chainMap E E' (𝟙 T)) :=
      IsHomLift.map GlobalChain.toOperation (chainMap E E' (𝟙 T))
    exact ⟨T, ⟨⟨⟨_, hf⟩, ⟨_, hf⟩, Subtype.ext h, Subtype.ext h⟩⟩⟩

/-- **The chains over an operation are the towers of modifications.** -/
instance isEquivalence_toFibre : (toFibre X G ha hl).IsEquivalence where

variable {P : Type*} [Category P] (F : BundleTower X G l ⥤ P) [F.IsEquivalence]

/-- The chains over the operation as the objects of a category that is equivalent to that of
towers. -/
def equivalence : P ≌ (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ :=
  F.asEquivalence.symm.trans (toFibre X G ha hl).asEquivalence

/-- It is over the algebras when the functor from towers is. -/
def equivalenceCompToAlgebra {A : P ⥤ CommAlgCat.{u} k}
    (e : F ⋙ A ≅ BundleTower.toAlgebra X G l) :
    (equivalence ha hl F).functor ⋙ Functor.Fiber.fiberInclusion ⋙ GlobalChain.toAlgebra ≅ A :=
  Functor.isoWhiskerLeft F.inv e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.asEquivalence.counitIso A ≪≫ A.leftUnitor

/-- The bundles of a chain on the whole curve are those of its tower. -/
theorem exists_tower (p : P) : ∃ T : BundleTower X G l, Nonempty (F.obj T ≅ p) ∧
    ∀ (i : Fin (m + 1)) (n : GlobalNode ((equivalence ha hl F).functor.obj p).1.operation)
      (hn : n.punctured = ∅), n.inputs.ncard = i →
        Nonempty (((equivalence ha hl F).functor.obj p).1.cutBundle n hn ≅
          (⟨T.algebra, T.bundle i⟩ : BunPoint (k := CommRingCat.of k) X G)) :=
  ⟨F.inv.obj p, ⟨F.asEquivalence.counitIso.app p⟩, fun i n hn h =>
    nonempty_cutBundle_iso (frame ha hl (F.inv.obj p)) i n hn (ha.inputs_eq_cut h)⟩

end Equivalence

end LanglandsStatement.TowerChains

end
