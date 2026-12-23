import Canon.Lemmas.LanglandsSpectral.HK.Segal.MorphismsFromCuts
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport

/-!
# A chain on the curve from its bundles at the cuts

Bundles at the cuts with identifications off all labels make a chain as soon as two cuts that
differ by one colour are identified off the labels of that colour: the cuts are linearly ordered,
so the identifications between any two follow.

So that the kernel compares composites through their factors, compatibility of a map with the
identifications off all labels is a definition (`IsCompatible`), and the chain takes its
restrictions as an argument.

## Main definitions

* `LanglandsTheory.Segal.CutBundles`, `LanglandsTheory.Segal.CutBundles.toChain`

## Main results

* `LanglandsTheory.Segal.CutBundles.restricts`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Segal

section Nodes

variable {ρ : ModuleOperation.{w}}

/-- Two sets closed under what comes before are comparable. -/
theorem inputs_subset_total (n n' : GlobalNode ρ) :
    n.inputs ⊆ n'.inputs ∨ n'.inputs ⊆ n.inputs := by
  refine or_iff_not_imp_left.2 fun h a ha' => ?_
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.1 h
  rcases eq_or_ne a b with rfl | hne
  · exact hb
  rcases ρ.hom.before_total a b (n'.inputs_subset ha') (n.inputs_subset hb) hne with hlt | hlt
  · exact n.mem_of_before a b hlt hb
  · exact absurd (n'.mem_of_before b a hlt ha') hb'

/-- Two nodes with the same cut are ordered by their punctured labels. -/
theorem le_of_inputs_eq {n n' : GlobalNode ρ} (h : n.inputs = n'.inputs)
    (hp : n.punctured ⊆ n'.punctured) : n ≤ n' :=
  ⟨hp, fun a ha => absurd (by rw [h]) ha⟩

end Nodes

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}

/-- Successive restrictions of parts of the curve compose. -/
theorem restrictDomain_comp (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n n' n'' : GlobalNode ρ}
    (h : n ≤ n') (h' : n' ≤ n'') :
    GlobalNode.restrictDomain x h' ≫ GlobalNode.restrictDomain x h =
      GlobalNode.restrictDomain x (h.trans h') := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, restrictDomain_domainι, restrictDomain_domainι, restrictDomain_domainι]

/-- The restriction of a node to itself is the identity. -/
theorem restrictDomain_refl (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (n : GlobalNode ρ) :
    GlobalNode.restrictDomain x (le_refl n) = 𝟙 _ := by
  refine graphsComplement.hom_ext ?_
  rw [restrictDomain_domainι, Category.id_comp]

omit [IsSmoothProjectiveCurve X.hom] in
/-- A map of bundles factors through another compatibly with maps into both. -/
theorem exists_mapOver_lift {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y} {f' : Y'' ⟶ Y}
    {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {Q' : SchemeTorsor G Y''}
    {S : SchemeTorsor G Z} {a : Z ⟶ Y''} {a' : Z ⟶ Y'} (q : MapOver f Q P) (r : MapOver f' Q' P)
    (g : Y'' ⟶ Y') (w : g ≫ f = f') (t : MapOver a S Q') (t' : MapOver a' S Q) (wa : a ≫ g = a')
    (e : t.hom ≫ r.hom = t'.hom ≫ q.hom) : ∃ m : MapOver g Q' Q, t.hom ≫ m.hom = t'.hom := by
  let m := q.lift r g w
  refine ⟨m, congrArg MapOver.hom (MapOver.hom_ext_of_comp q (g := a') (m := t.compOver m wa)
    (m' := t') ?_)⟩
  show (t.hom ≫ m.hom) ≫ q.hom = t'.hom ≫ q.hom
  rw [Category.assoc, MapOver.lift_hom_fst, e]

omit [IsSmoothProjectiveCurve X.hom] in
/-- Maps of bundles compatible with maps into them compose. -/
theorem exists_mapOver_comp {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y} {g : Y'' ⟶ Y'} {f' : Y'' ⟶ Y}
    {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {Q' : SchemeTorsor G Y''}
    {S : SchemeTorsor G Z} {a : Z ⟶ Y''} {a' : Z ⟶ Y'} {a'' : Z ⟶ Y} {t : MapOver a S Q'}
    {t' : MapOver a' S Q} {t'' : MapOver a'' S P} (r' : MapOver g Q' Q) (r : MapOver f Q P)
    (w : g ≫ f = f') (e' : t.hom ≫ r'.hom = t'.hom) (e : t'.hom ≫ r.hom = t''.hom) :
    ∃ m : MapOver f' Q' P, t.hom ≫ m.hom = t''.hom :=
  ⟨r'.compOver r w, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r.hom) e').trans e)⟩

omit [IsSmoothProjectiveCurve X.hom] in
/-- The identity is compatible with every map into its torsor. -/
theorem comp_idMap {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Z : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor G Y} {S : SchemeTorsor G Z}
    {a : Z ⟶ Y} (t : MapOver a S Q) {f : Y ⟶ Y} (hf : f = 𝟙 Y) :
    t.hom ≫ (MapOver.idMap Q hf).hom = t.hom :=
  Category.comp_id _

omit [IsSmoothProjectiveCurve X.hom] in
/-- A composite that is compatible is the compatible map, where that is unique. -/
theorem hom_comp_eq_of_unique {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y} {g : Y'' ⟶ Y'} {f' : Y'' ⟶ Y}
    {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {Q' : SchemeTorsor G Y''}
    {S : SchemeTorsor G Z} {a : Z ⟶ Y''} {a' : Z ⟶ Y'} {a'' : Z ⟶ Y} (w : g ≫ f = f')
    (t : MapOver a S Q') (t' : MapOver a' S Q) (t'' : MapOver a'' S P)
    (r' : MapOver g Q' Q) (r : MapOver f Q P) (m : MapOver f' Q' P)
    (e' : t.hom ≫ r'.hom = t'.hom) (e : t'.hom ≫ r.hom = t''.hom) (em : t.hom ≫ m.hom = t''.hom)
    (huniq : ∀ {u v : MapOver f' Q' P}, t.hom ≫ u.hom = t''.hom → t.hom ≫ v.hom = t''.hom →
      u = v) : r'.hom ≫ r.hom = m.hom :=
  congrArg MapOver.hom (huniq (u := r'.compOver r w)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r.hom) e').trans e)) em)

omit [IsSmoothProjectiveCurve X.hom] in
/-- A compatible endomorphism is the identity, where it is unique. -/
theorem hom_eq_id_of_unique {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Z : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor G Y} {S : SchemeTorsor G Z}
    {a : Z ⟶ Y} {f : Y ⟶ Y} (hf : f = 𝟙 Y) (t : MapOver a S Q) (m : MapOver f Q Q)
    (e : t.hom ≫ m.hom = t.hom)
    (huniq : ∀ {u v : MapOver f Q Q}, t.hom ≫ u.hom = t.hom → t.hom ≫ v.hom = t.hom → u = v) :
    m.hom = 𝟙 Q.tot :=
  congrArg MapOver.hom (huniq e (v := MapOver.idMap Q hf) (comp_idMap t hf))

/-- Maps of bundles `t`, `t''` into two bundles commute with a map `m` between these. -/
def IsCompatible {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Y' Z : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y} {a : Z ⟶ Y'} {a'' : Z ⟶ Y}
    {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {S : SchemeTorsor G Z}
    (t : MapOver a S Q) (t'' : MapOver a'' S P) (m : MapOver f Q P) : Prop :=
  t.hom ≫ m.hom = t''.hom

omit [IsSmoothProjectiveCurve X.hom] in
/-- Such maps commute. -/
theorem IsCompatible.eq {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Y' Z : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y} {a : Z ⟶ Y'} {a'' : Z ⟶ Y}
    {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {S : SchemeTorsor G Z}
    {t : MapOver a S Q} {t'' : MapOver a'' S P} {m : MapOver f Q P} (h : IsCompatible t t'' m) :
    t.hom ≫ m.hom = t''.hom :=
  h

/-- Bundles at the cuts with their restrictions off all labels. -/
structure CutBundles (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] (ρ : ModuleOperation.{w})
    (R : CommAlgCat.{u} k) (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) where
  /-- The bundle off all labels. -/
  top : SchemeTorsor G ((wholeNode ρ).domain x)
  /-- The bundle at a cut. -/
  bundle (c : GlobalCut ρ) : SchemeTorsor G (c.1.domain x)
  /-- Its restriction off all labels. -/
  toBundle (c : GlobalCut ρ) :
    MapOver (GlobalNode.restrictDomain x (le_wholeNode c.1)) top (bundle c)

namespace CutBundles

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} (T : CutBundles X G ρ R x)

/-- The bundle at a node: that of its cut off the punctured labels. -/
def nodeTorsor (n : GlobalNode ρ) : SchemeTorsor G (n.domain x) :=
  (T.bundle ⟨cutUnder n, rfl⟩).pullback (GlobalNode.restrictDomain x (cutUnder_le n))

/-- The bundle at a node as a restriction of that of its cut. -/
def fromNode (n : GlobalNode ρ) :
    MapOver (GlobalNode.restrictDomain x (cutUnder_le n)) (T.nodeTorsor n)
      (T.bundle ⟨cutUnder n, rfl⟩) :=
  MapOver.ofPullback _ _

/-- The restriction of the bundle at a node off all labels. -/
def topMap (n : GlobalNode ρ) :
    MapOver (GlobalNode.restrictDomain x (le_wholeNode n)) T.top (T.nodeTorsor n) :=
  (T.fromNode n).lift (T.toBundle ⟨cutUnder n, rfl⟩) _ (restrictDomain_comp x _ _)

/-- It is the restriction of the bundle of the cut. -/
theorem topMap_fromNode (n : GlobalNode ρ) :
    (T.topMap n).hom ≫ (T.fromNode n).hom = (T.toBundle ⟨cutUnder n, rfl⟩).hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- The bundles at two nodes restrict compatibly with the identifications off all labels. -/
structure Restricts {n n' : GlobalNode ρ} (h : n ≤ n') : Prop where
  /-- A map of bundles commutes with the identifications. -/
  exists_map : ∃ r : MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n),
    (T.topMap n').hom ≫ r.hom = (T.topMap n).hom

variable {T}

/-- Restrictions compose. -/
theorem Restricts.trans {n n' n'' : GlobalNode ρ} {h : n ≤ n'} {h' : n' ≤ n''}
    (e : T.Restricts h) (e' : T.Restricts h') : T.Restricts (h.trans h') := by
  obtain ⟨r, hr⟩ := e.exists_map
  obtain ⟨r', hr'⟩ := e'.exists_map
  exact ⟨exists_mapOver_comp r' r (restrictDomain_comp x h h') hr' hr⟩

/-- Nodes with one cut restrict to each other along inclusions of punctured labels. -/
theorem restricts_of_inputs_eq {n n' : GlobalNode ρ} (h : n ≤ n') (e : n.inputs = n'.inputs) :
    T.Restricts h := by
  have key : ∀ (d : GlobalCut ρ) (hd : d.1 ≤ n')
      (r : MapOver (GlobalNode.restrictDomain x hd) (T.nodeTorsor n') (T.bundle d)),
      (T.topMap n').hom ≫ r.hom = (T.toBundle d).hom → d = ⟨cutUnder n, rfl⟩ →
        T.Restricts h := by
    rintro d hd r hr rfl
    exact ⟨exists_mapOver_lift (T.fromNode n) r _ (restrictDomain_comp x _ h) (T.topMap n')
      (T.topMap n) (restrictDomain_comp x _ _) (hr.trans (T.topMap_fromNode n).symm)⟩
  exact key ⟨cutUnder n', rfl⟩ (cutUnder_le n') (T.fromNode n') (T.topMap_fromNode n')
    (Subtype.ext (GlobalNode.ext e.symm rfl))

variable (T)

/-- The cut of a node restricts to it. -/
theorem restricts_cutUnder (n : GlobalNode ρ) : T.Restricts (cutUnder_le n) :=
  restricts_of_inputs_eq _ rfl

variable {T}

/-- A restriction to the cut of a node gives one to the node. -/
theorem Restricts.of_cutUnder {n n' : GlobalNode ρ} (h : n ≤ n')
    (e : T.Restricts ((cutUnder_le n).trans h)) : T.Restricts h := by
  obtain ⟨r, hr⟩ := e.exists_map
  obtain ⟨q, hq⟩ := (T.restricts_cutUnder n).exists_map
  exact ⟨exists_mapOver_lift q r (GlobalNode.restrictDomain x h) (restrictDomain_comp x _ _)
    (T.topMap n') (T.topMap n) (restrictDomain_comp x _ _) (hr.trans hq.symm)⟩

/-- Between nodes with the same punctured labels restriction is symmetric. -/
theorem Restricts.symm {n n' : GlobalNode ρ} {h : n ≤ n'} (e : T.Restricts h) (h' : n' ≤ n) :
    T.Restricts h' := by
  obtain ⟨r, hr⟩ := e.exists_map
  exact ⟨exists_mapOver_lift r (MapOver.idMap (T.nodeTorsor n) rfl)
    (GlobalNode.restrictDomain x h')
    ((restrictDomain_comp x h h').trans (restrictDomain_refl x n)) (T.topMap n) (T.topMap n')
    (restrictDomain_comp x _ _) ((comp_idMap _ _).trans hr.symm)⟩

variable (hstep : ∀ (c n : GlobalNode ρ) (h : c ≤ n) (a : Fin ρ.src.points.index.card),
  c.punctured = ∅ → a ∉ c.inputs → n.inputs = insert a c.inputs →
    n.punctured = {j | ModuleOperation.Reaches ρ a j} → T.Restricts h)
include hstep

/-- A node with fewer colours restricts to one with more. -/
theorem restricts_of_subset (N : ℕ) : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
    n.inputs ⊆ n'.inputs → (n'.inputs \ n.inputs).ncard ≤ N → T.Restricts h := by
  induction N with
  | zero =>
    intro n n' h hs hN
    refine restricts_of_inputs_eq h (hs.antisymm ?_)
    exact Set.sdiff_eq_empty.1 ((Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hN))
  | succ N ih =>
    intro n n' h hs hN
    rcases (n'.inputs \ n.inputs).eq_empty_or_nonempty with he | hne
    · exact restricts_of_inputs_eq h (hs.antisymm (Set.sdiff_eq_empty.1 he))
    have : IsStrictOrder (Fin ρ.src.points.index.card) fun a b => ρ.hom.before b a :=
      { irrefl := fun a => ρ.hom.before_irrefl a
        trans := fun a b c hab hbc => ρ.hom.before_trans c b a hbc hab }
    obtain ⟨a, ha, hmax⟩ := (Finite.wellFounded_of_trans_of_irrefl
      fun a b => ρ.hom.before b a).has_min _ hne
    let n'' : GlobalNode ρ :=
      { inputs := n'.inputs \ {a}
        punctured := n'.punctured
        inputs_subset := fun b hb => n'.inputs_subset hb.1
        mem_of_before := fun b c hbc hc => ⟨n'.mem_of_before b c hbc hc.1, fun hb => by
          obtain rfl : b = a := hb
          exact hmax c ⟨hc.1, fun hcn => ha.2 (n.mem_of_before b c hbc hcn)⟩ hbc⟩ }
    have hn'' : n ≤ n'' := by
      refine ⟨h.1, fun b hb j hj => h.2 b (fun e => hb ⟨fun hbn => ?_, fun hbn => e.2 hbn.1⟩) j hj⟩
      exact ⟨e.1 hbn, fun hb' => ha.2 ((Set.mem_singleton_iff.1 hb') ▸ hbn)⟩
    have hdiff : n''.inputs \ n.inputs = (n'.inputs \ n.inputs) \ {a} := by
      ext b
      exact ⟨fun hb => ⟨⟨hb.1.1, hb.2⟩, hb.1.2⟩, fun hb => ⟨⟨hb.1.1, hb.2⟩, hb.1.2⟩⟩
    have h₁ : T.Restricts hn'' := ih hn''
      (fun b hb => ⟨hs hb, fun hb' => ha.2 ((Set.mem_singleton_iff.1 hb') ▸ hb)⟩) (by
      rw [hdiff]
      exact Nat.le_of_lt_succ (lt_of_lt_of_le
        (Set.ncard_sdiff_singleton_lt_of_mem ha (Set.toFinite _)) hN))
    let s : GlobalNode ρ :=
      ⟨n'.inputs, {j | ModuleOperation.Reaches ρ a j}, n'.inputs_subset, n'.mem_of_before⟩
    have hlab : {j | ModuleOperation.Reaches ρ a j} ⊆ n'.punctured := fun j hj =>
      h.2 a (fun e => ha.2 (e.2 ha.1)) j hj
    have hs'' : cutUnder n'' ≤ s := ⟨Set.empty_subset _, fun b hb j hj => by
      by_cases hba : b = a
      · subst hba
        exact hj
      · exact absurd (show b ∈ n'.inputs \ {a} ↔ b ∈ n'.inputs from
          ⟨And.left, fun hb' => ⟨hb', hba⟩⟩) hb⟩
    have h₂ : n'' ≤ n' := ⟨subset_rfl, fun b hb j hj => by
      by_cases hba : b = a
      · subst hba
        exact hlab hj
      · exact absurd (show b ∈ n'.inputs \ {a} ↔ b ∈ n'.inputs from
          ⟨And.left, fun hb' => ⟨hb', hba⟩⟩) hb⟩
    have h₃ : T.Restricts hs'' := hstep _ _ hs'' a rfl (fun hb => hb.2 rfl)
      (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem ha.1)).symm rfl
    exact h₁.trans (Restricts.of_cutUnder h₂
      (h₃.trans (restricts_of_inputs_eq (T := T) (show s ≤ n' from le_of_inputs_eq rfl hlab) rfl)))

/-- Every restriction of nodes is one of bundles. -/
theorem restricts {n n' : GlobalNode ρ} (h : n ≤ n') : T.Restricts h := by
  rcases inputs_subset_total n n' with hs | hs
  · exact restricts_of_subset hstep _ h hs le_rfl
  let n₁ : GlobalNode ρ := ⟨n.inputs, n'.punctured, n.inputs_subset, n.mem_of_before⟩
  have h₁ : n ≤ n₁ := le_of_inputs_eq rfl h.1
  have h₂ : n₁ ≤ n' := ⟨subset_rfl, h.2⟩
  have h₃ : n' ≤ n₁ := ⟨subset_rfl, fun a ha => h.2 a fun e => ha e.symm⟩
  exact (restricts_of_inputs_eq h₁ rfl).trans
    ((restricts_of_subset hstep _ h₃ hs le_rfl).symm h₂)

end CutBundles

section Chain

/- Properness is assumed by itself, so that the chain has it as a variable. -/
set_option linter.overlappingInstances false

variable [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} (T : CutBundles X G ρ R x)

/-- Restrictions between the bundles at the nodes which make a chain. -/
structure CutBundles.IsChainRestriction
    (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n)) : Prop where
  restrict_refl (n : GlobalNode ρ) : (r (le_refl n)).hom = 𝟙 _
  restrict_trans {n n' n'' : GlobalNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    (r h').hom ≫ (r h).hom = (r (h.trans h')).hom

/-- The chain with given restrictions. -/
def CutBundles.chainWith
    (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n))
    (hr : T.IsChainRestriction @r) : GlobalChain.{u, w} X G where
  operation := ρ
  algebra := R
  points := x
  torsor := T.nodeTorsor
  restrict := @r
  restrict_refl := hr.restrict_refl
  restrict_trans := hr.restrict_trans

end Chain

section Steps

variable [IsAlgClosed k] {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}
  (T : CutBundles X (hopfGroup k H) ρ R x)

/-- A map of bundles at nodes that commutes with the identifications off all labels is unique. -/
theorem CutBundles.hom_eq {n n' : GlobalNode ρ} {h : n ≤ n'}
    {r r' : MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n)}
    (e : (T.topMap n').hom ≫ r.hom = (T.topMap n).hom)
    (e' : (T.topMap n').hom ≫ r'.hom = (T.topMap n).hom) : r = r' :=
  mapOver_eq_of_restrictDomain x (le_wholeNode n') (T.topMap n') (e.trans e'.symm)

/-- Compatible maps between the bundles at nodes make a chain. -/
theorem CutBundles.isChainRestriction_of_compatible
    (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n))
    (hr : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      IsCompatible (T.topMap n') (T.topMap n) (r h)) : T.IsChainRestriction @r where
  restrict_refl n := hom_eq_id_of_unique (restrictDomain_refl x n) (T.topMap n) (r (le_refl n))
    (hr (le_refl n)).eq fun e e' => T.hom_eq e e'
  restrict_trans {n n' n''} h h' := hom_comp_eq_of_unique (restrictDomain_comp x h h')
    (T.topMap n'') (T.topMap n') (T.topMap n) (r h') (r h) (r (h.trans h'))
    (hr h').eq (hr h).eq (hr (h.trans h')).eq fun e e' => T.hom_eq e e'

variable
  (hstep : ∀ (c n : GlobalNode ρ) (h : c ≤ n) (a : Fin ρ.src.points.index.card),
    c.punctured = ∅ → a ∉ c.inputs → n.inputs = insert a c.inputs →
      n.punctured = {j | ModuleOperation.Reaches ρ a j} → T.Restricts h)

include hstep in
omit [IsAlgClosed k] in
/-- A map of bundles commutes with the identifications off all labels. -/
theorem CutBundles.exists_isCompatible {n n' : GlobalNode ρ} (h : n ≤ n') :
    ∃ r : MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n),
      IsCompatible (T.topMap n') (T.topMap n) r :=
  (CutBundles.restricts hstep h).exists_map

/-- The map of bundles of a restriction of nodes. -/
def CutBundles.restrictMap {n n' : GlobalNode ρ} (h : n ≤ n') :
    MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n) :=
  Classical.choose (T.exists_isCompatible hstep h)

omit [IsAlgClosed k] in
/-- It commutes with the identifications off all labels. -/
theorem CutBundles.topMap_restrictMap {n n' : GlobalNode ρ} (h : n ≤ n') :
    (T.topMap n').hom ≫ (T.restrictMap hstep h).hom = (T.topMap n).hom :=
  IsCompatible.eq (t := T.topMap n') (t'' := T.topMap n) (m := T.restrictMap hstep h)
    (Classical.choose_spec (T.exists_isCompatible hstep h))

/-- The chain of the bundles at the cuts. -/
def CutBundles.toChain : GlobalChain.{u, w} X (hopfGroup k H) :=
  T.chainWith (fun {_ _} h => T.restrictMap hstep h)
    (T.isChainRestriction_of_compatible _
      fun {_ _} h => Classical.choose_spec (T.exists_isCompatible hstep h))

end Steps

end LanglandsTheory.Segal

end
