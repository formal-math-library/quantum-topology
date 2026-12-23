import Canon.Lemmas.LanglandsSpectral.HK.Segal.MorphismsFromCuts
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport

/-!
# A chain on the curve from linked bundles at the cuts

Let bundles on the product of the curve with the test scheme be given at the cuts of an operation,
each with a map from one bundle off all labels.  The bundle at a cut is linked to a node when the
bundle of the cut of the node agrees with it off the punctured labels of the node, compatibly with
these maps.  Links compose and reverse, so when every step by one colour is linked all restrictions
of nodes are, and the bundles make a chain.

## Main definitions

* `LanglandsTheory.SegalSquare.CutData`: the bundles, with `CutData.Linked`.
* `LanglandsTheory.SegalSquare.CutData.chainOf`: the chain.

## Main results

* `LanglandsTheory.SegalSquare.CutData.linked_of_steps`
* `LanglandsTheory.SegalSquare.CutData.exists_isRestriction`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

section Maps

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y} {g : Y'' ⟶ Y'} {a : Z ⟶ Y''}
  {c : Z ⟶ Y'} {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {Q' : SchemeTorsor G Y''}
  {S : SchemeTorsor G Z}

/-- The map of bundles of a composite. -/
theorem compOver_hom (r : MapOver g Q' Q) (q : MapOver f Q P) {f' : Y'' ⟶ Y} (w : g ≫ f = f') :
    (r.compOver q w).hom = r.hom ≫ q.hom :=
  rfl

/-- Compatible maps compose to the composite map. -/
theorem exists_compOver {T : Over (Spec (CommRingCat.of k))} {a : T ⟶ Q'.tot} {b : T ⟶ Q.tot}
    {d : T ⟶ P.tot} {f' : Y'' ⟶ Y} (w : g ≫ f = f') (s : MapOver g Q' Q) (r : MapOver f Q P)
    (hs : a ≫ s.hom = b) (hr : b ≫ r.hom = d) :
    ∃ m : MapOver f' Q' P, m.hom = s.hom ≫ r.hom ∧ a ≫ m.hom = d :=
  ⟨s.compOver r w, rfl, by rw [compOver_hom, ← Category.assoc, hs, hr]⟩

/-- A map takes one map from a bundle to another. -/
def Sends {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ Q'.tot) (b : T ⟶ Q.tot)
    (s : Q'.tot ⟶ Q.tot) : Prop :=
  a ≫ s = b

/-- The identity is a map over a map equal to the identity. -/
theorem exists_idMap {T : Over (Spec (CommRingCat.of k))} (Q : SchemeTorsor G Y') {g : Y' ⟶ Y'}
    (w : g = 𝟙 Y') (a : T ⟶ Q.tot) : ∃ m : MapOver g Q Q, m.hom = 𝟙 _ ∧ a ≫ m.hom = a :=
  ⟨MapOver.idMap Q w, rfl, Category.comp_id a⟩

/-- A factor of a compatible map through another one is compatible. -/
theorem comp_lift_hom (q : MapOver f Q P) {f' : Y'' ⟶ Y} (r : MapOver f' Q' P)
    (w : g ≫ f = f') (t : MapOver a S Q') (s : MapOver c S Q) (w' : a ≫ g = c)
    (h : t.hom ≫ r.hom = s.hom ≫ q.hom) : t.hom ≫ (q.lift r g w).hom = s.hom := by
  refine (compOver_hom t (q.lift r g w) w').symm.trans
    (congrArg MapOver.hom (MapOver.hom_ext_of_comp q ?_))
  rw [compOver_hom, Category.assoc, MapOver.lift_hom_fst, h]

end Maps

section Nodes

variable {ρ : ModuleOperation.{w}}

/-- The inputs of two nodes are comparable, as the acting colours are totally ordered. -/
theorem inputs_subset_or (n n' : GlobalNode ρ) :
    n.inputs ⊆ n'.inputs ∨ n'.inputs ⊆ n.inputs := by
  by_contra h
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := (not_or.1 h).imp Set.not_subset.1 Set.not_subset.1
  rcases eq_or_ne a b with rfl | hne
  · exact hb' ha
  rcases ρ.hom.before_total a b (n.inputs_subset ha) (n'.inputs_subset hb) hne with hlt | hlt
  · exact ha' (n'.mem_of_before a b hlt hb)
  · exact hb' (n.mem_of_before b a hlt ha)

/-- The node with the inputs of one and given punctures. -/
@[reducible] def withPunctured (c : GlobalNode ρ) (J : Set (Fin ρ.tgt.size)) : GlobalNode ρ :=
  ⟨c.inputs, J, c.inputs_subset, c.mem_of_before⟩

/-- The cut of a node. -/
abbrev cutOf (n : GlobalNode ρ) : GlobalCut ρ :=
  ⟨cutUnder n, rfl⟩

/-- Nodes with equal inputs have one cut. -/
theorem cutOf_eq {n : GlobalNode ρ} {c : GlobalCut ρ} (h : n.inputs = c.1.inputs) : cutOf n = c :=
  Subtype.ext (GlobalNode.ext h c.2.symm)

end Nodes

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k} {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}

/-- The inclusion of the parts of the curve of nodes with more labels punctured. -/
def domainMono (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n n' : GlobalNode ρ}
    (h : n.punctured ⊆ n'.punctured) : n'.domain x ⟶ n.domain x :=
  GlobalNode.domainHom x n n' (𝟙 R) fun p hp => by
    obtain ⟨i, hi, rfl⟩ := (GlobalNode.mem_puncturedPoints x).1 hp
    exact (GlobalNode.mem_puncturedPoints x).2 ⟨i, h hi, by simp [testHom]⟩

/-- It lies over the product of the curve with the test scheme. -/
@[reassoc]
theorem domainMono_domainι (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n n' : GlobalNode ρ}
    (h : n.punctured ⊆ n'.punctured) : domainMono x h ≫ domainι x n = domainι x n' := by
  rw [domainMono, GlobalNode.domainHom_ι]
  simp [testHom]

/-- The part off all labels in that of a node. -/
def topIncl (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (n : GlobalNode ρ) :
    (wholeNode ρ).domain x ⟶ n.domain x :=
  GlobalNode.restrictDomain x (le_wholeNode n)

/-- It lies over the product of the curve with the test scheme. -/
theorem topIncl_domainι (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (n : GlobalNode ρ) :
    topIncl x n ≫ domainι x n = domainι x (wholeNode ρ) :=
  restrictDomain_domainι x _

/-- Off all labels the inclusions agree. -/
theorem topIncl_domainMono (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n n' : GlobalNode ρ}
    (h : n.punctured ⊆ n'.punctured) : topIncl x n' ≫ domainMono x h = topIncl x n := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, domainMono_domainι, topIncl_domainι, topIncl_domainι]

/-- Restriction commutes with the inclusions of the part off all labels. -/
theorem topIncl_restrictDomain (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n n' : GlobalNode ρ}
    (h : n ≤ n') : topIncl x n' ≫ GlobalNode.restrictDomain x h = topIncl x n := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, restrictDomain_domainι, topIncl_domainι, topIncl_domainι]

variable (X H x) in
/-- Bundles on the product at the cuts, with maps from one bundle off all labels. -/
structure CutData where
  /-- The bundle off all labels. -/
  top : SchemeTorsor (hopfGroup k H) ((wholeNode ρ).domain x)
  /-- The bundle at a cut. -/
  bundle (c : GlobalCut ρ) : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)
  /-- Its restriction off all labels. -/
  toBundle (c : GlobalCut ρ) : MapOver (domainι x (wholeNode ρ)) top (bundle c)

namespace CutData

variable (T : CutData X H x)

/-- The bundle at a node: that of its cut off the punctured labels. -/
def nodeTorsor (n : GlobalNode ρ) : SchemeTorsor (hopfGroup k H) (n.domain x) :=
  (T.bundle (cutOf n)).pullback (domainι x n)

/-- The bundle at a node as a restriction of that of its cut. -/
def fromNode (n : GlobalNode ρ) :
    MapOver (domainι x n) (T.nodeTorsor n) (T.bundle (cutOf n)) :=
  MapOver.ofPullback _ _

/-- The restriction of the bundle at a node off all labels. -/
def topMap (n : GlobalNode ρ) :
    MapOver (topIncl x n) T.top (T.nodeTorsor n) :=
  (T.fromNode n).lift (T.toBundle (cutOf n)) _ (topIncl_domainι x n)

/-- It is the restriction of the bundle of the cut. -/
@[reassoc]
theorem topMap_fromNode (n : GlobalNode ρ) :
    (T.topMap n).hom ≫ (T.fromNode n).hom = (T.toBundle (cutOf n)).hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- The bundle at a node agrees with that of a cut, compatibly off all labels. -/
def Linked (n : GlobalNode ρ) (c : GlobalCut ρ) : Prop :=
  ∃ r : MapOver (domainι x n) (T.nodeTorsor n) (T.bundle c),
    (T.topMap n).hom ≫ r.hom = (T.toBundle c).hom

/-- A node is linked to its cut. -/
theorem linked_cutOf (n : GlobalNode ρ) : T.Linked n (cutOf n) :=
  ⟨T.fromNode n, T.topMap_fromNode n⟩

/-- A linked cut gives the map from the bundle of a node with more punctures to that of its
node. -/
theorem exists_nodeMap {n n' : GlobalNode ρ} (h : n.punctured ⊆ n'.punctured)
    (e : T.Linked n' (cutOf n)) :
    ∃ s : MapOver (domainMono x h) (T.nodeTorsor n') (T.nodeTorsor n),
      (T.topMap n').hom ≫ s.hom = (T.topMap n).hom := by
  obtain ⟨r, hr⟩ := e
  exact ⟨(T.fromNode n).lift r _ (domainMono_domainι x h), comp_lift_hom (T.fromNode n) r _
    (T.topMap n') (T.topMap n) (topIncl_domainMono x h)
    (hr.trans (T.topMap_fromNode n).symm)⟩

variable {T}

/-- Links compose. -/
theorem Linked.comp {n n' : GlobalNode ρ} {c : GlobalCut ρ} (h : n.punctured ⊆ n'.punctured)
    (e' : T.Linked n' (cutOf n)) (e : T.Linked n c) : T.Linked n' c := by
  obtain ⟨s, hs⟩ := T.exists_nodeMap h e'
  obtain ⟨r, hr⟩ := e
  obtain ⟨m, -, hm⟩ := exists_compOver (domainMono_domainι x h) s r hs hr
  exact ⟨m, hm⟩

/-- A cut stays linked to a node with the same inputs and more punctures. -/
theorem Linked.mono {n n' : GlobalNode ρ} {c : GlobalCut ρ} (e : T.Linked n c)
    (hi : n'.inputs = n.inputs) (h : n.punctured ⊆ n'.punctured) : T.Linked n' c :=
  Linked.comp h ((cutOf_eq (c := cutOf n) hi) ▸ T.linked_cutOf n') e

/-- Links reverse. -/
theorem Linked.symm {n : GlobalNode ρ} {c : GlobalCut ρ} (e : T.Linked n c) :
    T.Linked (withPunctured c.1 n.punctured) (cutOf n) := by
  have hn : (withPunctured c.1 n.punctured).punctured ⊆ n.punctured := subset_rfl
  have hn' : n.punctured ⊆ (withPunctured c.1 n.punctured).punctured := subset_rfl
  have : IsIso (domainMono x hn) := ⟨domainMono x hn',
    graphsComplement.hom_ext (by simp [domainMono_domainι]),
    graphsComplement.hom_ext (by simp [domainMono_domainι])⟩
  obtain ⟨s, hs⟩ := T.exists_nodeMap hn ((cutOf_eq (n := withPunctured c.1 n.punctured) rfl) ▸ e)
  have hw : inv (domainMono x hn) ≫ domainι x n = domainι x (withPunctured c.1 n.punctured) := by
    rw [IsIso.inv_comp_eq, domainMono_domainι]
  refine ⟨s.inverse.compOver (T.fromNode n) hw, ?_⟩
  show _ ≫ _ ≫ _ = _
  have : IsIso s.hom := s.isIso_hom
  rw [← hs, Category.assoc, ← T.topMap_fromNode n,
    IsIso.eq_inv_of_inv_hom_id s.inverse_hom_comp, IsIso.hom_inv_id_assoc]

variable (T) (hstep : ∀ (c n : GlobalNode ρ) (a : Fin ρ.src.points.index.card) (hc : c.punctured = ∅),
  a ∉ c.inputs → n.inputs = insert a c.inputs →
    n.punctured = {j | ModuleOperation.Reaches ρ a j} → T.Linked n ⟨c, hc⟩)
include hstep

/-- A cut with fewer colours is linked to a node that restricts from it. -/
theorem linked_of_subset (N : ℕ) : ∀ (n : GlobalNode ρ) (c : GlobalCut ρ),
    c.1.inputs ⊆ n.inputs → (n.inputs \ c.1.inputs).ncard ≤ N →
    (∀ a ∈ n.inputs, a ∉ c.1.inputs → ∀ j, ModuleOperation.Reaches ρ a j → j ∈ n.punctured) →
      T.Linked n c := by
  induction N with
  | zero =>
    intro n c hs hN _
    have hi := hs.antisymm
      (Set.sdiff_eq_empty.1 ((Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hN)))
    exact cutOf_eq hi.symm ▸ T.linked_cutOf n
  | succ N ih =>
    intro n c hs hN hp
    rcases (n.inputs \ c.1.inputs).eq_empty_or_nonempty with he | hne
    · exact cutOf_eq (hs.antisymm (Set.sdiff_eq_empty.1 he)).symm ▸ T.linked_cutOf n
    have : IsStrictOrder (Fin ρ.src.points.index.card) fun a b => ρ.hom.before b a :=
      { irrefl := fun a => ρ.hom.before_irrefl a
        trans := fun a b c hab hbc => ρ.hom.before_trans c b a hbc hab }
    obtain ⟨a, ha, hmax⟩ := (Finite.wellFounded_of_trans_of_irrefl
      fun a b => ρ.hom.before b a).has_min _ hne
    let n₁ : GlobalNode ρ :=
      { inputs := n.inputs \ {a}
        punctured := n.punctured
        inputs_subset := fun b hb => n.inputs_subset hb.1
        mem_of_before := fun b d hbd hd => ⟨n.mem_of_before b d hbd hd.1, fun hb => by
          obtain rfl : b = a := hb
          exact hmax d ⟨hd.1, fun hdc => ha.2 (c.1.mem_of_before b d hbd hdc)⟩ hbd⟩ }
    have hsub : c.1.inputs ⊆ n₁.inputs := fun b hb =>
      ⟨hs hb, fun hb' => ha.2 ((Set.mem_singleton_iff.1 hb') ▸ hb)⟩
    have hN' : (n₁.inputs \ c.1.inputs).ncard ≤ N := by
      rw [show n₁.inputs \ c.1.inputs = (n.inputs \ c.1.inputs) \ {a} from sdiff_right_comm _ _ _]
      exact Nat.le_of_lt_succ
        (lt_of_lt_of_le (Set.ncard_sdiff_singleton_lt_of_mem ha (Set.toFinite _)) hN)
    have h₁ : T.Linked n₁ c := ih n₁ c hsub hN' fun b hb => hp b hb.1
    refine Linked.comp (n := n₁) subset_rfl ?_ h₁
    refine Linked.mono (n := withPunctured n {j | ModuleOperation.Reaches ρ a j}) ?_ rfl
      fun j hj => hp a ha.1 ha.2 j hj
    exact hstep _ _ a rfl (fun h => h.2 rfl)
      (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem ha.1)).symm rfl

/-- **Every restriction of nodes is linked.** -/
theorem linked_of_steps {n n' : GlobalNode ρ} (h : n ≤ n') : T.Linked n' (cutOf n) := by
  rcases inputs_subset_or n n' with hs | hs
  · exact T.linked_of_subset hstep _ n' (cutOf n) hs le_rfl fun a ha ha' =>
      h.2 a fun e => ha' (e.2 ha)
  · have h' : T.Linked (withPunctured n n'.punctured) (cutOf n') :=
      T.linked_of_subset hstep _ _ (cutOf n') hs le_rfl fun a ha ha' =>
        h.2 a fun e => ha' (e.1 ha)
    have := h'.symm
    rw [show cutOf (withPunctured n n'.punctured) = cutOf n from cutOf_eq rfl] at this
    exact this

/-- Linked nodes give a map of their bundles under those off all labels. -/
theorem exists_restrictMap {n n' : GlobalNode ρ} (h : n ≤ n') :
    ∃ s : MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n),
      (T.topMap n').hom ≫ s.hom = (T.topMap n).hom := by
  obtain ⟨r, hr⟩ := T.linked_of_steps hstep h
  exact ⟨(T.fromNode n).lift r _ (restrictDomain_domainι x h), comp_lift_hom (T.fromNode n) r _
    (T.topMap n') (T.topMap n) (topIncl_restrictDomain x h)
    (hr.trans (T.topMap_fromNode n).symm)⟩

end CutData

section Chain

/- Properness is assumed by itself, so that the chain has it as a variable. -/
set_option linter.overlappingInstances false

variable [IsProper X.hom]

/-- Restrictions between the bundles at nodes under the maps from the bundle off all labels. -/
structure IsRestriction (T : CutData X H x)
    (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n)) : Prop where
  restrict_refl (n : GlobalNode ρ) : (r (le_refl n)).hom = 𝟙 _
  restrict_trans {n n' n'' : GlobalNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    (r h').hom ≫ (r h).hom = (r (h.trans h')).hom
  topMap_restrict {n n' : GlobalNode ρ} (h : n ≤ n') :
    (T.topMap n').hom ≫ (r h).hom = (T.topMap n).hom

/-- **The chain of bundles at nodes with restrictions.** -/
def CutData.chainOf (T : CutData X H x)
    (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n))
    (hr : IsRestriction T @r) : GlobalChain.{u, w} X (hopfGroup k H) where
  operation := ρ
  algebra := R
  points := x
  torsor := T.nodeTorsor
  restrict := @r
  restrict_refl := hr.restrict_refl
  restrict_trans := hr.restrict_trans

/-- Its restrictions are the given ones. -/
theorem CutData.chainOf_restrict (T : CutData X H x)
    (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n))
    (hr : IsRestriction T @r) {n n' : GlobalNode ρ} (h : n ≤ n') :
    ((T.chainOf @r hr).restrict h).hom = (r h).hom :=
  rfl

end Chain

namespace CutData

variable [IsAlgClosed k]

/-- Maps from the bundle at a node are determined off all labels. -/
theorem mapOver_ext_topMap (T : CutData X H x) {n : GlobalNode ρ}
    {Y₀ : Over (Spec (CommRingCat.of k))} {f : n.domain x ⟶ Y₀}
    {P : SchemeTorsor (hopfGroup k H) Y₀} {m m' : MapOver f (T.nodeTorsor n) P}
    (e : (T.topMap n).hom ≫ m.hom = (T.topMap n).hom ≫ m'.hom) : m = m' :=
  mapOver_eq_of_restrictDomain x (le_wholeNode n) (T.topMap n) e

/-- Maps compatible off all labels are restrictions. -/
theorem isRestriction_of_topMap (T : CutData X H x)
    (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n))
    (hr : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      (T.topMap n').hom ≫ (r h).hom = (T.topMap n).hom) : IsRestriction T @r where
  restrict_refl n := by
    obtain ⟨m, hm, hm'⟩ := exists_idMap (T.nodeTorsor n)
      (g := GlobalNode.restrictDomain x (le_refl n))
      (graphsComplement.hom_ext ((restrictDomain_domainι x _).trans (Category.id_comp _).symm))
      (T.topMap n).hom
    exact (congrArg MapOver.hom (T.mapOver_ext_topMap (m := r (le_refl n)) (m' := m)
      ((hr (le_refl n)).trans hm'.symm))).trans hm
  restrict_trans {n n' n''} h h' := by
    have w : GlobalNode.restrictDomain x h' ≫ GlobalNode.restrictDomain x h =
        GlobalNode.restrictDomain x (h.trans h') := by
      refine graphsComplement.hom_ext ?_
      rw [Category.assoc, restrictDomain_domainι, restrictDomain_domainι, restrictDomain_domainι]
    obtain ⟨m, hm, hm'⟩ := exists_compOver w (r h') (r h) (hr h') (hr h)
    exact ((congrArg MapOver.hom (T.mapOver_ext_topMap (m := r (h.trans h')) (m' := m)
      ((hr (h.trans h')).trans hm'.symm))).trans hm).symm
  topMap_restrict := hr

/-- **Linked bundles have restrictions.** -/
theorem exists_isRestriction (T : CutData X H x)
    (hstep : ∀ (c n : GlobalNode ρ) (a : Fin ρ.src.points.index.card) (hc : c.punctured = ∅),
      a ∉ c.inputs → n.inputs = insert a c.inputs →
        n.punctured = {j | ModuleOperation.Reaches ρ a j} → T.Linked n ⟨c, hc⟩) :
    ∃ r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n),
        IsRestriction T @r := by
  have e : ∀ (n n' : GlobalNode ρ) (h : n ≤ n'),
      ∃ s : MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n),
        Sends (T.topMap n').hom (T.topMap n).hom s.hom :=
    fun _ _ h => T.exists_restrictMap hstep h
  choose r hr using e
  exact ⟨@r, T.isRestriction_of_topMap @r @hr⟩

end CutData

end LanglandsTheory.SegalSquare

end
