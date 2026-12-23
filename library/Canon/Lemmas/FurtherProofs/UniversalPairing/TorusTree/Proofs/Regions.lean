/-
The regions of a closed manifold cut along the tori of a part.
-/
import Canon.Bridge.Proofs.JSJ.TreeAction
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.EdgeClasses
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.EdgeFlats
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SolidKinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.Subtrees
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.KleinNormal
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.SideMap

/-!
# Regions

A closed manifold is cut along the tori of a part and further tori, and the group acts on the tree
of these tori.  The tori of the part alone cut it into regions.  We show that the pieces in the
interior of the part are the vertices of the tree in their regions.

## Main results

* `UniversalPairing.IsSideMap.region_injective`: different vertices have different regions.
* `UniversalPairing.IsSideMap.exists_isSeifertVertex`: Seifert pieces in the interior of the part.
* `UniversalPairing.IsSideMap.stabilizer_eq_of_isSolidPiece`: hyperbolic pieces in the interior.
-/

open Function SimpleGraph MulAction Canon.TreeSplitting LowDimensionalTopology.Splitting
open Manifold3.JSJBridge (mem_half_or)

namespace UniversalPairing

section Half

variable {V : Type*} {T : SimpleGraph V}

/-- The near end of an edge is between the points on its two sides. -/
theorem between_of_mem_half (hT : T.IsTree) {p q y z : V} (hpq : T.Adj p q) (hy : y ∈ half T p q)
    (hz : z ∈ half T q p) : Between T y z p := by
  obtain ⟨W, hW⟩ := hT.connected.exists_walk_length_eq_dist y z
  have hp : p ∈ W.support := by
    by_contra h
    refine notMem_half_symm hT hpq hy (walk_mem_half W.reverse ?_ hz)
    rwa [Walk.support_reverse, List.mem_reverse]
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hp
  exact (dist_getVert hT W hW hi).2

/-- What fixes a point on each side of an edge fixes the edge. -/
theorem smul_eq_of_mem_half {G : Type*} [Group G] [MulAction G V] (hT : T.IsTree)
    (hadj : PreservesAdj G T) {p q y z : V} (hpq : T.Adj p q) (hy : y ∈ half T p q)
    (hz : z ∈ half T q p) {g : G} (hgy : g • y = y) (hgz : g • z = z) :
    g • p = p ∧ g • q = q :=
  ⟨smul_eq_of_between hT hadj hgy hgz (between_of_mem_half hT hpq hy hz),
    smul_eq_of_between hT hadj hgz hgy (between_of_mem_half hT hpq.symm hz hy)⟩

/-- A point different from a vertex is beyond one of the edges at the vertex. -/
theorem exists_mem_half (hT : T.IsTree) {p x : V} (hx : x ≠ p) :
    ∃ q, T.Adj p q ∧ x ∈ half T q p := by
  obtain ⟨W, hW⟩ := (hT.connected p x).exists_isPath
  cases W with
  | nil => exact absurd rfl hx
  | cons h W =>
    rw [Walk.cons_isPath_iff] at hW
    exact ⟨_, h, walk_mem_half W hW.2 (self_mem_half _ _)⟩

end Half

section Kinds

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v w w' : V} {g k : X}

/-- The squares of elements of the group of a Klein vertex commute. -/
theorem IsKleinVertex.commute_mul_self (hT : IsTorusTree X T) (hv : IsKleinVertex X T v)
    (hg : g • v = v) (hk : k • v = v) : Commute (g * g) (k * k) := by
  obtain ⟨z, b, -, hb, hzb, hall, -⟩ := hv
  have key : ∀ {a : X}, a • v = v → a • a • b = b := fun {a} ha => by
    have h1 : ∀ {u}, T.Adj v u → T.Adj v (a • u) := fun h => by
      have := hT.smul_adj a h
      rwa [ha] at this
    rcases hall _ (h1 hb) with h | h
    · rw [h, h]
    · rcases hall _ (h1 (h1 hb)) with h' | h'
      · exact h'
      · have h2 : a • b = b := smul_left_cancel a (h'.trans h.symm)
        rw [h2, h2]
  exact hT.isCommutativeTree.commute hb _ _ (by rw [mul_smul, hg, hg]) (by rw [mul_smul, key hg])
    (by rw [mul_smul, hk, hk]) (by rw [mul_smul, key hk])

/-- A vertex with two edges that have a common element is a Klein vertex, or it is a Seifert vertex
and the element is in the class of the fibre. -/
theorem exists_isSeifertVertex_of_smul_eq
    (hV : IsLatticeVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
    (hv : ¬ IsKleinVertex X T v) (hw : T.Adj v w) (hw' : T.Adj v w') (hne : w ≠ w') (hg : g ≠ 1)
    (hgv : g • v = v) (hgw : g • w = w) (hgw' : g • w' = w') :
    ∃ t, IsSeifertVertex T v t ∧ PowerClass.mk g = .mk t := by
  rcases hV with h | ⟨t, h⟩ | h
  · exact (hne (h.eq_of_smul_eq hw hw' hg hgv hgw hgw')).elim
  · exact ⟨t, h, h.mk_eq_mk hw hw' hne hg hgv hgw hgw'⟩
  · exact (hv h).elim

end Kinds

namespace IsSideMap

variable {G Γ V U Q : Type*} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U] [MulAction Γ Q]
  {f : G →* Γ} {T : SimpleGraph V} {R : SimpleGraph U} {u : V → V → U} {r : V → Q} {κ : U → Q}
  (h : IsSideMap f T R u r κ)
include h

theorem ne_region {a b : V} (hab : T.Adj a b) : κ (u a b) ≠ κ (u b a) := by
  rw [h.region_side hab, h.region_side hab.symm]
  exact h.region_ne hab

section Tree

variable (hR : R.IsTree)
include hR

/-- An edge between different regions does not separate the points of a region. -/
theorem mem_half_of_region_eq {p q x y : U} (hpq : R.Adj p q) (hne : κ p ≠ κ q) (hxy : κ x = κ y)
    (hx : x ∈ half R p q) : y ∈ half R p q := by
  refine (mem_half_or hR y).resolve_right fun hy => hne ?_
  rw [h.region_eq_of_between hxy (between_of_mem_half hR hpq hx hy),
    ← h.region_eq_of_between hxy (between_of_mem_half hR hpq.symm hy hx).symm]

/-- The region of a vertex is on its side of each edge at the vertex. -/
theorem mem_half {a b : V} (hab : T.Adj a b) {x : U} (hx : κ x = r a) :
    x ∈ half R (u a b) (u b a) :=
  h.mem_half_of_region_eq hR (h.adj hab) (h.ne_region hab) ((h.region_side hab).trans hx.symm)
    (self_mem_half _ _)

/-- The sides of an edge in the tree of the part are on the two sides of it in the other tree. -/
theorem mem_half_of_mem_half {a b c : V} (hab : T.Adj a b) (hc : c ∈ half T b a) {x : U}
    (hx : κ x = r c) : x ∈ half R (u b a) (u a b) := by
  have hc' : Relation.ReflTransGen (T.deleteEdges {s(b, a)}).Adj b c :=
    (SimpleGraph.reachable_iff_reflTransGen _ _).1 hc
  clear hc
  induction hc' generalizing x with
  | refl => exact h.mem_half hR hab.symm hx
  | @tail c d _ hcd ih =>
    obtain ⟨hcd, hne⟩ := deleteEdges_adj.1 hcd
    refine h.mem_half_of_region_eq hR (h.adj hab.symm) (h.ne_region hab.symm)
      ((h.region_side hcd.symm).trans hx.symm)
      (half_step (ih (h.region_side hcd)) (h.adj hcd) fun e => hne ?_)
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h.eq_of_side_eq hcd hab.symm h1 h2, h.eq_of_side_eq hcd.symm hab h2 h1]
      rfl
    · rw [h.eq_of_side_eq hcd hab h1 h2, h.eq_of_side_eq hcd.symm hab.symm h2 h1, Sym2.eq_swap]
      rfl

/-- **Different vertices have different regions.** -/
theorem region_injective (hT : T.IsTree) : Injective r := fun a c hac => by
  by_contra hne
  obtain ⟨b, hab, hc⟩ := exists_mem_half hT (Ne.symm hne)
  exact notMem_half_symm hR (h.adj hab) (self_mem_half _ _)
    (h.mem_half_of_mem_half hR hab hc ((h.region_side hab).trans hac))

omit hR in
/-- The regions are equivariant. -/
theorem region_smul (hadj : PreservesAdj G T) {a b : V} (hab : T.Adj a b) (x : G) :
    r (x • a) = f x • r a := by
  rw [← h.region_side (hadj x hab), h.smul_side x hab, h.smul_region, h.region_side hab]

/-- What keeps the region of a vertex fixes the vertex. -/
theorem smul_eq_of_region (hT : T.IsTree) (hadj : PreservesAdj G T) {a b : V} (hab : T.Adj a b)
    {x : G} (hx : f x • r a = r a) : x • a = a :=
  h.region_injective hR hT ((h.region_smul hadj hab x).trans hx)

omit hR in
/-- The region of a vertex is a subtree. -/
theorem isSubtree {a b : V} (hab : T.Adj a b) : IsSubtree R {x | κ x = r a} where
  nonempty := ⟨_, h.region_side hab⟩
  mem_of_between _ _ _ hx hy hz := (h.region_eq_of_between (Eq.trans hx (Eq.symm hy)) hz).trans hx

variable (hadj : PreservesAdj Γ R)
include hadj

/-- What keeps the region of a vertex and fixes a point beyond an edge at the vertex fixes the
edge. -/
theorem smul_side_eq {a b : V} (hab : T.Adj a b) {y : U} (hy : y ∈ half R (u b a) (u a b)) {g : Γ}
    (hgy : g • y = y) (hg : g • r a = r a) : g • u a b = u a b ∧ g • u b a = u b a := by
  obtain ⟨z, hz, hgz⟩ := (h.isSubtree hab).exists_smul_eq hR hadj (G := Γ) y
  exact smul_eq_of_mem_half hR hadj (h.adj hab) (h.mem_half hR hab hz) hy
    (hgz g hgy fun s hs => by rw [Set.mem_ofPred_eq, h.smul_region, hs, hg]) hgy

/-- **A second edge.**  An element of the group of an edge fixes an edge at another vertex of the
region.  Then it fixes another edge at the end of the first one. -/
theorem exists_adj_smul_eq {a b : V} (hab : T.Adj a b) {l : Γ} (hl : l • u a b = u a b) {y z : U}
    (hyz : R.Adj y z) (hy : κ y = r a) (hly : l • y = y) (hlz : l • z = z)
    (hne : y = u a b → z ≠ u b a) : ∃ w, R.Adj (u a b) w ∧ w ≠ u b a ∧ l • w = w := by
  by_cases hya : y = u a b
  · exact ⟨z, hya ▸ hyz, hne hya, hlz⟩
  obtain ⟨w, hw, hyw⟩ := exists_mem_half hR hya
  refine ⟨w, hw, ?_, (smul_eq_of_mem_half hR hadj hw (self_mem_half _ _) hyw hl hly).2⟩
  rintro rfl
  exact notMem_half_symm hR hw (h.mem_half hR hab hy) hyw

omit hadj in
/-- A region is one vertex if all edges at an end of one of its edges leave it. -/
theorem eq_side_of_region_eq {a b : V} (hab : T.Adj a b)
    (hall : ∀ w, R.Adj (u a b) w → κ w ≠ r a) {x : U} (hx : κ x = r a) : x = u a b := by
  by_contra hne
  obtain ⟨w, hw, hxw⟩ := exists_mem_half hR hne
  refine notMem_half_symm hR hw (h.mem_half_of_region_eq hR hw ?_
    ((h.region_side hab).trans hx.symm) (self_mem_half _ _)) hxw
  rw [h.region_side hab]
  exact (hall w hw).symm

omit hadj in
/-- **Klein vertices** are regions. -/
theorem eq_side_of_isKleinVertex {a b : V} (hab : T.Adj a b) (hK : IsKleinVertex Γ R (u a b))
    {x : U} (hx : κ x = r a) : x = u a b := by
  obtain ⟨k, c, hk, hc, -, hall, -⟩ := hK
  have hkr : k • r a = r a := by rw [← h.region_side hab, ← h.smul_region, hk]
  have key : κ c ≠ r a := fun e => by
    refine h.region_ne hab.symm ?_
    rw [← h.region_side hab.symm]
    rcases hall _ (h.adj hab) with e' | e'
    · rw [e', e]
    · rw [e', h.smul_region, e, hkr]
  refine h.eq_side_of_region_eq hR hab (fun w hw e => key ?_) hx
  rcases hall w hw with rfl | rfl
  · exact e
  · exact smul_left_cancel k (by rw [← h.smul_region, e, hkr])

end Tree

section Kinds

variable (hR : IsTorusTree Γ R)
include hR

/-- The squares of elements that keep the region of a Klein vertex commute. -/
theorem commute_mul_self {a b : V} (hab : T.Adj a b) (hK : IsKleinVertex Γ R (u a b)) {g k : Γ}
    (hg : g • r a = r a) (hk : k • r a = r a) : Commute (g * g) (k * k) := by
  have key {g : Γ} (hg : g • r a = r a) : g • u a b = u a b :=
    h.eq_side_of_isKleinVertex hR.isTree hab hK (by rw [h.smul_region, h.region_side hab, hg])
  exact hK.commute_mul_self hR (key hg) (key hk)

/-- **Seifert pieces in the interior of the part.** -/
theorem exists_isSeifertVertex (hf : Injective f) (hT : IsTorusTree G T)
    (hV : ∀ v, IsLatticeVertex Γ R v ∨ (∃ t : Γ, IsSeifertVertex R v t) ∨ IsKleinVertex Γ R v)
    {a b : V} {t : G} (ha : IsSeifertVertex T a t) (hab : T.Adj a b) :
    ∃ s, IsSeifertVertex R (u a b) s ∧ PowerClass.mk (f t) = .mk s := by
  have hadj : PreservesAdj G T := fun g _ _ => hT.smul_adj g
  obtain ⟨x, hx, hxb⟩ : ∃ x : G, x • a = a ∧ x • b ≠ b := by
    by_contra! hall
    obtain ⟨g, k, hg, hk, hgk⟩ := ha.exists_not_commute
    exact hgk (hT.isCommutativeTree.commute hab g k hg (hall g hg) hk (hall k hk))
  have hac : T.Adj a (x • b) := by simpa only [hx] using hadj x hab
  have key {c : V} (hc : T.Adj a c) : f t • u a c = u a c ∧ f t • u c a = u c a :=
    (h.stabilizer_eq hc).ge ⟨t, ⟨ha.smul_eq, ha.smul_eq_of_adj hc⟩, rfl⟩
  obtain ⟨w, hw, hne, htw⟩ := h.exists_adj_smul_eq hR.isTree (fun g _ _ => hR.smul_adj g) hab
    (key hab).1 (h.adj hac) (h.region_side hac) (key hac).1 (key hac).2
    fun e e' => hxb (h.eq_of_side_eq hac.symm hab.symm e' e)
  refine exists_isSeifertVertex_of_smul_eq (hV _) (fun hK => ?_) hw (h.adj hab) hne
    ((map_ne_one_iff f hf).2 ha.ne_one) (key hab).1 htw (key hab).2
  obtain ⟨c, -⟩ := ha.exists_fibreClass
  obtain ⟨g, -, k, -, hgk⟩ := c.2.isLarge.exists_not_commute
  have hreg {g : stabilizer G a} : f g • r a = r a := by
    rw [← h.region_smul hadj hab, show (g : G) • a = a from g.2]
  refine hgk (Subtype.ext (hf ?_))
  have := h.commute_mul_self hR hab hK (hreg (g := g)) (hreg (g := k))
  simpa only [Subgroup.coe_mul, map_mul] using this.eq

end Kinds

end IsSideMap

/-- **Hyperbolic pieces in the interior of the part.** -/
theorem IsSideMap.stabilizer_eq_of_isSolidPiece {G V Q : Type*} {Γ U : Type} [Group G] [Group Γ]
    [MulAction G V] [MulAction Γ U] [MulAction Γ Q] {f : G →* Γ} {T : SimpleGraph V}
    {R : SimpleGraph U} {u : V → V → U} {r : V → Q} {κ : U → Q} (h : IsSideMap f T R u r κ)
    (hT : IsTorusTree G T) (hR : IsTorusTree Γ R)
    (hV : ∀ v, IsLatticeVertex Γ R v ∨ (∃ t : Γ, IsSeifertVertex R v t) ∨ IsKleinVertex Γ R v)
    {a b : V} (hab : T.Adj a b) (ha : IsSolidPiece ((stabilizer G a).map f)) :
    IsLatticeVertex Γ R (u a b) ∧ stabilizer Γ (u a b) = (stabilizer G a).map f := by
  have hadj : PreservesAdj Γ R := fun g _ _ => hR.smul_adj g
  obtain ⟨w, hw, hwK⟩ := (hR.isSolidPiece_iff hV).1 ha
  suffices hwu : w = u a b from hwu ▸ ⟨hw, hwK⟩
  obtain ⟨z, hz, hKz⟩ := (h.isSubtree hab).exists_smul_eq hR.isTree hadj w
  have hreg {g : Γ} (hg : g • w = w) : g • r a = r a := by
    obtain ⟨x, hx, rfl⟩ := hwK.le hg
    rw [← h.region_smul (fun g _ _ => hT.smul_adj g) hab, show x • a = a from hx]
  have hKz' {g : Γ} (hg : g • w = w) : g • z = z :=
    hKz g hg fun s hs => by rw [Set.mem_ofPred_eq, h.smul_region, hs, hreg hg]
  obtain rfl : w = z := by
    by_contra hne
    obtain ⟨g, k, hgk⟩ := hw.isUnsplit.exists_not_commute
    exact hgk (Subtype.ext (commute_of_fix_two hR.isTree hadj hR.isCommutativeTree.commute hne
      g.2 (hKz' g.2) k.2 (hKz' k.2)))
  by_contra hne
  obtain ⟨c, hc, hwc⟩ := exists_mem_half hR.isTree hne
  have hcb : c ≠ u b a := by
    rintro rfl
    exact notMem_half_symm hR.isTree hc (h.mem_half hR.isTree hab hz) hwc
  refine hcb (hR.eq_of_forall_smul_eq hV (h.adj hab)
    (fun hK => hne (h.eq_side_of_isKleinVertex hR.isTree hab hK hz)) hc (h.adj hab)
    fun g hga hgb => ⟨hga, (smul_eq_of_mem_half hR.isTree hadj hc (self_mem_half _ _) hwc hga
      ?_).2, hgb⟩)
  obtain ⟨x, hx, rfl⟩ := (h.stabilizer_eq hab).le ⟨hga, hgb⟩
  exact hwK.ge ⟨x, hx.1, rfl⟩

end UniversalPairing
