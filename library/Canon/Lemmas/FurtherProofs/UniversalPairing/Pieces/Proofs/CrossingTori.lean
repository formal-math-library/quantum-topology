/-
The bare tori that cross a surface, on the tree of the surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Flats
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.Horizontal

/-!
# Tori that cross a surface

A group acts on a tree.  The vertices whose stabilisers are met by a commutative subgroup form a
subtree, which is not empty for a flat.  Let the group be that of a closed three-manifold and the
tree that of a surface.  A bare torus that crosses the surface acts on a line by translations, and
the elements that fix the line are the intersection of the stabilisers of two edges at any vertex of
the line.  This intersection is commutative and meets the stabiliser of no third edge.  Conversely,
every intersection of this kind comes from one bare torus.  So the bare tori that cross the surface
are known at a vertex from the stabilisers of the edges there.

## Main definitions

* `UniversalPairing.thinOverlaps`: the commutative intersections of the stabilisers of two edges
  which meet no third one.
* `UniversalPairing.IsSeamTree`: the actions considered here.

## Main results

* `UniversalPairing.inf_stabilizer_ne_bot_of_between`,
  `UniversalPairing.IsFlat.exists_inf_stabilizer_ne_bot`: the subtree of a flat.
* `UniversalPairing.IsSeamTree.bijOn_inf_stabilizer`: the bare tori that cross the surface.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- A vertex between two others is between one of them and any third vertex. -/
theorem between_or_between (hT : T.IsTree) {p q y : V} (h : Between T p q y) (r : V) :
    Between T p r y ∨ Between T r q y := by
  obtain ⟨W, hW⟩ := hT.connected.exists_walk_length_eq_dist p r
  obtain ⟨W', hW'⟩ := hT.connected.exists_walk_length_eq_dist r q
  have hy := h.mem_support hT (W.append W')
  rw [Walk.mem_support_append_iff] at hy
  rcases hy with hy | hy
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hy
    exact .inl (dist_getVert hT W hW hi).2
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hy
    exact .inr (dist_getVert hT W' hW' hi).2

/-- **What lies between fixed vertices of two commuting elements** is fixed by one of them. -/
theorem smul_eq_or_smul_eq (hT : T.IsTree) (hadj : PreservesAdj G T) {g k : G} (h : Commute g k)
    {v w x : V} (hv : g • v = v) (hw : k • w = w) (hx : Between T v w x) :
    g • x = x ∨ k • x = x := by
  refine (between_or_between hT hx (g • w)).imp (fun hx' => ?_) fun hx' =>
    smul_eq_of_between hT hadj (by rw [smul_smul, ← h.eq, mul_smul, hw]) hw hx'
  have h1 := hx.smul hT hadj g
  rw [hv] at h1
  refine h1.eq_of_dist_eq hT hx' ?_
  conv_lhs => rw [← hv]
  exact Canon.TreePotential.dist_smul hT hadj g v x

/-- What commutes with a member of a horizontal class is a translation of its line. -/
theorem PowerClass.IsHorizontal.exists_translation (hT : T.IsTree) (hadj : PreservesAdj G T) {h : G}
    (hh : (PowerClass.mk h).IsHorizontal V) : ∃ γ, IsLine T γ ∧
      (∀ v, (PowerClass.mk h).LivesAt T v ↔ v ∈ Set.range γ) ∧
        ∀ z, Commute z h → ∃ s : ℤ, ∀ i, z • γ i = γ (i + s) := by
  obtain ⟨γ, hγ, hv, hm⟩ := PowerClass.exists_isLine hT hadj hh
  obtain ⟨l, hl0, hl⟩ := hm h rfl
  refine ⟨γ, hγ, hv, fun z hz => ?_⟩
  have hz' : z • PowerClass.mk h = PowerClass.mk h := by
    rw [PowerClass.smul_mk, hz.eq, mul_inv_cancel_right]
  obtain ⟨ε, s, hε, hs⟩ := hγ.exists_smul_eq hT hadj (g := z) fun i => (hv _).1 (by
    rw [← hz']
    exact ((hv (γ i)).2 ⟨i, rfl⟩).smul hT hadj z)
  have e : z • h • γ 0 = h • z • γ 0 := by rw [smul_smul, hz.eq, mul_smul]
  rw [hl, hs, hs, hl] at e
  have := hγ.injective e
  rcases hε with rfl | rfl
  · exact ⟨s, fun i => by rw [hs, one_mul]⟩
  · omega

/-- An element that fixes a vertex is in no cyclic group with a member of a horizontal class. -/
theorem PowerClass.IsHorizontal.not_mem_zpowers {h l : G} {v : V}
    (hh : (PowerClass.mk h).IsHorizontal V) (hl : l ≠ 1) (hlv : l • v = v) (z : G) :
    ¬ (l ∈ Subgroup.zpowers z ∧ h ∈ Subgroup.zpowers z) := by
  rintro ⟨⟨i, rfl⟩, j, rfl⟩
  have hi : i ≠ 0 := fun hi => hl (by rw [hi]; exact zpow_zero z)
  refine hh v (PowerClass.meets_mk.2 ⟨i, hi, ?_⟩)
  change (z ^ j) ^ i ∈ _
  rw [← zpow_mul, mul_comm, zpow_mul]
  exact zpow_mem (mem_stabilizer_iff.2 hlv) j

/-- A flat is commutative. -/
theorem IsFlat.commute {P : Subgroup G} (hP : IsFlat P) {x y : G} (hx : x ∈ P) (hy : y ∈ P) :
    Commute x y := by
  rw [← hP.centralizer_eq] at hx
  exact (Subgroup.mem_centralizer_iff.1 hx y hy).symm

/-- Commuting elements belong to a flat, unless they belong to a cyclic subgroup. -/
theorem exists_isFlat {s : Set G} (hs : ∀ x ∈ s, ∀ y ∈ s, Commute x y)
    (hc : ∀ z : G, ¬ s ⊆ Subgroup.zpowers z) : ∃ P : Subgroup G, IsFlat P ∧ s ⊆ P := by
  obtain ⟨m, hsm, hm, hmax⟩ := zorn_subset_nonempty {s : Set G | ∀ x ∈ s, ∀ y ∈ s, Commute x y}
    (fun C hC hchain _ => ⟨⋃₀ C, fun x ⟨a, ha, hx⟩ y ⟨b, hb, hy⟩ => by
      rcases hchain.total ha hb with h | h
      · exact hC hb x (h hx) y hy
      · exact hC ha x hx y (h hy), fun a ha => Set.subset_sUnion_of_mem ha⟩) s hs
  have e : (Subgroup.centralizer m : Set G) = m := by
    refine subset_antisymm (fun x hx => ?_) fun x hx =>
      Subgroup.mem_centralizer_iff.2 fun y hy => hm y hy x hx
    refine @hmax (insert x m) ?_ (Set.subset_insert x m) x (Set.mem_insert x m)
    have hx' := Subgroup.mem_centralizer_iff.1 hx
    rintro y (rfl | hy) z (rfl | hz)
    · exact .refl _
    · exact (hx' z hz).symm
    · exact hx' y hy
    · exact hm y hy z hz
  refine ⟨Subgroup.centralizer m, ⟨by rw [e], fun h => ?_⟩, hsm.trans e.ge⟩
  obtain ⟨⟨z, hz⟩, h⟩ := h
  refine hc z fun x hx => ?_
  obtain ⟨n, hn⟩ := h ⟨x, e.ge (hsm hx)⟩
  exact ⟨n, congrArg Subtype.val hn⟩

/-- **The vertices whose stabilisers are met by a commutative subgroup** form a subtree. -/
theorem inf_stabilizer_ne_bot_of_between (hT : T.IsTree) (hadj : PreservesAdj G T) {P : Subgroup G}
    (hP : ∀ x ∈ P, ∀ y ∈ P, Commute x y) {v w x : V} (hv : P ⊓ stabilizer G v ≠ ⊥)
    (hw : P ⊓ stabilizer G w ≠ ⊥) (hx : Between T v w x) : P ⊓ stabilizer G x ≠ ⊥ := by
  obtain ⟨⟨g, hgP, hgv⟩, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hv
  obtain ⟨⟨k, hkP, hkw⟩, hk⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hw
  rw [Subgroup.ne_bot_iff_exists_ne_one]
  rcases smul_eq_or_smul_eq hT hadj (hP g hgP k hkP) hgv hkw hx with h | h
  · exact ⟨⟨g, hgP, h⟩, fun e => hg (Subtype.ext (Subtype.ext_iff.1 e : g = 1))⟩
  · exact ⟨⟨k, hkP, h⟩, fun e => hk (Subtype.ext (Subtype.ext_iff.1 e : k = 1))⟩

/-- A flat meets the stabiliser of a vertex. -/
theorem IsFlat.exists_inf_stabilizer_ne_bot (hT : T.IsTree) (hadj : PreservesAdj G T)
    (hfin : ∀ g : G, IsOfFinOrder g → g = 1) {P : Subgroup G} (hP : IsFlat P) :
    ∃ v : V, P ⊓ stabilizer G v ≠ ⊥ := by
  by_contra! hno
  have hfree : ∀ x ∈ P, ∀ v : V, x • v = v → x = 1 := fun x hx v hv =>
    (Subgroup.eq_bot_iff_forall _).1 (hno v) x ⟨hx, hv⟩
  obtain ⟨x, hx, hx1⟩ : ∃ x ∈ P, x ≠ 1 := by
    by_contra! h
    have : Subsingleton P := ⟨fun a b => Subtype.ext ((h a a.2).trans (h b b.2).symm)⟩
    exact hP.not_isCyclic isCyclic_of_subsingleton
  have hhor : (PowerClass.mk x).IsHorizontal V := fun v hv => by
    obtain ⟨m, hm, e⟩ := PowerClass.meets_mk.1 hv
    exact hx1 (hfin x (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, hfree _ (zpow_mem hx m) v e⟩))
  obtain ⟨γ, hγ, -, hmove⟩ := hhor.exists_translation hT hadj
  choose s hs using fun p : P => hmove p (hP.commute p.2 hx)
  let f : P →* Multiplicative ℤ := MonoidHom.mk' (fun p => .ofAdd (s p)) fun p q => by
    have e : ((p * q : P) : G) • γ 0 = (p : G) • (q : G) • γ 0 := mul_smul _ _ _
    rw [hs, hs, hs] at e
    have := hγ.injective e
    exact congrArg Multiplicative.ofAdd (by omega : s (p * q) = s p + s q)
  refine hP.not_isCyclic (isCyclic_of_injective f ((injective_iff_map_eq_one f).2 fun p hp => ?_))
  refine Subtype.ext (hfree p p.2 (γ 0) ?_)
  rw [hs, show s p = 0 from hp, add_zero]

/-- No element of a bare torus belongs to a fibre class. -/
theorem IsBareTorus.not_isFibreClass {P : Subgroup G} (hP : IsBareTorus P) {x : G} (hx : x ∈ P) :
    ¬ IsFibreClass (PowerClass.mk x) := fun h =>
  hP.not_meets _ h ⟨x, hx, rfl⟩

variable (G T) in
/-- **The thin overlaps at a vertex**: the intersections of the stabilisers of two edges that are
commutative and not trivial, and meet the stabiliser of no other edge. -/
def thinOverlaps (v : V) : Set (Subgroup G) :=
  {K | K ≠ ⊥ ∧ (∀ x ∈ K, ∀ y ∈ K, Commute x y) ∧ ∃ a b, T.Adj v a ∧ T.Adj v b ∧ a ≠ b ∧
    stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b = K ∧
    ∀ x, T.Adj v x → x ≠ a → x ≠ b → K ⊓ stabilizer G x = ⊥}

variable (G T) in
/-- **A seam tree**: a tied tree without inversions, for a group without elements of finite order in
which different flats meet only in fibre classes.  An element that fixes three edges at a vertex is
in a fibre class; a fibre class that meets only two edges at a vertex has a large stabiliser there.
An element whose class meets exactly two edges at a vertex has a mirror image, too. -/
structure IsSeamTree : Prop extends IsTiedTree G T where
  /-- No element exchanges two neighbours. -/
  noInversion : NoInversion G T
  /-- There are no elements of finite order. -/
  eq_one ⦃g : G⦄ : IsOfFinOrder g → g = 1
  /-- Different flats meet in fibre classes. -/
  eq_of_isFlat ⦃P Q : Subgroup G⦄ : IsFlat P → IsFlat Q → ∀ ⦃l : G⦄, l ∈ P → l ∈ Q → l ≠ 1 →
    ¬ IsFibreClass (PowerClass.mk l) → P = Q
  /-- Elements that fix three edges at a vertex are in fibre classes. -/
  isFibreClass_of_adj ⦃v a b x : V⦄ : T.Adj v a → T.Adj v b → T.Adj v x → a ≠ b → a ≠ x → b ≠ x →
    ∀ ⦃l : G⦄, l ≠ 1 → l • v = v → l • a = a → l • b = b → l • x = x →
      IsFibreClass (PowerClass.mk l)
  /-- Fibre classes that meet only two edges at a vertex have a large stabiliser there. -/
  isLarge_of_isFibreClass ⦃v a b : V⦄ : T.Adj v a → T.Adj v b → a ≠ b → ∀ ⦃l : G⦄, l • v = v →
    l • a = a → l • b = b →
    (∀ x, T.Adj v x → (PowerClass.mk l).Meets (stabilizer G x) → x = a ∨ x = b) →
      IsFibreClass (PowerClass.mk l) → IsLarge (stabilizer G v ⊓ stabilizer G (PowerClass.mk l))
  /-- A path through the part at a vertex between two edges, fixed by an element whose class meets
  no third edge, closes up with its mirror image. -/
  exists_tie_of_mem ⦃v a b : V⦄ : T.Adj v a → T.Adj v b → a ≠ b → ∀ ⦃l : G⦄, l ≠ 1 → l • v = v →
    l • a = a → l • b = b →
    (∀ x, T.Adj v x → (PowerClass.mk l).Meets (stabilizer G x) → x = a ∨ x = b) →
      ∃ h : G, h • a = b ∧ h • v ≠ v ∧
        ∀ k ∈ stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b, Commute k h

namespace IsSeamTree

variable (hT : IsSeamTree G T) {P : Subgroup G} {v a b : V} {l : G}
include hT

/-- A power with exponent different from `0` of an element that is not trivial is not trivial. -/
theorem zpow_ne_one (hl : l ≠ 1) {m : ℤ} (hm : m ≠ 0) : l ^ m ≠ 1 := fun h =>
  hl (hT.eq_one (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, h⟩))

/-- An element of a bare torus meets at most two edges at a vertex. -/
theorem eq_or_eq_of_meets (hP : IsBareTorus P) (hlP : l ∈ P) (hl : l ≠ 1) (ha : T.Adj v a)
    (hb : T.Adj v b) (hab : a ≠ b) (hlv : l • v = v) (hla : l • a = a) (hlb : l • b = b) {x : V}
    (hx : T.Adj v x) (hlx : (PowerClass.mk l).Meets (stabilizer G x)) : x = a ∨ x = b := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨m, hm, hlx⟩ := PowerClass.meets_mk.1 hlx
  exact hP.not_isFibreClass (zpow_mem hlP m) (hT.isFibreClass_of_adj ha hb hx hab (Ne.symm hne.1)
    (Ne.symm hne.2) (hT.zpow_ne_one hl hm) (zpow_mem (mem_stabilizer_iff.2 hlv) m)
    (zpow_mem (mem_stabilizer_iff.2 hla) m) (zpow_mem (mem_stabilizer_iff.2 hlb) m) hlx)

/-- **The flat through two edges.**  If an element of a bare torus fixes two edges at a vertex, then
the torus contains an element that carries the end of one edge to that of the other and moves the
vertex, and it meets the stabiliser of the vertex in the intersection of the stabilisers of the
edges. -/
theorem exists_smul_eq (hP : IsBareTorus P) (hlP : l ∈ P) (hl : l ≠ 1) (ha : T.Adj v a)
    (hb : T.Adj v b) (hab : a ≠ b) (hlv : l • v = v) (hla : l • a = a) (hlb : l • b = b) :
    (∃ h ∈ P, h • a = b ∧ h • v ≠ v) ∧
      P ⊓ stabilizer G v = stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b := by
  set K := stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b with hK
  obtain ⟨h, hha, hhv, hh⟩ := hT.exists_tie_of_mem ha hb hab hl hlv hla hlb fun x hx hlx =>
    hT.eq_or_eq_of_meets hP hlP hl ha hb hab hlv hla hlb hx hlx
  obtain ⟨hhor, hcv, hca, hcb⟩ :=
    PowerClass.isHorizontal_mk hT.isTree hT.adj_smul ha hb hab hha hhv
  have hlK : l ∈ K := ⟨⟨hlv, hla⟩, hlb⟩
  have hflat : ∀ s : Set G, l ∈ s → h ∈ s → (∀ x ∈ s, ∀ y ∈ s, Commute x y) → s ⊆ P :=
    fun s hls hhs hs => by
      obtain ⟨Q, hQ, hsQ⟩ := exists_isFlat hs fun z hz =>
        hhor.not_mem_zpowers hl hlv z ⟨hz hls, hz hhs⟩
      rwa [hT.eq_of_isFlat hP.toIsFlat hQ hlP (hsQ hls) hl (hP.not_isFibreClass hlP)]
  have hhP : h ∈ P := hflat {l, h} (.inl rfl) (.inr rfl) (by
    rintro x (rfl | rfl) y (rfl | rfl)
    exacts [.refl _, hh _ hlK, (hh _ hlK).symm, .refl _]) (.inr rfl)
  have hcomm : ∀ x ∈ K, ∀ y ∈ K, Commute x y := fun x hx y hy => by
    by_contra hne
    refine hP.not_isFibreClass hhP ⟨fun e => hhor v ?_, (hT.isLarge ha (K := K)
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) x hx y hy hne).mono
        fun k hk => ?_⟩
    · rw [e]
      exact ⟨1, one_mem _, rfl⟩
    · rw [mem_stabilizer_iff, PowerClass.smul_mk, (hh k hk).eq, mul_inv_cancel_right]
  refine ⟨⟨h, hhP, hha, hhv⟩, le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_)
    (inf_le_left.trans inf_le_left))⟩
  · have hxh : Commute x h := hP.commute hx.1 hhP
    have hxc : x ∈ stabilizer G (PowerClass.mk h) := by
      rw [mem_stabilizer_iff, PowerClass.smul_mk, hxh.eq, mul_inv_cancel_right]
    have hxhv : x • h • v = h • v := by rw [smul_smul, hxh.eq, mul_smul, hx.2]
    have hchv := hcv.smul hT.isTree hT.adj_smul h
    rw [mem_stabilizer_iff.1 (PowerClass.mem_stabilizer_self h)] at hchv
    have key := fun y hy => hhor.smul_eq hT.isTree hT.adj_smul hxc hhv.symm hcv hchv hx.2 hxhv
      (x := y) hy
    exact ⟨⟨hx.2, key a hca⟩, key b hcb⟩
  · refine hflat (insert h K) (.inr hlK) (.inl rfl) ?_ (.inr hx)
    rintro x (rfl | hx) y (rfl | hy)
    exacts [.refl _, (hh y hy).symm, hh x hx, hcomm x hx y hy]

/-- A bare torus that meets the stabiliser of a vertex, and is not inside, has an element that fixes
two edges at the vertex. -/
theorem exists_adj (hP : IsBareTorus P) (hv : P ⊓ stabilizer G v ≠ ⊥) (hPv : ¬ P ≤ stabilizer G v) :
    ∃ a b l, T.Adj v a ∧ T.Adj v b ∧ a ≠ b ∧ l ∈ P ∧ l ≠ 1 ∧ l • v = v ∧ l • a = a ∧ l • b = b := by
  obtain ⟨⟨l, hlP, hlv⟩, hl⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hv
  replace hl : l ≠ 1 := fun h => hl (Subtype.ext h)
  obtain ⟨p, hp, hpv⟩ := SetLike.not_le_iff_exists.1 hPv
  -- an element that moves the vertex by more than one
  obtain ⟨q, hq, hqv⟩ : ∃ q ∈ P, 2 ≤ T.dist v (q • v) := by
    by_cases h2 : 2 ≤ T.dist v (p • v)
    · exact ⟨p, hp, h2⟩
    have h1 : T.Adj v (p • v) := dist_eq_one_iff_adj.1 (by
      have := hT.isTree.connected.pos_dist_of_ne (u := v) (v := p • v) fun e => hpv e.symm
      omega)
    refine ⟨p * p, mul_mem hp hp, ?_⟩
    have h3 := hT.adj_smul p h1
    rw [mul_smul, dist_eq_add_of_adj hT.isTree h1.symm h3
      (fun e => hT.noInversion p h1 rfl e.symm), dist_comm, dist_eq_one_iff_adj.2 h1.symm,
      dist_eq_one_iff_adj.2 h3]
  have hlq : l • q • v = q • v := by
    rw [smul_smul, (hP.commute hlP hq).eq, mul_smul, hlv]
  obtain ⟨w, hw, hwd⟩ := exists_between hT.isTree v (q • v) (i := 1) (by omega)
  obtain ⟨x, hx, hxd⟩ := exists_between hT.isTree v (q • v) (i := 2) hqv
  have hwx := hw.dist_eq hT.isTree hx (by omega)
  have hlw := smul_eq_of_between hT.isTree hT.adj_smul hlv hlq hw
  have hlx := smul_eq_of_between hT.isTree hT.adj_smul hlv hlq hx
  have hvw : T.Adj w v := (dist_eq_one_iff_adj.1 hwd).symm
  have hwx' : T.Adj w x := dist_eq_one_iff_adj.1 (by omega)
  have hvx : v ≠ x := fun e => by
    rw [← e, dist_self] at hxd
    omega
  -- so the vertex is on the line of an element of the torus
  obtain ⟨⟨h, hhP, hhv, hhw⟩, -⟩ := hT.exists_smul_eq hP hlP hl hvw hwx' hvx hlw hlv hlx
  obtain ⟨hhor, hcw, hcv, -⟩ :=
    PowerClass.isHorizontal_mk hT.isTree hT.adj_smul hvw hwx' hvx hhv hhw
  obtain ⟨a, b, ha, hb, hab, hca, hcb, -⟩ := hhor.exists_adj hT.isTree hT.adj_smul hcv
  have hlc : l ∈ stabilizer G (PowerClass.mk h) := by
    rw [mem_stabilizer_iff, PowerClass.smul_mk, (hP.commute hlP hhP).eq, mul_inv_cancel_right]
  have key := fun y hy => hhor.smul_eq hT.isTree hT.adj_smul hlc hvw.ne hcw hcv hlw hlv (x := y) hy
  exact ⟨a, b, l, ha, hb, hab, hlP, hl, hlv, key a hca, key b hcb⟩

/-- A thin overlap is the intersection of a bare torus with the stabiliser of the vertex. -/
theorem exists_isBareTorus {K : Subgroup G} (hK : K ∈ thinOverlaps G T v) :
    ∃ P, IsBareTorus P ∧ P ⊓ stabilizer G v = K ∧ ¬ P ≤ stabilizer G v := by
  obtain ⟨hK0, hcomm, a, b, ha, hb, hab, rfl, hthin⟩ := hK
  set K := stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b with hK
  obtain ⟨⟨l, hlK⟩, hl⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hK0
  replace hl : l ≠ 1 := fun h => hl (Subtype.ext h)
  have hmeets : ∀ k ∈ K, k ≠ 1 → ∀ x, T.Adj v x → (PowerClass.mk k).Meets (stabilizer G x) →
      x = a ∨ x = b := fun k hk hk1 x hx hkx => by
    by_contra hne
    rw [not_or] at hne
    obtain ⟨m, hm, hkx⟩ := PowerClass.meets_mk.1 hkx
    have : k ^ m ∈ K ⊓ stabilizer G x := ⟨zpow_mem hk m, hkx⟩
    rw [hthin x hx hne.1 hne.2] at this
    exact hT.zpow_ne_one hk1 hm (Subgroup.mem_bot.1 this)
  obtain ⟨h, hha, hhv, hh⟩ := hT.exists_tie_of_mem ha hb hab hl hlK.1.1 hlK.1.2 hlK.2
    (hmeets l hlK hl)
  obtain ⟨hhor, hcv, hca, hcb⟩ :=
    PowerClass.isHorizontal_mk hT.isTree hT.adj_smul ha hb hab hha hhv
  obtain ⟨P, hP, hsP⟩ := exists_isFlat (s := insert h K) (by
    rintro x (rfl | hx) y (rfl | hy)
    exacts [.refl _, (hh y hy).symm, hh x hx, hcomm x hx y hy]) fun z hz =>
      hhor.not_mem_zpowers hl hlK.1.1 z ⟨hz (.inr hlK), hz (.inl rfl)⟩
  have hhP : h ∈ P := hsP (.inl rfl)
  have hbare : IsBareTorus P := ⟨hP, fun c hfib ⟨z, hz, e⟩ => ?_⟩
  · refine ⟨P, hbare, ?_, fun hle => hhv (hle hhP)⟩
    exact (hT.exists_smul_eq hbare (hsP (.inr hlK)) hl ha hb hab hlK.1.1 hlK.1.2 hlK.2).2
  -- an element of a fibre class acts on the line by a translation
  subst e
  obtain ⟨γ, hγ, hlive, hmove⟩ := hhor.exists_translation hT.isTree hT.adj_smul
  obtain ⟨s, hs⟩ := hmove z (hP.commute hz hhP)
  rcases eq_or_ne s 0 with rfl | hs0
  · -- if it fixes the line, then its stabiliser at the vertex permutes the two edges
    have hfix : ∀ y, (PowerClass.mk h).LivesAt T y → z • y = y := fun y hy => by
      obtain ⟨i, rfl⟩ := (hlive y).1 hy
      rw [hs, add_zero]
    have hzK : z ∈ K := ⟨⟨hfix v hcv, hfix a hca⟩, hfix b hcb⟩
    have hz1 : z ≠ 1 := fun h => hfib.ne_one (by rw [h])
    obtain ⟨x, hx, y, hy, hne⟩ := (hT.isLarge_of_isFibreClass ha hb hab hzK.1.1 hzK.1.2 hzK.2
      (hmeets z hzK hz1) hfib).exists_not_commute
    have hsq : ∀ g ∈ stabilizer G v ⊓ stabilizer G (PowerClass.mk z), g * g ∈ K := by
      rintro g ⟨hgv, hgz⟩
      have hperm : ∀ y, T.Adj v y → z • y = y → g • y = a ∨ g • y = b := fun y hy hzy => by
        have h1 := hT.adj_smul g hy
        rw [mem_stabilizer_iff.1 hgv] at h1
        have h2 := (PowerClass.meets_stabilizer_smul (c := PowerClass.mk z) (v := y) g).2
          ⟨z, hzy, rfl⟩
        rw [mem_stabilizer_iff.1 hgz] at h2
        exact hmeets z hzK hz1 _ h1 h2
      have hga := hperm a ha hzK.1.2
      have hgb := hperm b hb hzK.2
      have hgab : g • a ≠ g • b := fun e => hab (MulAction.injective g e)
      refine ⟨⟨mul_mem hgv hgv, ?_⟩, ?_⟩
      · change (g * g) • a = a
        rw [mul_smul]
        rcases hga with h1 | h1
        · rw [h1, h1]
        · rw [h1]
          exact hgb.resolve_right fun h2 => hgab (h1.trans h2.symm)
      · change (g * g) • b = b
        rw [mul_smul]
        rcases hgb with h1 | h1
        · rw [h1]
          exact hga.resolve_left fun h2 => hgab (h2.trans h1.symm)
        · rw [h1, h1]
    exact hne (hcomm _ (hsq x hx) _ (hsq y hy))
  · -- otherwise its class is horizontal, and the overlap is large
    have hbet := fun i => (hγ.between_iff hT.isTree hT.adj_smul hs0 hs).2 ⟨i, rfl⟩
    have hz' : ∀ y, (PowerClass.mk h).LivesAt T y → (PowerClass.mk z).LivesAt T y := fun y hy => by
      obtain ⟨i, rfl⟩ := (hlive y).1 hy
      exact ⟨z, rfl, hbet i⟩
    have hzhor : (PowerClass.mk z).IsHorizontal V := fun w hw => by
      obtain ⟨m, hm, e⟩ := PowerClass.meets_mk.1 hw
      have e' := smul_eq_of_zpow_smul_eq hT.isTree hT.adj_smul (hbet 0) hm e
      rw [hs] at e'
      have := hγ.injective e'
      omega
    obtain ⟨h1, h2, -⟩ := hT.axisFixer_eq hfib hzhor ha hb hab (hz' v hcv) (hz' a hca) (hz' b hcb)
    obtain ⟨x, hx, y, hy, hne⟩ := h2.exists_not_commute
    rw [← h1] at hx hy
    exact hne (hcomm _ (mul_mem hx hx) _ (mul_mem hy hy))

/-- All the vertices whose stabilisers are met by a bare torus that is not inside one of them have
the same intersection with the torus. -/
theorem inf_stabilizer_le (hP : IsBareTorus P) (hv : P ⊓ stabilizer G v ≠ ⊥)
    (hPv : ¬ P ≤ stabilizer G v) (x : V) : P ⊓ stabilizer G x ≤ stabilizer G v := by
  rintro k ⟨hkP, hkx⟩
  obtain ⟨a, b, l, ha, hb, hab, hlP, hl, hlv, hla, hlb⟩ := hT.exists_adj hP hv hPv
  obtain ⟨⟨h, hhP, hha, hhv⟩, -⟩ := hT.exists_smul_eq hP hlP hl ha hb hab hlv hla hlb
  obtain ⟨hhor, hcv, -, -⟩ := PowerClass.isHorizontal_mk hT.isTree hT.adj_smul ha hb hab hha hhv
  obtain ⟨γ, hγ, hlive, hmove⟩ := hhor.exists_translation hT.isTree hT.adj_smul
  obtain ⟨s, hs⟩ := hmove k (hP.commute hkP hhP)
  obtain ⟨i, rfl⟩ := (hlive v).1 hcv
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [mem_stabilizer_iff, hs, add_zero]
  · exact smul_eq_of_zpow_smul_eq hT.isTree hT.adj_smul
      ((hγ.between_iff hT.isTree hT.adj_smul hs0 hs).2 ⟨i, rfl⟩) one_ne_zero
      ((zpow_one k).symm ▸ hkx)

/-- **The bare tori that cross an edge at a vertex** correspond to the thin overlaps at the
vertex. -/
theorem bijOn_inf_stabilizer (v : V) : Set.BijOn (fun P => P ⊓ stabilizer G v)
    {P | IsBareTorus P ∧ P ⊓ stabilizer G v ≠ ⊥ ∧ ¬ P ≤ stabilizer G v} (thinOverlaps G T v) := by
  refine ⟨fun P ⟨hP, hv, hPv⟩ => ?_, fun P ⟨hP, hv, _⟩ Q ⟨hQ, _, _⟩
    (e : P ⊓ stabilizer G v = Q ⊓ stabilizer G v) => ?_, fun K hK => ?_⟩
  · obtain ⟨a, b, l, ha, hb, hab, hlP, hl, hlv, hla, hlb⟩ := hT.exists_adj hP hv hPv
    have e := (hT.exists_smul_eq hP hlP hl ha hb hab hlv hla hlb).2
    refine ⟨hv, fun x hx y hy => hP.commute hx.1 hy.1, a, b, ha, hb, hab, e.symm,
      fun x hx hxa hxb => (Subgroup.eq_bot_iff_forall _).2 fun k hk => by_contra fun hk1 => ?_⟩
    have hk' : k ∈ stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b := e ▸ hk.1
    exact (hT.eq_or_eq_of_meets hP hk.1.1 hk1 ha hb hab hk'.1.1 hk'.1.2 hk'.2 hx
      ⟨k, hk.2, rfl⟩).elim hxa hxb
  · obtain ⟨⟨l, hl⟩, hl1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hv
    exact hT.eq_of_isFlat hP.toIsFlat hQ.toIsFlat hl.1 (e ▸ hl : l ∈ Q ⊓ stabilizer G v).1
      (fun h => hl1 (Subtype.ext h)) (hP.not_isFibreClass hl.1)
  · obtain ⟨P, hP, e, hPv⟩ := hT.exists_isBareTorus hK
    exact ⟨P, ⟨hP, e ▸ hK.1, hPv⟩, e⟩

end IsSeamTree

end UniversalPairing
