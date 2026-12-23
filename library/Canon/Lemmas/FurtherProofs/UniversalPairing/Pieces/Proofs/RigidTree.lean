/-
The subtree on which a rigid piece of a group lives.
-/
import Canon.Lemmas.GroupTheory.TreeSeparability.Contraction
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.ClassTree

/-!
# Where a rigid piece lives on a tree

A group acts on a tree; nothing is asked of the stabilisers of the edges.  A subgroup lives at a
vertex when it has two elements which fix the vertex and do not commute.  An unsplit subgroup lives
at some vertex, and when it lives at two vertices, it has two elements which do not commute and fix
both.  So these vertices form a subtree.  Two rigid pieces with two common elements which do not
commute are equal.  So a rigid piece is known by its intersection with the stabiliser of any vertex
or edge of its subtree: this is its mark there.

For the fundamental group of a closed three-manifold and the tree of a surface, this describes the
hyperbolic pieces that cross the surface.  Cut the manifold along tori as well.  Then the marks of a
part of the complement of the surface are those in the group of the component of the cut manifold
that contains the part.

## Main definitions

* `UniversalPairing.LivesAt`: the vertices at which a subgroup lives.
* `UniversalPairing.rigidMarks`: the intersections of rigid pieces with a subgroup.

## Main results

* `UniversalPairing.IsUnsplit.exists_livesAt`: an unsplit subgroup lives at some vertex.
* `UniversalPairing.IsUnsplit.livesAt_of_between`: the vertices form a subtree.
* `UniversalPairing.IsRigidPiece.eq_of_not_commute`: rigid pieces with a common part are equal.
* `UniversalPairing.rigidMarks_comp`: marks can be seen in a vertex group of a tree with commutative
  stabilisers of edges.
-/

open SimpleGraph MulAction Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {G : Type*} [Group G]

/-- An unsplit group is not commutative. -/
theorem IsUnsplit.exists_not_commute (hG : IsUnsplit G) : ∃ g k : G, ¬ Commute g k := by
  by_contra! h
  let _ : MulAction G Bool :=
    { smul := fun _ b => b
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  obtain ⟨v, -, hv⟩ := hG Bool ⊤
    { isTree := ⟨connected_top, .of_card_le_two (by simp)⟩
      adj_smul := fun _ _ _ h => h
      commute := fun _ _ _ g k _ _ _ _ => h g k }
  exact Bool.false_ne_true ((hv false fun _ => rfl).trans (hv true fun _ => rfl).symm)

/-- Two unsplit subgroups with two common elements that do not commute generate an unsplit one. -/
theorem IsUnsplit.sup {H K : Subgroup G} (hH : IsUnsplit H) (hK : IsUnsplit K) {g k : G}
    (hg : g ∈ H ⊓ K) (hk : k ∈ H ⊓ K) (hgk : ¬ Commute g k) :
    IsUnsplit (H ⊔ K : Subgroup G) := fun V _ T hT => by
  have h1 := hH.congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : H ≤ H ⊔ K)).symm
  have h2 := hK.congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : K ≤ H ⊔ K)).symm
  obtain ⟨v, hv, hv'⟩ := h1.existsUnique_le_stabilizer hT
  obtain ⟨w, hw, -⟩ := h2.existsUnique_le_stabilizer hT
  obtain rfl : v = w := by
    by_contra hvw
    have hgL : g ∈ H ⊔ K := (le_sup_left : H ≤ H ⊔ K) hg.1
    have hkL : k ∈ H ⊔ K := (le_sup_left : H ≤ H ⊔ K) hk.1
    have := commute_of_fix_two hT.isTree hT.adj_smul hT.commute hvw (g := ⟨g, hgL⟩) (k := ⟨k, hkL⟩)
      (hv hg.1) (hw hg.2) (hv hk.1) (hw hk.2)
    exact hgk (congrArg Subtype.val this.eq)
  refine ⟨v, fun g => ?_, fun w hw => hv' w fun g _ => hw g⟩
  have h3 : (⊤ : Subgroup ↥(H ⊔ K)) ≤ stabilizer _ v := by
    rw [← Subgroup.subgroupOf_self, Subgroup.subgroupOf_sup le_sup_left le_sup_right]
    exact sup_le hv hw
  exact h3 (Subgroup.mem_top g)

/-- **Rigid pieces with two common elements that do not commute are equal.** -/
theorem IsRigidPiece.eq_of_not_commute {H K : Subgroup G} (hH : IsRigidPiece H)
    (hK : IsRigidPiece K) {g k : G} (hg : g ∈ H ⊓ K) (hk : k ∈ H ⊓ K) (hgk : ¬ Commute g k) :
    H = K := by
  have h := hH.1.sup hK.1 hg hk hgk
  exact (hH.eq_of_le h le_sup_left).trans (hK.eq_of_le h le_sup_right).symm

variable {V : Type} [MulAction G V] {T : SimpleGraph V}

/-- **A subgroup lives at a vertex** when it has two elements that fix the vertex and do not
commute. -/
def LivesAt (H : Subgroup G) (v : V) : Prop :=
  ∃ g ∈ H, ∃ k ∈ H, g • v = v ∧ k • v = v ∧ ¬ Commute g k

section Tree

variable (hT : T.IsTree) (hadj : PreservesAdj G T) {H : Subgroup G} (hH : IsUnsplit H)
include hT hadj hH

/-- **An unsplit subgroup lives at some vertex.** -/
theorem IsUnsplit.exists_livesAt : ∃ v : V, LivesAt H v := by
  by_contra! h
  have hc : ∀ v : V, ∀ g k : H, g • v = v → k • v = v → Commute g k := fun v g k hg hk => by
    by_contra hne
    exact h v ⟨g, g.2, k, k.2, hg, hk, fun e => hne (Subtype.ext e)⟩
  obtain ⟨v, hv, -⟩ := hH V T
    { isTree := hT
      adj_smul := fun g => hadj g
      commute := fun a b _ g k hg _ hk _ => hc a g k hg hk }
  obtain ⟨g, k, hgk⟩ := hH.exists_not_commute
  exact hgk (hc v g k (hv g) (hv k))

/-- **Elements that fix an edge.**  When an unsplit subgroup lives at two vertices, it has two
elements which do not commute and fix the first edge between them. -/
theorem IsUnsplit.exists_not_commute_of_livesAt {v w x : V} (hv : LivesAt H v) (hw : LivesAt H w)
    (hvx : T.Adj v x) (hx : Between T v w x) :
    ∃ g ∈ H, ∃ k ∈ H, g • v = v ∧ g • x = x ∧ k • v = v ∧ k • x = x ∧ ¬ Commute g k := by
  classical
  by_contra! h
  -- contract all edges but the translates of the first one
  let D : SimpleGraph V :=
    { Adj a b := T.Adj a b ∧ ∀ h : H, ¬ (h • v = a ∧ h • x = b) ∧ ¬ (h • v = b ∧ h • x = a)
      symm := ⟨fun a b ⟨h1, h2⟩ => ⟨h1.symm, fun h => (h2 h).symm⟩⟩
      loopless := ⟨fun a h => h.1.ne rfl⟩ }
  have hDT : D ≤ T := fun _ _ h => h.1
  have hadj' : ∀ (k : H) a b, T.Adj a b → T.Adj (k • a) (k • b) := fun k _ _ e => hadj k e
  have hD : ∀ (k : H) a b, D.Adj a b → D.Adj (k • a) (k • b) := fun k a b ⟨h1, h2⟩ =>
    ⟨hadj' k a b h1, fun m => by simpa [mul_smul, inv_smul_eq_iff] using h2 (k⁻¹ * m)⟩
  have hvx' : ¬ D.Reachable v x := fun hr => by
    obtain ⟨q, hq⟩ := hr.exists_isPath
    have e : q.mapLe hDT = .cons hvx .nil := congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path v x).elim ⟨_, hq.mapLe hDT⟩ ⟨_, by simp [hvx.ne]⟩)
    have hmem : s(v, x) ∈ q.edges := by
      rw [← Walk.edges_mapLe_eq_edges hDT, e]
      simp
    exact ((q.adj_of_mem_edges hmem).2 1).1 ⟨one_smul H v, one_smul H x⟩
  have hcomm : ∀ m : H, ∀ g k : H, g • m • v = m • v → g • m • x = m • x → k • m • v = m • v →
      k • m • x = m • x → Commute g k := fun m g k h1 h2 h3 h4 => by
    have key : ∀ {g : H} {z : V}, g • m • z = m • z → (m⁻¹ * g * m) • z = z := fun e => by
      rw [mul_smul, mul_smul, e, inv_smul_smul]
    have e := h _ (m⁻¹ * g * m).2 _ (m⁻¹ * k * m).2 (key h1) (key h2) (key h3) (key h4)
    have e' : Commute (m⁻¹ * g * m) (m⁻¹ * k * m) := Subtype.ext e.eq
    simpa [mul_assoc] using e'.map (MulAut.conj m).toMonoidHom
  let _ := componentAction hD
  have hT' : IsCommutativeTree H (T.map D.connectedComponentMk) :=
    { isTree := hT.isTree_map_connectedComponentMk hDT
      adj_smul := contracted_adj_smul hadj' hD
      commute := by
        rintro _ _ ⟨hne, a, b, hab, rfl, rfl⟩ g k h1 h2 h3 h4
        have hne' : ¬ D.Reachable a b := fun hr => hne (ConnectedComponent.sound hr)
        have e := hT.stabilizer_inf_contracted hadj' hDT hD hab hne'
        obtain ⟨hga, hgb⟩ := e.le ⟨h1, h2⟩
        obtain ⟨hka, hkb⟩ := e.le ⟨h3, h4⟩
        obtain ⟨m, hm⟩ : ∃ m : H, (m • v = a ∧ m • x = b) ∨ (m • v = b ∧ m • x = a) := by
          by_contra! hm
          exact hne' (show D.Adj a b from ⟨hab, fun m => ⟨fun e => (hm m).1 e.1 e.2,
            fun e => (hm m).2 e.1 e.2⟩⟩).reachable
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcomm m g k hga hgb hka hkb
        · exact hcomm m g k hgb hga hkb hka }
  obtain ⟨C, hC, -⟩ := hH _ _ hT'
  have key : ∀ {z : V}, LivesAt H z → D.connectedComponentMk z = C := by
    rintro z ⟨g, hg, k, hk, hgz, hkz, hgk⟩
    by_contra hne
    exact hgk (congrArg Subtype.val (commute_of_fix_two hT'.isTree hT'.adj_smul hT'.commute hne
      (g := ⟨g, hg⟩) (k := ⟨k, hk⟩) (congrArg D.connectedComponentMk hgz) (hC _)
      (congrArg D.connectedComponentMk hkz) (hC _)).eq)
  obtain ⟨q⟩ := ConnectedComponent.exact ((key hv).trans (key hw).symm)
  have hxq := hx.mem_support hT (q.mapLe hDT)
  rw [Walk.support_mapLe_eq_support] at hxq
  exact hvx' ⟨q.takeUntil x hxq⟩

/-- **The vertices at which an unsplit subgroup lives form a subtree.** -/
theorem IsUnsplit.livesAt_of_between {v w x : V} (hv : LivesAt H v) (hw : LivesAt H w)
    (hx : Between T v w x) : LivesAt H x := by
  obtain ⟨n, hn⟩ : ∃ n, T.dist v x = n := ⟨_, rfl⟩
  induction n generalizing v with
  | zero => rwa [← hT.connected.dist_eq_zero_iff.1 hn]
  | succ n ih =>
    obtain ⟨y, hy, hyd⟩ := exists_between hT v x (i := 1) (by omega)
    have e : T.dist v y + T.dist y x = T.dist v x := hy
    have e' : T.dist v x + T.dist x w = T.dist v w := hx
    have h1 := hT.connected.dist_triangle (u := y) (v := x) (w := w)
    have h2 := hT.connected.dist_triangle (u := v) (v := y) (w := w)
    obtain ⟨g, hg, k, hk, -, hgy, -, hky, hgk⟩ := hH.exists_not_commute_of_livesAt hT hadj hv hw
      (dist_eq_one_iff_adj.1 hyd) (show T.dist v y + T.dist y w = T.dist v w by omega)
    exact ih ⟨g, hg, k, hk, hgy, hky, hgk⟩ (show T.dist y x + T.dist x w = T.dist y w by omega)
      (by omega)

end Tree

section Marks

variable {P Q : Type*} [Group P] [Group Q]

/-- **The rigid marks** of a group that maps to another one: the preimages of the rigid pieces of
the other one that are not commutative. -/
def rigidMarks (f : P →* G) : Set (Subgroup P) :=
  {L | (∃ K, IsRigidPiece K ∧ K.comap f = L) ∧ ∃ g ∈ L, ∃ k ∈ L, ¬ Commute g k}

/-- A rigid piece lives at a vertex when it has a mark in a group that maps onto the stabiliser. -/
theorem IsRigidPiece.livesAt_iff {K : Subgroup G} (hK : IsRigidPiece K) {f : P →* G}
    (hf : Function.Injective f) {v : V} (hv : f.range = stabilizer G v) :
    LivesAt K v ↔ K.comap f ∈ rigidMarks f := by
  constructor
  · rintro ⟨g, hg, k, hk, hgv, hkv, hgk⟩
    obtain ⟨g, rfl⟩ := hv.ge hgv
    obtain ⟨k, rfl⟩ := hv.ge hkv
    exact ⟨⟨K, hK, rfl⟩, g, hg, k, hk, fun h => hgk (h.map f)⟩
  · rintro ⟨-, g, hg, k, hk, hgk⟩
    exact ⟨f g, hg, f k, hk, hv.le ⟨g, rfl⟩, hv.le ⟨k, rfl⟩, fun h => hgk (h.of_map hf)⟩

/-- A rigid piece lives at both ends of an edge when it has a mark in a group that maps onto the
stabiliser of the edge. -/
theorem IsRigidPiece.livesAt_and_iff (hT : T.IsTree) (hadj : PreservesAdj G T) {K : Subgroup G}
    (hK : IsRigidPiece K) {f : P →* G} (hf : Function.Injective f) {v w : V} (hvw : T.Adj v w)
    (hv : f.range = stabilizer G v ⊓ stabilizer G w) :
    LivesAt K v ∧ LivesAt K w ↔ K.comap f ∈ rigidMarks f := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨g, hg, k, hk, hgv, hgw, hkv, hkw, hgk⟩ :=
      IsUnsplit.exists_not_commute_of_livesAt hT hadj hK.1 h1 h2 hvw (by simp [Between])
    obtain ⟨g, rfl⟩ := hv.ge ⟨hgv, hgw⟩
    obtain ⟨k, rfl⟩ := hv.ge ⟨hkv, hkw⟩
    exact ⟨⟨K, hK, rfl⟩, g, hg, k, hk, fun h => hgk (h.map f)⟩
  · rintro ⟨-, g, hg, k, hk, hgk⟩
    have h := fun g => hv.le ⟨g, rfl⟩
    exact ⟨⟨f g, hg, f k, hk, (h g).1, (h k).1, fun h => hgk (h.of_map hf)⟩,
      f g, hg, f k, hk, (h g).2, (h k).2, fun h => hgk (h.of_map hf)⟩

/-- A rigid piece is known by its mark. -/
theorem injOn_comap {f : P →* G} (hf : Function.Injective f) :
    Set.InjOn (Subgroup.comap f) {K | IsRigidPiece K ∧ K.comap f ∈ rigidMarks f} := by
  rintro K ⟨hK, -, g, hg, k, hk, hgk⟩ L ⟨hL, -⟩ (e : K.comap f = L.comap f)
  exact hK.eq_of_not_commute hL (g := f g) (k := f k) ⟨hg, e.le hg⟩ ⟨hk, e.le hk⟩
    fun h => hgk (h.of_map hf)

/-- **The marks can be seen in a vertex group** of a tree with commutative stabilisers of edges. -/
theorem rigidMarks_comp (hT : IsCommutativeTree G T) {f : P →* G} (hf : Function.Injective f)
    {v : V} (hv : f.range = stabilizer G v) {φ : Q →* P} (hφ : Function.Injective φ) :
    rigidMarks (f.comp φ) = rigidMarks φ := by
  ext L
  refine and_congr_left fun ⟨g, hg, k, hk, hgk⟩ => ⟨?_, ?_⟩
  · rintro ⟨K, hK, rfl⟩
    obtain ⟨w, hw, -⟩ := IsUnsplit.existsUnique_le_stabilizer hK.1 hT
    have hmem : ∀ q, f (φ q) • v = v := fun q => hv.le ⟨_, rfl⟩
    obtain rfl : w = v := by
      by_contra hne
      exact hgk ((commute_of_fix_two hT.isTree hT.adj_smul hT.commute hne (hw hg) (hmem g) (hw hk)
        (hmem k)).of_map (f := f.comp φ) (hf.comp hφ))
    have e : (K.comap f).map f = K := Subgroup.map_comap_eq_self (hv.symm ▸ hw)
    exact ⟨K.comap f, (isRigidPiece_map_iff hT hf hv).1 (e.symm ▸ hK), Subgroup.comap_comap K f φ⟩
  · rintro ⟨K, hK, rfl⟩
    exact ⟨K.map f, (isRigidPiece_map_iff hT hf hv).2 hK, by
      rw [← Subgroup.comap_comap, Subgroup.comap_map_eq_self_of_injective hf]⟩

/-- Isomorphisms keep the marks. -/
theorem rigidMarks_equiv_comp (e : P ≃* G) (φ : Q →* P) :
    rigidMarks (e.toMonoidHom.comp φ) = rigidMarks φ := by
  ext L
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨K, hK, rfl⟩
    refine ⟨K.comap e.toMonoidHom, (isRigidPiece_map_equiv_iff e).1 ?_, Subgroup.comap_comap K _ φ⟩
    rwa [Subgroup.map_comap_eq_self_of_surjective e.surjective]
  · rintro ⟨K, hK, rfl⟩
    exact ⟨K.map e.toMonoidHom, (isRigidPiece_map_equiv_iff e).2 hK, by
      rw [← Subgroup.comap_comap, Subgroup.comap_map_eq_self_of_injective e.injective]⟩

end Marks

end UniversalPairing
