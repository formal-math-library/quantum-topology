/-
Contractions of invariant forests in trees.
-/
import Canon.Lemmas.CubeComplex.Filling.TreeQuotient
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Contracting a forest in a tree

Let `D` be a subgraph of a tree `T`. The components of `D` form a tree, and an edge between two
of them comes from a single edge of `T`. A group acting on the tree that keeps the subgraph acts
on the contracted tree, again without inversions and with the same stabilisers of edges.

## Main results

* `SimpleGraph.IsTree.contracted_unique`: an edge of the contraction has one lift.
* `SimpleGraph.IsTree.isTree_map_connectedComponentMk`: the contraction is a tree.
* `SimpleGraph.IsTree.stabilizer_inf_contracted`: stabilisers of its edges.
* `SimpleGraph.IsTree.exists_fixed_of_two_components`: a group fixing components of two forests
  that have no edge in common fixes a node.
-/

open MulAction

namespace SimpleGraph

variable {G α : Type*} [Group G] [MulAction G α] {T D : SimpleGraph α}

/-- A group keeping a graph acts on its components. -/
@[reducible] def componentAction (hD : ∀ (g : G) a b, D.Adj a b → D.Adj (g • a) (g • b)) :
    MulAction G D.ConnectedComponent where
  smul g C := C.map (⟨(g • ·), fun h => hD g _ _ h⟩ : D →g D)
  one_smul C := by
    induction C using ConnectedComponent.ind with
    | h x => exact congrArg D.connectedComponentMk (one_smul G x)
  mul_smul g h C := by
    induction C using ConnectedComponent.ind with
    | h x => exact congrArg D.connectedComponentMk (mul_smul g h x)

omit [MulAction G α] in
/-- An edge between two components of a subgraph of a tree has one lift. -/
theorem IsTree.contracted_unique (hT : T.IsTree) (hDT : D ≤ T) {a b a' b' : α} (hab : T.Adj a b)
    (hab' : T.Adj a' b') (ha : D.Reachable a a') (hb : D.Reachable b b')
    (hne : ¬D.Reachable a b) : a = a' ∧ b = b' := by
  classical
  obtain ⟨s, hs⟩ := hT.exists_parity {s(a, b)}
  have hD : ∀ x y, D.Adj x y → s y = s x := fun x y h => by
    rw [hs x y (hDT h), if_neg, add_zero]
    rintro he
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hne h.reachable, hne h.reachable.symm]
  have h1 := hs a b hab
  have h2 := hs a' b' hab'
  rw [parity_eq_of_reachable hD ha, parity_eq_of_reachable hD hb, h1, if_pos (Set.mem_singleton _)] at h2
  by_cases he : s(a', b') ∈ ({s(a, b)} : Set (Sym2 α))
  · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with h | ⟨h, -⟩
    exacts [⟨h.1.symm, h.2.symm⟩, absurd (h ▸ ha) hne]
  · rw [if_neg he] at h2
    simp at h2

omit [MulAction G α] in
/-- The components of a subgraph of a tree form a tree. -/
theorem IsTree.isTree_map_connectedComponentMk (hT : T.IsTree) (hDT : D ≤ T) :
    (T.map D.connectedComponentMk).IsTree := by
  classical
  have : Nonempty D.ConnectedComponent := hT.connected.nonempty.map D.connectedComponentMk
  refine ⟨⟨fun A B => ?_⟩, ?_⟩
  · induction A using ConnectedComponent.ind with | h x =>
    induction B using ConnectedComponent.ind with | h y =>
    obtain ⟨w⟩ := hT.connected x y
    induction w with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      by_cases h : D.connectedComponentMk a = D.connectedComponentMk b
      · rwa [h]
      · exact (map_adj_apply' hab h).reachable.trans ih
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro A B ⟨hne, a, b, hab, rfl, rfl⟩
  obtain ⟨s, hs⟩ := hT.exists_parity {s(a, b)}
  have hsD : ∀ x y, D.Adj x y → s y = s x := fun x y h => by
    rw [hs x y (hDT h), if_neg, add_zero]
    rintro he
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hne (ConnectedComponent.sound h.reachable),
      hne (ConnectedComponent.sound h.reachable).symm]
  let S : D.ConnectedComponent → ZMod 2 := Quot.lift s fun x y h =>
    (parity_eq_of_reachable hsD h).symm
  rw [isBridge_iff]
  intro hreach
  have hab' := parity_eq_of_reachable (s := S) ?_ hreach
  · have h := hs a b hab
    change s b = s a at hab'
    rw [hab', if_pos (Set.mem_singleton _)] at h
    simp at h
  intro X Y hXY
  obtain ⟨⟨-, x, y, hxy, rfl, rfl⟩, hdel⟩ := deleteEdges_adj.1 hXY
  change s y = s x
  rw [hs x y hxy, if_neg, add_zero]
  exact fun he => hdel (by
    simpa using congrArg (Sym2.map D.connectedComponentMk) (Set.mem_singleton_iff.1 he))

section

variable (hT : T.IsTree) (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
  (hDT : D ≤ T) (hD : ∀ (g : G) a b, D.Adj a b → D.Adj (g • a) (g • b))

include hadj hD in
/-- The contraction is invariant. -/
theorem contracted_adj_smul :
    letI := componentAction hD
    ∀ (g : G) A B, (T.map D.connectedComponentMk).Adj A B →
      (T.map D.connectedComponentMk).Adj (g • A) (g • B) := by
  let _ := componentAction hD
  rintro g A B ⟨hne, a, b, hab, rfl, rfl⟩
  exact ⟨fun h => hne (MulAction.injective g h), g • a, g • b, hadj g a b hab, rfl, rfl⟩

include hT hadj hDT hD in
/-- The stabiliser of an edge of the contraction is that of its lift. -/
theorem IsTree.stabilizer_inf_contracted {a b : α} (hab : T.Adj a b) (hne : ¬D.Reachable a b) :
    letI := componentAction hD
    stabilizer G (D.connectedComponentMk a) ⊓ stabilizer G (D.connectedComponentMk b) =
      stabilizer G a ⊓ stabilizer G b := by
  let _ := componentAction hD
  ext g
  refine ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨ha, hb⟩ => ⟨congrArg D.connectedComponentMk ha,
    congrArg D.connectedComponentMk hb⟩⟩
  obtain ⟨h1, h2⟩ := hT.contracted_unique hDT hab (hadj g a b hab)
    (ConnectedComponent.exact (mem_stabilizer_iff.1 ha).symm)
    (ConnectedComponent.exact (mem_stabilizer_iff.1 hb).symm) hne
  exact ⟨h1.symm, h2.symm⟩

include hT hadj hDT hD in
/-- The contraction has no inversions when the tree has none. -/
theorem IsTree.contracted_no_inversion
    (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a) :
    letI := componentAction hD
    ∀ (g : G) A B, (T.map D.connectedComponentMk).Adj A B → g • A = B → g • B ≠ A := by
  let _ := componentAction hD
  rintro g A B ⟨hne, a, b, hab, rfl, rfl⟩ h1 h2
  obtain ⟨h3, h4⟩ := hT.contracted_unique hDT hab.symm (hadj g a b hab)
    (ConnectedComponent.exact h1.symm) (ConnectedComponent.exact h2.symm)
    fun h => hne (ConnectedComponent.sound h.symm)
  exact hinv g a b hab h3.symm h4.symm

include hadj hD in
/-- Finitely many edges up to the group at a node of the contraction, when the tree has finitely
many orbits of nodes and finitely many edges at a node up to its stabiliser. -/
theorem exists_finite_contracted_neighbours [Finite (orbitRel.Quotient G α)]
    (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B) :
    letI := componentAction hD
    ∀ A : D.ConnectedComponent, ∃ B : Set D.ConnectedComponent, B.Finite ∧
      ∀ A', (T.map D.connectedComponentMk).Adj A A' → ∃ g : G, g • A = A ∧ g • A' ∈ B := by
  classical
  let _ := componentAction hD
  intro A
  choose F hF hFb using hloc
  let E : Set (α × α) := ⋃ q : orbitRel.Quotient G α, ({q.out} : Set α) ×ˢ F q.out
  have hE : E.Finite := Set.finite_iUnion fun q => (Set.finite_singleton _).prod (hF _)
  let r : α × α → D.ConnectedComponent := fun d =>
    if h : ∃ g : G, g • A = D.connectedComponentMk d.1 then
      h.choose⁻¹ • D.connectedComponentMk d.2 else A
  refine ⟨r '' E, hE.image r, ?_⟩
  rintro A' ⟨-, a, b, hab, ha, rfl⟩
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G α) a)
  simp only at hg
  obtain ⟨j, hj, hjB⟩ := hFb _ _ (hadj g a b hab)
  have he : (((⟦a⟧ : orbitRel.Quotient G α).out, j • g • b) : α × α) ∈ E :=
    Set.mem_iUnion.2 ⟨⟦a⟧, rfl, hg ▸ hjB⟩
  have hA : (j * g) • A = D.connectedComponentMk (⟦a⟧ : orbitRel.Quotient G α).out := by
    rw [← ha, ← hg]
    exact congrArg D.connectedComponentMk ((mul_smul j g a).trans hj)
  have hex : ∃ g : G, g • A = D.connectedComponentMk (⟦a⟧ : orbitRel.Quotient G α).out := ⟨_, hA⟩
  refine ⟨hex.choose⁻¹ * (j * g), by rw [mul_smul, hA, inv_smul_eq_iff, hex.choose_spec],
    _, he, ?_⟩
  simp only [r, dif_pos hex, mul_smul]
  rfl

include hT hadj hDT hD in
/-- A group fixing a component of each of two subgraphs of a tree that have no edge in common
fixes a node. -/
theorem IsTree.exists_fixed_of_two_components {D' : SimpleGraph α} (hDT' : D' ≤ T)
    (hD' : ∀ (g : G) a b, D'.Adj a b → D'.Adj (g • a) (g • b))
    (hdis : ∀ a b, D.Adj a b → ¬D'.Adj a b) (x y : α) :
    ∃ z : α, ∀ g : G, D.Reachable x (g • x) → D'.Reachable y (g • y) → g • z = z := by
  classical
  have hmove : ∀ {E : SimpleGraph α}, (∀ (g : G) (a b : α), E.Adj a b → E.Adj (g • a) (g • b)) →
      ∀ (g : G) {a b : α}, E.Reachable a b → E.Reachable (g • a) (g • b) := fun {E} h g {a b} hr =>
    hr.map (⟨(g • ·), fun e => h g _ _ e⟩ : E →g E)
  by_cases hmeet : ∃ z, D.Reachable x z ∧ D'.Reachable y z
  · obtain ⟨z, hxz, hyz⟩ := hmeet
    refine ⟨z, fun g hx hy => ?_⟩
    -- the path between two points of both components has an edge in each
    obtain ⟨p, hp⟩ := ((hxz.symm.trans hx).trans (hmove hD g hxz)).exists_isPath
    obtain ⟨q, hq⟩ := ((hyz.symm.trans hy).trans (hmove hD' g hyz)).exists_isPath
    have heq : p.mapLe hDT = q.mapLe hDT' := congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path z (g • z)).elim ⟨_, hp.mapLe hDT⟩ ⟨_, hq.mapLe hDT'⟩)
    by_contra hne
    obtain ⟨c, hc, hmem⟩ : ∃ c, D.Adj z c ∧ s(z, c) ∈ p.edges :=
      ⟨_, p.adj_snd (Walk.not_nil_of_ne (Ne.symm hne)),
        p.mk_start_snd_mem_edges (Walk.not_nil_of_ne (Ne.symm hne))⟩
    rw [← Walk.edges_mapLe_eq_edges hDT, heq, Walk.edges_mapLe_eq_edges] at hmem
    exact hdis _ _ hc (q.adj_of_mem_edges hmem)
  · -- the point of the first component nearest to the second point
    obtain ⟨z, hxz : D.Reachable x z, hmin⟩ :=
      exists_minimalFor_of_wellFoundedLT (fun a => D.Reachable x a) (fun a => T.dist a y)
        ⟨x, Reachable.refl x⟩
    obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist z y
    have honly : ∀ u ∈ w.support, D.Reachable x u → u = z := fun u hu hxu => by
      by_contra hne
      have h1 := Walk.length_dropUntil_lt_length hu hne
      have h2 : T.dist u y ≤ (w.dropUntil u hu).length := dist_le _
      have h3 : T.dist z y ≤ T.dist u y := hmin hxu (show T.dist u y ≤ T.dist z y by omega)
      omega
    have hzy : z ≠ y := fun h => hmeet ⟨z, hxz, h ▸ Reachable.refl z⟩
    have hnil : ¬w.Nil := Walk.not_nil_of_ne hzy
    refine ⟨z, fun g hx hy => ?_⟩
    have hgz : D.Reachable x (g • z) := hx.trans (hmove hD g hxz)
    let f : T →g T := ⟨(g • ·), fun h => hadj g _ _ h⟩
    obtain ⟨p, -⟩ := (hgz.symm.trans hxz).exists_isPath
    obtain ⟨q, -⟩ := hy.exists_isPath
    -- the first edge of the translated path lies on the old one
    have hpath : (w.map f).IsPath :=
      (Walk.isPath_of_length_eq_dist _ hw).map (MulAction.injective g)
    have hmem : s(g • z, g • w.snd) ∈ ((p.mapLe hDT).append (w.append (q.mapLe hDT'))).edges := by
      refine Walk.edges_toPath_subset_edges _ ?_
      rw [show (((p.mapLe hDT).append (w.append (q.mapLe hDT'))).toPath : T.Walk _ _) = w.map f from
        congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim _ ⟨_, hpath⟩),
        Walk.edges_map]
      exact List.mem_map.2 ⟨_, w.mk_start_snd_mem_edges hnil, rfl⟩
    simp only [Walk.edges_append, List.mem_append, Walk.edges_mapLe_eq_edges] at hmem
    rcases hmem with h | h | h
    · have h1 : D.Reachable z w.snd := by
        simpa using hmove hD g⁻¹ (p.adj_of_mem_edges h).reachable
      exact absurd (honly _ (w.getVert_mem_support 1) (hxz.trans h1)) (w.adj_snd hnil).ne'
    · exact honly _ (w.fst_mem_support_of_mem_edges h) hgz
    · exact absurd ⟨g • z, hgz, ⟨q.takeUntil _ (q.fst_mem_support_of_mem_edges h)⟩⟩ hmeet

end

end SimpleGraph
