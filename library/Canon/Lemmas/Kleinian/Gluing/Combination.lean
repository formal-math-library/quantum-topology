/-
Ping-pong on trees: combining groups along paired open sets.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction

/-!
# Combination along a tree

A group `W` acts on a tree, `ρ : W →* G` is a homomorphism to a group acting on a space, and every
oriented edge `(x, y)` has an open set `D x y`, equivariantly, disjoint from the set of the
reversed edge, and containing, but not densely, the sets of the edges that continue it.  Then an
element which moves an edge moves its set.  So `ρ` is injective when it is so on the stabiliser of
one edge, and its image is discrete when the image of a vertex stabiliser is.  This combines the
groups of a graph of groups in one step, amalgams and HNN extensions alike.

## Main results

* `KleinMaskitCombination.IsTreePairing.of_disjoint`: the hypotheses from discs and their
  complementary discs.
* `KleinMaskitCombination.IsTreePairing.injective`: the combined representation is injective.
* `KleinMaskitCombination.IsTreePairing.exists_nhd_one`,
  `KleinMaskitCombination.IsTreePairing.discreteTopology_range`: its image is discrete.
-/

open Filter Function Set SimpleGraph Topology

namespace KleinMaskitCombination

variable {V W G X : Type*} [Group W] [MulAction W V] [Group G] [MulAction G X]
  [TopologicalSpace X] {T : SimpleGraph V} {ρ : W →* G} {D : V → V → Set X}

/-- The hypotheses of combination along a tree. -/
structure IsTreePairing (T : SimpleGraph V) (ρ : W →* G) (D : V → V → Set X) : Prop where
  isTree : T.IsTree
  adj_smul : ∀ (w : W) {x y : V}, T.Adj x y → T.Adj (w • x) (w • y)
  smul_mem_iff : ∀ (w : W) {x y : V}, T.Adj x y →
    ∀ a : X, ρ w • a ∈ D (w • x) (w • y) ↔ a ∈ D x y
  isOpen : ∀ {x y : V}, T.Adj x y → IsOpen (D x y)
  nonempty : ∀ {x y : V}, T.Adj x y → (D x y).Nonempty
  disjoint : ∀ {x y : V}, T.Adj x y → Disjoint (D x y) (D y x)
  subset : ∀ {x y z : V}, T.Adj x y → T.Adj y z → x ≠ z → D y z ⊆ D x y
  not_subset_closure : ∀ {x y z : V}, T.Adj x y → T.Adj y z → x ≠ z →
    ¬ D x y ⊆ closure (D y z)

/-- The hypotheses of combination along a tree hold for regular open sets, those of opposite
orientations complementary up to their frontiers, those at one vertex disjoint, and no two
consecutive ones equal. -/
theorem IsTreePairing.of_disjoint (hT : T.IsTree)
    (hadj : ∀ (w : W) {x y : V}, T.Adj x y → T.Adj (w • x) (w • y))
    (hD : ∀ (w : W) {x y : V}, T.Adj x y →
      ∀ a : X, ρ w • a ∈ D (w • x) (w • y) ↔ a ∈ D x y)
    (hreg : ∀ {x y : V}, T.Adj x y → interior (closure (D x y)) = D x y)
    (hne : ∀ {x y : V}, T.Adj x y → (D x y).Nonempty)
    (hopp : ∀ {x y : V}, T.Adj x y → Disjoint (D x y) (D y x))
    (hdense : ∀ {x y : V}, T.Adj x y → Dense (D x y ∪ D y x))
    (hvert : ∀ {x y z : V}, T.Adj y x → T.Adj y z → x ≠ z → Disjoint (D y x) (D y z))
    (hdiff : ∀ {x y z : V}, T.Adj x y → T.Adj y z → x ≠ z → D y z ≠ D x y) :
    IsTreePairing T ρ D := by
  have hopen : ∀ {x y : V}, T.Adj x y → IsOpen (D x y) := fun h => hreg h ▸ isOpen_interior
  have hsub : ∀ {x y z : V}, T.Adj x y → T.Adj y z → x ≠ z → D y z ⊆ D x y := by
    intro x y z hxy hyz hxz
    rw [← hreg hxy]
    refine interior_maximal (fun a ha => ?_) (hopen hyz)
    rw [mem_closure_iff]
    intro o ho hao
    obtain ⟨b, ⟨hbo, hbz⟩, hb⟩ :=
      (hdense hxy).inter_open_nonempty _ (ho.inter (hopen hyz)) ⟨a, hao, ha⟩
    exact ⟨b, hbo, hb.resolve_right ((hvert hxy.symm hyz hxz).symm.notMem_of_mem_left hbz)⟩
  exact ⟨hT, hadj, hD, hopen, hne, hopp, hsub, fun hxy hyz hxz h => hdiff hxy hyz hxz
    (Subset.antisymm (hsub hxy hyz hxz)
      ((interior_maximal h (hopen hxy)).trans (hreg hyz).le))⟩

namespace IsTreePairing

variable (hP : IsTreePairing T ρ D)
include hP

/-- Two edges leaving one vertex have disjoint sets. -/
theorem disjoint_of_ne {x y z : V} (hy : T.Adj x y) (hz : T.Adj x z) (hyz : y ≠ z) :
    Disjoint (D x y) (D x z) :=
  (hP.disjoint hz).symm.mono_left (hP.subset hz.symm hy hyz.symm)

/-- The last edge of a path has its set inside that of an edge continuing the first one. -/
theorem exists_successor {x u : V} (p : T.Walk x u) (hp : p.IsPath) (hl : 2 ≤ p.length) :
    ∃ z, T.Adj p.snd z ∧ x ≠ z ∧ D p.penultimate u ⊆ D p.snd z := by
  induction p with
  | nil => simp at hl
  | @cons a b c h q ih =>
    have hne : ¬ q.Nil := fun hn => by
      have := hn.length_eq_zero
      simp only [Walk.length_cons] at hl
      omega
    have haz : a ≠ q.snd := fun he =>
      ((Walk.cons_isPath_iff h q).1 hp).2 (he ▸ q.getVert_mem_support 1)
    refine ⟨q.snd, by simpa using Walk.adj_snd hne, haz, ?_⟩
    rw [Walk.penultimate_cons_of_not_nil h q hne, Walk.snd_cons]
    by_cases hq : 2 ≤ q.length
    · obtain ⟨z, hz, hbz, hsub⟩ := ih hp.of_cons hq
      exact hsub.trans (hP.subset (Walk.adj_snd hne) hz hbz)
    · cases q with
      | nil => exact absurd Walk.Nil.nil hne
      | cons h' r =>
        cases r with
        | nil => simp
        | cons h'' s => simp at hq

/-- Along a path the set of the last edge lies strictly, and not densely, in that of the first. -/
theorem subset_of_isPath {x u : V} (p : T.Walk x u) (hp : p.IsPath) (hl : 2 ≤ p.length) :
    D p.penultimate u ⊆ D x p.snd ∧ ¬ D x p.snd ⊆ closure (D p.penultimate u) := by
  obtain ⟨z, hz, hxz, hsub⟩ := hP.exists_successor p hp hl
  have hn : ¬ p.Nil := fun hn => by have := hn.length_eq_zero; omega
  have hx : T.Adj x p.snd := Walk.adj_snd hn
  exact ⟨hsub.trans (hP.subset hx hz hxz),
    fun h => hP.not_subset_closure hx hz hxz (h.trans (closure_mono hsub))⟩

/-- A neighbour of an end of a path which lies on it is the second vertex. -/
theorem snd_eq_of_mem {x y a : V} (h : T.Adj x y) {p : T.Walk x a} (hp : p.IsPath)
    (hy : y ∈ p.support) : p.snd = y := by
  classical
  have he : p.takeUntil y hy = h.toWalk := congrArg Subtype.val
    ((hP.isTree.isAcyclic.subsingleton_path _ _).elim ⟨_, hp.takeUntil hy⟩
      ⟨h.toWalk, by simpa using h.ne⟩)
  cases p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hy
    exact absurd hy.symm h.ne
  | @cons _ b _ h' q =>
    have := congrArg Walk.snd he
    rw [Walk.snd_takeUntil h.ne.symm] at this
    simpa using this

/-- Two distinct edges are the first and the last edge of one path. -/
theorem exists_path_between {x y a b : V} (h : T.Adj x y) (h' : T.Adj a b)
    (hne : s(x, y) ≠ s(a, b)) :
    ∃ (u v : V) (p : T.Walk u v), p.IsPath ∧ 2 ≤ p.length ∧
      (u = x ∧ p.snd = y ∨ u = y ∧ p.snd = x) ∧
      (v = b ∧ p.penultimate = a ∨ v = a ∧ p.penultimate = b) := by
  classical
  obtain ⟨p, hp⟩ := (hP.isTree.connected.preconnected x a).exists_isPath
  obtain ⟨u, q, hq, hqn, hu⟩ : ∃ (u : V) (q : T.Walk u a), q.IsPath ∧ ¬ q.Nil ∧
      (u = x ∧ q.snd = y ∨ u = y ∧ q.snd = x) := by
    by_cases hy : y ∈ p.support
    · refine ⟨x, p, hp, fun hn => ?_, Or.inl ⟨rfl, hP.snd_eq_of_mem h hp hy⟩⟩
      rw [Walk.nil_iff_support_eq.1 hn, List.mem_singleton] at hy
      exact h.ne hy.symm
    · exact ⟨y, p.cons h.symm, (Walk.cons_isPath_iff _ _).2 ⟨hp, hy⟩, by simp, Or.inr ⟨rfl, by simp⟩⟩
  by_cases hb : b ∈ q.support
  · have hpen : q.penultimate = b := by
      have := hP.snd_eq_of_mem h' hq.reverse (by simpa using hb)
      simpa using this
    refine ⟨u, a, q, hq, ?_, hu, Or.inr ⟨rfl, hpen⟩⟩
    by_contra hl
    cases q with
    | nil => exact hqn Walk.Nil.nil
    | cons hh r =>
      cases r with
      | nil =>
        simp only [Walk.penultimate_cons_nil] at hpen
        simp only [Walk.snd_cons] at hu
        rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> subst hpen
        · exact hne Sym2.eq_swap
        · exact hne rfl
      | cons hh' s => simp at hl
  · refine ⟨u, b, q.concat h', hq.concat hb h', ?_, ?_, Or.inl ⟨rfl, by simp⟩⟩
    · rw [Walk.length_concat]
      have : q.length ≠ 0 := fun hl => hqn (Walk.length_eq_zero_iff.1 hl)
      omega
    · cases q with
      | nil => exact absurd Walk.Nil.nil hqn
      | cons hh r => simpa using hu

/-- Two edges with one set are one edge, with one orientation. -/
theorem eq_of_set_eq {x y a b : V} (h : T.Adj x y) (h' : T.Adj a b) (he : D a b = D x y) :
    a = x ∧ b = y := by
  by_cases hs : s(x, y) = s(a, b)
  · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd ((hP.disjoint h).eq_bot_of_le he.ge) (hP.nonempty h).ne_empty
  obtain ⟨u, v, p, hp, hl, hu, hv⟩ := hP.exists_path_between h h' hs
  obtain ⟨hsub, hnd⟩ := hP.subset_of_isPath p hp hl
  obtain ⟨hsub', hnd'⟩ := hP.subset_of_isPath p.reverse hp.reverse (by simpa using hl)
  rw [Walk.snd_reverse, Walk.penultimate_reverse] at hsub' hnd'
  exfalso
  rcases hu with ⟨rfl, hu⟩ | ⟨rfl, hu⟩ <;> rcases hv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;>
    rw [hu, hv] at hsub hnd hsub' hnd'
  · exact hnd (he ▸ subset_closure)
  · exact (hP.nonempty h'.symm).ne_empty
      ((hP.disjoint h').symm.eq_bot_of_le (hsub.trans he.ge))
  · exact (hP.nonempty h).ne_empty ((hP.disjoint h).eq_bot_of_le (he.ge.trans hsub))
  · exact hnd' (he ▸ subset_closure)

/-- An element which acts trivially fixes every edge. -/
theorem smul_eq_of_map_eq_one {w : W} (hw : ρ w = 1) {x y : V} (h : T.Adj x y) :
    w • x = x ∧ w • y = y :=
  hP.eq_of_set_eq h (hP.adj_smul w h) <| Set.ext fun a => by
    simpa [hw] using hP.smul_mem_iff w h a

/-- The combined representation is injective when it is injective on the stabiliser of one
edge. -/
theorem injective {x y : V} (h : T.Adj x y)
    (hinj : ∀ w : W, w • x = x → w • y = y → ρ w = 1 → w = 1) : Injective ρ :=
  (injective_iff_map_eq_one ρ).2 fun w hw =>
    hinj w (hP.smul_eq_of_map_eq_one hw h).1 (hP.smul_eq_of_map_eq_one hw h).2 hw

section Discrete

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Near the identity the image contains only images of elements fixing a given edge. -/
theorem exists_nhd_one (horbit : ∀ a : X, Continuous fun g : G => g • a) {x y : V}
    (h : T.Adj x y) :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ w : W, ρ w ∈ U → w • x = x ∧ w • y = y := by
  obtain ⟨p, p', N, N', hpN, hp', hN, hN', hpD, hp'D, hsep⟩ :
      ∃ (p p' : X) (N N' : Set X), p ∈ N ∧ p' ∈ N' ∧ IsOpen N ∧ IsOpen N' ∧ p ∈ D x y ∧
        p' ∈ D x y ∧ ∀ z, T.Adj y z → x ≠ z → ∀ c ∈ N, ∀ c' ∈ N', c ∈ D y z → c' ∉ D y z := by
    by_cases hz : ∃ z, T.Adj y z ∧ x ≠ z
    · obtain ⟨z₀, hz₀, hxz₀⟩ := hz
      obtain ⟨p, hp⟩ := hP.nonempty hz₀
      obtain ⟨p', hp', hp''⟩ := not_subset.1 (hP.not_subset_closure h hz₀ hxz₀)
      refine ⟨p, p', D y z₀, (closure (D y z₀))ᶜ, hp, hp'', hP.isOpen hz₀,
        isClosed_closure.isOpen_compl, hP.subset h hz₀ hxz₀ hp, hp',
        fun z hz _ c hc c' hc' hcz => ?_⟩
      rcases eq_or_ne z z₀ with rfl | hne
      · exact fun hc'' => hc' (subset_closure hc'')
      · exact absurd hc ((hP.disjoint_of_ne hz hz₀ hne).le_bot ⟨hcz, ·⟩)
    · obtain ⟨p, hp⟩ := hP.nonempty h
      exact ⟨p, p, univ, univ, trivial, trivial, isOpen_univ, isOpen_univ, hp, hp,
        fun z hz' hxz => absurd ⟨z, hz', hxz⟩ hz⟩
  obtain ⟨q, hq⟩ := hP.nonempty h.symm
  let O : Set G := (· • p) ⁻¹' (D x y ∩ N) ∩ (· • p') ⁻¹' N' ∩ (· • q) ⁻¹' D y x
  have hO : IsOpen O := ((((hP.isOpen h).inter hN).preimage (horbit p)).inter
    (hN'.preimage (horbit p'))).inter ((hP.isOpen h.symm).preimage (horbit q))
  have hO1 : (1 : G) ∈ O := by simp [O, hpD, hpN, hp', hq]
  -- an element near the identity does not carry the edge forwards
  have key : ∀ w : W, ρ w ∈ O → ∀ {u v : V} (r : T.Walk u v), r.IsPath → 2 ≤ r.length →
      u = x → r.snd = y → v = w • y → r.penultimate = w • x → False := by
    rintro w ⟨⟨⟨-, hwN⟩, hwN'⟩, -⟩ u v r hr hl rfl hs rfl hpen
    obtain ⟨z, hz, huz, hsub⟩ := hP.exists_successor r hr hl
    rw [hpen] at hsub
    rw [hs] at hz hsub
    exact hsep z hz huz _ hwN _ hwN' (hsub ((hP.smul_mem_iff w h p).2 hpD))
      (hsub ((hP.smul_mem_iff w h p').2 hp'D))
  refine ⟨O ∩ (·⁻¹) ⁻¹' O, hO.inter (hO.preimage continuous_inv), ⟨hO1, by simpa using hO1⟩,
    fun w ⟨hw, hw'⟩ => ?_⟩
  obtain ⟨⟨⟨hwp, -⟩, -⟩, hwq⟩ := id hw
  have hinv : ρ w⁻¹ ∈ O := by rw [map_inv]; exact hw'
  by_cases hs : s(x, y) = s(w • x, w • y)
  · rcases Sym2.eq_iff.1 hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨hx.symm, hy.symm⟩
    · have hh := (hP.smul_mem_iff w h p).2 hpD
      rw [← hx, ← hy] at hh
      exact absurd hh ((hP.disjoint h).notMem_of_mem_left hwp)
  obtain ⟨u, v, r, hr, hl, hu, hv⟩ := hP.exists_path_between h (hP.adj_smul w h) hs
  obtain ⟨hsub, -⟩ := hP.subset_of_isPath r hr hl
  exfalso
  rcases hu with ⟨hu₀, hu⟩ | ⟨hu₀, hu⟩ <;> rcases hv with ⟨hv₀, hv⟩ | ⟨hv₀, hv⟩ <;>
    subst u v <;> rw [hu, hv] at hsub
  · exact key w hw r hr hl rfl hu rfl hv
  · exact (hP.disjoint h).notMem_of_mem_left
      (hsub ((hP.smul_mem_iff w h.symm q).2 hq)) hwq
  · exact (hP.disjoint h).notMem_of_mem_left hwp
      (hsub ((hP.smul_mem_iff w h p).2 hpD))
  · let act : T →g T := ⟨(w⁻¹ • ·), fun h' => hP.adj_smul w⁻¹ h'⟩
    refine key w⁻¹ hinv (r.reverse.map act)
      (hr.reverse.map (MulAction.injective w⁻¹)) (by simpa using hl) (inv_smul_smul w x) ?_ rfl ?_
    · rw [Walk.snd, Walk.getVert_map, ← Walk.snd, Walk.snd_reverse, hv]
      exact inv_smul_smul w y
    · rw [Walk.penultimate, Walk.length_map, Walk.getVert_map, ← Walk.penultimate,
        Walk.penultimate_reverse, hu]
      rfl

/-- The image is discrete when the image of the stabiliser of one vertex is. -/
theorem discreteTopology_range (horbit : ∀ a : X, Continuous fun g : G => g • a) {x y : V}
    (h : T.Adj x y) [DiscreteTopology ((MulAction.stabilizer W x).map ρ)] :
    DiscreteTopology ρ.range := by
  obtain ⟨U, hU, hU1, hUx⟩ := hP.exists_nhd_one horbit h
  obtain ⟨O, hO, hOeq⟩ :=
    isOpen_induced_iff.mp (isOpen_discrete ({1} : Set ((MulAction.stabilizer W x).map ρ)))
  have hO1 : (1 : G) ∈ O := by
    have : (1 : (MulAction.stabilizer W x).map ρ) ∈ Subtype.val ⁻¹' O := hOeq ▸ mem_singleton _
    simpa using this
  refine discreteTopology_iff_isOpen_singleton_one.mpr
    (isOpen_induced_iff.mpr ⟨U ∩ O, hU.inter hO, Set.ext fun g => ⟨fun hg => ?_, ?_⟩⟩)
  · obtain ⟨w, hw⟩ := g.2
    have hmem : (g : G) ∈ (MulAction.stabilizer W x).map ρ :=
      ⟨w, (hUx w (hw ▸ hg.1)).1, hw⟩
    have hg1 : (⟨g, hmem⟩ : (MulAction.stabilizer W x).map ρ) ∈ ({1} : Set _) := hOeq ▸ hg.2
    exact Subtype.ext (by simpa using congrArg Subtype.val (mem_singleton_iff.mp hg1) : (g : G) = 1)
  · rintro rfl
    exact ⟨hU1, hO1⟩

end Discrete

/-- Open sets left over at two vertices do not meet when the sets of the two orientations of
each edge fill a dense set. -/
theorem eq_of_inter_nonempty (hd : ∀ {a b : V}, T.Adj a b → Dense (D a b ∪ D b a)) {x u : V}
    {O O' : Set X} (hO : IsOpen O) (hO' : IsOpen O') (hOD : ∀ y, T.Adj x y → Disjoint O (D x y))
    (hOD' : ∀ y, T.Adj u y → Disjoint O' (D u y)) (hne : (O ∩ O').Nonempty) : x = u := by
  by_contra hxu
  obtain ⟨p, hp⟩ := (hP.isTree.connected.preconnected u x).exists_isPath
  have hn : ¬ p.Nil := fun hn => hxu hn.eq.symm
  have hlast : T.Adj p.penultimate x := Walk.adj_penultimate hn
  have hsub : D p.penultimate x ⊆ D u p.snd := by
    by_cases hl : 2 ≤ p.length
    · exact (hP.subset_of_isPath p hp hl).1
    · cases p with
      | nil => exact absurd rfl hxu
      | cons h' r =>
        cases r with
        | nil => simp
        | cons h'' s => simp at hl
  obtain ⟨c, hc', hc⟩ := (hd hlast).inter_open_nonempty _ (hO.inter hO') hne |>.imp
    fun c hc => (⟨hc.2, hc.1⟩ : _ ∧ c ∈ O ∩ O')
  rcases hc' with hc' | hc'
  · exact (hOD' _ (Walk.adj_snd hn)).notMem_of_mem_left hc.2 (hsub hc')
  · exact (hOD _ hlast.symm).notMem_of_mem_left hc.1 hc'

/-- An element without fixed vertex which inverts no edge carries some edge forwards along its
axis. -/
theorem exists_axis {w : W} (hfix : ∀ x : V, w • x ≠ x)
    (hinv : ∀ x y : V, T.Adj x y → ¬ (w • x = y ∧ w • y = x)) :
    ∃ x y : V, T.Adj x y ∧ D (w • x) (w • y) ⊆ D x y ∧ D y x ⊆ D (w • y) (w • x) := by
  classical
  have hne : ∃ m, ∃ x : V, T.dist x (w • x) = m :=
    ⟨_, hP.isTree.connected.nonempty.some, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hne
  obtain ⟨p, hp, hpl⟩ := hP.isTree.connected.exists_path_of_dist x (w • x)
  have hn : ¬ p.Nil := fun hn => hfix x hn.eq.symm
  have hxy : T.Adj x p.snd := Walk.adj_snd hn
  by_cases hy : w • p.snd ∈ p.support
  · exfalso
    have hmin' : ∀ z, p.length ≤ T.dist z (w • z) := fun z => by
      rw [hpl, hx]; exact Nat.find_min' hne ⟨z, rfl⟩
    have hpen : p.penultimate = w • p.snd := by
      have := hP.snd_eq_of_mem (hP.adj_smul w hxy) hp.reverse (by simpa using hy)
      simpa using this
    generalize hwx : w • x = u at p
    cases p with
    | nil => exact hfix x hwx
    | @cons _ b _ h' r =>
      cases r with
      | nil =>
        simp only [Walk.penultimate_cons_nil, Walk.snd_cons] at hpen
        exact hinv _ _ h' ⟨hwx, hpen.symm⟩
      | cons h'' s =>
        rw [Walk.penultimate_cons_of_not_nil _ _ (by simp), Walk.snd_cons] at hpen
        have hlt := Walk.length_dropLast_add_one (p := Walk.cons h'' s) (by simp)
        have hd := dist_le (((Walk.cons h'' s).dropLast).copy rfl hpen)
        have hm := hmin' b
        simp only [Walk.length_copy, Walk.length_cons] at hd hlt hm
        omega
  · have hq := hp.concat hy (hP.adj_smul w hxy)
    have hl : 2 ≤ (p.concat (hP.adj_smul w hxy)).length := by
      have : p.length ≠ 0 := fun hl => hn (Walk.length_eq_zero_iff.1 hl)
      rw [Walk.length_concat]
      omega
    have hs : (p.concat (hP.adj_smul w hxy)).snd = p.snd := by
      rw [Walk.concat_eq_append, Walk.snd, Walk.getVert_append', if_pos]
      have : p.length ≠ 0 := fun hl => hn (Walk.length_eq_zero_iff.1 hl)
      omega
    obtain ⟨hsub, -⟩ := hP.subset_of_isPath _ hq hl
    obtain ⟨hsub', -⟩ := hP.subset_of_isPath _ hq.reverse (by simpa using hl)
    rw [Walk.penultimate_concat, hs] at hsub
    rw [Walk.snd_reverse, Walk.penultimate_reverse, Walk.penultimate_concat, hs] at hsub'
    exact ⟨x, p.snd, hxy, hsub, hsub'⟩

end IsTreePairing

end KleinMaskitCombination
