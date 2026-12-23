/-
Nodes and arrows of the `m`-triangulations of a surface.
-/
import Canon.FareySet.SignedAdjacency
import Canon.Lemmas.FareySet.SurfaceFaceCount
import Canon.Lemmas.FareySet.SurfaceFeed
import Mathlib.Data.Sym.NatCard

/-!
# The nodes of the `m`-triangulations

Every edge of an ideal triangulation carries `m - 1` nodes of its `m`-triangulation and every face
`(m - 1).choose 2` further ones.  For `m = 2` the nodes are the edges, and the arrows are the
corners between them.

## Main results

* `FurtherTheory.ncard_node_support`: the number of nodes with given vertices.
* `FurtherTheory.exists_equiv_node_two`: the feed for `m = 2`.
-/

namespace FurtherTheory

open FareySet FareySet.IdealTriangulation

/-- The multisets of size `m` whose support is a given finite set `F` with at least two members
are as many as the choices of `|F| - 1` out of `m - 1` things. -/
theorem ncard_sym_support {C : Type*} (F : Finset C) (hF : 2 ≤ F.card) (m : ℕ) :
    {s : Sym C m | ∀ c, c ∈ s ↔ c ∈ F}.ncard = (m - 1).choose (F.card - 1) := by
  classical
  rcases lt_or_ge m F.card with hm | hm
  · rw [Nat.choose_eq_zero_of_lt (by omega), Set.ncard_eq_zero (s := _) (hs := ?_)]
    · refine Set.eq_empty_of_forall_notMem fun s hs => ?_
      have : F ⊆ s.1.toFinset := fun c hc => Multiset.mem_toFinset.2 ((hs c).2 hc)
      have h1 := (Finset.card_le_card this).trans (Multiset.toFinset_card_le _)
      have h2 : s.1.card = m := s.2
      omega
    · refine (Finset.finite_toSet (F.sym m)).subset fun s hs => ?_
      exact Finset.mem_coe.2 (Finset.mem_sym_iff.2 fun c hc => (hs c).1 hc)
  · let f : Sym F (m - F.card) → Sym C m := fun t =>
      ⟨F.val + t.1.map Subtype.val, by
        have h2 : t.1.card = m - F.card := t.2
        rw [Multiset.card_add, Multiset.card_map, h2, Finset.card_val]
        omega⟩
    have hf : Function.Injective f := fun t t' h => Subtype.ext
      (Multiset.map_injective Subtype.val_injective (add_left_cancel (congrArg Subtype.val h)))
    have hr : {s : Sym C m | ∀ c, c ∈ s ↔ c ∈ F} = Set.range f := by
      ext s
      constructor
      · intro hs
        have hle : F.val ≤ s.1 := (Multiset.le_iff_subset F.nodup).2 fun c hc => (hs c).2 hc
        obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 hle
        have hmem : ∀ c ∈ u, c ∈ F := fun c hc =>
          (hs c).1 (show c ∈ s.1 from hu ▸ Multiset.mem_add.2 (Or.inr hc))
        refine ⟨⟨u.attach.map fun c => ⟨c.1, hmem c.1 c.2⟩, ?_⟩, Subtype.ext ?_⟩
        · have h2 : s.1.card = m := s.2
          rw [hu, Multiset.card_add, Finset.card_val] at h2
          rw [Multiset.card_map, Multiset.card_attach]
          omega
        · show F.val + Multiset.map _ (Multiset.map _ _) = s.1
          rw [Multiset.map_map, hu]
          exact congrArg _ (Multiset.attach_map_val u)
      · rintro ⟨t, rfl⟩ c
        show c ∈ F.val + t.1.map Subtype.val ↔ _
        rw [Multiset.mem_add]
        constructor
        · rintro (h | h)
          · exact h
          · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 h
            exact x.2
        · exact Or.inl
    rw [hr, Set.ncard_range_of_injective hf, Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card,
      Fintype.card_coe, Nat.add_sub_cancel' hm]
    exact Nat.choose_symm_of_eq_add (by omega)

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι} {m : ℕ}

/-- Let `F` be the set of the vertices of an edge or of a face.  The nodes with a lift whose
members are exactly those of `F` are as many as the choices of `|F| - 1` out of `m - 1`
things. -/
theorem ncard_node_support {v x y : C} (h : IsCorner T.label v x y) (F : Finset C)
    (hF : 2 ≤ F.card) (hv : ∀ c ∈ F, c = v ∨ c = x ∨ c = y) (m : ℕ) :
    {z : Node T m | ∃ s ∈ z.1, ∀ c, c ∈ s ↔ c ∈ F}.ncard = (m - 1).choose (F.card - 1) := by
  have := T.isFareyAction
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hF
  have hnode : ∀ s : Sym C m, (∀ c, c ∈ s ↔ c ∈ F) → IsLiftedNode T s := fun s hs =>
    ⟨⟨v, x, y, h, fun c hc => hv c ((hs c).1 hc)⟩, a, (hs a).2 ha, b, (hs b).2 hb, hab⟩
  rw [← ncard_sym_support F hF m]
  symm
  refine Set.ncard_congr (fun s hs => ⟨_, s, hnode s hs, rfl⟩) ?_ ?_ ?_
  · exact fun s hs => ⟨s, ⟨1, by simp⟩, hs⟩
  · intro s t hs ht hst
    have hmem : s ∈ (⟨_, t, hnode t ht, rfl⟩ : Node T m).1 := by
      rw [← hst]
      exact ⟨1, by simp⟩
    obtain ⟨g, hg⟩ := hmem
    have hg1 : g = 1 := by
      refine eq_one_of_smul_mem_of_finite F.finite_toSet (fun c hc => ?_) ha hb hab
      refine (hs _).1 ?_
      rw [← hg]
      exact Sym.mem_map.2 ⟨c, (ht c).2 hc, rfl⟩
    rw [← hg, hg1]
    simp
  · rintro ⟨z, s, hs, rfl⟩ ⟨_, ⟨g, rfl⟩, ht⟩
    refine ⟨s.map (g • ·), ht, Subtype.ext ?_⟩
    ext t
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k * g, by simp [Sym.map_map, mul_smul]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k * g⁻¹, by simp [Sym.map_map, mul_smul]⟩

/-- Every lifted edge is a side of a lifted face. -/
theorem exists_isCorner_of_isEdge {a b : C} (h : T.IsEdge s(a, b)) :
    ∃ z, IsCorner T.label a b z ∨ IsCorner T.label b a z := by
  obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
    obtain ⟨u, v, w, huv, hvw, huw⟩ := T.exists_three
    by_contra hcon
    push Not at hcon
    have key : ∀ c, c = a ∨ c = b := fun c => or_iff_not_imp_left.2 (hcon c)
    rcases key u with hu | hu <;> rcases key v with hv | hv <;> rcases key w with hw | hw <;>
      simp_all
  rcases sbtw_or_sbtw hca.symm h.ne hcb with hs | hs
  · obtain ⟨z, hz, h1, h2⟩ := T.exists_face h hs
    exact ⟨z, Or.inr ⟨hz.cyclic_right, T.isEdge_comm.1 h, h1, h2⟩⟩
  · obtain ⟨z, hz, h1, h2⟩ := T.exists_face (T.isEdge_comm.1 h) hs.cyclic_left
    exact ⟨z, Or.inl ⟨hz.cyclic_right, h, h1, h2⟩⟩

/-- The node of an edge in the `2`-triangulation: the midpoint, with the two ends of any lift as
members. -/
theorem exists_node_two (T : IdealTriangulation G p cusp ι) (i : ι) :
    ∃ z : Node T 2, ∀ s : Sym C 2,
      s ∈ z.1 ↔ ∃ a b, (s : Multiset C) = {a, b} ∧ T.label s(a, b) = some i := by
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ a b =>
    have he := T.isEdge_of_label_eq_some hs
    have hn : IsLiftedNode T (⟨{a, b}, rfl⟩ : Sym C 2) := by
      refine ⟨?_, a, ?_, b, ?_, he.ne⟩
      · obtain ⟨z, hz | hz⟩ := exists_isCorner_of_isEdge he
        · exact ⟨a, b, z, hz, fun c hc => by
            have : c ∈ ({a, b} : Multiset C) := hc
            simp at this
            tauto⟩
        · exact ⟨b, a, z, hz, fun c hc => by
            have : c ∈ ({a, b} : Multiset C) := hc
            simp at this
            tauto⟩
      · show a ∈ ({a, b} : Multiset C)
        simp
      · show b ∈ ({a, b} : Multiset C)
        simp
    refine ⟨⟨_, _, hn, rfl⟩, fun s => ⟨?_, ?_⟩⟩
    · rintro ⟨g, rfl⟩
      refine ⟨g • a, g • b, ?_, ?_⟩
      · show Multiset.map _ {a, b} = _
        simp
      · rw [← hs, ← T.label_smul g s(a, b), Sym2.map_mk]
    · rintro ⟨c, d, hs', hl⟩
      obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i hs hl
      refine ⟨g, Subtype.ext ?_⟩
      show Multiset.map _ {a, b} = (s : Multiset C)
      rw [hs']
      rw [Sym2.map_mk, Sym2.eq_iff] at hg
      rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, h1, h2]
        exact Multiset.pair_comm d c

/-- Two nodes with a common lift are equal. -/
theorem node_eq_of_mem {z w : Node T m} {s : Sym C m} (hz : s ∈ z.1) (hw : s ∈ w.1) : z = w := by
  obtain ⟨_, t, ht₀, rfl⟩ := z
  obtain ⟨_, u, hu₀, rfl⟩ := w
  obtain ⟨g, rfl⟩ := hz
  obtain ⟨k, hk⟩ := hw
  have ht : t = u.map ((g⁻¹ * k) • ·) := by
    have := congrArg (Sym.map (g⁻¹ • ·)) hk
    simpa [Sym.map_map, Function.comp_def, mul_smul] using this.symm
  refine Subtype.ext (Set.ext fun s => ?_)
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l * (g⁻¹ * k), by simp [ht, Sym.map_map, mul_smul]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l * (g⁻¹ * k)⁻¹, by simp [ht, Sym.map_map, mul_smul]⟩

/-- Two pairs are equal as multisets when they are equal up to order. -/
theorem pair_eq_pair_iff {α : Type*} {a b c d : α} :
    ({a, b} : Multiset α) = {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  constructor
  · intro h
    rcases Multiset.cons_eq_cons.1 h with ⟨h1, h2⟩ | ⟨-, u, h1, h2⟩
    · exact Or.inl ⟨h1, Multiset.singleton_inj.1 h2⟩
    · have hu : u = 0 := by
        have := congrArg Multiset.card h1
        simpa using this.symm
      subst hu
      exact Or.inr ⟨(Multiset.singleton_inj.1 h2).symm, Multiset.singleton_inj.1 h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Multiset.pair_comm a b

/-- The nodes of the `2`-triangulation are the edges, and its arrows are the corners between
them. -/
theorem exists_equiv_node_two (T : IdealTriangulation G p cusp ι) :
    ∃ e : ι ≃ Node T 2,
      (∀ (i : ι) (s : Sym C 2), s ∈ (e i).1 ↔
        ∃ a b, (s : Multiset C) = {a, b} ∧ T.label s(a, b) = some i) ∧
      ∀ i j, arrowCount T (e i) (e j) = T.cornerCount i j := by
  choose f hf using exists_node_two T
  have hinj : Function.Injective f := fun i j hij => by
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a b =>
      have h1 : (⟨{a, b}, rfl⟩ : Sym C 2) ∈ (f i).1 := (hf i _).2 ⟨a, b, rfl, hs⟩
      rw [hij] at h1
      obtain ⟨c, d, hcd, hl⟩ := (hf j _).1 h1
      have h2 : s(a, b) = s(c, d) := Sym2.eq_iff.2 (pair_eq_pair_iff.1 hcd)
      rw [h2, hl] at hs
      exact (Option.some_injective _ hs).symm
  have hsurj : Function.Surjective f := by
    rintro ⟨_, s, hs, rfl⟩
    obtain ⟨⟨v, x, y, ⟨-, h1, h2, h3⟩, hv⟩, a, ha, b, hb, hab⟩ := id hs
    have hsab : (s : Multiset C) = {a, b} := by
      obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem (show a ∈ (s : Multiset C) from ha)
      have hb' : b ∈ u := by
        have : b ∈ (s : Multiset C) := hb
        rw [hu, Multiset.mem_cons] at this
        exact this.resolve_left hab.symm
      obtain ⟨w, hw⟩ := Multiset.exists_cons_of_mem hb'
      have hcard : Multiset.card (s : Multiset C) = 2 := s.2
      rw [hu, hw] at hcard ⊢
      have hw0 : w = 0 := by simpa using hcard
      rw [hw0]
      rfl
    obtain ⟨i, hi⟩ : ∃ i, T.label s(a, b) = some i := by
      refine T.isEdge_iff_exists.1 ?_
      have e1 : T.IsEdge s(v, x) := h1
      have e2 : T.IsEdge s(x, y) := h2
      have e3 : T.IsEdge s(y, v) := h3
      have e1' := T.isEdge_comm.1 e1
      have e2' := T.isEdge_comm.1 e2
      have e3' := T.isEdge_comm.1 e3
      rcases hv a ha with rfl | rfl | rfl <;> rcases hv b hb with rfl | rfl | rfl <;>
        first | assumption | exact absurd rfl hab
    exact ⟨i, node_eq_of_mem ((hf i s).2 ⟨a, b, hsab, hi⟩) ⟨1, by simp⟩⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf, fun i j => ?_⟩
  show arrowCount T (f i) (f j) = _
  have himg : {q : Sym C 2 × Sym C 2 | q.1 ∈ (f i).1 ∧ q.2 ∈ (f j).1 ∧ IsLiftedArrow T q.1 q.2} =
      (fun c : C × C × C => ((⟨{c.1, c.2.1}, rfl⟩, ⟨{c.1, c.2.2}, rfl⟩) : Sym C 2 × Sym C 2)) ''
        T.cornerSet i j := by
    ext ⟨s, t⟩
    constructor
    · rintro ⟨hs, ht, v, x, y, k, ⟨h0, -, h2, -⟩, -, hv, h4, h5⟩
      obtain rfl : k = {v} := by
        have hcard : Multiset.card (s : Multiset C) = 2 := s.2
        rw [h4, Multiset.card_cons, Nat.succ_inj, Multiset.card_eq_one] at hcard
        obtain ⟨a, rfl⟩ := hcard
        rw [Multiset.mem_singleton.1 hv]
      replace h4 : (s : Multiset C) = {v, x} := h4.trans (Multiset.pair_comm x v)
      replace h5 : (t : Multiset C) = {v, y} := h5.trans (Multiset.pair_comm y v)
      obtain ⟨a, b, hab, hi⟩ := (hf i s).1 hs
      obtain ⟨c, d, hcd, hj⟩ := (hf j t).1 ht
      refine ⟨(v, x, y), ⟨h0, ?_, ?_, h2⟩, Prod.ext (Subtype.ext h4.symm) (Subtype.ext h5.symm)⟩
      · rw [← hi]
        exact congrArg _ (Sym2.eq_iff.2 (pair_eq_pair_iff.1 (h4.symm.trans hab)))
      · rw [← hj]
        exact congrArg _ (Sym2.eq_iff.2 (pair_eq_pair_iff.1 (h5.symm.trans hcd)))
    · rintro ⟨⟨v, x, y⟩, ⟨h0, h1, h2, h3⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨(hf i _).2 ⟨v, x, rfl, h1⟩, (hf j _).2 ⟨v, y, rfl, h2⟩, v, x, y, {v},
        ⟨h0, T.isEdge_of_label_eq_some h1, h3, ?_⟩, by simp, by simp, Multiset.pair_comm v x,
        Multiset.pair_comm v y⟩
      exact T.isEdge_comm.1 (T.isEdge_of_label_eq_some h2)
  rw [arrowCount, himg, Set.image_image, cornerCount]
  refine Set.ncard_image_eq_of_forall_eq_iff ?_
  rintro ⟨v, x, y⟩ ⟨h0, -⟩ ⟨v', x', y'⟩ ⟨h0', -⟩
  rw [Quotient.eq]
  constructor
  · intro h
    have hmem : ((⟨{v, x}, rfl⟩, ⟨{v, y}, rfl⟩) : Sym C 2 × Sym C 2) ∈ Set.range fun g : G =>
        ((Sym.map (g • ·) ⟨{v', x'}, rfl⟩, Sym.map (g • ·) ⟨{v', y'}, rfl⟩) :
          Sym C 2 × Sym C 2) := by
      rw [← h]
      exact ⟨1, by simp⟩
    obtain ⟨g, hg⟩ := hmem
    obtain ⟨h1, h2⟩ := Prod.mk.inj hg
    have h1' : ({g • v', g • x'} : Multiset C) = {v, x} := congrArg Subtype.val h1
    have h2' : ({g • v', g • y'} : Multiset C) = {v, y} := congrArg Subtype.val h2
    have hxy : x ≠ y := by
      rintro rfl
      exact sbtw_irrefl_right h0
    refine ⟨g, ?_⟩
    show (g • v', g • x', g • y') = (v, x, y)
    rcases pair_eq_pair_iff.1 h1' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases pair_eq_pair_iff.1 h2' with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · rw [e1, e2, e4]
    · exact absurd (e1.symm.trans e3) (by rintro rfl; exact sbtw_irrefl_left_right h0)
    · exact absurd (e3.symm.trans e1) (by rintro rfl; exact sbtw_irrefl_left h0)
    · exact absurd (e1.symm.trans e3) hxy
  · rintro ⟨g, hg⟩
    obtain ⟨rfl, rfl, rfl⟩ : v = g • v' ∧ x = g • x' ∧ y = g • y' := by
      have := hg.symm
      simpa using this
    ext q
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k * g, by simp [mul_smul]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k * g⁻¹, by simp [mul_smul]⟩

/-- Over a surface which is its own universal cover, as a polygon is, the nodes are the lifted
nodes. -/
theorem ncard_node_of_subsingleton [Subsingleton G] (P : Sym C m → Prop) :
    {x : Node T m | ∃ s ∈ x.1, P s}.ncard = {s | IsLiftedNode T s ∧ P s}.ncard := by
  have hr : ∀ s : Sym C m, (Set.range fun g : G => s.map (g • ·)) = {s} := fun s => by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp⟩, ?_⟩
    rintro _ ⟨g, rfl⟩
    rw [Subsingleton.elim g 1]
    simp
  refine (Set.ncard_congr (fun s hs => ⟨_, s, hs.1, rfl⟩) ?_ ?_ ?_).symm
  · exact fun s hs => ⟨s, ⟨1, by simp⟩, hs.2⟩
  · intro s t hs ht hst
    have := congrArg Subtype.val hst
    simpa [hr] using this
  · rintro ⟨_, t, ht, rfl⟩ ⟨s, hs, hP⟩
    obtain rfl : s = t := by simpa [hr] using hs
    exact ⟨s, ⟨ht, hP⟩, rfl⟩

/-- Over a surface which is its own universal cover there is at most one arrow from a node to
another, and there is one if there is a lifted one. -/
theorem arrowCount_of_subsingleton [Subsingleton G] {x y : Node T m} {s t : Sym C m}
    (hs : s ∈ x.1) (ht : t ∈ y.1) [Decidable (IsLiftedArrow T s t)] :
    arrowCount T x y = if IsLiftedArrow T s t then 1 else 0 := by
  have hx : ∀ u, u ∈ x.1 → u = s := fun u hu => by
    obtain ⟨_, v, hv, rfl⟩ := x
    obtain ⟨g, rfl⟩ := hs
    obtain ⟨k, rfl⟩ := hu
    rw [Subsingleton.elim g k]
  have hy : ∀ u, u ∈ y.1 → u = t := fun u hu => by
    obtain ⟨_, v, hv, rfl⟩ := y
    obtain ⟨g, rfl⟩ := ht
    obtain ⟨k, rfl⟩ := hu
    rw [Subsingleton.elim g k]
  have key : {q : Sym C m × Sym C m | q.1 ∈ x.1 ∧ q.2 ∈ y.1 ∧ IsLiftedArrow T q.1 q.2} =
      {q | q = (s, t) ∧ IsLiftedArrow T s t} := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨hu, hv, h⟩
      obtain rfl := hx u hu
      obtain rfl := hy v hv
      exact ⟨rfl, h⟩
    · rintro ⟨h, h'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨hs, ht, h'⟩
  rw [arrowCount, key]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- An arrow starting at a given lifted node. -/
theorem isLiftedArrow_iff [DecidableEq C] {s t : Sym C m} : IsLiftedArrow T s t ↔
    ∃ v x y : C, IsCorner T.label v x y ∧ (∀ c ∈ (s : Multiset C), c = v ∨ c = x ∨ c = y) ∧
      x ∈ (s : Multiset C) ∧ v ∈ (s : Multiset C).erase x ∧
        (t : Multiset C) = y ::ₘ (s : Multiset C).erase x := by
  constructor
  · rintro ⟨v, x, y, k, h, hk, hv, hs, ht⟩
    have hs' : (s : Multiset C).erase x = k := by rw [hs, Multiset.erase_cons_head]
    refine ⟨v, x, y, h, fun c hc => ?_, hs ▸ Multiset.mem_cons_self _ _, hs' ▸ hv, hs' ▸ ht⟩
    rw [hs, Multiset.mem_cons] at hc
    exact hc.elim (fun hc => Or.inr (Or.inl hc)) (hk c)
  · rintro ⟨v, x, y, h, hc, hx, hv, ht⟩
    exact ⟨v, x, y, _, h, fun c hc' => hc c (Multiset.mem_of_mem_erase hc'), hv,
      (Multiset.cons_erase hx).symm, ht⟩

/-- Over finitely many cusps it is decidable whether there is an arrow. -/
instance decidableIsLiftedArrow [Fintype C] [DecidableEq C]
    [∀ v x y : C, Decidable (IsCorner T.label v x y)] (s t : Sym C m) :
    Decidable (IsLiftedArrow T s t) :=
  decidable_of_iff _ isLiftedArrow_iff.symm

/-- Over finitely many cusps it is decidable whether a multiset is a lifted node. -/
instance decidableIsLiftedNode [Fintype C] [DecidableEq C]
    [∀ v x y : C, Decidable (IsCorner T.label v x y)] (s : Sym C m) :
    Decidable (IsLiftedNode T s) :=
  inferInstanceAs (Decidable ((∃ v x y : C, IsCorner T.label v x y ∧
    ∀ c ∈ (s : Multiset C), c = v ∨ c = x ∨ c = y) ∧
      ∃ a ∈ (s : Multiset C), ∃ b ∈ (s : Multiset C), a ≠ b))

end FurtherTheory
