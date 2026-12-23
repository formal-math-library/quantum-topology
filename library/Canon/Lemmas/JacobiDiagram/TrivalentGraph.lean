/-
The algebra of Jacobi diagrams without skeleton and labels as an algebra of trivalent graphs.
-/
import Canon.Jacobi.Union
import Canon.Lemmas.JacobiDiagram.OfGraph

/-!
# Trivalent graphs and Jacobi diagrams without skeleton and labels

A Jacobi diagram without skeleton and labels, a `JacobiDiagram (.twist 0) Empty`, is a trivalent
graph whose vertices are numbered.  Reading off the graph respects isomorphism, the antisymmetry
and IHX relations and disjoint unions, and numbering the vertices of a graph goes back.  So the
space `Jacobi.Space R Empty` of trivalent graphs and the algebra `JacobiAlgebra R Empty` of
diagrams are two models of one algebra.

## Main definitions

* `JacobiDiagram.graph D`: the trivalent graph of the diagram `D`.
* `JacobiDiagram.ofTrivalent p G`: the diagram of the graph `G` with its vertices numbered by `p`.
* `JacobiAlgebra.ofTrivalentSpace R`: the linear map from graphs to diagrams.

## Main results

* `JacobiDiagram.IsIso.cls_graph_eq`, `JacobiDiagram.IsAS.cls_graph_eq`,
  `JacobiDiagram.IsIHX.cls_graph_add`, `JacobiDiagram.IsDisjUnion.cls_graph`: the relations of the
  algebra of diagrams hold for the classes of the graphs.
* `JacobiAlgebra.ofTrivalentSpace_cls_graph`: the linear map undoes the reading.
* `JacobiAlgebra.ofTrivalentSpace_cls_unionClosed`: it takes disjoint unions to products.
-/

noncomputable section

namespace Jacobi.Diagram

variable {V L : Type*} {R : Type*} [CommRing R]

/-- Exchanging the two half-edges of an edge changes nothing. -/
theorem conj_swap_of_pair [DecidableEq V] [DecidableEq L] {D : Diagram V L} {a b : HalfEdge V L}
    (h : D.pair a = b) : D.conj (Equiv.swap a b) = D := by
  have h' : D.pair b = a := by rw [← h, D.pair_pair]
  ext x
  obtain ⟨x, rfl⟩ := (Equiv.swap a b).surjective x
  rw [conj, map_pair_apply]
  by_cases hxa : x = a
  · subst hxa
    rw [Equiv.swap_apply_left, h', h, Equiv.swap_apply_right]
  by_cases hxb : x = b
  · subst hxb
    rw [Equiv.swap_apply_right, h', h, Equiv.swap_apply_left]
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne]
  · exact fun e => hxb (by rw [← h, ← e, D.pair_pair])
  · exact fun e => hxa (by rw [← h', ← e, D.pair_pair])

/-- The permutation of the half-edges that moves each half-edge at a vertex `v` forward by `r v`
slots. -/
def turnPerm (L : Type*) (r : V → Fin 3) : Equiv.Perm (HalfEdge V L) :=
  Equiv.sumCongr ((Equiv.refl V).prodShear fun v => Equiv.addRight (r v)) (Equiv.refl L)

@[simp]
theorem turnPerm_inl (r : V → Fin 3) (v : V) (i : Fin 3) :
    turnPerm L r (Sum.inl (v, i)) = Sum.inl (v, i + r v) := rfl

@[simp]
theorem turnPerm_inr (r : V → Fin 3) (l : L) : turnPerm L r (Sum.inr l) = Sum.inr l := rfl

/-- Turning the half-edges at the vertices does not change the class of a graph. -/
theorem cls_conj_turnPerm [Fintype V] [DecidableEq L] (r : V → Fin 3) (D : Diagram V L) :
    (D.conj (turnPerm L r)).cls R = D.cls R := by
  classical
  let S : AddSubmonoid (V → Fin 3) :=
    { carrier := {r | ∀ D : Diagram V L, (D.conj (turnPerm L r)).cls R = D.cls R}
      zero_mem' := fun D => by
        have : turnPerm L (0 : V → Fin 3) = 1 := by
          ext x : 1
          rcases x with ⟨v, i⟩ | l
          · simp
          · rfl
        rw [this, conj_one]
      add_mem' := fun {a b} ha hb D => by
        have : turnPerm L (a + b) = turnPerm L a * turnPerm L b := by
          ext x : 1
          rcases x with ⟨v, i⟩ | l
          · simp [add_assoc, add_comm (a v)]
          · rfl
        rw [this, conj_mul, ha, hb] }
  suffices h : r ∈ S from h D
  rw [← Finset.univ_sum_single r]
  refine sum_mem fun v _ => ?_
  have one : Pi.single v 1 ∈ S := fun D => by
    have : turnPerm L (Pi.single v 1 : V → Fin 3) =
        Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) *
          Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) := by
      ext x : 1
      rcases x with ⟨w, i⟩ | l
      · by_cases h : w = v
        · subst h
          rw [turnPerm_inl, Pi.single_eq_same]
          fin_cases i <;> simp [Equiv.swap_apply_def]
        · simp [Equiv.swap_apply_def, h]
      · simp [Equiv.swap_apply_def]
    rw [this, conj_mul, cls_swap_slots _ _ (by decide), cls_swap_slots _ _ (by decide), neg_neg]
  have key : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 1 + 1 := by decide
  rcases key (r v) with h | h | h
  · rw [h, Pi.single_zero]
    exact zero_mem _
  · rwa [h]
  · rw [h, Pi.single_add]
    exact add_mem one one

end Jacobi.Diagram

namespace JacobiDiagram

variable (D : JacobiDiagram (.twist 0) Empty) {E F : JacobiDiagram (.twist 0) Empty}

/-- The trivalent vertices of a diagram without skeleton and labels. -/
abbrev Vertex : Type := {v : ℕ // HalfEdge.inner v 0 ∈ D.ends}

/-- A diagram has finitely many vertices. -/
instance : Fintype D.Vertex :=
  Fintype.ofInjective (fun v : D.Vertex => (⟨_, v.2⟩ : D.ends)) fun _ _ h =>
    Subtype.ext (HalfEdge.inner.inj (congrArg Subtype.val h)).1

/-- The half-edges of the graph, as half-edges of the diagram. -/
def read : Jacobi.HalfEdge D.Vertex Empty → HalfEdge (.twist 0) Empty :=
  Sum.elim (fun p => .inner p.1 p.2) Empty.elim

@[simp]
theorem read_inl (v : D.Vertex) (i : Fin 3) : D.read (Sum.inl (v, i)) = .inner v i := rfl

/-- Different half-edges of the graph are different half-edges of the diagram. -/
theorem read_injective : Function.Injective D.read := by
  rintro (⟨v, i⟩ | l) (⟨w, j⟩ | m) h
  · obtain ⟨h1, h2⟩ := HalfEdge.inner.inj h
    have h1' : v = w := Subtype.ext h1
    have h2' : i = j := h2
    rw [h1', h2']
  · exact m.elim
  · exact l.elim
  · exact l.elim

/-- Exchanging two half-edges of the graph exchanges them in the diagram. -/
theorem swap_read [DecidableEq (HalfEdge (.twist 0) Empty)] [DecidableEq D.Vertex]
    (x y z : Jacobi.HalfEdge D.Vertex Empty) :
    Equiv.swap (D.read x) (D.read y) (D.read z) = D.read (Equiv.swap x y z) :=
  D.read_injective.swap_apply x y z

/-- The half-edges of the graph are in use in the diagram. -/
theorem read_mem (x : Jacobi.HalfEdge D.Vertex Empty) : D.read x ∈ D.ends := by
  rcases x with ⟨v, i⟩ | l
  · exact D.inner_mem v 0 i v.2
  · exact l.elim

/-- Each half-edge in use in the diagram is one of the graph. -/
theorem exists_read {e : HalfEdge (.twist 0) Empty} (he : e ∈ D.ends) : ∃ x, D.read x = e := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · exact ⟨Sum.inl (⟨v, D.inner_mem v k 0 he⟩, k), rfl⟩
  · exact y.elim
  · exact j.elim (fun i => i.elim0) fun i => i.elim0

/-- The half-edge joined to one in use is in use. -/
theorem pair_mem {e : HalfEdge (.twist 0) Empty} (he : e ∈ D.ends) : D.pair e ∈ D.ends := by
  by_contra h
  have := (D.pair_eq_self _).2 h
  rw [D.pair_pair] at this
  exact (D.pair_eq_self e).1 this.symm he

/-- The half-edge joined to one of the graph is one of the graph. -/
theorem exists_read_pair (x : Jacobi.HalfEdge D.Vertex Empty) :
    ∃ y, D.read y = D.pair (D.read x) :=
  D.exists_read (D.pair_mem (D.read_mem x))

/-- The trivalent graph of a diagram without skeleton and labels. -/
def graph : Jacobi.Diagram D.Vertex Empty :=
  have h : Function.Involutive fun x => (D.exists_read_pair x).choose := fun x =>
    D.read_injective (by
      rw [(D.exists_read_pair _).choose_spec, (D.exists_read_pair _).choose_spec, D.pair_pair])
  { pair := h.toPerm
    pair_pair := h
    pair_ne := fun x hx => (D.pair_eq_self (D.read x)).1
      ((D.exists_read_pair x).choose_spec.symm.trans (congrArg D.read hx)) (D.read_mem x) }

/-- The half-edges of the graph are joined as in the diagram. -/
theorem read_pair (x : Jacobi.HalfEdge D.Vertex Empty) :
    D.read (D.graph.pair x) = D.pair (D.read x) :=
  (D.exists_read_pair x).choose_spec

/-- The degree of a diagram without skeleton and labels is half the number of its vertices. -/
theorem degree_eq_card_vertex : D.degree = Fintype.card D.Vertex / 2 := by
  classical
  have hin : ∀ e ∈ D.ends, e.isInner = true := fun e he => by
    obtain ⟨⟨v, i⟩ | l, rfl⟩ := D.exists_read he
    · rfl
    · exact l.elim
  have hc : D.ends.card = Fintype.card D.Vertex * 3 := by
    have : D.ends = Finset.univ.map ⟨D.read, D.read_injective⟩ := by
      ext e
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      exact ⟨fun he => D.exists_read he, fun ⟨x, hx⟩ => hx ▸ D.read_mem x⟩
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_empty, Nat.add_zero]
  rw [degree, Finset.filter_true_of_mem hin, Finset.filter_false_of_mem fun e he => by
    simp [hin e he], hc, Finset.card_empty, Nat.add_zero, Nat.mul_div_cancel _ (by decide)]

variable {D} (R : Type*) [CommRing R]

/-- A renaming of the half-edges of a diagram gives a renaming of those of its graph. -/
theorem cls_graph_eq {σ : Equiv.Perm (HalfEdge (.twist 0) Empty)} (h : IsRelabel σ D E)
    (f : D.Vertex ≃ E.Vertex) (g : Equiv.Perm (Jacobi.HalfEdge D.Vertex Empty))
    (hσ : ∀ x, σ (D.read x) = E.read (Jacobi.Diagram.vertexEquiv Empty f (g x))) :
    E.graph.cls R = (D.graph.conj g).cls R := by
  have hE : E.graph = (D.graph.conj g).relabel f := by
    ext y : 1
    obtain ⟨x, rfl⟩ := (g.trans (Jacobi.Diagram.vertexEquiv Empty f)).surjective y
    refine E.read_injective ?_
    rw [read_pair, Equiv.trans_apply, ← hσ, h, ← read_pair, hσ, Jacobi.Diagram.relabel,
      Jacobi.Diagram.map_pair_apply, Jacobi.Diagram.conj, Jacobi.Diagram.map_pair_apply]
  rw [hE, Jacobi.Diagram.cls_relabel]

/-- A half-edge is in use exactly if the renamed one is. -/
theorem IsRelabel.mem_iff {σ : Equiv.Perm (HalfEdge (.twist 0) Empty)} (h : IsRelabel σ D E)
    (e : HalfEdge (.twist 0) Empty) : σ e ∈ E.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← E.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

/-- A permutation of the half-edges in use acts on the graph. -/
theorem cls_graph_eq_conj {σ : Equiv.Perm (HalfEdge (.twist 0) Empty)} (h : IsRelabel σ D E)
    (g : Equiv.Perm (Jacobi.HalfEdge D.Vertex Empty)) (hσ : ∀ x, σ (D.read x) = D.read (g x)) :
    E.graph.cls R = (D.graph.conj g).cls R := by
  refine cls_graph_eq R h (Equiv.subtypeEquivRight fun v => ⟨fun hv => ?_, fun hv => ?_⟩) g
    fun x => ?_
  · have := (h.mem_iff (D.read (g.symm (Sum.inl (⟨v, hv⟩, 0))))).2 (D.read_mem _)
    rwa [hσ, Equiv.apply_symm_apply] at this
  · obtain ⟨e, he⟩ := σ.surjective (.inner v 0)
    obtain ⟨x, rfl⟩ := D.exists_read ((h.mem_iff e).1 (he ▸ hv))
    rw [← he, hσ]
    exact D.read_mem _
  · rw [hσ]
    rcases g x with ⟨v, i⟩ | l
    · rfl
    · exact l.elim

/-- Isomorphic diagrams have graphs of one class. -/
theorem IsIso.cls_graph_eq (h : IsIso D E) : D.graph.cls R = E.graph.cls R := by
  obtain ⟨σ, hσ, hv, -⟩ := h
  choose w r hw using hv
  have hmem : ∀ v : D.Vertex, HalfEdge.inner (w v) 0 ∈ E.ends := fun v => by
    have h1 := (hσ.mem_iff (.inner v (-r v))).2 (D.inner_mem v 0 _ v.2)
    rwa [hw, neg_add_cancel] at h1
  let f : D.Vertex ≃ E.Vertex := Equiv.ofBijective (fun v => ⟨w v, hmem v⟩) <| by
    refine ⟨fun v v' h => ?_, fun u => ?_⟩
    · have h1 : w v = w v' := congrArg Subtype.val h
      have h2 : σ (.inner v (-r v)) = σ (.inner v' (-r v')) := by
        rw [hw, hw, neg_add_cancel, neg_add_cancel, h1]
      exact Subtype.ext (HalfEdge.inner.inj (σ.injective h2)).1
    · obtain ⟨e, he⟩ := σ.surjective (.inner u 0)
      obtain ⟨⟨v, i⟩ | l, rfl⟩ := D.exists_read ((hσ.mem_iff e).1 (he ▸ u.2))
      · exact ⟨v, Subtype.ext (HalfEdge.inner.inj ((hw v i).symm.trans he)).1⟩
      · exact l.elim
  rw [JacobiDiagram.cls_graph_eq R hσ f (Jacobi.Diagram.turnPerm Empty fun v => r v) ?_,
    Jacobi.Diagram.cls_conj_turnPerm]
  rintro (⟨v, i⟩ | l)
  · exact hw v i
  · exact l.elim

open Classical in
/-- The antisymmetry relation holds for the graphs. -/
theorem IsAS.cls_graph_eq (h : IsAS D E) : E.graph.cls R = -D.graph.cls R := by
  obtain ⟨v, hv, hσ⟩ := h
  replace hσ : IsRelabel (Equiv.swap (.inner v 1) (.inner v 2)) D E := by convert hσ
  rw [cls_graph_eq_conj R hσ (Equiv.swap (Sum.inl (⟨v, hv⟩, 1)) (Sum.inl (⟨v, hv⟩, 2))) fun x =>
    D.swap_read (Sum.inl (⟨v, hv⟩, 1)) (Sum.inl (⟨v, hv⟩, 2)) x]
  exact Jacobi.Diagram.cls_swap_slots _ _ (by decide)

open Classical in
/-- The IHX relation holds for the graphs. -/
theorem IsIHX.cls_graph_add (h : IsIHX D E F) :
    D.graph.cls R + E.graph.cls R + F.graph.cls R = 0 := by
  obtain ⟨u, w, huw, hp, h₁, h₂⟩ := h
  let σ : Equiv.Perm (HalfEdge (.twist 0) Empty) :=
    Equiv.swap (.inner u 1) (.inner u 2) * Equiv.swap (.inner u 2) (.inner w 1)
  replace h₁ : IsRelabel σ D E := by convert h₁
  replace h₂ : IsRelabel σ E F := by convert h₂
  have hne : (HalfEdge.inner u 0 : HalfEdge (.twist 0) Empty) ≠ .inner w 0 :=
    fun h => huw (HalfEdge.inner.inj h).1
  have hu : HalfEdge.inner u 0 ∈ D.ends := by
    by_contra h
    exact hne (((D.pair_eq_self _).2 h).symm.trans hp)
  have hw : HalfEdge.inner w 0 ∈ D.ends := hp ▸ D.pair_mem hu
  set a : D.Vertex := ⟨u, hu⟩
  set b : D.Vertex := ⟨w, hw⟩
  have hab : a ≠ b := fun h => huw (congrArg Subtype.val h)
  let s : D.Vertex × Fin 3 → Jacobi.HalfEdge D.Vertex Empty := Sum.inl
  have hg : D.graph.pair (s (a, 0)) = s (b, 0) := D.read_injective ((D.read_pair _).trans hp)
  let ρ : Equiv.Perm (Jacobi.HalfEdge D.Vertex Empty) :=
    Equiv.swap (s (a, 1)) (s (a, 2)) * Equiv.swap (s (a, 2)) (s (b, 1))
  have hρ : ∀ x, σ (D.read x) = D.read (ρ x) := fun x =>
    (congrArg _ (D.swap_read (s (a, 2)) (s (b, 1)) x)).trans (D.swap_read (s (a, 1)) (s (a, 2)) _)
  have hE : E.graph.cls R = -(D.graph.conj (Equiv.swap (s (a, 2)) (s (b, 1)))).cls R := by
    rw [cls_graph_eq_conj R h₁ ρ hρ, Jacobi.Diagram.conj_mul]
    exact Jacobi.Diagram.cls_swap_slots _ _ (by decide)
  have hF : F.graph.cls R = -(D.graph.conj (Equiv.swap (s (a, 2)) (s (b, 2)))).cls R := by
    rw [cls_graph_eq_conj R (h₁.mul h₂) (ρ * ρ) fun x => (congrArg σ (hρ x)).trans (hρ _),
      ← Jacobi.Diagram.cls_relabel (D.graph.conj (ρ * ρ)) (Equiv.swap a b),
      ← Jacobi.Diagram.cls_swap_slots (D.graph.conj (Equiv.swap (s (a, 2)) (s (b, 2)))) b
        (i := 1) (j := 2) (by decide)]
    congr 1
    have key : Jacobi.Diagram.vertexEquiv Empty (Equiv.swap a b) * (ρ * ρ) =
        Equiv.swap (s (a, 0)) (s (b, 0)) * (Equiv.swap (s (b, 1)) (s (b, 2)) *
          Equiv.swap (s (a, 2)) (s (b, 2))) := by
      ext x : 1
      rcases x with ⟨v, i⟩ | l
      · by_cases hva : v = a
        · subst hva
          fin_cases i <;> simp [ρ, s, Equiv.swap_apply_def, hab, hab.symm]
        by_cases hvb : v = b
        · subst hvb
          fin_cases i <;> simp [ρ, s, Equiv.swap_apply_def, hab, hab.symm]
        simp [ρ, s, Equiv.swap_apply_def, hva, hvb]
      · exact l.elim
    have h3 : (D.graph.conj (ρ * ρ)).relabel (Equiv.swap a b) =
        D.graph.conj (Jacobi.Diagram.vertexEquiv Empty (Equiv.swap a b) * (ρ * ρ)) :=
      (Jacobi.Diagram.conj_mul _ _ D.graph).symm
    rw [h3, key, Jacobi.Diagram.conj_mul, Jacobi.Diagram.conj_mul]
    refine Jacobi.Diagram.conj_swap_of_pair ?_
    have fix : ∀ (x y : D.Vertex) (i j : Fin 3), i ≠ 0 → j ≠ 0 → ∀ c : D.Vertex,
        Equiv.swap (s (x, i)) (s (y, j)) (s (c, 0)) = s (c, 0) := fun x y i j hi hj c =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hi (congrArg Prod.snd (Sum.inl_injective h)).symm)
        fun h => hj (congrArg Prod.snd (Sum.inl_injective h)).symm
    rw [Jacobi.Diagram.map_pair, Equiv.symm_swap, fix _ _ _ _ (by decide) (by decide),
      Jacobi.Diagram.map_pair, Equiv.symm_swap, fix _ _ _ _ (by decide) (by decide), hg,
      fix _ _ _ _ (by decide) (by decide), fix _ _ _ _ (by decide) (by decide)]
  rw [hE, hF, Jacobi.Diagram.cls_ihx D.graph hab hg]
  abel

/-- The graph of an empty diagram is the empty graph. -/
theorem cls_graph_of_ends_eq_empty (h : D.ends = ∅) :
    D.graph.cls R = (Jacobi.Diagram.nil (Fin 0) Empty).cls R := by
  have : IsEmpty D.Vertex := ⟨fun v => by simpa [h] using v.2⟩
  rw [← Jacobi.Diagram.cls_relabel D.graph (Equiv.equivOfIsEmpty D.Vertex (Fin 0))]
  congr 1
  ext x
  rcases x with ⟨v, _⟩ | l
  · exact v.elim0
  · exact l.elim

/-- An injection of a finite set of natural numbers extends to a permutation. -/
theorem exists_perm_extends {V : Type*} [Finite V] (p q : V ↪ ℕ) :
    ∃ ν : Equiv.Perm ℕ, ∀ v, ν (p v) = q v := by
  classical
  have := Fintype.ofFinite V
  let s := Finset.univ.map p ∪ Finset.univ.map q
  have hp : ∀ v, p v ∈ s := fun v =>
    Finset.mem_union_left _ (Finset.mem_map_of_mem p (Finset.mem_univ v))
  have hq : ∀ v, q v ∈ s := fun v =>
    Finset.mem_union_right _ (Finset.mem_map_of_mem q (Finset.mem_univ v))
  let f : s → ℕ := fun x => if h : ∃ v, p v = x then q h.choose else 0
  have hf : ∀ v, f ⟨p v, hp v⟩ = q v := fun v => by
    have h : ∃ w, p w = p v := ⟨v, rfl⟩
    exact (dif_pos h).trans (congrArg q (p.injective h.choose_spec))
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := s) (Fintype.card_coe s)
    (s := Finset.univ.image fun v => (⟨p v, hp v⟩ : s)) (f := f)
    (by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and, hf] at hy
      obtain ⟨v, rfl⟩ := hy
      exact hq v)
    (by
      intro x hx y hy h
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨v, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      rw [hf, hf] at h
      rw [q.injective h])
  refine ⟨Equiv.Perm.ofSubtype g, fun v => ?_⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem g (hp v),
    hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)), hf]

/-- Diagrams whose graphs differ by a renaming of the vertices are isomorphic. -/
theorem isIso_of_graph_eq (f : D.Vertex ≃ E.Vertex) (h : E.graph = D.graph.relabel f) :
    IsIso D E := by
  obtain ⟨ν, hν⟩ := exists_perm_extends (V := D.Vertex) ⟨Subtype.val, Subtype.val_injective⟩
    ⟨fun v => f v, fun _ _ h => f.injective (Subtype.ext h)⟩
  have hread : ∀ x, vertexLegPerm ν 1 (D.read x) =
      E.read (Jacobi.Diagram.vertexEquiv Empty f x) := by
    rintro (⟨v, i⟩ | l)
    · exact congrArg (HalfEdge.inner · i) (hν v)
    · exact l.elim
  refine isIso_of_isRelabel_vertexLegPerm (ν := ν) (l := 1) fun e => ?_
  by_cases he : e ∈ D.ends
  · obtain ⟨x, rfl⟩ := D.exists_read he
    rw [hread, ← read_pair, ← read_pair, hread, h, Jacobi.Diagram.relabel,
      Jacobi.Diagram.map_pair_apply]
  · rw [(D.pair_eq_self e).2 he, E.pair_eq_self]
    intro hE
    obtain ⟨y, hy⟩ := E.exists_read hE
    obtain ⟨x, rfl⟩ := (Jacobi.Diagram.vertexEquiv Empty f).surjective y
    rw [← hread, (vertexLegPerm ν 1).apply_eq_iff_eq] at hy
    exact he (hy ▸ D.read_mem x)

end JacobiDiagram

namespace Jacobi.Diagram

variable {V W : Type*} (A : Diagram V Empty) (B : Diagram W Empty)

/-- The disjoint union of two graphs without legs, as a graph without legs. -/
def unionClosed : Diagram (V ⊕ W) Empty :=
  (A.sum B).relabelLegs (Equiv.sumEmpty Empty Empty)

/-- In the union the half-edges of the first graph are paired as in that graph. -/
theorem unionClosed_pair_inl (x : HalfEdge V Empty) :
    (A.unionClosed B).pair (Sum.map (Prod.map Sum.inl id) id x) =
      Sum.map (Prod.map Sum.inl id) id (A.pair x) := by
  have h : ∀ x : HalfEdge V Empty, legEquiv (V ⊕ W) (Equiv.sumEmpty Empty Empty)
      (sumEquiv V W Empty Empty (Sum.inl x)) = Sum.map (Prod.map Sum.inl id) id x := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact l.elim
  rw [← h, ← h, unionClosed, relabelLegs, map_pair_apply, sum_pair_inl]

/-- In the union the half-edges of the second graph are paired as in that graph. -/
theorem unionClosed_pair_inr (x : HalfEdge W Empty) :
    (A.unionClosed B).pair (Sum.map (Prod.map Sum.inr id) id x) =
      Sum.map (Prod.map Sum.inr id) id (B.pair x) := by
  have h : ∀ x : HalfEdge W Empty, legEquiv (V ⊕ W) (Equiv.sumEmpty Empty Empty)
      (sumEquiv V W Empty Empty (Sum.inr x)) = Sum.map (Prod.map Sum.inr id) id x := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact l.elim
  rw [← h, ← h, unionClosed, relabelLegs, map_pair_apply, sum_pair_inr]

end Jacobi.Diagram

namespace JacobiDiagram

variable {D E F : JacobiDiagram (.twist 0) Empty} (R : Type*) [CommRing R]

open Jacobi.Diagram in
/-- The graph of a disjoint union of diagrams is the disjoint union of their graphs. -/
theorem IsDisjUnion.cls_graph (h : IsDisjUnion D E F) :
    (D.graph.unionClosed E.graph).cls R = F.graph.cls R := by
  obtain ⟨hd, hF, hD, hE⟩ := h
  let f : D.Vertex ⊕ E.Vertex ≃ F.Vertex := Equiv.ofBijective
    (Sum.elim (fun v => ⟨v, (hF _).2 (.inl v.2)⟩) fun v => ⟨v, (hF _).2 (.inr v.2)⟩) <| by
    refine ⟨?_, fun u => ?_⟩
    · rintro (v | v) (w | w) h <;>
        have h' : (v : ℕ) = w := congrArg (fun u : F.Vertex => (u : ℕ)) h
      · exact congrArg _ (Subtype.ext h')
      · exact (Finset.disjoint_left.1 hd v.2 (h' ▸ w.2)).elim
      · exact (Finset.disjoint_left.1 hd w.2 (h' ▸ v.2)).elim
      · exact congrArg _ (Subtype.ext h')
    · rcases (hF _).1 u.2 with hu | hu
      · exact ⟨.inl ⟨u, hu⟩, rfl⟩
      · exact ⟨.inr ⟨u, hu⟩, rfl⟩
  have hl : ∀ x, F.read (vertexEquiv Empty f (Sum.map (Prod.map Sum.inl id) id x)) = D.read x := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact l.elim
  have hr : ∀ x, F.read (vertexEquiv Empty f (Sum.map (Prod.map Sum.inr id) id x)) = E.read x := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact l.elim
  have : F.graph = (D.graph.unionClosed E.graph).relabel f := by
    ext y : 1
    obtain ⟨⟨v | v, i⟩ | l, rfl⟩ := (vertexEquiv Empty f).surjective y
    · refine F.read_injective ?_
      rw [read_pair, Jacobi.Diagram.relabel, map_pair_apply]
      have h1 := unionClosed_pair_inl D.graph E.graph (Sum.inl (v, i))
      exact (congrArg F.pair (hl (Sum.inl (v, i)))).trans ((hD _ (D.read_mem _)).trans
        ((D.read_pair _).symm.trans ((hl _).symm.trans (congrArg (F.read ∘ vertexEquiv Empty f)
          h1.symm))))
    · refine F.read_injective ?_
      rw [read_pair, Jacobi.Diagram.relabel, map_pair_apply]
      have h1 := unionClosed_pair_inr D.graph E.graph (Sum.inl (v, i))
      exact (congrArg F.pair (hr (Sum.inl (v, i)))).trans ((hE _ (E.read_mem _)).trans
        ((E.read_pair _).symm.trans ((hr _).symm.trans (congrArg (F.read ∘ vertexEquiv Empty f)
          h1.symm))))
    · exact l.elim
  rw [this, Jacobi.Diagram.cls_relabel]

section OfTrivalent

variable {V W : Type*} (p : V ↪ ℕ) (G : Jacobi.Diagram V Empty)

/-- The half-edges of a graph whose vertices are numbered. -/
def number : Jacobi.HalfEdge V Empty ↪ HalfEdge (.twist 0) Empty where
  toFun := Sum.elim (fun x => .inner (p x.1) x.2) Empty.elim
  inj' := by
    rintro (⟨v, i⟩ | l) (⟨w, j⟩ | m) h
    · obtain ⟨h1, h2⟩ := HalfEdge.inner.inj h
      have h1' : v = w := p.injective h1
      have h2' : i = j := h2
      rw [h1', h2']
    · exact m.elim
    · exact l.elim
    · exact l.elim

open Classical in
/-- The diagram without skeleton and labels of a graph whose vertices are numbered. -/
def ofTrivalent [Fintype V] : JacobiDiagram (.twist 0) Empty where
  ends := Finset.univ.map (number p)
  pair e := if h : ∃ x, number p x = e then number p (G.pair h.choose) else e
  pair_pair e := by
    by_cases h : ∃ x, number p x = e
    · obtain ⟨x, rfl⟩ := h
      have key : ∀ x (h : ∃ y, number p y = number p x), h.choose = x := fun x h =>
        (number p).injective h.choose_spec
      have h1 : ∀ x, ∃ y, number p y = number p x := fun x => ⟨x, rfl⟩
      simp only [h1, dif_pos, key, G.pair_pair]
    · simp only [h, dif_neg, not_false_eq_true]
  pair_eq_self e := by
    by_cases h : ∃ x, number p x = e
    · obtain ⟨x, rfl⟩ := h
      have h1 : ∃ y, number p y = number p x := ⟨x, rfl⟩
      have h2 : h1.choose = x := (number p).injective h1.choose_spec
      rw [(dif_pos h1).trans (congrArg (fun y => number p (G.pair y)) h2),
        (number p).injective.eq_iff]
      exact iff_of_false (G.pair_ne x)
        (not_not.2 (Finset.mem_map_of_mem _ (Finset.mem_univ x)))
    · simp only [h, dif_neg, not_false_eq_true, Finset.mem_map, Finset.mem_univ, true_and]
  inner_mem v k k' h := by
    obtain ⟨⟨w, i⟩ | l, -, hx⟩ := Finset.mem_map.1 h
    · exact Finset.mem_map.2 ⟨Sum.inl (w, k'), Finset.mem_univ _,
        congrArg (HalfEdge.inner · k') (HalfEdge.inner.inj hx).1⟩
    · exact l.elim

variable [Fintype V]

/-- The half-edges of the diagram of a graph are joined as in the graph. -/
theorem ofTrivalent_pair (x : Jacobi.HalfEdge V Empty) :
    (ofTrivalent p G).pair (number p x) = number p (G.pair x) := by
  have h : ∃ y, number p y = number p x := ⟨x, rfl⟩
  have h2 : h.choose = x := (number p).injective h.choose_spec
  exact (dif_pos h).trans (congrArg (fun y => number p (G.pair y)) h2)

/-- The half-edges in use in the diagram of a graph are those of the graph. -/
theorem mem_ofTrivalent {e : HalfEdge (.twist 0) Empty} :
    e ∈ (ofTrivalent p G).ends ↔ ∃ x, number p x = e := by
  simp [ofTrivalent]

/-- The vertices of a graph are those of its diagram. -/
def vertexOfTrivalent : V ≃ (ofTrivalent p G).Vertex := Equiv.ofBijective
  (fun v => ⟨p v, (mem_ofTrivalent p G).2 ⟨Sum.inl (v, 0), rfl⟩⟩) <| by
  refine ⟨fun v w h => p.injective (congrArg Subtype.val h), fun u => ?_⟩
  obtain ⟨⟨v, i⟩ | l, hx⟩ := (mem_ofTrivalent p G).1 u.2
  · exact ⟨v, Subtype.ext (HalfEdge.inner.inj hx).1⟩
  · exact l.elim

/-- The graph of the diagram of a graph is that graph. -/
theorem graph_ofTrivalent :
    (ofTrivalent p G).graph = G.relabel (vertexOfTrivalent p G) := by
  have h : ∀ x, (ofTrivalent p G).read
      (Jacobi.Diagram.vertexEquiv Empty (vertexOfTrivalent p G) x) = number p x := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact l.elim
  ext y : 1
  obtain ⟨x, rfl⟩ := (Jacobi.Diagram.vertexEquiv Empty (vertexOfTrivalent p G)).surjective y
  refine (ofTrivalent p G).read_injective ?_
  rw [read_pair, h, ofTrivalent_pair, Jacobi.Diagram.relabel, Jacobi.Diagram.map_pair_apply, h]

/-- The diagram of a disjoint union of graphs is the disjoint union of their diagrams. -/
theorem isDisjUnion_ofTrivalent [Fintype W] (H : Jacobi.Diagram W Empty) (q : V ⊕ W ↪ ℕ) :
    IsDisjUnion (ofTrivalent (Function.Embedding.inl.trans q) G)
      (ofTrivalent (Function.Embedding.inr.trans q) H) (ofTrivalent q (G.unionClosed H)) := by
  have hl : ∀ x, number (Function.Embedding.inl.trans q) x =
      number q (Sum.map (Prod.map Sum.inl id) id x) := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact l.elim
  have hr : ∀ x, number (Function.Embedding.inr.trans q) x =
      number q (Sum.map (Prod.map Sum.inr id) id x) := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact l.elim
  refine ⟨Finset.disjoint_left.2 fun e he he' => ?_, fun e => ?_, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨⟨v, i⟩ | l, rfl⟩ := (mem_ofTrivalent _ _).1 he
    · obtain ⟨⟨w, j⟩ | l, hw⟩ := (mem_ofTrivalent _ _).1 he'
      · exact Sum.inr_ne_inl (q.injective (HalfEdge.inner.inj hw).1)
      · exact l.elim
    · exact l.elim
  · simp only [mem_ofTrivalent]
    constructor
    · rintro ⟨⟨v | v, i⟩ | l, rfl⟩
      · exact .inl ⟨Sum.inl (v, i), rfl⟩
      · exact .inr ⟨Sum.inl (v, i), rfl⟩
      · exact l.elim
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨_, (hl x).symm⟩
      · exact ⟨_, (hr x).symm⟩
  · obtain ⟨x, rfl⟩ := (mem_ofTrivalent _ _).1 he
    rw [ofTrivalent_pair, hl, hl, ofTrivalent_pair, Jacobi.Diagram.unionClosed_pair_inl]
  · obtain ⟨x, rfl⟩ := (mem_ofTrivalent _ _).1 he
    rw [ofTrivalent_pair, hr, hr, ofTrivalent_pair, Jacobi.Diagram.unionClosed_pair_inr]

/-- The diagram of a graph does not depend on the numbers of its vertices. -/
theorem isIso_ofTrivalent (f : V ≃ D.Vertex) (h : D.graph = G.relabel f) :
    IsIso (ofTrivalent p G) D :=
  isIso_of_graph_eq ((vertexOfTrivalent p G).symm.trans f) (by
    rw [h, graph_ofTrivalent, Jacobi.Diagram.relabel_relabel]
    congr 1
    ext v
    simp)

/-- A permutation of the half-edges of the graph acts on its diagram. -/
theorem isRelabel_ofTrivalent (g : Equiv.Perm (Jacobi.HalfEdge V Empty))
    (σ : Equiv.Perm (HalfEdge (.twist 0) Empty)) (h : ∀ x, σ (number p x) = number p (g x)) :
    IsRelabel σ (ofTrivalent p G) (ofTrivalent p (G.conj g)) := fun e => by
  by_cases he : e ∈ (ofTrivalent p G).ends
  · obtain ⟨x, rfl⟩ := (mem_ofTrivalent p G).1 he
    rw [h, ofTrivalent_pair, ofTrivalent_pair, h, Jacobi.Diagram.conj,
      Jacobi.Diagram.map_pair_apply]
  · rw [((ofTrivalent p G).pair_eq_self e).2 he, pair_eq_self]
    intro h'
    obtain ⟨y, hy⟩ := (mem_ofTrivalent p _).1 h'
    obtain ⟨x, rfl⟩ := g.surjective y
    rw [← h, σ.apply_eq_iff_eq] at hy
    exact he ((mem_ofTrivalent p G).2 ⟨x, hy⟩)

/-- Exchanging two half-edges of a graph exchanges them in its diagram. -/
theorem isRelabel_swap_ofTrivalent [DecidableEq V] {i : DecidableEq (HalfEdge (.twist 0) Empty)}
    (x y : Jacobi.HalfEdge V Empty) :
    IsRelabel (Equiv.swap (number p x) (number p y)) (ofTrivalent p G)
      (ofTrivalent p (G.conj (Equiv.swap x y))) :=
  isRelabel_ofTrivalent p G _ _ ((number p).injective.swap_apply x y)

/-- The degree of the diagram of a graph is half the number of its vertices. -/
theorem degree_ofTrivalent : (ofTrivalent p G).degree = Fintype.card V / 2 := by
  rw [degree_eq_card_vertex, Fintype.card_congr (vertexOfTrivalent p G)]

end OfTrivalent

end JacobiDiagram

namespace JacobiAlgebra

open JacobiDiagram

variable (R : Type*) [CommRing R]

/-- The linear map from the space of trivalent graphs to the algebra of Jacobi diagrams without
skeleton and labels that takes a graph to its diagram. -/
def ofTrivalentSpace : Jacobi.Space R Empty →ₗ[R] JacobiAlgebra R Empty :=
  Jacobi.Space.lift (fun _ G => ofDiagram R (ofTrivalent Fin.valEmbedding G))
    (fun n G f => ofDiagram_eq_of_isIso R (isIso_ofTrivalent _ _
      (f.symm.trans (vertexOfTrivalent _ G)) (by
        rw [graph_ofTrivalent, Jacobi.Diagram.relabel_relabel]
        congr 1
        ext v
        simp)))
    (fun n G v i j hij => ofDiagram_neg_of_isRelabel_swap R (v : ℕ) hij
      ((mem_ofTrivalent _ G).2 ⟨Sum.inl (v, 0), rfl⟩)
      (isRelabel_swap_ofTrivalent Fin.valEmbedding G (Sum.inl (v, i)) (Sum.inl (v, j))))
    (fun n G v w hvw h => ofDiagram_eq_add_of_isRelabel_swap R (u := v) (w := w)
      (fun h' => hvw (Fin.ext h'))
      ((ofTrivalent_pair Fin.valEmbedding G (Sum.inl (v, 0))).trans (congrArg _ h))
      (isRelabel_swap_ofTrivalent Fin.valEmbedding G (Sum.inl (v, 2)) (Sum.inl (w, 1)))
      (isRelabel_swap_ofTrivalent Fin.valEmbedding G (Sum.inl (v, 2)) (Sum.inl (w, 2))))

/-- The class of the graph of a diagram goes to the class of the diagram. -/
theorem ofTrivalentSpace_cls_graph (D : JacobiDiagram (.twist 0) Empty) :
    ofTrivalentSpace R (D.graph.cls R) = ofDiagram R D := by
  refine (Jacobi.Space.lift_of _ _ _ _ _ _).trans (ofDiagram_eq_of_isIso R
    (isIso_ofTrivalent _ _ (Fintype.equivFin D.Vertex).symm ?_))
  rw [Jacobi.Diagram.relabel_relabel, Equiv.self_trans_symm, Jacobi.Diagram.relabel_refl]

/-- The class of a graph goes to the class of its diagram, with any numbers of the vertices. -/
theorem ofTrivalentSpace_cls {V : Type*} [Fintype V] (p : V ↪ ℕ) (G : Jacobi.Diagram V Empty) :
    ofTrivalentSpace R (G.cls R) = ofDiagram R (ofTrivalent p G) := by
  rw [← ofTrivalentSpace_cls_graph, graph_ofTrivalent, Jacobi.Diagram.cls_relabel]

/-- The class of a disjoint union of graphs goes to the product of the classes. -/
theorem ofTrivalentSpace_cls_unionClosed {V W : Type*} [Fintype V] [Fintype W]
    (G : Jacobi.Diagram V Empty) (H : Jacobi.Diagram W Empty) :
    ofTrivalentSpace R ((G.unionClosed H).cls R) =
      ofTrivalentSpace R (G.cls R) * ofTrivalentSpace R (H.cls R) := by
  let q : V ⊕ W ↪ ℕ := (Fintype.equivFin (V ⊕ W)).toEmbedding.trans Fin.valEmbedding
  rw [ofTrivalentSpace_cls R q, ofTrivalentSpace_cls R (Function.Embedding.inl.trans q),
    ofTrivalentSpace_cls R (Function.Embedding.inr.trans q), ofDiagram, ofDiagram, ofDiagram,
    ← map_mul]
  exact (RingQuot.mkAlgHom_rel R (AlgRel.union (isDisjUnion_ofTrivalent G H q))).symm

end JacobiAlgebra
