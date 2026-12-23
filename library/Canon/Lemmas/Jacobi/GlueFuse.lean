import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Jacobi.LinkRelation

/-!
# Gluing commutes with merging two legs that are not glued

The chains of glued edges of a graph are carried to chains by any injective map of half-edges
that commutes with the pairings and with the matchings, also when the two graphs have different
numbers of legs. This is applied to the graph in which two legs that the matching leaves alone
are merged at a new vertex: gluing the legs of an open diagram `C` to legs of `D.fuse p q` gives
the diagram obtained from the glued diagram by merging `p` and `q`, and the two gluings are
admissible together.
-/

namespace Jacobi

namespace Diagram

section chase

variable {V L W M : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq W] [DecidableEq M]

/-- Once a chain has reached a half-edge that the matching does not move, further steps change
nothing. -/
theorem chase_eq_of_fixed_of_le (D : Diagram V L) (m : L → L) :
    ∀ (n : ℕ) (y : HalfEdge V L), legMap m (D.chase m n y) = D.chase m n y →
      ∀ n', n ≤ n' → D.chase m n' y = D.chase m n y := by
  intro n
  induction n with
  | zero =>
    intro y hy n' _
    exact D.chase_of_fixed m n' hy
  | succ n ih =>
    intro y hy n' hn'
    by_cases h0 : legMap m y = y
    · rw [D.chase_of_fixed m _ h0, D.chase_of_fixed m _ h0]
    · obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by omega⟩
      rw [D.chase_succ_of_ne m n h0] at hy ⊢
      rw [D.chase_succ_of_ne m n'' h0]
      exact ih _ hy n'' (by omega)

/-- As long as no half-edge met so far is left alone by the matching, a chain is given by
iterating the step: cross the matching and follow the edge. -/
theorem chase_eq_iterate_of_ne (D : Diagram V L) (m : L → L) :
    ∀ (n : ℕ) (y : HalfEdge V L),
      (∀ i < n, legMap m ((fun z => D.pair (legMap m z))^[i] y)
        ≠ (fun z => D.pair (legMap m z))^[i] y) →
      D.chase m n y = (fun z => D.pair (legMap m z))^[n] y := by
  intro n
  induction n with
  | zero => intro y _; rfl
  | succ n ih =>
    intro y hne
    have h0 : legMap m y ≠ y := hne 0 (Nat.succ_pos n)
    rw [D.chase_succ_of_ne m n h0, Function.iterate_succ_apply]
    refine ih _ fun i hi => ?_
    rw [← Function.iterate_succ_apply (fun z => D.pair (legMap m z))]
    exact hne (i + 1) (by omega)

/-- A chain that ends at all ends after at most as many steps as there are legs, when the
matching is injective: the legs that it crosses are distinct. -/
theorem chase_card_fixed_of_exists [Fintype L] (D : Diagram V L) {m : L → L}
    (hm : Function.Injective m) (y : HalfEdge V L)
    (h : ∃ n, legMap m (D.chase m n y) = D.chase m n y) :
    legMap m (D.chase m (Fintype.card L) y) = D.chase m (Fintype.card L) y := by
  classical
  set T : HalfEdge V L → HalfEdge V L := fun z => D.pair (legMap m z) with hT
  have hTinj : Function.Injective T := by
    intro a b hab
    have h1 : legMap m a = legMap m b := D.pair_injective hab
    rcases a with a | a <;> rcases b with b | b
    · exact h1
    · exact absurd h1 (by simp [legMap])
    · exact absurd h1 (by simp [legMap])
    · exact congrArg Sum.inr (hm (Sum.inr_injective h1))
  -- the first step at which the chain has ended
  let N := Nat.find h
  have hN : legMap m (D.chase m N y) = D.chase m N y := Nat.find_spec h
  have hmin : ∀ i < N, legMap m (D.chase m i y) ≠ D.chase m i y := fun i hi => Nat.find_min h hi
  -- before it, the chain is given by the iterates of the step
  have hiter : ∀ i ≤ N, (∀ j < i, legMap m (T^[j] y) ≠ T^[j] y) := by
    intro i
    induction i with
    | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero j)
    | succ i ih =>
      intro hi j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact ih (by omega) j hj'
      · have := hmin j (by omega)
        rwa [D.chase_eq_iterate_of_ne m j y (ih (by omega))] at this
  have hne : ∀ j < N, legMap m (T^[j] y) ≠ T^[j] y := hiter N le_rfl
  have hNT : D.chase m N y = T^[N] y := D.chase_eq_iterate_of_ne m N y hne
  -- the half-edges met before the end are distinct legs
  have hleg : ∀ i : Fin N, ∃ l : L, T^[i.1] y = Sum.inr l := by
    intro i
    have := hne i.1 i.2
    rcases hq : T^[i.1] y with a | l
    · rw [hq] at this
      exact absurd rfl this
    · exact ⟨l, rfl⟩
  choose f hf using hleg
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : T^[i.1] y = T^[j.1] y := by rw [hf i, hf j, hij]
    by_contra hne'
    have hne'' : i.1 ≠ j.1 := fun h => hne' (Fin.ext h)
    -- a repetition would make the chain periodic, so that it could not end
    have key : ∀ a b : ℕ, a < b → b < N → T^[a] y = T^[b] y → False := by
      intro a b hab hb hTab
      have h2 : T^[b - a] y = y := by
        apply (hTinj.iterate a)
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]
        exact hTab.symm
      have h3 : T^[N] y = T^[N - (b - a)] y := by
        conv_lhs => rw [show N = (N - (b - a)) + (b - a) by omega, Function.iterate_add_apply, h2]
      have h4 := hne (N - (b - a)) (by omega)
      rw [← h3, ← hNT] at h4
      exact h4 hN
    rcases Nat.lt_or_gt_of_ne hne'' with h' | h'
    · exact key _ _ h' j.2 h1
    · exact key _ _ h' i.2 h1.symm
  have hcard : N ≤ Fintype.card L := by
    simpa using Fintype.card_le_of_injective f hinj
  rw [D.chase_eq_of_fixed_of_le m N y hN _ hcard]
  exact hN

/-- A matching of the legs is proper as soon as the chain from each leg ends at some step. -/
theorem glueProper_of_forall_exists [Fintype L] (D : Diagram V L) {m : L → L}
    (hm : Function.Injective m)
    (h : ∀ l : L, ∃ n, legMap m (D.chase m n (Sum.inr l)) = D.chase m n (Sum.inr l)) :
    D.GlueProper m :=
  fun l => D.chase_card_fixed_of_exists hm _ (h l)

end chase

section embed

variable {V L W M : Type*}

/-- A half-edge is left alone by the first matching exactly when its image is left alone by the
second, for an injective map of half-edges that commutes with the matchings. -/
theorem legMap_embed_eq_iff {m : L → L} {m' : M → M} (ι : HalfEdge V L → HalfEdge W M)
    (hι : Function.Injective ι) (hleg : ∀ x, legMap m' (ι x) = ι (legMap m x))
    (x : HalfEdge V L) : legMap m' (ι x) = ι x ↔ legMap m x = x := by
  rw [hleg]
  exact ⟨fun h => hι h, fun h => congrArg ι h⟩

variable [DecidableEq V] [DecidableEq L] [DecidableEq W] [DecidableEq M]
  (D : Diagram V L) (E : Diagram W M) {m : L → L} {m' : M → M}
  (ι : HalfEdge V L → HalfEdge W M) (hι : Function.Injective ι)
  (hpair : ∀ x, E.pair (ι x) = ι (D.pair x)) (hleg : ∀ x, legMap m' (ι x) = ι (legMap m x))

include hι hpair hleg

/-- An injective map of half-edges that commutes with the pairings and with the matchings carries
chains to chains. -/
theorem chase_embed (n : ℕ) (y : HalfEdge V L) : E.chase m' n (ι y) = ι (D.chase m n y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    by_cases hy : legMap m y = y
    · rw [D.chase_of_fixed m _ hy, chase_of_fixed]
      rw [hleg, hy]
    · have hy' : legMap m' (ι y) ≠ ι y := by
        rw [hleg]
        exact fun h => hy (hι h)
      rw [D.chase_succ_of_ne m n hy, E.chase_succ_of_ne m' n hy', hleg, hpair, ih]

variable [Fintype L] [Fintype M]

/-- An injective map of half-edges that commutes with the pairings and with the matchings carries
the far end of a chain to the far end of the image chain, also when the two graphs have
different numbers of legs. -/
theorem glueEnd_embed (hv : D.GlueValid m) (hv' : E.GlueValid m') {x : HalfEdge V L}
    (hx : legMap m x = x) : E.glueEnd m' (ι x) = ι (D.glueEnd m x) := by
  have hx' : legMap m' (ι x) = ι x := (legMap_embed_eq_iff ι hι hleg x).mpr hx
  have h1 : E.glueEnd m' (ι x) = ι (D.chase m (Fintype.card M) (D.pair x)) := by
    rw [glueEnd, hpair, chase_embed D E ι hι hpair hleg]
  rw [h1]
  congr 1
  rcases le_total (Fintype.card L) (Fintype.card M) with hle | hle
  · exact D.chase_eq_of_fixed_of_le m _ _ (hv x hx).1 _ hle
  · have h2 := (hv' (ι x) hx').1
    rw [h1, legMap_embed_eq_iff ι hι hleg] at h2
    exact (D.chase_eq_of_fixed_of_le m _ _ h2 _ hle).symm

/-- If every leg of the second graph is the image of a half-edge of the first or is left alone
by the matching, then the two matchings are proper together. -/
theorem glueProper_embed_iff (hm : Function.Injective m) (hm' : Function.Injective m')
    (hrest : ∀ l' : M, (∃ x, ι x = Sum.inr l') ∨ m' l' = l') :
    E.GlueProper m' ↔ D.GlueProper m := by
  constructor
  · intro h
    refine D.glueProper_of_forall_exists hm fun l => ?_
    rcases hq : ι (Sum.inr l) with a | l'
    · refine ⟨0, ?_⟩
      have : legMap m' (ι (Sum.inr l)) = ι (Sum.inr l) := by rw [hq]; rfl
      exact (legMap_embed_eq_iff ι hι hleg _).mp this
    · refine ⟨Fintype.card M, ?_⟩
      have := h l'
      rw [← hq, chase_embed D E ι hι hpair hleg] at this
      exact (legMap_embed_eq_iff ι hι hleg _).mp this
  · intro h
    refine E.glueProper_of_forall_exists hm' fun l' => ?_
    rcases hrest l' with ⟨x, hx⟩ | hfix
    · rcases x with a | l
      · refine ⟨0, ?_⟩
        change legMap m' (Sum.inr l') = Sum.inr l'
        rw [← hx]
        exact (legMap_embed_eq_iff ι hι hleg _).mpr rfl
      · refine ⟨Fintype.card L, ?_⟩
        rw [← hx, chase_embed D E ι hι hpair hleg]
        exact (legMap_embed_eq_iff ι hι hleg _).mpr (h l)
    · exact ⟨0, congrArg Sum.inr hfix⟩

end embed

section fuseGraph

variable {V L : Type*} [DecidableEq L]

/-- The graph in which the legs `p` and `q` are merged at a new trivalent vertex `none`: slot `0`
of the new vertex is joined to the leg that keeps the name `p`, slot `1` to the former partner of
`q` and slot `2` to the former partner of `p`. This is the graph of `TangleDiagram.fuse`. -/
def fuseGraph (G : Diagram V L) (p q : L) (hpq : p ≠ q) : Diagram (Option V) {l : L // l ≠ q} :=
  haveI := G.finite_vertices
  haveI := G.finite_legs
  ofPerm (fuseEquiv p q hpq) (Equiv.sumCongr G.pair (Equiv.swap 0 1))
    (fun a => by rcases a with a | a <;> simp)
    (fun a => by
      rcases a with a | a
      · simp [G.pair_ne]
      · fin_cases a <;> simp)

variable (G : Diagram V L) (p q : L) (hpq : p ≠ q)

/-- In the graph with two legs merged the old half-edges are paired as before. -/
theorem fuseGraph_pair_emb (x : HalfEdge V L) :
    (G.fuseGraph p q hpq).pair (fuseEquiv p q hpq (Sum.inl x))
      = fuseEquiv p q hpq (Sum.inl (G.pair x)) := by
  have := G.finite_vertices
  have := G.finite_legs
  rw [fuseGraph, ofPerm_pair_apply]
  rfl

/-- Slot `0` of the new vertex is joined to the remaining leg. -/
theorem fuseGraph_pair_none_zero :
    (G.fuseGraph p q hpq).pair (Sum.inl (none, 0)) = Sum.inr ⟨p, hpq⟩ := by
  have := G.finite_vertices
  have := G.finite_legs
  rw [fuseGraph, ← fuseEquiv_inr_zero p q hpq, ofPerm_pair_apply]
  simp

/-- The remaining leg is joined to slot `0` of the new vertex. -/
theorem fuseGraph_pair_leg :
    (G.fuseGraph p q hpq).pair (Sum.inr ⟨p, hpq⟩) = Sum.inl (none, 0) :=
  (((G.fuseGraph p q hpq).pair_eq_iff).mp (fuseGraph_pair_none_zero G p q hpq)).symm

/-- Every half-edge of the graph with two legs merged is an old half-edge, slot `0` of the new
vertex, or the half-edge of the remaining leg. -/
theorem fuseEquiv_cases (z : HalfEdge (Option V) {l : L // l ≠ q}) :
    (∃ x : HalfEdge V L, z = fuseEquiv p q hpq (Sum.inl x)) ∨ z = Sum.inl (none, 0) ∨
      z = Sum.inr ⟨p, hpq⟩ := by
  obtain ⟨y, rfl⟩ := (fuseEquiv (V := V) p q hpq).surjective z
  rcases y with x | i
  · exact Or.inl ⟨x, rfl⟩
  · fin_cases i
    · exact Or.inr (Or.inl (fuseEquiv_inr_zero p q hpq))
    · exact Or.inr (Or.inr (fuseEquiv_inr_one p q hpq))

omit [DecidableEq L] in
/-- A property of vertices that is passed along every edge is passed along every chain of
edges. -/
theorem Linked.of_forall_pair {G : Diagram V L} {R : V ⊕ L → Prop}
    (hR : ∀ x : HalfEdge V L, R (vertexOf x) → R (vertexOf (G.pair x))) {a b : V ⊕ L}
    (h : G.Linked a b) (ha : R a) : R b := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih =>
    obtain ⟨x, rfl, rfl⟩ := hbc
    exact hR x ih

/-- Merging two legs neither creates nor removes a component without legs: every trivalent vertex
of the new graph is joined to a leg exactly when this holds in the old graph. -/
theorem fuseGraph_legLinked_iff : (G.fuseGraph p q hpq).LegLinked ↔ G.LegLinked := by
  constructor
  · intro h v
    obtain ⟨l, hl⟩ := h (some v)
    -- the vertices of the new graph that are new, are legs, or come from a vertex joined to a leg
    let R : Option V ⊕ {l : L // l ≠ q} → Prop := fun a =>
      match a with
      | Sum.inl (some w) => ∃ l : L, G.Linked (Sum.inl w) (Sum.inr l)
      | _ => True
    have hR0 : ∀ x : HalfEdge V L,
        R (vertexOf (fuseEquiv p q hpq (Sum.inl x))) ↔
          ∃ l : L, G.Linked (vertexOf x) (Sum.inr l) := by
      intro x
      rcases x with ⟨w, i⟩ | l
      · exact Iff.rfl
      · have h1 : ∃ l' : L, G.Linked (vertexOf (Sum.inr l : HalfEdge V L)) (Sum.inr l') :=
          ⟨l, Linked.refl _ _⟩
        refine ⟨fun _ => h1, fun _ => ?_⟩
        by_cases hq : l = q
        · subst hq
          rw [fuseEquiv_inl_inr_right]
          trivial
        · by_cases hp : l = p
          · subst hp
            rw [fuseEquiv_inl_inr_left]
            trivial
          · rw [fuseEquiv_inl_inr_of_ne p q hpq hq hp]
            trivial
    have hR : ∀ z : HalfEdge (Option V) {l : L // l ≠ q},
        R (vertexOf z) → R (vertexOf ((G.fuseGraph p q hpq).pair z)) := by
      intro z hz
      rcases fuseEquiv_cases p q hpq z with ⟨x, rfl⟩ | rfl | rfl
      · rw [fuseGraph_pair_emb, hR0]
        obtain ⟨l, hl⟩ := (hR0 x).mp hz
        exact ⟨l, (G.linked_pair x).symm.trans hl⟩
      · rw [fuseGraph_pair_none_zero]
        trivial
      · rw [fuseGraph_pair_leg]
        trivial
    exact Linked.of_forall_pair hR hl.symm trivial
  · intro h
    have := G.finite_vertices
    have := G.finite_legs
    exact fuse_linked_leg G p q hpq _ _ h

end fuseGraph

section matching

variable {L M M' : Type*} [Fintype L] [DecidableEq M] [DecidableEq M']

/-- Composing the injection with an injection of the second set of legs into a larger set
carries the matching along. -/
theorem matching_trans (φ : L ↪ M) (j : M ↪ M') (x : L ⊕ M) :
    matching (φ.trans j) (Sum.map id j x) = Sum.map id j (matching φ x) := by
  rcases x with l | y
  · rfl
  · by_cases h : ∃ l, φ l = y
    · obtain ⟨l, rfl⟩ := h
      rw [matching_inr_apply]
      exact matching_inr_apply (φ.trans j) l
    · have h' : ¬ ∃ l, (φ.trans j) l = j y := by
        rintro ⟨l, hl⟩
        exact h ⟨l, j.injective hl⟩
      rw [matching_inr_of_not_exists φ h]
      exact matching_inr_of_not_exists (φ.trans j) h'

/-- The matching along an injection is injective. -/
theorem matching_injective (φ : L ↪ M) : Function.Injective (matching φ) :=
  Function.LeftInverse.injective (matching_matching φ)

end matching

section sumFuse

variable {V₁ L₁ V₂ L₂ : Type*}

/-- The trivalent vertices of a disjoint union with a new vertex, seen as the vertices of the
disjoint union in which the new vertex belongs to the second summand. -/
def optionSumEquiv (V₁ V₂ : Type*) : Option (V₁ ⊕ V₂) ≃ V₁ ⊕ Option V₂ where
  toFun
    | none => Sum.inr none
    | some (Sum.inl a) => Sum.inl a
    | some (Sum.inr b) => Sum.inr (some b)
  invFun
    | Sum.inl a => some (Sum.inl a)
    | Sum.inr none => none
    | Sum.inr (some b) => some (Sum.inr b)
  left_inv x := by rcases x with _ | a | b <;> rfl
  right_inv x := by rcases x with a | _ | b <;> rfl

variable [DecidableEq L₂] (p q : L₂) (hpq : p ≠ q)

/-- The half-edges of a disjoint union of two graphs, as half-edges of the disjoint union in
which the legs `p` and `q` of the second graph are merged. -/
def sumFuseEmb (V₁ L₁ : Type*) {V₂ : Type*} (p q : L₂) (hpq : p ≠ q) :
    HalfEdge (V₁ ⊕ V₂) (L₁ ⊕ L₂) → HalfEdge (V₁ ⊕ Option V₂) (L₁ ⊕ {l : L₂ // l ≠ q}) :=
  fun x => sumEquiv V₁ (Option V₂) L₁ {l : L₂ // l ≠ q}
    (Sum.map id (fun y => fuseEquiv p q hpq (Sum.inl y)) ((sumEquiv V₁ V₂ L₁ L₂).symm x))

/-- The half-edges of the first graph stay in place. -/
theorem sumFuseEmb_sumEquiv_inl (y : HalfEdge V₁ L₁) :
    sumFuseEmb V₁ L₁ (V₂ := V₂) p q hpq (sumEquiv V₁ V₂ L₁ L₂ (Sum.inl y))
      = sumEquiv V₁ (Option V₂) L₁ {l : L₂ // l ≠ q} (Sum.inl y) := by
  simp [sumFuseEmb]

/-- The half-edges of the second graph go to their places in the graph with two legs merged. -/
theorem sumFuseEmb_sumEquiv_inr (y : HalfEdge V₂ L₂) :
    sumFuseEmb V₁ L₁ p q hpq (sumEquiv V₁ V₂ L₁ L₂ (Sum.inr y))
      = sumEquiv V₁ (Option V₂) L₁ {l : L₂ // l ≠ q}
        (Sum.inr (fuseEquiv p q hpq (Sum.inl y))) := by
  simp [sumFuseEmb]

/-- Distinct half-edges stay distinct when two legs of the second graph are merged. -/
theorem sumFuseEmb_injective :
    Function.Injective (sumFuseEmb V₁ L₁ (V₂ := V₂) p q hpq) := by
  intro a b hab
  have h1 := (sumEquiv V₁ (Option V₂) L₁ {l : L₂ // l ≠ q}).injective hab
  have h2 : Function.Injective
      (Sum.map (id : HalfEdge V₁ L₁ → HalfEdge V₁ L₁)
        (fun y : HalfEdge V₂ L₂ => fuseEquiv p q hpq (Sum.inl y))) :=
    Sum.map_injective.mpr ⟨Function.injective_id,
      fun a b h => Sum.inl_injective ((fuseEquiv p q hpq).injective h)⟩
  exact (sumEquiv V₁ V₂ L₁ L₂).symm.injective (h2 h1)

/-- A half-edge at a trivalent vertex keeps its slot. -/
theorem sumFuseEmb_inl (a : V₁ ⊕ V₂) (i : Fin 3) :
    sumFuseEmb V₁ L₁ p q hpq (Sum.inl (a, i)) = Sum.inl (optionSumEquiv V₁ V₂ (some a), i) := by
  rcases a with v | w <;> rfl

/-- The leg `q` becomes slot `1` of the new vertex. -/
theorem sumFuseEmb_inr_inr_right :
    sumFuseEmb V₁ L₁ (V₂ := V₂) p q hpq (Sum.inr (Sum.inr q)) = Sum.inl (Sum.inr none, 1) := by
  have := sumFuseEmb_sumEquiv_inr (V₁ := V₁) (L₁ := L₁) (V₂ := V₂) p q hpq (Sum.inr q)
  rw [fuseEquiv_inl_inr_right] at this
  exact this

/-- The leg `p` becomes slot `2` of the new vertex. -/
theorem sumFuseEmb_inr_inr_left :
    sumFuseEmb V₁ L₁ (V₂ := V₂) p q hpq (Sum.inr (Sum.inr p)) = Sum.inl (Sum.inr none, 2) := by
  have := sumFuseEmb_sumEquiv_inr (V₁ := V₁) (L₁ := L₁) (V₂ := V₂) p q hpq (Sum.inr p)
  rw [fuseEquiv_inl_inr_left] at this
  exact this

/-- The other legs keep their names. -/
theorem sumFuseEmb_inr_map (u : L₁ ⊕ {l : L₂ // l ≠ q}) (hu : u ≠ Sum.inr ⟨p, hpq⟩) :
    sumFuseEmb V₁ L₁ (V₂ := V₂) p q hpq (Sum.inr (Sum.map id Subtype.val u)) = Sum.inr u := by
  rcases u with c | ⟨l, hl⟩
  · rfl
  · have hp : l ≠ p := fun h => hu (by subst h; rfl)
    have := sumFuseEmb_sumEquiv_inr (V₁ := V₁) (L₁ := L₁) (V₂ := V₂) p q hpq (Sum.inr l)
    rw [fuseEquiv_inl_inr_of_ne p q hpq hl hp] at this
    exact this

/-- The embedding commutes with the pairings. -/
theorem sumFuseEmb_pair (G₁ : Diagram V₁ L₁) (G₂ : Diagram V₂ L₂)
    (x : HalfEdge (V₁ ⊕ V₂) (L₁ ⊕ L₂)) :
    (G₁.sum (G₂.fuseGraph p q hpq)).pair (sumFuseEmb V₁ L₁ p q hpq x)
      = sumFuseEmb V₁ L₁ p q hpq ((G₁.sum G₂).pair x) := by
  obtain ⟨z, rfl⟩ := (sumEquiv V₁ V₂ L₁ L₂).surjective x
  rcases z with y | y
  · rw [sumFuseEmb_sumEquiv_inl, sum_pair_inl, sum_pair_inl, sumFuseEmb_sumEquiv_inl]
  · rw [sumFuseEmb_sumEquiv_inr, sum_pair_inr, sum_pair_inr, sumFuseEmb_sumEquiv_inr,
      fuseGraph_pair_emb]

variable [Fintype L₁] (φ : L₁ ↪ {l : L₂ // l ≠ q})

/-- The leg `q` is not glued. -/
theorem matching_trans_subtype_inr_right :
    matching (φ.trans (Function.Embedding.subtype _)) (Sum.inr q) = Sum.inr q :=
  matching_inr_of_not_exists _ (fun ⟨l, hl⟩ => (φ l).2 hl)

variable (hφ : ∀ l, φ l ≠ ⟨p, hpq⟩)

include hφ

/-- The leg `p` is not glued. -/
theorem matching_inr_left : matching φ (Sum.inr ⟨p, hpq⟩) = Sum.inr ⟨p, hpq⟩ :=
  matching_inr_of_not_exists _ (fun ⟨l, hl⟩ => hφ l hl)

/-- The leg `p` is not glued. -/
theorem matching_trans_subtype_inr_left :
    matching (φ.trans (Function.Embedding.subtype _)) (Sum.inr p) = Sum.inr p :=
  matching_inr_of_not_exists _ (fun ⟨l, hl⟩ => hφ l (Subtype.ext hl))

/-- The embedding commutes with the matchings. -/
theorem sumFuseEmb_legMap (x : HalfEdge (V₁ ⊕ V₂) (L₁ ⊕ L₂)) :
    legMap (matching φ) (sumFuseEmb V₁ L₁ p q hpq x)
      = sumFuseEmb V₁ L₁ p q hpq
        (legMap (matching (φ.trans (Function.Embedding.subtype _))) x) := by
  rcases x with ⟨a, i⟩ | z
  · rw [legMap_inl, sumFuseEmb_inl, legMap_inl]
  · rw [legMap_inr]
    by_cases hq : z = Sum.inr q
    · subst hq
      rw [matching_trans_subtype_inr_right, sumFuseEmb_inr_inr_right, legMap_inl]
    · by_cases hp : z = Sum.inr p
      · subst hp
        rw [matching_trans_subtype_inr_left p q hpq φ hφ, sumFuseEmb_inr_inr_left, legMap_inl]
      · obtain ⟨u, rfl, hu⟩ : ∃ u : L₁ ⊕ {l : L₂ // l ≠ q},
            z = Sum.map id Subtype.val u ∧ u ≠ Sum.inr ⟨p, hpq⟩ := by
          rcases z with c | l
          · exact ⟨Sum.inl c, rfl, by simp⟩
          · have hl : l ≠ q := fun h => hq (congrArg Sum.inr h)
            refine ⟨Sum.inr ⟨l, hl⟩, rfl, fun h => hp ?_⟩
            have := congrArg (Sum.map id Subtype.val) h
            exact this
        have hu' : matching φ u ≠ Sum.inr ⟨p, hpq⟩ := by
          intro h
          apply hu
          rw [← matching_matching φ u, h, matching_inr_left p q hpq φ hφ]
        have hm : matching (φ.trans (Function.Embedding.subtype _)) (Sum.map id Subtype.val u)
            = Sum.map id Subtype.val (matching φ u) :=
          matching_trans φ (Function.Embedding.subtype _) u
        rw [sumFuseEmb_inr_map p q hpq u hu, legMap_inr, hm, sumFuseEmb_inr_map p q hpq _ hu']

/-- Every leg of the graph with `p` and `q` merged is an old half-edge or is not glued. -/
theorem sumFuseEmb_rest (l' : L₁ ⊕ {l : L₂ // l ≠ q}) :
    (∃ x, sumFuseEmb V₁ L₁ (V₂ := V₂) p q hpq x = Sum.inr l') ∨ matching φ l' = l' := by
  by_cases h : l' = Sum.inr ⟨p, hpq⟩
  · exact Or.inr (by rw [h]; exact matching_inr_left p q hpq φ hφ)
  · exact Or.inl ⟨_, sumFuseEmb_inr_map p q hpq l' h⟩

/-- The legs of the disjoint union with `p` and `q` merged that are not glued, as legs of the
disjoint union that are not glued and differ from `q`. -/
def sumFuseLeg (u : {u : L₁ ⊕ {l : L₂ // l ≠ q} // matching φ u = u}) :
    {w : {x : L₁ ⊕ L₂ // matching (φ.trans (Function.Embedding.subtype _)) x = x} //
      w ≠ ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩} :=
  ⟨⟨Sum.map id Subtype.val u.1, by
      have hm : matching (φ.trans (Function.Embedding.subtype _)) (Sum.map id Subtype.val u.1)
          = Sum.map id Subtype.val (matching φ u.1) :=
        matching_trans φ (Function.Embedding.subtype _) u.1
      rw [hm, u.2]⟩, by
    intro h
    have h1 : Sum.map id Subtype.val u.1 = (Sum.inr q : L₁ ⊕ L₂) := congrArg Subtype.val h
    rcases hu : u.1 with c | ⟨l, hl⟩
    · rw [hu] at h1
      exact Sum.inl_ne_inr h1
    · rw [hu] at h1
      exact hl (Sum.inr_injective h1)⟩

omit hφ in
/-- Every leg of the glued graph other than `q` comes from exactly one leg that remains when the
graph with `p` and `q` merged is glued. -/
theorem sumFuseLeg_bijective : Function.Bijective (sumFuseLeg q φ) := by
  constructor
  · intro a b hab
    have h1 : Sum.map id Subtype.val a.1 = (Sum.map id Subtype.val b.1 : L₁ ⊕ L₂) :=
      congrArg (fun w => w.1.1) hab
    exact Subtype.ext
      ((Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩) h1)
  · rintro ⟨⟨x, hx⟩, hne⟩
    obtain ⟨y, rfl, hy⟩ := (matching_eq_self_iff _ x).mp hx
    have hyq : y ≠ q := fun h => hne (Subtype.ext (congrArg Sum.inr h))
    have hfix : matching φ (Sum.inr ⟨y, hyq⟩) = Sum.inr ⟨y, hyq⟩ :=
      matching_inr_of_not_exists φ (fun ⟨l, hl⟩ => hy ⟨l, congrArg Subtype.val hl⟩)
    exact ⟨⟨Sum.inr ⟨y, hyq⟩, hfix⟩, rfl⟩

/-- The bijection between the legs of the glued graph that differ from `q`, and the legs that
remain when the graph with `p` and `q` merged is glued. -/
noncomputable def sumFuseLegEquiv :
    {w : {x : L₁ ⊕ L₂ // matching (φ.trans (Function.Embedding.subtype _)) x = x} //
      w ≠ ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩} ≃
    {u : L₁ ⊕ {l : L₂ // l ≠ q} // matching φ u = u} :=
  (Equiv.ofBijective (sumFuseLeg q φ) (sumFuseLeg_bijective q φ)).symm

omit hφ in
/-- A leg and its image under the bijection have the same name. -/
theorem map_val_sumFuseLegEquiv
    (w : {w : {x : L₁ ⊕ L₂ // matching (φ.trans (Function.Embedding.subtype _)) x = x} //
      w ≠ ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩}) :
    Sum.map id Subtype.val (sumFuseLegEquiv q φ w).1 = w.1.1 := by
  have := Equiv.ofBijective_apply_symm_apply (sumFuseLeg q φ) (sumFuseLeg_bijective q φ) w
  exact congrArg (fun w => w.1.1) this

variable [DecidableEq L₁]

/-- Under the bijections of vertices and legs, an old half-edge of the glued graph, seen in the
glued graph with `p` and `q` merged, is its image under the embedding of half-edges. -/
theorem glueIncl_halfEdgeEquiv_fuseEquiv
    (hpq' : (⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩ :
        {x : L₁ ⊕ L₂ // matching (φ.trans (Function.Embedding.subtype _)) x = x})
      ≠ ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩)
    (x : HalfEdge (V₁ ⊕ V₂)
      {x : L₁ ⊕ L₂ // matching (φ.trans (Function.Embedding.subtype _)) x = x}) :
    glueIncl (matching φ)
        (TangleDiagram.halfEdgeEquiv (optionSumEquiv V₁ V₂) (sumFuseLegEquiv q φ)
          (fuseEquiv ⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩
            ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩ hpq' (Sum.inl x)))
      = sumFuseEmb V₁ L₁ p q hpq
        (glueIncl (matching (φ.trans (Function.Embedding.subtype _))) x) := by
  rcases x with ⟨a, i⟩ | w
  · rw [fuseEquiv_inl_inl]
    exact (sumFuseEmb_inl p q hpq a i).symm
  · by_cases hwq : w = ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩
    · subst hwq
      rw [fuseEquiv_inl_inr_right]
      exact (sumFuseEmb_inr_inr_right p q hpq).symm
    · by_cases hwp : w = ⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩
      · subst hwp
        rw [fuseEquiv_inl_inr_left]
        exact (sumFuseEmb_inr_inr_left p q hpq).symm
      · rw [fuseEquiv_inl_inr_of_ne _ _ hpq' hwq hwp]
        have h1 := map_val_sumFuseLegEquiv q φ ⟨w, hwq⟩
        have h2 : (sumFuseLegEquiv q φ ⟨w, hwq⟩).1 ≠ Sum.inr ⟨p, hpq⟩ := by
          intro h
          rw [h] at h1
          exact hwp (Subtype.ext h1.symm)
        have h3 := sumFuseEmb_inr_map (V₁ := V₁) (V₂ := V₂) p q hpq _ h2
        rw [h1] at h3
        exact h3.symm

variable [DecidableEq V₁] [DecidableEq V₂] [Fintype L₂]
  (G₁ : Diagram V₁ L₁) (G₂ : Diagram V₂ L₂)

/-- Merging two legs of the second graph that are not glued does not change whether the matching
is proper. -/
theorem glueProper_sum_fuseGraph_iff :
    (G₁.sum (G₂.fuseGraph p q hpq)).GlueProper (matching φ) ↔
      (G₁.sum G₂).GlueProper (matching (φ.trans (Function.Embedding.subtype _))) :=
  glueProper_embed_iff (G₁.sum G₂) (G₁.sum (G₂.fuseGraph p q hpq)) (sumFuseEmb V₁ L₁ p q hpq)
    (sumFuseEmb_injective p q hpq) (sumFuseEmb_pair p q hpq G₁ G₂)
    (sumFuseEmb_legMap p q hpq φ hφ) (matching_injective _) (matching_injective _)
    (sumFuseEmb_rest p q hpq φ hφ)

/-- Gluing commutes with merging two legs of the second graph that are not glued: the graph
glued after the merging is the glued graph with the two legs merged, up to the renaming of the
vertices and of the legs. -/
theorem glue_sum_fuseGraph
    (hpq' : (⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩ :
        {x : L₁ ⊕ L₂ // matching (φ.trans (Function.Embedding.subtype _)) x = x})
      ≠ ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩)
    (hv : (G₁.sum G₂).GlueValid (matching (φ.trans (Function.Embedding.subtype _))))
    (hv' : (G₁.sum (G₂.fuseGraph p q hpq)).GlueValid (matching φ)) :
    (G₁.sum (G₂.fuseGraph p q hpq)).glue (matching φ) hv'
      = (((G₁.sum G₂).glue (matching (φ.trans (Function.Embedding.subtype _))) hv).fuseGraph
          ⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩
          ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩ hpq').map
        (TangleDiagram.halfEdgeEquiv (optionSumEquiv V₁ V₂) (sumFuseLegEquiv q φ)) := by
  have hnone : ((G₁.sum (G₂.fuseGraph p q hpq)).glue (matching φ) hv').pair
      (Sum.inl (Sum.inr none, 0)) = Sum.inr (sumFuseLegEquiv q φ
        ⟨⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩, hpq'⟩) := by
    apply glueIncl_injective (matching φ)
    rw [glueIncl_glue_pair]
    have h1 : (G₁.sum (G₂.fuseGraph p q hpq)).pair (Sum.inl (Sum.inr none, 0))
        = Sum.inr (Sum.inr ⟨p, hpq⟩) := by
      have := sum_pair_inr G₁ (G₂.fuseGraph p q hpq) (Sum.inl (none, 0))
      rw [fuseGraph_pair_none_zero] at this
      exact this
    have h2 : legMap (matching φ) (Sum.inr (Sum.inr ⟨p, hpq⟩) :
        HalfEdge (V₁ ⊕ Option V₂) (L₁ ⊕ {l : L₂ // l ≠ q})) = Sum.inr (Sum.inr ⟨p, hpq⟩) :=
      congrArg Sum.inr (matching_inr_left p q hpq φ hφ)
    have h3 : glueIncl (matching φ) (Sum.inl (Sum.inr none, 0) :
        HalfEdge (V₁ ⊕ Option V₂) {u : L₁ ⊕ {l : L₂ // l ≠ q} // matching φ u = u})
        = Sum.inl (Sum.inr none, 0) := rfl
    rw [h3, glueEnd, h1, chase_of_fixed _ _ _ h2]
    have h4 := map_val_sumFuseLegEquiv q φ
      ⟨⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩, hpq'⟩
    rcases hu : (sumFuseLegEquiv q φ
      ⟨⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩, hpq'⟩).1 with c | ⟨l, hl⟩
    · rw [hu] at h4
      exact absurd h4 Sum.inl_ne_inr
    · rw [hu] at h4
      have hlp : l = p := Sum.inr_injective h4
      subst hlp
      change _ = Sum.inr (sumFuseLegEquiv q φ _).1
      rw [hu]
  ext z
  obtain ⟨w, rfl⟩ := (TangleDiagram.halfEdgeEquiv (optionSumEquiv V₁ V₂)
    (sumFuseLegEquiv q φ)).surjective z
  rw [map_pair_apply]
  rcases fuseEquiv_cases _ _ hpq' w with ⟨x, rfl⟩ | rfl | rfl
  · rw [fuseGraph_pair_emb]
    apply glueIncl_injective (matching φ)
    rw [glueIncl_glue_pair, glueIncl_halfEdgeEquiv_fuseEquiv p q hpq φ hφ hpq',
      glueIncl_halfEdgeEquiv_fuseEquiv p q hpq φ hφ hpq', glueIncl_glue_pair]
    exact glueEnd_embed (G₁.sum G₂) (G₁.sum (G₂.fuseGraph p q hpq)) (sumFuseEmb V₁ L₁ p q hpq)
      (sumFuseEmb_injective p q hpq) (sumFuseEmb_pair p q hpq G₁ G₂)
      (sumFuseEmb_legMap p q hpq φ hφ) hv hv' (legMap_glueIncl _ x)
  · rw [fuseGraph_pair_none_zero]
    exact hnone
  · rw [fuseGraph_pair_leg]
    exact (pair_eq_iff _).mpr hnone.symm

end sumFuse

end Diagram

namespace TangleDiagram

open Diagram

variable {S : Type} (C : TangleDiagram Unit) (D : TangleDiagram S)

section fuse

variable {p q : D.L} (hpq : p ≠ q) (φ : C.L ↪ {l : D.L // l ≠ q}) (hφ : ∀ l, φ l ≠ ⟨p, hpq⟩)

include hφ

/-- Merging two legs of `D` that are not glued does not change whether a gluing is
admissible. -/
theorem glueAdmissible_fuse_iff :
    C.GlueAdmissible (D.fuse p q hpq) φ ↔
      C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _)) := by
  have hpq' : (⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩ :
      {x : C.L ⊕ D.L // matching (φ.trans (Function.Embedding.subtype _)) x = x})
      ≠ ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩ :=
    fun h => hpq (Sum.inr_injective (congrArg Subtype.val h))
  have hv : (C.graph.sum D.graph).GlueValid
      (matching (φ.trans (Function.Embedding.subtype _))) := glueValid_matching C D _
  have hv' : (C.graph.sum (D.graph.fuseGraph p q hpq)).GlueValid (matching φ) :=
    glueValid_matching C (D.fuse p q hpq) φ
  have hproper := glueProper_sum_fuseGraph_iff p q hpq φ hφ C.graph D.graph
  have hglue := glue_sum_fuseGraph p q hpq φ hφ C.graph D.graph hpq' hv hv'
  have hlinked : ((C.graph.sum (D.graph.fuseGraph p q hpq)).glue (matching φ) hv').LegLinked ↔
      ((C.graph.sum D.graph).glue (matching (φ.trans (Function.Embedding.subtype _)))
        hv).LegLinked := by
    rw [hglue]
    exact (forall_exists_linked_map_iff _ _ _).trans (fuseGraph_legLinked_iff _ _ _ hpq')
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨hv, hproper.mp h1, hlinked.mp h2⟩
  · rintro ⟨_, h1, h2⟩
    exact ⟨hv', hproper.mpr h1, hlinked.mpr h2⟩

/-- The legs of the diagram glued after merging `p` and `q` are the legs of the glued diagram
with `p` and `q` merged, at each site and in the same order. -/
theorem glueInto_fuse_legs (h : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _)))
    (h' : C.GlueAdmissible (D.fuse p q hpq) φ)
    (hpq' : (⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩ :
        (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).L)
      ≠ ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩) (s : S) :
    (C.glueInto (D.fuse p q hpq) φ h').legs s
      = (((C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).fuse
          ⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩
          ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩ hpq').legs s).map
        (sumFuseLegEquiv q φ) := by
  have hj : Function.Injective
      (fun u : {u : C.L ⊕ {l : D.L // l ≠ q} // matching φ u = u} =>
        (Sum.map id Subtype.val u.1 : C.L ⊕ D.L)) := fun a b hab =>
    Subtype.ext ((Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩) hab)
  apply (List.map_injective_iff.mpr hj)
  have hL : (C.glueInto (D.fuse p q hpq) φ h').legs s
      = ((D.legs s).filterMap
          (fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none)).filterMap
        (fun l => if hl : matching φ (Sum.inr l) = Sum.inr l then
          some (⟨Sum.inr l, hl⟩ : {u : C.L ⊕ {l : D.L // l ≠ q} // matching φ u = u})
          else none) := rfl
  have hR : ((C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).fuse
        ⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩
        ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩ hpq').legs s
      = ((D.legs s).filterMap
          (fun l => if hl : matching (φ.trans (Function.Embedding.subtype _)) (Sum.inr l)
              = Sum.inr l then
            some (⟨Sum.inr l, hl⟩ :
              {x : C.L ⊕ D.L // matching (φ.trans (Function.Embedding.subtype _)) x = x})
            else none)).filterMap
        (fun w => if hw : w ≠ ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩ then
          some (⟨w, hw⟩ :
            {w : {x : C.L ⊕ D.L // matching (φ.trans (Function.Embedding.subtype _)) x = x} //
              w ≠ ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩})
          else none) := rfl
  rw [hL, hR, List.filterMap_filterMap, List.map_filterMap, List.map_map,
    List.filterMap_filterMap, List.map_filterMap]
  refine List.filterMap_congr fun l _ => ?_
  have hcomp : ((fun u : {u : C.L ⊕ {l : D.L // l ≠ q} // matching φ u = u} =>
      (Sum.map id Subtype.val u.1 : C.L ⊕ D.L)) ∘ ⇑(sumFuseLegEquiv q φ)) = fun w => w.1.1 :=
    funext fun w => map_val_sumFuseLegEquiv q φ w
  rw [hcomp]
  by_cases hlq : l = q
  · subst hlq
    rw [dif_neg (not_not.mpr rfl), dif_pos (matching_trans_subtype_inr_right l φ),
      Option.bind_none, Option.bind_some, dif_neg (not_not.mpr rfl)]
    rfl
  · have hm : matching (φ.trans (Function.Embedding.subtype _)) (Sum.inr l)
        = Sum.map id Subtype.val (matching φ (Sum.inr ⟨l, hlq⟩)) :=
      matching_trans φ (Function.Embedding.subtype _) (Sum.inr ⟨l, hlq⟩)
    rw [dif_pos hlq, Option.bind_some]
    by_cases hfix : matching φ (Sum.inr ⟨l, hlq⟩) = Sum.inr ⟨l, hlq⟩
    · have hfix' : matching (φ.trans (Function.Embedding.subtype _)) (Sum.inr l) = Sum.inr l := by
        rw [hm, hfix]
        rfl
      have hne : (⟨Sum.inr l, hfix'⟩ :
          {x : C.L ⊕ D.L // matching (φ.trans (Function.Embedding.subtype _)) x = x})
          ≠ ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩ :=
        fun h => hlq (Sum.inr_injective (congrArg Subtype.val h))
      rw [dif_pos hfix, dif_pos hfix', Option.bind_some, dif_pos hne]
      rfl
    · have hfix' : ¬ matching (φ.trans (Function.Embedding.subtype _)) (Sum.inr l)
          = Sum.inr l := by
        intro h
        rw [hm] at h
        exact hfix ((Sum.map_injective.mpr
          ⟨Function.injective_id, Subtype.val_injective⟩) h)
      rw [dif_neg hfix, dif_neg hfix', Option.bind_none]
      rfl

/-- Gluing after merging two legs that are not glued gives the glued diagram with the two legs
merged. -/
theorem glueInto_fuse_iso (κ : S → SiteKind)
    (h : C.GlueAdmissible D (φ.trans (Function.Embedding.subtype _)))
    (h' : C.GlueAdmissible (D.fuse p q hpq) φ)
    (hpq' : (⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩ :
        (C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).L)
      ≠ ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩) :
    Iso κ ((C.glueInto D (φ.trans (Function.Embedding.subtype _)) h).fuse
        ⟨Sum.inr p, matching_trans_subtype_inr_left p q hpq φ hφ⟩
        ⟨Sum.inr q, matching_trans_subtype_inr_right q φ⟩ hpq')
      (C.glueInto (D.fuse p q hpq) φ h') :=
  ⟨optionSumEquiv C.V D.V, sumFuseLegEquiv q φ,
    glue_sum_fuseGraph p q hpq φ hφ C.graph D.graph hpq' h.fst h'.fst,
    fun s => SiteKind.SameLegs.of_eq _ (glueInto_fuse_legs C D hpq φ hφ h h' hpq' s)⟩

end fuse

section perm

variable {p q : D.L} (φ : C.L ↪ D.L) (hp : matching φ (Sum.inr p) = Sum.inr p)
  (hq : matching φ (Sum.inr q) = Sum.inr q)

/-- Gluing after an exchange of two legs that are not glued gives the glued diagram with the two
legs exchanged. -/
theorem glueInto_permLegs_iso (κ : S → SiteKind) (h : C.GlueAdmissible D φ)
    (h' : C.GlueAdmissible (D.permLegs (Equiv.swap p q)) φ) :
    Iso κ ((C.glueInto D φ h).permLegs (Equiv.swap ⟨Sum.inr p, hp⟩ ⟨Sum.inr q, hq⟩))
      (C.glueInto (D.permLegs (Equiv.swap p q)) φ h') := by
  refine ⟨Equiv.refl _, Equiv.refl _, Diagram.eq_map_sumCongr_refl _, fun s =>
    SiteKind.SameLegs.of_eq _ ?_⟩
  change List.filterMap
      (fun l => if hl : matching φ (Sum.inr l) = Sum.inr l then
        some (⟨Sum.inr l, hl⟩ : {x : C.L ⊕ D.L // matching φ x = x}) else none)
      (List.map (Equiv.swap p q) (D.legs s))
    = List.map (Equiv.refl {x : C.L ⊕ D.L // matching φ x = x})
      (List.map (Equiv.swap (⟨Sum.inr p, hp⟩ : {x : C.L ⊕ D.L // matching φ x = x})
          ⟨Sum.inr q, hq⟩)
        (List.filterMap
          (fun l => if hl : matching φ (Sum.inr l) = Sum.inr l then
            some (⟨Sum.inr l, hl⟩ : {x : C.L ⊕ D.L // matching φ x = x}) else none)
          (D.legs s)))
  rw [List.filterMap_map, List.map_map, List.map_filterMap]
  refine List.filterMap_congr fun l _ => ?_
  change (if hl : matching φ (Sum.inr (Equiv.swap p q l)) = Sum.inr (Equiv.swap p q l) then
      some (⟨Sum.inr (Equiv.swap p q l), hl⟩ : {x : C.L ⊕ D.L // matching φ x = x}) else none)
    = Option.map (fun w => Equiv.swap (⟨Sum.inr p, hp⟩ : {x : C.L ⊕ D.L // matching φ x = x})
        ⟨Sum.inr q, hq⟩ w) _
  by_cases hlp : l = p
  · subst hlp
    simp only [Equiv.swap_apply_left, dif_pos hq, dif_pos hp, Option.map_some]
  · by_cases hlq : l = q
    · subst hlq
      simp only [Equiv.swap_apply_right, dif_pos hq, dif_pos hp, Option.map_some]
    · rw [Equiv.swap_apply_of_ne_of_ne hlp hlq]
      by_cases hfix : matching φ (Sum.inr l) = Sum.inr l
      · rw [dif_pos hfix, Option.map_some, Equiv.swap_apply_of_ne_of_ne]
        · exact fun h => hlp (Sum.inr_injective (congrArg Subtype.val h))
        · exact fun h => hlq (Sum.inr_injective (congrArg Subtype.val h))
      · rw [dif_neg hfix, Option.map_none]

/-- Two legs that are not glued and follow each other at a site of `D` follow each other at this
site of the glued diagram. -/
theorem glueInto_legs_eq_append (h : C.GlueAdmissible D φ) {t : S} {l₁ l₂ : List D.L}
    (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    ∃ l₁' l₂' : List (C.glueInto D φ h).L,
      (C.glueInto D φ h).legs t = l₁' ++ ⟨Sum.inr p, hp⟩ :: ⟨Sum.inr q, hq⟩ :: l₂' := by
  have hL : (C.glueInto D φ h).legs t
      = (D.legs t).filterMap
        (fun l => if hl : matching φ (Sum.inr l) = Sum.inr l then
          some (⟨Sum.inr l, hl⟩ : {x : C.L ⊕ D.L // matching φ x = x}) else none) := rfl
  refine ⟨l₁.filterMap
      (fun l => if hl : matching φ (Sum.inr l) = Sum.inr l then
        some (⟨Sum.inr l, hl⟩ : {x : C.L ⊕ D.L // matching φ x = x}) else none),
    l₂.filterMap
      (fun l => if hl : matching φ (Sum.inr l) = Sum.inr l then
        some (⟨Sum.inr l, hl⟩ : {x : C.L ⊕ D.L // matching φ x = x}) else none), ?_⟩
  rw [hL, hl, List.filterMap_append, List.filterMap_cons_some (dif_pos hp),
    List.filterMap_cons_some (dif_pos hq)]
  rfl

end perm

end TangleDiagram

end Jacobi
