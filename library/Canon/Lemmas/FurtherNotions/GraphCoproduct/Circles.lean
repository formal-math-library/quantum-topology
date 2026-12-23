import Canon.Lemmas.FiniteTypeFoundations.Diagrams.Coproduct
import Canon.Lemmas.FurtherNotions.GraphCoproduct.Basic

/-!
# Choices of sides for a glued graph with circles

Gluing all legs of a graph in pairs gives a graph without legs and some circles without vertices.
A choice of sides for the components of the graph that keeps the pairs together is a choice of sides
for the glued graph and for every circle.

## Main definitions and results

* `FurtherNotions.GraphCoproduct.closedGlue`: the glued graph.
* `FurtherNotions.GraphCoproduct.image_loopClasses`: the circles of a part of a glued graph.
* `FurtherNotions.GraphCoproduct.sum_keepsPairs`: the choices of sides.
-/

open Jacobi Jacobi.Diagram Jacobi.GaussianParts FiniteTypeFoundations

noncomputable section

namespace FurtherNotions.GraphCoproduct

section Part

variable {V L V' L' : Type*} {G : Diagram V L} {m : L → L} {G' : Diagram V' L'} {m' : L' → L'}
  {i : HalfEdge V' L' → HalfEdge V L} (hp : ∀ x, G.pair (i x) = i (G'.pair x))
  (hl : ∀ x, legMap m (i x) = i (legMap m' x))
include hp hl

/-- The chains from the half-edges of a part are the chains of the part. -/
theorem reach_iff_of_part (x : HalfEdge V' L') (y : HalfEdge V L) :
    G.Reach m (i x) y ↔ ∃ x', y = i x' ∧ G'.Reach m' x x' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨x, rfl, Reach.refl G' m' x⟩
    | @tail b c _ hbc ih =>
      obtain ⟨x', rfl, hx'⟩ := ih
      rcases hbc with rfl | rfl
      · exact ⟨_, hp x', hx'.trans (reach_pair G' m' x')⟩
      · exact ⟨_, hl x', hx'.trans (reach_legMap G' m' x')⟩
  · rintro ⟨x', rfl, h⟩
    induction h with
    | refl => exact Reach.refl G m _
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      rcases hbc with rfl | rfl
      · rw [← hp]
        exact reach_pair G m _
      · rw [← hl]
        exact reach_legMap G m _

/-- The circles of a part of a glued graph are the circles of the graph that meet the part. -/
theorem image_loopClasses (hm : ∀ l, m (m l) = l) (hi : Function.Injective i) :
    Set.image i '' loopClasses G' m' = {C ∈ loopClasses G m | ∃ x, i x ∈ C} := by
  have hr := reach_iff_of_part hp hl
  have hc : ∀ x, joinClass G m (i x) = i '' joinClass G' m' x := fun x =>
    Set.ext fun y => (hr x y).trans ⟨fun ⟨x', h, h'⟩ => ⟨x', h', h.symm⟩,
      fun ⟨x', h', h⟩ => ⟨x', h.symm, h'⟩⟩
  have ho : ∀ x, OnCircle G m (i x) ↔ OnCircle G' m' x := fun x => by
    refine ⟨fun h y hy he => h (i y) ((hr x _).2 ⟨y, rfl, hy⟩) (by rw [hl, he]),
      fun h y hy he => ?_⟩
    obtain ⟨x', rfl, hx'⟩ := (hr x y).1 hy
    exact h x' hx' (hi ((hl x').symm.trans he))
  ext C
  constructor
  · rintro ⟨S, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨⟨i x, (ho x).2 hx, (hc x).symm⟩, x, x, mem_joinClass_self x, rfl⟩
  · rintro ⟨⟨z, hz, rfl⟩, x, hx⟩
    exact ⟨_, ⟨x, (ho x).1 (hz.of_reach hx), rfl⟩,
      (hc x).symm.trans (joinClass_eq_of_reach hm hx)⟩

end Part

section Choices

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] {G : Diagram V L}

/-- The graph without legs obtained by gluing all legs in pairs. -/
def closedGlue (G : Diagram V L) (m : LegPairs L) [IsEmpty {l : L // m.1 l = l}] :
    Diagram V Empty :=
  (G.glue m.1 (G.glueValid_of_involutive m.2)).relabelLegs (Equiv.equivOfIsEmpty _ Empty)

/-- The edges of the glued graph. -/
theorem closedGlue_pair (G : Diagram V L) (m : LegPairs L) [IsEmpty {l : L // m.1 l = l}]
    (x : HalfEdge V {l : L // m.1 l = l}) :
    (closedGlue G m).pair (legEquiv V (Equiv.equivOfIsEmpty _ Empty) x) =
      legEquiv V (Equiv.equivOfIsEmpty _ Empty)
        ((G.glue m.1 (G.glueValid_of_involutive m.2)).pair x) :=
  map_pair_apply _ _ x

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- Only the half-edges at the vertices are left alone when all legs are glued. -/
theorem exists_vertex_of_legMap_eq {m : LegPairs L} [IsEmpty {l : L // m.1 l = l}]
    {z : HalfEdge V L} (h : legMap m.1 z = z) : ∃ x, z = Sum.inl x := by
  rcases z with x | l
  · exact ⟨x, rfl⟩
  · exact (IsEmpty.false (⟨l, Sum.inr_injective h⟩ : {l : L // m.1 l = l})).elim

/-- The edge of the glued graph at a half-edge is the chain that leads to another one. -/
theorem closedGlue_pair_eq_iff (G : Diagram V L) (m : LegPairs L) [IsEmpty {l : L // m.1 l = l}]
    (x y : V × Fin 3) : (closedGlue G m).pair (Sum.inl x) = Sum.inl y ↔
      x ≠ y ∧ G.Reach m.1 (Sum.inl x) (Sum.inl y) := by
  have h := closedGlue_pair G m (Sum.inl x)
  have h1 := glueIncl_glue_pair G (G.glueValid_of_involutive m.2) (Sum.inl x)
  constructor
  · intro hxy
    refine ⟨fun e => (closedGlue G m).pair_ne (Sum.inl x) (hxy.trans (congrArg _ e.symm)), ?_⟩
    rcases h2 : (G.glue m.1 (G.glueValid_of_involutive m.2)).pair (Sum.inl x) with z | l
    · obtain rfl : z = y := Sum.inl_injective ((congrArg _ h2).symm.trans (h.symm.trans hxy))
      rw [h2] at h1
      exact Eq.subst (motive := G.Reach m.1 (Sum.inl x)) h1.symm (reach_glueEnd G m.1 _)
    · exact isEmptyElim l
  · rintro ⟨hxy, hr⟩
    have h2 : (G.glue m.1 (G.glueValid_of_involutive m.2)).pair (Sum.inl x) = Sum.inl y :=
      glueIncl_injective m.1 (h1.trans (G.glueEnd_eq_of_reach m.2 rfl rfl
        (fun e => hxy (Sum.inl_injective e).symm) hr))
    exact h.trans (congrArg _ h2)

/-- A choice of sides for the glued graph is the same at the two ends of every chain. -/
theorem IsSides.eq_of_reach {m : LegPairs L} [IsEmpty {l : L // m.1 l = l}] {c : V → Bool}
    (hc : IsSides (closedGlue G m) c) {x y : V × Fin 3}
    (h : G.Reach m.1 (Sum.inl x) (Sum.inl y)) : c y.1 = c x.1 := by
  by_cases hxy : x = y
  · rw [hxy]
  · have h1 := hc (Sum.inl x)
    rwa [(closedGlue_pair_eq_iff G m x y).2 ⟨hxy, h⟩] at h1

/-- A glued part is a part of the glued graph. -/
theorem isOver_closedGlue {m : LegPairs L} [IsEmpty {l : L // m.1 l = l}] {V' L' : Type}
    [Fintype V'] [DecidableEq V'] [Fintype L'] [DecidableEq L'] {G' : Diagram V' L'}
    {m' : LegPairs L'} [IsEmpty {l : L' // m'.1 l = l}] {i : HalfEdge V' L' → HalfEdge V L}
    (hp : ∀ x, G.pair (i x) = i (G'.pair x)) (hl : ∀ x, legMap m.1 (i x) = i (legMap m'.1 x))
    (hi : Function.Injective i) {f : V' → V}
    (hf : ∀ x, i (Sum.inl x) = Sum.inl (f x.1, x.2)) :
    Checks.ConnectedPart.IsOver f (closedGlue G' m') (closedGlue G m) := by
  rintro (x | l)
  swap
  · exact l.elim
  rcases h : (closedGlue G' m').pair (Sum.inl x) with y | l
  swap
  · exact l.elim
  obtain ⟨hxy, hr⟩ := (closedGlue_pair_eq_iff G' m' x y).1 h
  refine ((closedGlue_pair_eq_iff G m (f x.1, x.2) (f y.1, y.2)).2 ⟨fun e => hxy ?_, ?_⟩).symm
  · exact Sum.inl_injective (hi ((hf x).trans ((congrArg Sum.inl e).trans (hf y).symm)))
  · rw [← hf, ← hf]
    exact (reach_iff_of_part hp hl _ _).2 ⟨_, rfl, hr⟩

/-- A choice of sides for the components that keeps the pairs together. -/
def KeepsPairs (G : Diagram V L) (m : LegPairs L) (c : V ⊕ L → Bool) : Prop :=
  G.IsSideChoice c ∧ ∀ l, c (Sum.inr (m.1 l)) = c (Sum.inr l)

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- A choice of sides that keeps the pairs together is the same along every chain. -/
theorem KeepsPairs.eq_of_reach {m : LegPairs L} {c : V ⊕ L → Bool} (hc : KeepsPairs G m c)
    {x y : HalfEdge V L} (h : G.Reach m.1 x y) : c (vertexOf y) = c (vertexOf x) :=
  DiagramSpace.eq_of_reach_of_isSideChoice hc.1 hc.2 h

/-- A choice of sides that keeps the pairs together is one for the glued graph. -/
theorem KeepsPairs.isSides {m : LegPairs L} [IsEmpty {l : L // m.1 l = l}] {c : V ⊕ L → Bool}
    (hc : KeepsPairs G m c) : IsSides (closedGlue G m) (c ∘ Sum.inl) := by
  rintro (x | l)
  · rcases h : (closedGlue G m).pair (Sum.inl x) with y | l
    · exact hc.eq_of_reach ((closedGlue_pair_eq_iff G m x y).1 h).2
    · exact l.elim
  · exact l.elim

/-- The choices of sides for the components that keep the pairs together are the choices of sides
for the glued graph and for every circle. -/
theorem exists_equiv_keepsPairs (G : Diagram V L) (m : LegPairs L)
    [IsEmpty {l : L // m.1 l = l}] :
    ∃ e : {c // KeepsPairs G m c} ≃ {c // IsSides (closedGlue G m) c} × (loopClasses G m.1 → Bool),
      ∀ c, (e c).1.1 = c.1 ∘ Sum.inl ∧ ∀ C, ∀ z ∈ C.1, (e c).2 C = c.1 (vertexOf z) := by
  classical
  have hend : ∀ z : HalfEdge V L, ¬ OnCircle G m.1 z → ∃ x, G.Reach m.1 z (Sum.inl x) := by
    intro z hz
    simp only [OnCircle, not_forall, not_not] at hz
    obtain ⟨y, hy, hy'⟩ := hz
    obtain ⟨x, rfl⟩ := exists_vertex_of_legMap_eq hy'
    exact ⟨x, hy⟩
  have hv : ∀ x, ¬ OnCircle G m.1 (Sum.inl x) := fun x h => h _ (Reach.refl G m.1 _) rfl
  choose y hy using hend
  have hmem : ∀ (C : loopClasses G m.1), ∃ z, z ∈ C.1 := by
    rintro ⟨_, z, -, rfl⟩
    exact ⟨z, mem_joinClass_self z⟩
  choose r hr using hmem
  have hreach : ∀ (C : loopClasses G m.1), ∀ z ∈ C.1, G.Reach m.1 (r C) z := by
    rintro ⟨_, z₀, h₀, rfl⟩ z hz
    exact (Reach.symm m.2 (hr ⟨_, z₀, h₀, rfl⟩)).trans hz
  -- the side of a half-edge
  let ext : {c // IsSides (closedGlue G m) c} × (loopClasses G m.1 → Bool) → HalfEdge V L → Bool :=
    fun p z => if h : OnCircle G m.1 z then p.2 ⟨joinClass G m.1 z, z, h, rfl⟩
      else p.1.1 (y z h).1
  have hext : ∀ p {x z}, G.Reach m.1 x z → ext p z = ext p x := by
    intro p x z h
    by_cases hx : OnCircle G m.1 x
    · have hz := hx.of_reach h
      simp only [ext, dif_pos hx, dif_pos hz]
      exact congrArg p.2 (Subtype.ext (joinClass_eq_of_reach m.2 h))
    · have hz : ¬ OnCircle G m.1 z := fun hz => hx (hz.of_reach (h.symm m.2))
      simp only [ext, dif_neg hx, dif_neg hz]
      exact p.1.2.eq_of_reach (((hy x hx).symm m.2).trans (h.trans (hy z hz)))
  have hextv : ∀ p x, ext p (Sum.inl x) = p.1.1 x.1 := by
    intro p x
    simp only [ext, dif_neg (hv x)]
    exact p.1.2.eq_of_reach (hy _ (hv x))
  have hextc : ∀ p z, Sum.elim p.1.1 (fun l => ext p (Sum.inr l)) (vertexOf z) = ext p z := by
    rintro p (x | l)
    · exact (hextv p x).symm
    · rfl
  refine ⟨⟨fun c => (⟨c.1 ∘ Sum.inl, c.2.isSides⟩, fun C => c.1 (vertexOf (r C))),
    fun p => ⟨Sum.elim p.1.1 fun l => ext p (Sum.inr l), fun x => ?_, fun l => ?_⟩,
    fun c => ?_, fun p => ?_⟩, fun c => ⟨rfl, fun C z hz => ?_⟩⟩
  · rw [hextc, hextc]
    exact hext p (reach_pair G m.1 x)
  · exact hext p (reach_legMap G m.1 (Sum.inr l))
  · refine Subtype.ext (funext fun a => ?_)
    rcases a with v | l
    · rfl
    · change ext _ (Sum.inr l) = c.1 (vertexOf (Sum.inr l))
      by_cases h : OnCircle G m.1 (Sum.inr l)
      · simp only [ext, dif_pos h]
        exact c.2.eq_of_reach ((hreach ⟨_, _, h, rfl⟩ _ (mem_joinClass_self _)).symm m.2)
      · simp only [ext, dif_neg h]
        exact c.2.eq_of_reach (hy _ h)
  · refine Prod.ext (Subtype.ext rfl) (funext fun C => ?_)
    change Sum.elim p.1.1 (fun l => ext p (Sum.inr l)) (vertexOf (r C)) = p.2 C
    rw [hextc]
    obtain ⟨C, z, hz, rfl⟩ := C
    have h : OnCircle G m.1 (r ⟨_, z, hz, rfl⟩) := hz.of_reach (hr ⟨_, z, hz, rfl⟩)
    simp only [ext, dif_pos h]
    exact congrArg p.2 (Subtype.ext (joinClass_eq_of_reach m.2 (hr ⟨_, z, hz, rfl⟩)))
  · exact (c.2.eq_of_reach (hreach C z hz)).symm

open Classical in
/-- **The choices of sides for a glued graph with circles.** A choice of sides that keeps the pairs
together is weighted by a factor for every circle, which depends on the side of the circle. -/
theorem sum_keepsPairs {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A] (G : Diagram V L)
    (m : LegPairs L) [IsEmpty {l : L // m.1 l = l}] (δ : Bool → k) (F : (V → Bool) → A) :
    (∑ c : V ⊕ L → Bool, if KeepsPairs G m c then
      (∏ b, δ b ^ {C ∈ loopClasses G m.1 | ∃ z ∈ C, c (vertexOf z) = b}.ncard) •
        F (c ∘ Sum.inl) else 0) =
      (∑ b, δ b) ^ G.glueLoops m.1 • ∑ c, if IsSides (closedGlue G m) c then F c else 0 := by
  obtain ⟨e, he⟩ := exists_equiv_keepsPairs G m
  have hfin : Finite (loopClasses G m.1) := Set.toFinite _
  have := Fintype.ofFinite (loopClasses G m.1)
  have hw : ∀ c : {c // KeepsPairs G m c},
      ∏ b, δ b ^ {C ∈ loopClasses G m.1 | ∃ z ∈ C, c.1 (vertexOf z) = b}.ncard =
        ∏ C, δ ((e c).2 C) := by
    intro c
    rw [← Finset.prod_fiberwise Finset.univ (e c).2]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Finset.prod_congr rfl fun C hC => by rw [(Finset.mem_filter.1 hC).2], Finset.prod_const]
    congr 1
    rw [show {C ∈ loopClasses G m.1 | ∃ z ∈ C, c.1 (vertexOf z) = b} =
      Subtype.val '' {C | (e c).2 C = b} from Set.ext fun C => ?_,
      Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card',
      Set.toFinset_ofPred]
    constructor
    · rintro ⟨hC, z, hz, h⟩
      exact ⟨⟨C, hC⟩, ((he c).2 ⟨C, hC⟩ z hz).trans h, rfl⟩
    · rintro ⟨⟨_, z, hz, rfl⟩, hC, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, z, mem_joinClass_self z,
        ((he c).2 ⟨_, z, hz, rfl⟩ z (mem_joinClass_self z)).symm.trans hC⟩
  rw [← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_subtype _ (fun c => by simp : ∀ c, c ∈ _ ↔ KeepsPairs G m c),
    Finset.sum_subtype _ (fun c => by simp : ∀ c, c ∈ _ ↔ IsSides (closedGlue G m) c),
    Fintype.sum_equiv e _ (fun p => (∏ C, δ (p.2 C)) • F p.1.1) fun c => by
      rw [hw, (he c).1], Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only
  rw [← Finset.sum_smul, ← Fintype.prod_sum fun (_ : loopClasses G m.1) b => δ b, Finset.prod_const,
    Finset.card_univ, glueLoops_eq_ncard_loopClasses m.2, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

end Choices

end FurtherNotions.GraphCoproduct

end
