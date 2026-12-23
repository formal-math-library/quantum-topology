/-
The legs at the vertices of a ciliated graph and the crossings of two edges.
-/
import Canon.Lemmas.FockRosly.EntryLegs

/-!
# The vertices of a ciliated graph

* `vertexLegs Γ S`: the legs at each vertex from the cilium, `vertexList` all of them.
* `covers_vertexList`: every leg is listed once.
* `crossingsOp_vertexList`: the crossings of two edges at the vertices act as the reordering
  operator of the graph algebra.
-/

noncomputable section

open PowerSeries CategoryTheory QuantumGroup QuantumGroup.HadicWeightRep TensorProduct Combinatorics

open Combinatorics.CiliatedGraph (legCrossing crossingOp EntrySpace IsOrientation Before)

namespace FockRoslyModel

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H}

theorem lt_of_before {h h' : H} (a : Γ.Before h h') {v : V} (hh : Γ.vert h = v)
    (hh' : Γ.vert h' = v) : (Γ.order v).lt ⟨h, hh⟩ ⟨h', hh'⟩ := by
  subst hh'
  exact a.2

theorem before_of_lt {h h' : H} {v : V} (hh : Γ.vert h = v) (hh' : Γ.vert h' = v)
    (a : (Γ.order v).lt ⟨h, hh⟩ ⟨h', hh'⟩) : Γ.Before h h' := by
  subst hh'
  exact ⟨hh, a⟩

theorem before_asymm {h h' : H} (a : Γ.Before h h') : ¬Γ.Before h' h := fun b =>
  @lt_asymm _ (Γ.order (Γ.vert h')).toPreorder _ _ (lt_of_before a a.1 rfl)
    (lt_of_before b rfl a.1)

theorem before_irrefl (h : H) : ¬Γ.Before h h := fun a => before_asymm a a

theorem before_vert_eq {h h' : H} (a : Γ.Before h h') : Γ.vert h = Γ.vert h' :=
  a.1

theorem before_or_before {h h' : H} (hv : Γ.vert h = Γ.vert h') (hne : h ≠ h') :
    Γ.Before h h' ∨ Γ.Before h' h := by
  obtain hlt | hgt := @lt_or_gt_of_ne _ (Γ.order (Γ.vert h')) ⟨h, hv⟩ ⟨h', rfl⟩
    (fun e => hne (congrArg Subtype.val e))
  · exact Or.inl (before_of_lt hv rfl hlt)
  · exact Or.inr (before_of_lt rfl hv hgt)

variable (Γ S) in
/-- The half-edge of a leg. -/
def legEnd (p : S × Bool) : H :=
  Γ.edgeEnd p.1.1 p.2

theorem legEnd_injective (hS : Γ.IsOrientation S) : Function.Injective (legEnd Γ S) := by
  have hflip : ∀ e : S, Γ.flip e.1 ∉ S := fun e => (hS e.1).1 e.2
  rintro ⟨e, b⟩ ⟨f, c⟩ h
  cases b <;> cases c
  · rw [show e = f from Subtype.ext h]
  · exact absurd (show Γ.flip f.1 ∈ S from (show e.1 = Γ.flip f.1 from h) ▸ e.2) (hflip f)
  · exact absurd (show Γ.flip e.1 ∈ S from (show Γ.flip e.1 = f.1 from h) ▸ f.2) (hflip e)
  · rw [show e = f from Subtype.ext (by
      rw [← Γ.flip_flip e.1, show Γ.flip e.1 = Γ.flip f.1 from h, Γ.flip_flip])]

open Classical in
/-- The leg of a half-edge. -/
def legOf (hS : Γ.IsOrientation S) (h : H) : S × Bool :=
  if hh : h ∈ S then (⟨h, hh⟩, false)
  else (⟨Γ.flip h, by_contra fun hf => hh ((hS h).2 hf)⟩, true)

theorem legEnd_legOf (hS : Γ.IsOrientation S) (h : H) : legEnd Γ S (legOf hS h) = h := by
  unfold legOf
  split
  · rfl
  · exact Γ.flip_flip h

theorem legOf_legEnd (hS : Γ.IsOrientation S) (p : S × Bool) : legOf hS (legEnd Γ S p) = p :=
  legEnd_injective hS (legEnd_legOf hS _)

/-- The half-edges at a vertex, in their order from the cilium. -/
def vertexEnds (v : V) : List {h : H // Γ.vert h = v} :=
  letI := Γ.order v
  letI := Fintype.ofFinite {h : H // Γ.vert h = v}
  Finset.univ.sort (· ≤ ·)

/-- The legs at a vertex, in their order from the cilium. -/
def vertexLegs (hS : Γ.IsOrientation S) (v : V) : List (S × Bool) :=
  (vertexEnds (Γ := Γ) v).map fun h => legOf hS h.1

theorem mem_vertexLegs (hS : Γ.IsOrientation S) {v : V} {p : S × Bool} :
    p ∈ vertexLegs hS v ↔ Γ.vert (legEnd Γ S p) = v := by
  constructor
  · intro hp
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hp
    rw [legEnd_legOf]
    exact h.2
  · intro hp
    refine List.mem_map.2 ⟨⟨legEnd Γ S p, hp⟩, ?_, legOf_legEnd hS p⟩
    simp [vertexEnds]

theorem vertexLegs_nodup (hS : Γ.IsOrientation S) (v : V) : (vertexLegs hS v).Nodup := by
  refine List.Nodup.map (fun a b h => Subtype.ext ?_) (Finset.sort_nodup _ _)
  rw [← legEnd_legOf hS a.1, ← legEnd_legOf hS b.1]
  exact congrArg _ h

theorem vertexLegs_pairwise (hS : Γ.IsOrientation S) (v : V) :
    (vertexLegs hS v).Pairwise fun p q => Γ.Before (legEnd Γ S p) (legEnd Γ S q) := by
  let _ := Γ.order v
  let _ := Fintype.ofFinite {h : H // Γ.vert h = v}
  have h : (vertexEnds (Γ := Γ) v).Pairwise fun a b => a < b :=
    ((Finset.pairwise_sort (Finset.univ : Finset {h : H // Γ.vert h = v}) (· ≤ ·)).and
      (Finset.sort_nodup _ _)).imp fun hab => lt_of_le_of_ne hab.1 hab.2
  refine List.pairwise_map.2 (h.imp fun {a b} hab => ?_)
  rw [legEnd_legOf, legEnd_legOf]
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  exact before_of_lt ha hb hab

/-- The legs at all vertices. -/
def vertexList (hS : Γ.IsOrientation S) : List (List (S × Bool)) :=
  letI := Fintype.ofFinite V
  (Finset.univ : Finset V).toList.map (vertexLegs hS)

/-- Every leg is listed once. -/
theorem covers_vertexList (hS : Γ.IsOrientation S) : Covers (vertexList hS) := by
  let _ := Fintype.ofFinite V
  refine ⟨List.nodup_flatten.2 ⟨fun L hL => ?_, ?_⟩, fun p => ?_⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hL
    exact vertexLegs_nodup hS v
  · refine List.pairwise_map.2 ((Finset.nodup_toList _).imp fun {v w} hvw p hp hp' => ?_)
    exact hvw ((mem_vertexLegs hS).1 hp ▸ (mem_vertexLegs hS).1 hp')
  · exact List.mem_flatten.2 ⟨vertexLegs hS (Γ.vert (legEnd Γ S p)),
      List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩, (mem_vertexLegs hS).2 rfl⟩

section Restrict

variable [DecidableEq S]

variable (S) in
/-- The ends of the edge `e` in a list of legs. -/
def endsIn (e : S) (L : List (S × Bool)) : List Bool :=
  L.filterMap fun q => if q.1 = e then some q.2 else none

omit [Finite H] in
theorem mem_endsIn {e : S} {L : List (S × Bool)} {b : Bool} :
    b ∈ endsIn S e L ↔ (e, b) ∈ L := by
  simp only [endsIn, List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, c⟩, hq, h⟩
    split at h
    · simp_all
    · simp at h
  · exact fun h => ⟨(e, b), h, by simp⟩

omit [Finite H] in
theorem restrictTo_map (e f : S) (p : S × Bool) : ∀ L : List (S × Bool),
    restrictTo e f (L.map fun q => (q, p)) =
      if p.1 = f then (endsIn S e L).map fun a => (a, p.2) else []
  | [] => by simp [restrictTo, endsIn]
  | q :: L => by
    have ih := restrictTo_map e f p L
    simp only [restrictTo, endsIn, List.map_cons, List.filterMap_cons] at ih ⊢
    by_cases hp : p.1 = f <;> by_cases hq : q.1 = e <;> simp [hp, hq] at ih ⊢ <;> exact ih

open Classical in
variable (Γ) in
/-- The leg `b` of `f` crosses the leg `a` of `e`. -/
def crosses (e f : S) (b a : Bool) : Bool :=
  decide (Γ.Before (Γ.edgeEnd f.1 b) (Γ.edgeEnd e.1 a) ∨
    (b = true ∧ Γ.edgeEnd f.1 b = Γ.edgeEnd e.1 a))

open Classical in
/-- The crossings of two edges at a vertex. -/
theorem restrictTo_legCrossings (hS : Γ.IsOrientation S) (e f : S) : ∀ {L : List (S × Bool)},
    L.Pairwise (fun p q => Γ.Before (legEnd Γ S p) (legEnd Γ S q)) →
      restrictTo e f (legCrossings L) = (endsIn S f L.reverse).flatMap fun b =>
        ((endsIn S e L).filter (crosses Γ e f b)).map fun a => (a, b)
  | [], _ => rfl
  | p :: L, h => by
    obtain ⟨hp, hL⟩ := List.pairwise_cons.1 h
    have ih := restrictTo_legCrossings hS e f hL
    have hold : ∀ b ∈ endsIn S f L.reverse,
        (endsIn S e (p :: L)).filter (crosses Γ e f b) =
          (endsIn S e L).filter (crosses Γ e f b) := fun b hb => by
      by_cases hpe : p.1 = e
      · have hb' : (f, b) ∈ L := List.mem_reverse.1 (mem_endsIn.1 hb)
        have hcr : crosses Γ e f b p.2 = false := by
          refine decide_eq_false fun hc => ?_
          subst hpe
          obtain hc | ⟨-, hc⟩ := hc
          · exact before_asymm (hp _ hb') hc
          · have := hp _ hb'
            exact before_irrefl _ ((show legEnd Γ S (f, b) = legEnd Γ S p from hc) ▸ this)
        rw [endsIn, List.filterMap_cons_some (b := p.2) (by simp [hpe]),
          List.filter_cons_of_neg (by simp [hcr])]
        rfl
      · rw [endsIn, List.filterMap_cons_none (by simp [hpe])]
        rfl
    have hnew : p.1 = f → (endsIn S e (p :: L)).filter (crosses Γ e f p.2) =
        (if p.2 ∧ e = f then [p.2] else []) ++ endsIn S e L := fun hpf => by
      subst hpf
      have hall : (endsIn S e L).filter (crosses Γ e p.1 p.2) = endsIn S e L :=
        List.filter_eq_self.2 fun a ha => decide_eq_true (Or.inl (hp _ (mem_endsIn.1 ha)))
      by_cases hpe : p.1 = e
      · subst hpe
        rw [endsIn, List.filterMap_cons_some (b := p.2) (by simp)]
        cases hb : p.2
        · have hcr : crosses Γ p.1 p.1 false false = false := by
            refine decide_eq_false fun hc => ?_
            obtain hc | ⟨h0, -⟩ := hc
            · exact before_irrefl _ hc
            · simp at h0
          rw [List.filter_cons_of_neg (by simp [hcr])]
          rw [hb] at hall
          simpa [endsIn] using hall
        · have hcr : crosses Γ p.1 p.1 true true = true := decide_eq_true (Or.inr ⟨rfl, rfl⟩)
          rw [List.filter_cons_of_pos (by simp [hcr])]
          rw [hb] at hall
          simpa [endsIn] using hall
      · rw [endsIn, List.filterMap_cons_none (by simp [hpe])]
        rw [if_neg (fun h => hpe h.2.symm)]
        exact hall
    simp only [legCrossings, restrictTo, List.filterMap_append] at ih ⊢
    rw [ih]
    simp only [endsIn, List.reverse_cons, List.filterMap_append, List.flatMap_append]
    rw [List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · exact List.flatMap_congr fun b hb => congrArg _ (hold b hb).symm
    · have hmap := restrictTo_map e f p L
      simp only [restrictTo] at hmap
      rw [hmap]
      by_cases hpf : p.1 = f
      · have hn := hnew hpf
        simp only [endsIn] at hn ⊢
        have hs : List.filterMap (fun q : S × Bool => if q.1 = f then some q.2 else none) [p] =
            [p.2] := by simp [hpf]
        rw [if_pos hpf, hs, List.flatMap_cons, List.flatMap_nil, List.append_nil, hn,
          List.map_append]
        refine congrArg (· ++ _) ?_
        obtain ⟨q, c⟩ := p
        cases c <;> by_cases hef : e = f <;> simp_all
        exact fun h => hef h.symm
      · have hs : List.filterMap (fun q : S × Bool => if q.1 = f then some q.2 else none) [p] =
            [] := by simp [hpf]
        simp only [endsIn]
        rw [if_neg hpf, hs]
        obtain ⟨q, c⟩ := p
        cases c <;> simp_all

omit [DecidableEq S] in
/-- Two lists of ends, each once and in the order of the graph, agree when they have the same
members. -/
theorem ends_eq (e : S) {l l' : List Bool} (hm : ∀ a, a ∈ l ↔ a ∈ l') (hl : l.Nodup)
    (hl' : l'.Nodup)
    (ho : l.Pairwise fun a a' => Γ.Before (Γ.edgeEnd e.1 a) (Γ.edgeEnd e.1 a'))
    (ho' : l'.Pairwise fun a a' => Γ.Before (Γ.edgeEnd e.1 a) (Γ.edgeEnd e.1 a')) : l = l' :=
  ((List.perm_ext_iff_of_nodup hl hl').2 hm).eq_of_pairwise
    (fun _ _ _ _ h h' => absurd h' (before_asymm h)) ho ho'

open Classical in
/-- The crossings of two edges: each end of `f` takes its ends of `e` in turn. -/
theorem restrictTo_vertexList (hS : Γ.IsOrientation S) (e f : S) :
    ∃ bs : List Bool, (bs = [true, false] ∨ bs = [false, true]) ∧
      (Γ.Before (Γ.edgeEnd f.1 false) (Γ.edgeEnd f.1 true) → bs = [true, false]) ∧
      (Γ.Before (Γ.edgeEnd f.1 true) (Γ.edgeEnd f.1 false) → bs = [false, true]) ∧
      restrictTo e f (graphCrossings (vertexList hS)) = bs.flatMap fun b =>
        ((if Γ.Before (Γ.edgeEnd e.1 false) (Γ.edgeEnd e.1 true) then [false, true]
          else [true, false]).filter (crosses Γ e f b)).map fun a => (a, b) := by
  let _ := Fintype.ofFinite V
  let vs := (Finset.univ : Finset V).toList
  let bs := vs.flatMap fun v => endsIn S f (vertexLegs hS v).reverse
  let P : Bool → Bool → Prop := fun b b' => b ≠ b' ∧
    ¬Γ.Before (Γ.edgeEnd f.1 b) (Γ.edgeEnd f.1 b')
  have hmem : ∀ {v b}, b ∈ endsIn S f (vertexLegs hS v).reverse →
      Γ.vert (Γ.edgeEnd f.1 b) = v := fun hb =>
    (mem_vertexLegs hS).1 (List.mem_reverse.1 (mem_endsIn.1 hb))
  have hbs : bs.Pairwise P := by
    refine List.pairwise_flatMap.2 ⟨fun v _ => ?_, (Finset.nodup_toList _).imp ?_⟩
    · refine List.pairwise_filterMap.2 (List.pairwise_reverse.2 ?_)
      refine (((vertexLegs_pairwise hS v).and (vertexLegs_nodup hS v))).imp ?_
      rintro ⟨q, c⟩ ⟨q', c'⟩ hqq b hb b' hb'
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hb hb'
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨fun h => hqq.2 (by rw [h]), before_asymm hqq.1⟩
    · intro v w hvw b hb b' hb'
      refine ⟨fun h => hvw ((hmem hb).symm.trans (h ▸ hmem hb')), fun hB => hvw ?_⟩
      exact (hmem hb).symm.trans ((before_vert_eq hB).trans (hmem hb'))
  have hnd : bs.Nodup := hbs.imp fun h => h.1
  have hall : ∀ b, b ∈ bs := fun b => List.mem_flatMap.2
    ⟨_, Finset.mem_toList.2 (Finset.mem_univ _),
      mem_endsIn.2 (List.mem_reverse.2 ((mem_vertexLegs hS).2 rfl : (f, b) ∈ vertexLegs hS _))⟩
  have hperm : bs.Perm [true, false] :=
    (List.perm_ext_iff_of_nodup hnd (by decide)).2 fun b => by simp [hall b]
  have hcases : bs = [true, false] ∨ bs = [false, true] := by
    obtain ⟨a, c, hac⟩ := List.length_eq_two.1 hperm.length_eq
    rw [hac] at hnd ⊢
    cases a <;> cases c <;> simp_all
  refine ⟨bs, hcases, fun hB => ?_, fun hB => ?_, ?_⟩
  · refine hcases.resolve_right fun h => ?_
    rw [h] at hbs
    exact ((List.pairwise_cons.1 hbs).1 true (by simp)).2 hB
  · refine hcases.resolve_left fun h => ?_
    rw [h] at hbs
    exact ((List.pairwise_cons.1 hbs).1 false (by simp)).2 hB
  · have h1 : restrictTo e f (graphCrossings (vertexList hS)) = vs.flatMap fun v =>
        restrictTo e f (legCrossings (vertexLegs hS v)) := by
      simp only [restrictTo, graphCrossings, vertexList, List.filterMap_flatten, List.map_map,
        List.flatMap_def, vs]
      rfl
    rw [h1, List.flatMap_assoc]
    refine List.flatMap_congr fun v _ => ?_
    rw [restrictTo_legCrossings hS e f (vertexLegs_pairwise hS v)]
    refine List.flatMap_congr fun b hb => congrArg _ ?_
    refine ends_eq (Γ := Γ) e (fun a => ?_) ?_ ?_ ?_ ?_
    · simp only [List.mem_filter, mem_endsIn, mem_vertexLegs]
      refine ⟨fun h => ⟨by split <;> cases a <;> simp, h.2⟩, fun h => ⟨?_, h.2⟩⟩
      obtain hc | ⟨-, hc⟩ := of_decide_eq_true h.2
      · exact (before_vert_eq hc).symm.trans (hmem hb)
      · exact (congrArg Γ.vert hc).symm.trans (hmem hb)
    · refine List.Nodup.filter _ ((vertexLegs_nodup hS v).filterMap ?_)
      rintro ⟨q, c⟩ ⟨q', c'⟩ d hd hd'
      simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hd hd'
      rw [hd.1, hd'.1, hd.2, hd'.2]
    · exact List.Nodup.filter _ (by split <;> decide)
    · refine List.Pairwise.filter _ (List.pairwise_filterMap.2 ?_)
      refine (vertexLegs_pairwise hS v).imp ?_
      rintro ⟨q, c⟩ ⟨q', c'⟩ hqq a ha a' ha'
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ha ha'
      obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨rfl, rfl⟩ := ha'
      exact hqq
    · refine List.pairwise_filter.2 ?_
      have key : ∀ a a', a ≠ a' → crosses Γ e f b a = true → crosses Γ e f b a' = true →
          Γ.Before (Γ.edgeEnd e.1 a) (Γ.edgeEnd e.1 a') ∨
            Γ.Before (Γ.edgeEnd e.1 a') (Γ.edgeEnd e.1 a) := fun a a' hne ha ha' => by
        have hv : ∀ {a}, crosses Γ e f b a = true → Γ.vert (Γ.edgeEnd e.1 a) = v := fun ha => by
          obtain hc | ⟨-, hc⟩ := of_decide_eq_true ha
          · exact (before_vert_eq hc).symm.trans (hmem hb)
          · exact (congrArg Γ.vert hc).symm.trans (hmem hb)
        refine before_or_before ((hv ha).trans (hv ha').symm) fun h => hne ?_
        exact congrArg Prod.snd (legEnd_injective hS (a₁ := (e, a)) (a₂ := (e, a')) h)
      split
      · rename_i hB
        simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
          and_true, List.not_mem_nil, false_imp_iff, implies_true]
        exact fun _ _ => hB
      · rename_i hB
        simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
          and_true, List.not_mem_nil, false_imp_iff, implies_true]
        exact fun ht hf => (key true false (by simp) ht hf).resolve_right hB

end Restrict

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] (W W' : HadicWeightRep Λ B α)

/-- The crossings of a concatenation act one after the other. -/
theorem crossingsOp_append (l l' : List (Bool × Bool)) :
    crossingsOp W W' (l ++ l') = crossingsOp W W' l' * crossingsOp W W' l := by
  simp [crossingsOp, List.map_append, List.reverse_append, List.prod_append]

/-- Crossings of disjoint pairs of legs commute. -/
theorem legCrossing_commute (a : Bool) :
    Commute (legCrossing W W' a true) (legCrossing W W' (!a) false) := by
  cases a
  · let e1 := TensorProduct.congr (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M)
        (LinearEquiv.refl ℂ⟦X⟧ (EntrySpace W')) ≪≫ₗ
      TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ W.M (dual W).M (dual W').M W'.M
    let e2 := TensorProduct.congr (LinearEquiv.refl ℂ⟦X⟧ (EntrySpace W))
        (TensorProduct.comm ℂ⟦X⟧ (dual W').M W'.M) ≪≫ₗ
      TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ (dual W).M W.M W'.M (dual W').M
    let A := crossingOp (dual W') W
    let B' := crossingOp W' (dual W)
    have h12 : ∀ z, e2 z = TensorProduct.comm ℂ⟦X⟧ _ _ (e1 z) :=
      LinearMap.congr_fun (f := e2.toLinearMap)
        (g := (TensorProduct.comm ℂ⟦X⟧ _ _).toLinearMap ∘ₗ e1.toLinearMap)
        (TensorProduct.ext_fourfold' fun φ v ψ w => rfl)
    have h2 : ∀ z, legCrossing W W' true false z =
        e1.symm (TensorProduct.map LinearMap.id B' (e1 z)) := fun z => by
      change e2.symm (TensorProduct.map B' LinearMap.id (e2 z)) = _
      rw [LinearEquiv.symm_apply_eq, h12, h12, LinearEquiv.apply_symm_apply,
        TensorProduct.map_comm]
    refine LinearMap.ext fun z => ?_
    change e1.symm (TensorProduct.map A LinearMap.id (e1 (legCrossing W W' true false z))) =
      legCrossing W W' true false (e1.symm (TensorProduct.map A LinearMap.id (e1 z)))
    rw [h2, h2, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact congrArg e1.symm (LinearMap.congr_fun
      ((TensorProduct.map_comp A LinearMap.id LinearMap.id B').symm.trans
        (TensorProduct.map_comp LinearMap.id B' A LinearMap.id)) (e1 z))
  · refine LinearMap.ext fun z => ?_
    let e1 := TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ (dual W).M W.M (dual W').M W'.M
    let A := crossingOp (dual W') (dual W)
    let B' := crossingOp W' W
    change e1.symm (TensorProduct.map A LinearMap.id (e1 (e1.symm
        (TensorProduct.map LinearMap.id B' (e1 z))))) =
      e1.symm (TensorProduct.map LinearMap.id B' (e1 (e1.symm
        (TensorProduct.map A LinearMap.id (e1 z)))))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact congrArg e1.symm (LinearMap.congr_fun
      ((TensorProduct.map_comp A LinearMap.id LinearMap.id B').symm.trans
        (TensorProduct.map_comp LinearMap.id B' A LinearMap.id)) (e1 z))

open Classical in
/-- The crossings of two edges at the vertices act as the reordering operator. -/
theorem crossingsOp_vertexList [DecidableEq S] (hS : Γ.IsOrientation S) (e f : S) :
    crossingsOp W W' (restrictTo e f (graphCrossings (vertexList hS))) =
      Γ.reorder e.1 f.1 W W' := by
  obtain ⟨bs, hbs, hF, hT, hres⟩ := restrictTo_vertexList hS e f
  let g : Bool → List (Bool × Bool) := fun b =>
    ((if Γ.Before (Γ.edgeEnd e.1 false) (Γ.edgeEnd e.1 true) then [false, true]
      else [true, false]).filter (crosses Γ e f b)).map fun a => (a, b)
  have hlist : Γ.crossingList e.1 f.1 =
      (if Γ.Before (Γ.edgeEnd f.1 false) (Γ.edgeEnd f.1 true) then [true, false]
        else [false, true]).flatMap g := by
    unfold CiliatedGraph.crossingList
    refine List.flatMap_congr fun b _ => congrArg _ (List.filter_congr fun a _ => ?_)
    simp [crosses]
  change _ = crossingsOp W W' (Γ.crossingList e.1 f.1)
  rw [hres, hlist]
  by_cases hB : Γ.Before (Γ.edgeEnd f.1 false) (Γ.edgeEnd f.1 true)
  · rw [if_pos hB, hF hB]
  · rw [if_neg hB]
    obtain rfl | rfl := hbs
    · have hne : ∀ a a', (a, true) ∈ g true → (a', false) ∈ g false → a' = !a :=
          fun a a' ha ha' => by
        simp only [g, List.mem_map, Prod.mk.injEq] at ha ha'
        obtain ⟨a₀, ha, rfl, -⟩ := ha
        obtain ⟨a₁, ha', rfl, -⟩ := ha'
        have hv : ∀ {b c}, crosses Γ e f b c = true →
            Γ.vert (Γ.edgeEnd f.1 b) = Γ.vert (Γ.edgeEnd e.1 c) := fun hc => by
          obtain hc | ⟨-, hc⟩ := of_decide_eq_true hc
          · exact before_vert_eq hc
          · exact congrArg Γ.vert hc
        have h1 := hv (List.mem_filter.1 ha).2
        have h2 := hv (List.mem_filter.1 ha').2
        cases a₀ <;> cases a₁ <;> try rfl
        all_goals
          exfalso
          have hd := before_or_before (h1.trans h2.symm) fun h =>
            Bool.noConfusion (congrArg Prod.snd
              (legEnd_injective hS (a₁ := (f, true)) (a₂ := (f, false)) h))
          obtain hd | hd := hd
          · exact absurd (hT hd) (by simp)
          · exact hB hd
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [crossingsOp_append, crossingsOp_append]
      refine (Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      obtain rfl := hne a a' (List.mem_map.2 ⟨a, ha, rfl⟩) (List.mem_map.2 ⟨a', ha', rfl⟩)
      exact (legCrossing_commute W W' a).symm
    · rfl

end FockRoslyModel
