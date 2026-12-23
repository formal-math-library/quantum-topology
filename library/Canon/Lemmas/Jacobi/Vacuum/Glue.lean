import Canon.Jacobi.ConfigurationIntegral
import Canon.Jacobi.ConnectedClass
import Canon.Jacobi.KnotIntegral
import Canon.Jacobi.Truncation
import Canon.Lemmas.Jacobi.Linked
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Nat.Choose.Sum

/-!
# Named trivalent graphs cut at the component of a vertex

A trivalent graph on the vertices `Fin N` is the union of the component of a given vertex and of
the rest, each numbered in increasing order. So the sum over the graphs without loops of a weight
that is multiplicative under this union satisfies the recursion of the exponential formula.

## Main results

* `Jacobi.Vacuum.cls_glue`: the class of the union is the product of the classes;
* `Jacobi.Vacuum.sum_loopFree_eq`: the recursion.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.Vacuum

open Diagram

variable {N a b : ℕ}

/-- The named trivalent graphs on finitely many vertices are finite in number. -/
theorem finite_diagram (N : ℕ) : Finite (Diagram (Fin N) Empty) :=
  Finite.of_injective Diagram.pair fun _ _ h => Diagram.ext (Equiv.congr_fun h)

/-- The named trivalent graphs without loops. -/
def loopFree (N : ℕ) : Finset (Diagram (Fin N) Empty) :=
  haveI := finite_diagram N
  (Set.toFinite {D : Diagram (Fin N) Empty | D.IsLoopFree}).toFinset

theorem mem_loopFree {D : Diagram (Fin N) Empty} : D ∈ loopFree N ↔ D.IsLoopFree :=
  Set.Finite.mem_toFinset _

open Classical in
/-- The connected named trivalent graphs without loops. -/
def connected (N : ℕ) : Finset (Diagram (Fin N) Empty) :=
  (loopFree N).filter Diagram.Connected

theorem mem_connected {D : Diagram (Fin N) Empty} :
    D ∈ connected N ↔ D.IsLoopFree ∧ D.Connected := by
  simp [connected, mem_loopFree]

/-- The pair of a slot, read from the pairing of the slots. -/
theorem pair_inl {V : Type*} (D : Diagram V Empty) (h : V × Fin 3) :
    D.pair (Sum.inl h) = Sum.inl (D.slotPair h) := by
  rcases hx : D.pair (Sum.inl h) with x | l
  · simp [slotPair, hx]
  · exact l.elim

/-- The pairing of the slots is an involution. -/
theorem slotPair_slotPair {V : Type*} (D : Diagram V Empty) (h : V × Fin 3) :
    D.slotPair (D.slotPair h) = h := by
  have := D.pair_pair (Sum.inl h)
  rw [pair_inl, pair_inl] at this
  exact Sum.inl_injective this

/-- The pairing of the slots has no fixed point. -/
theorem slotPair_ne {V : Type*} (D : Diagram V Empty) (h : V × Fin 3) : D.slotPair h ≠ h :=
  fun e => D.pair_ne (Sum.inl h) (by rw [pair_inl, e])

/-- Trivalent graphs are equal when the pairings of their slots are. -/
theorem ext_slotPair {V : Type*} {D E : Diagram V Empty}
    (h : ∀ x, D.slotPair x = E.slotPair x) : D = E :=
  Diagram.ext fun x => by
    rcases x with x | l
    · rw [pair_inl, pair_inl, h]
    · exact l.elim

/-- A graph has no loop when no slot is paired with one of its vertex. -/
theorem isLoopFree_iff {V : Type*} (D : Diagram V Empty) :
    D.IsLoopFree ↔ ∀ h, (D.slotPair h).1 ≠ h.1 := by
  constructor
  · intro hD h e
    apply hD (Sum.inl h)
    rw [pair_inl]
    exact congrArg Sum.inl e
  · rintro hD (h | l)
    · rw [pair_inl]
      exact fun e => hD h (Sum.inl_injective e)
    · exact l.elim

/-- The union of two named graphs, in the names given by a bijection of the vertices. -/
def glue (e : Fin a ⊕ Fin b ≃ Fin N) (D : Diagram (Fin a) Empty) (E : Diagram (Fin b) Empty) :
    Diagram (Fin N) Empty :=
  (D.closedSum E).relabel e

theorem slotPair_glue_inl (e : Fin a ⊕ Fin b ≃ Fin N) (D : Diagram (Fin a) Empty)
    (E : Diagram (Fin b) Empty) (v : Fin a) (i : Fin 3) :
    (glue e D E).slotPair (e (Sum.inl v), i) =
      (e (Sum.inl (D.slotPair (v, i)).1), (D.slotPair (v, i)).2) := by
  apply Sum.inl_injective (β := Empty)
  rw [← pair_inl, glue, relabel_pair_inl, closedSum_pair_inl, pair_inl]
  rfl

theorem slotPair_glue_inr (e : Fin a ⊕ Fin b ≃ Fin N) (D : Diagram (Fin a) Empty)
    (E : Diagram (Fin b) Empty) (v : Fin b) (i : Fin 3) :
    (glue e D E).slotPair (e (Sum.inr v), i) =
      (e (Sum.inr (E.slotPair (v, i)).1), (E.slotPair (v, i)).2) := by
  apply Sum.inl_injective (β := Empty)
  rw [← pair_inl, glue, relabel_pair_inl, closedSum_pair_inr, pair_inl]
  rfl

/-- The class of the union is the product of the classes. -/
theorem cls_glue (R : Type*) [CommRing R] (e : Fin a ⊕ Fin b ≃ Fin N)
    (D : Diagram (Fin a) Empty) (E : Diagram (Fin b) Empty) :
    Space.of R N (glue e D E) = Space.of R a D * Space.of R b E := by
  rw [← cls_fin N, glue, cls_relabel, ← Space.cls_mul_cls, cls_fin, cls_fin]

/-- The union has no loop exactly when neither part has one. -/
theorem isLoopFree_glue (e : Fin a ⊕ Fin b ≃ Fin N) {D : Diagram (Fin a) Empty}
    {E : Diagram (Fin b) Empty} : (glue e D E).IsLoopFree ↔ D.IsLoopFree ∧ E.IsLoopFree := by
  simp only [isLoopFree_iff]
  constructor
  · refine fun h => ⟨fun x hx => h (e (Sum.inl x.1), x.2) ?_,
      fun x hx => h (e (Sum.inr x.1), x.2) ?_⟩
    · rw [slotPair_glue_inl, Prod.mk.eta, hx]
    · rw [slotPair_glue_inr, Prod.mk.eta, hx]
  · rintro ⟨hD, hE⟩ ⟨w, i⟩
    obtain ⟨v | v, rfl⟩ := e.surjective w
    · rw [slotPair_glue_inl]
      exact fun h => hD (v, i) (Sum.inl_injective (e.injective h))
    · rw [slotPair_glue_inr]
      exact fun h => hE (v, i) (Sum.inr_injective (e.injective h))

/-- The two parts are determined by the union. -/
theorem glue_injective (e : Fin a ⊕ Fin b ≃ Fin N) {D D' : Diagram (Fin a) Empty}
    {E E' : Diagram (Fin b) Empty} (h : glue e D E = glue e D' E') : D = D' ∧ E = E' := by
  refine ⟨ext_slotPair fun x => ?_, ext_slotPair fun x => ?_⟩
  · have h2 := congrArg (fun G : Diagram (Fin N) Empty => G.slotPair (e (Sum.inl x.1), x.2)) h
    simp only [slotPair_glue_inl, Prod.mk.eta, Prod.mk.injEq] at h2
    exact Prod.ext (Sum.inl_injective (e.injective h2.1)) h2.2
  · have h2 := congrArg (fun G : Diagram (Fin N) Empty => G.slotPair (e (Sum.inr x.1), x.2)) h
    simp only [slotPair_glue_inr, Prod.mk.eta, Prod.mk.injEq] at h2
    exact Prod.ext (Sum.inr_injective (e.injective h2.1)) h2.2

/-- A set of vertices is closed when no edge leaves it. -/
def IsClosed (G : Diagram (Fin N) Empty) (S : Finset (Fin N)) : Prop :=
  ∀ h : Fin N × Fin 3, (G.slotPair h).1 ∈ S ↔ h.1 ∈ S

/-- A graph with a closed set of vertices is a union along it. -/
theorem exists_glue_eq {G : Diagram (Fin N) Empty} {S : Finset (Fin N)} (hS : IsClosed G S)
    (e : Fin a ⊕ Fin b ≃ Fin N) (he : ∀ x, e x ∈ S ↔ x.isLeft) :
    ∃ D E, glue e D E = G := by
  have hl : ∀ x : Fin a × Fin 3, ∃ y : Fin a × Fin 3,
      G.slotPair (e (Sum.inl x.1), x.2) = (e (Sum.inl y.1), y.2) := fun x => by
    have h := (hS (e (Sum.inl x.1), x.2)).2 ((he _).2 rfl)
    obtain ⟨v | v, hv⟩ := e.surjective (G.slotPair (e (Sum.inl x.1), x.2)).1
    · exact ⟨(v, _), Prod.ext hv.symm rfl⟩
    · rw [← hv, he] at h
      exact absurd h (by simp)
  have hr : ∀ x : Fin b × Fin 3, ∃ y : Fin b × Fin 3,
      G.slotPair (e (Sum.inr x.1), x.2) = (e (Sum.inr y.1), y.2) := fun x => by
    obtain ⟨v | v, hv⟩ := e.surjective (G.slotPair (e (Sum.inr x.1), x.2)).1
    · have h := (hS (e (Sum.inr x.1), x.2)).1 (by rw [← hv]; exact (he _).2 rfl)
      rw [he] at h
      exact absurd h (by simp)
    · exact ⟨(v, _), Prod.ext hv.symm rfl⟩
  choose f hf using hl
  choose g hg using hr
  have hf2 : ∀ x, f (f x) = x := fun x => by
    have h := slotPair_slotPair G (e (Sum.inl x.1), x.2)
    rw [hf, hf] at h
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    exact Prod.ext (Sum.inl_injective (e.injective h1)) h2
  have hg2 : ∀ x, g (g x) = x := fun x => by
    have h := slotPair_slotPair G (e (Sum.inr x.1), x.2)
    rw [hg, hg] at h
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    exact Prod.ext (Sum.inr_injective (e.injective h1)) h2
  have hf1 : ∀ x, f x ≠ x := fun x h => slotPair_ne G _ ((hf x).trans (by rw [h]))
  have hg1 : ∀ x, g x ≠ x := fun x h => slotPair_ne G _ ((hg x).trans (by rw [h]))
  let D : Diagram (Fin a) Empty :=
    { pair := Equiv.sumCongr ⟨f, f, hf2, hf2⟩ (Equiv.refl _)
      pair_pair := by rintro (x | l) <;> [simp [hf2]; exact l.elim]
      pair_ne := by rintro (x | l) <;> [simp [hf1]; exact l.elim] }
  let E : Diagram (Fin b) Empty :=
    { pair := Equiv.sumCongr ⟨g, g, hg2, hg2⟩ (Equiv.refl _)
      pair_pair := by rintro (x | l) <;> [simp [hg2]; exact l.elim]
      pair_ne := by rintro (x | l) <;> [simp [hg1]; exact l.elim] }
  refine ⟨D, E, ext_slotPair fun ⟨w, i⟩ => ?_⟩
  obtain ⟨v | v, rfl⟩ := e.surjective w
  · rw [slotPair_glue_inl, show D.slotPair (v, i) = f (v, i) from rfl, ← hf]
  · rw [slotPair_glue_inr, show E.slotPair (v, i) = g (v, i) from rfl, ← hg]

open Classical in
/-- The vertices of the component of a vertex. -/
def componentSet (G : Diagram (Fin N) Empty) (z : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun w => G.Linked (Sum.inl z) (Sum.inl w)

theorem mem_componentSet {G : Diagram (Fin N) Empty} {z w : Fin N} :
    w ∈ componentSet G z ↔ G.Linked (Sum.inl z) (Sum.inl w) := by
  simp [componentSet]

theorem isClosed_componentSet (G : Diagram (Fin N) Empty) (z : Fin N) :
    IsClosed G (componentSet G z) := fun h => by
  have hl := G.linked_pair (Sum.inl h)
  rw [pair_inl] at hl
  simp only [mem_componentSet]
  exact ⟨fun h1 => h1.trans hl.symm, fun h1 => h1.trans hl⟩

/-- Linked vertices of the first part stay linked in the union. -/
theorem linked_glue_inl (e : Fin a ⊕ Fin b ≃ Fin N) {D : Diagram (Fin a) Empty}
    (E : Diagram (Fin b) Empty) {v w : Fin a} (h : D.Linked (Sum.inl v) (Sum.inl w)) :
    (glue e D E).Linked (Sum.inl (e (Sum.inl v))) (Sum.inl (e (Sum.inl w))) := by
  refine Linked.map (Sum.map (fun x : Fin a × Fin 3 => (e (Sum.inl x.1), x.2)) id) ?_ ?_ h
    (Sum.inl (v, 0)) (Sum.inl (w, 0)) rfl rfl
  · rintro (x | l)
    · simp only [Sum.map_inl, pair_inl, slotPair_glue_inl, Prod.mk.eta]
    · exact l.elim
  · rintro (x | l) (y | l') hxy
    · refine Linked.of_eq ?_
      simp only [vertexOf, Sum.map_inl, Sum.inl.injEq] at hxy ⊢
      rw [hxy]
    all_goals exact Empty.elim ‹_›

/-- A vertex linked to the first part lies in it and is linked to it there. -/
theorem exists_of_linked_glue (e : Fin a ⊕ Fin b ≃ Fin N) {D : Diagram (Fin a) Empty}
    {E : Diagram (Fin b) Empty} {v : Fin a} {p : Fin N ⊕ Empty}
    (h : (glue e D E).Linked (Sum.inl (e (Sum.inl v))) p) :
    ∃ w, p = Sum.inl (e (Sum.inl w)) ∧ D.Linked (Sum.inl v) (Sum.inl w) := by
  induction h with
  | refl => exact ⟨v, rfl, Linked.refl _ _⟩
  | tail _ hadj ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨⟨u, i⟩ | l, hx, rfl⟩ := hadj
    · simp only [vertexOf, Sum.inl.injEq] at hx
      subst hx
      refine ⟨(D.slotPair (w, i)).1, by rw [pair_inl, slotPair_glue_inl]; rfl, hw.trans ?_⟩
      have := D.linked_pair (Sum.inl (w, i))
      rwa [pair_inl] at this
    · exact l.elim

/-- The component of a vertex of the first part is the first part exactly if that is
connected. -/
theorem componentSet_glue_iff (e : Fin a ⊕ Fin b ≃ Fin N) {S : Finset (Fin N)}
    (he : ∀ x, e x ∈ S ↔ x.isLeft) {z : Fin N} (hz : z ∈ S) (D : Diagram (Fin a) Empty)
    (E : Diagram (Fin b) Empty) : componentSet (glue e D E) z = S ↔ D.Connected := by
  obtain ⟨v | v, rfl⟩ := e.surjective z
  swap
  · exact absurd ((he _).1 hz) (by simp)
  constructor
  · intro h
    have hall : ∀ w, D.Linked (Sum.inl v) (Sum.inl w) := fun w => by
      have hw : e (Sum.inl w) ∈ componentSet (glue e D E) (e (Sum.inl v)) := h ▸ (he _).2 rfl
      obtain ⟨w', hw', hl⟩ := exists_of_linked_glue e (mem_componentSet.1 hw)
      rwa [Sum.inl_injective (e.injective (Sum.inl_injective hw'))]
    refine ⟨⟨Sum.inl v⟩, ?_⟩
    rintro (x | l) (y | l')
    · exact (hall x).symm.trans (hall y)
    all_goals exact Empty.elim ‹_›
  · intro hD
    ext w
    rw [mem_componentSet]
    constructor
    · intro hw
      obtain ⟨w', hw', -⟩ := exists_of_linked_glue e hw
      rw [Sum.inl_injective hw']
      exact (he _).2 rfl
    · intro hw
      obtain ⟨w' | w', rfl⟩ := e.surjective w
      · exact linked_glue_inl e E (hD.2 _ _)
      · exact absurd ((he _).1 hw) (by simp)

/-- The increasing numberings of a set of vertices and of its complement. -/
def blockEquiv {S : Finset (Fin N)} (ha : S.card = a) (hb : Sᶜ.card = b) :
    Fin a ⊕ Fin b ≃ Fin N :=
  finSumEquivOfFinset ha hb

theorem blockEquiv_mem {S : Finset (Fin N)} (ha : S.card = a) (hb : Sᶜ.card = b)
    (x : Fin a ⊕ Fin b) : blockEquiv ha hb x ∈ S ↔ x.isLeft := by
  rcases x with i | i
  · simp [blockEquiv]
  · simp only [blockEquiv, finSumEquivOfFinset_inr, Sum.isLeft_inr, Bool.false_eq_true,
      iff_false]
    exact Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ _ _)

theorem strictMono_blockEquiv_inl {S : Finset (Fin N)} (ha : S.card = a) (hb : Sᶜ.card = b) :
    StrictMono fun i => blockEquiv ha hb (Sum.inl i) := fun i j h => by
  simpa [blockEquiv] using h

theorem strictMono_blockEquiv_inr {S : Finset (Fin N)} (ha : S.card = a) (hb : Sᶜ.card = b) :
    StrictMono fun i => blockEquiv ha hb (Sum.inr i) := fun i j h => by
  simpa [blockEquiv] using h

/-- The recursion of the exponential formula: if a weight of the graphs without loops is
multiplicative under the unions along increasing numberings, its sum over the graphs on `m + 1`
vertices is the sum over `j` of the choices of `j` vertices beside the first one, times the sum
over the connected graphs on them, times the sum over the graphs on the rest. -/
theorem sum_loopFree_eq {A : Type*} [CommSemiring A] (F : ∀ n, Diagram (Fin n) Empty → A)
    (hF : ∀ a b N (e : Fin a ⊕ Fin b ≃ Fin N), StrictMono (fun i => e (Sum.inl i)) →
      StrictMono (fun i => e (Sum.inr i)) → ∀ (D : Diagram (Fin a) Empty)
      (E : Diagram (Fin b) Empty), D.IsLoopFree → E.IsLoopFree →
        F N (glue e D E) = F a D * F b E) (m : ℕ) :
    ∑ G ∈ loopFree (m + 1), F (m + 1) G = ∑ j ∈ Finset.range (m + 1),
      m.choose j • ((∑ D ∈ connected (j + 1), F (j + 1) D) * ∑ E ∈ loopFree (m - j), F (m - j) E) := by
  classical
  let z : Fin (m + 1) := 0
  let f : ℕ → A := fun j =>
    (∑ D ∈ connected (j + 1), F (j + 1) D) * ∑ E ∈ loopFree (m - j), F (m - j) E
  have key : ∀ T ∈ (Finset.univ.erase z).powerset,
      (∑ G ∈ (loopFree (m + 1)).filter (fun G => componentSet G z = insert z T), F (m + 1) G) =
        f T.card := by
    intro T hT
    have hzT : z ∉ T := fun h => (Finset.mem_erase.1 (Finset.mem_powerset.1 hT h)).1 rfl
    have ha : (insert z T).card = T.card + 1 := Finset.card_insert_of_notMem hzT
    have hb : (insert z T)ᶜ.card = m - T.card := by
      rw [Finset.card_compl, ha, Fintype.card_fin]
      omega
    set e := blockEquiv ha hb with he
    have hmem := blockEquiv_mem ha hb
    simp only [f, Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => glue e p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨D, E⟩ hp
      simp only [Finset.mem_product, mem_connected, mem_loopFree] at hp
      rw [Finset.mem_filter, mem_loopFree, isLoopFree_glue,
        componentSet_glue_iff e hmem (Finset.mem_insert_self _ _)]
      exact ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩
    · intro p _ q _ h
      exact Prod.ext (glue_injective e h).1 (glue_injective e h).2
    · intro G hG
      rw [Finset.mem_filter, mem_loopFree] at hG
      have hclosed : IsClosed G (insert z T) := hG.2 ▸ isClosed_componentSet G z
      obtain ⟨D, E, rfl⟩ := exists_glue_eq hclosed e hmem
      rw [isLoopFree_glue, componentSet_glue_iff e hmem (Finset.mem_insert_self _ _)] at hG
      exact ⟨(D, E), by simp [mem_connected, mem_loopFree, hG.1.1, hG.1.2, hG.2], rfl⟩
    · rintro ⟨D, E⟩ hp
      simp only [Finset.mem_product, mem_connected, mem_loopFree] at hp
      exact (hF _ _ _ e (strictMono_blockEquiv_inl ha hb) (strictMono_blockEquiv_inr ha hb) D E
        hp.1.1 hp.2).symm
  calc ∑ G ∈ loopFree (m + 1), F (m + 1) G
      = ∑ T ∈ (Finset.univ.erase z).powerset,
          ∑ G ∈ (loopFree (m + 1)).filter (fun G => componentSet G z = insert z T),
            F (m + 1) G := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun G => (componentSet G z).erase z)
          (t := (Finset.univ.erase z).powerset) (fun G _ => Finset.mem_powerset.2
            (Finset.erase_subset_erase _ (Finset.subset_univ _)))]
        refine Finset.sum_congr rfl fun T hT => Finset.sum_congr ?_ fun _ _ => rfl
        have hzT : z ∉ T := fun h => (Finset.mem_erase.1 (Finset.mem_powerset.1 hT h)).1 rfl
        refine Finset.filter_congr fun G _ => ?_
        have hz : z ∈ componentSet G z := mem_componentSet.2 (Linked.refl _ _)
        constructor
        · intro h
          rw [← h, Finset.insert_erase hz]
        · intro h
          rw [h, Finset.erase_insert hzT]
    _ = ∑ T ∈ (Finset.univ.erase z).powerset, f T.card := Finset.sum_congr rfl key
    _ = _ := by
        rw [Finset.sum_powerset_apply_card, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        simp [f]

end Jacobi.Vacuum
