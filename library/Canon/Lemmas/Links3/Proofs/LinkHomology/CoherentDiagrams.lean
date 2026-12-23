import Canon.Lemmas.HomotopyCoherent.HocolimReduce
import Canon.Lemmas.HomotopyCoherent.Reduce
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.ChainTimes
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimMap
import Canon.Published3.HomotopyCoherent.DiagramMap

/-!
# Homotopy coherent diagrams on a partially ordered set

The proofs give a homotopy coherent diagram on a partially ordered set `P` by its maps on the
strictly decreasing chains, that is, on the sequences of morphisms without identities.  It is an
official diagram on `P`, where a morphism goes from an element to a smaller one: the parameters that
follow the morphisms ending at the same element are multiplied together, and this product is the
time of the element.  Every official diagram on `P` is that of exactly one diagram of the proofs,
and the strictly natural maps of two diagrams are the same in both forms.

## Main definitions and results

* `time`: the time of an element on a sequence of morphisms with parameters.
* `diagram`: the official diagram of a diagram of the proofs.
* `exists_map_eq`: on chains it has the given maps.
* `ofDiagram`: the diagram of the proofs of an official diagram on a poset.
* `diagram_ofDiagram`, `ofDiagram_diagram`: the two constructions are inverse to each other.
* `homEquiv`: the strictly natural maps.
-/

open CategoryTheory HomotopyCoherentDiagram OrderDual
open Canon.LinkHomology (IsListIn IsChainBetween exists_isListIn eq_of_forgets_one)
open scoped unitInterval

namespace Published3.Links.CoherentDiagrams

variable {P : Type} [PartialOrder P] {w x y z : Pᵒᵈ}

section Time

open Classical in
/-- The time of an element of the poset on a sequence of morphisms with parameters: the product of
the parameters after the morphisms that end at the element. -/
noncomputable def time (t : ℕ → I) (v : P) : ∀ {y : Pᵒᵈ}, Quiver.Path x y → I
  | _, .nil => 1
  | y, .cons p _ => time t v p * if v = ofDual y then t p.length else 1

/-- The times on a concatenation are the products of the times on the two parts. -/
theorem time_comp (t : ℕ → I) (v : P) (p : Quiver.Path x y) (q : Quiver.Path y z) :
    time t v (p.comp q) = time t v p * time (fun j => t (p.length + j)) v q := by
  induction q with
  | nil => exact (mul_one _).symm
  | cons q f ih =>
    rw [Quiver.Path.comp_cons, time, ih, mul_assoc, Quiver.Path.length_comp]
    rfl

/-- The times depend on one parameter for every morphism. -/
theorem time_congr {t t' : ℕ → I} (v : P) (p : Quiver.Path x y)
    (h : ∀ j, j < p.length → t j = t' j) : time t v p = time t' v p := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    rw [time, time, ih fun j hj => h j (Nat.lt_succ_of_lt hj), h _ (Nat.lt_succ_self _)]

/-- The times of the other elements than the last do not depend on the last parameter. -/
theorem time_congr_of_ne {t t' : ℕ → I} {v : P} (p : Quiver.Path x y) (hv : v ≠ ofDual y)
    (h : ∀ j, j + 1 < p.length → t j = t' j) : time t v p = time t' v p := by
  cases p with
  | nil => rfl
  | cons p f =>
    rw [time, time, if_neg hv, if_neg hv, time_congr v p fun j hj => h j (Nat.succ_lt_succ hj)]

/-- An identity in first place changes only the time of the first object. -/
theorem time_id_first (t : ℕ → I) {v : P} (hv : v ≠ ofDual x) (q : Quiver.Path x y) :
    time t v ((𝟙 x : x ⟶ x).toPath.comp q) = time (skip 0 t) v q := by
  rw [time_comp, Quiver.Hom.toPath, time, if_neg hv, time, mul_one, one_mul]
  exact congrArg (fun t => time t v q) (funext fun j => congrArg t (Nat.add_comm _ _))

/-- Where a parameter is `1`, the composite of two morphisms has the same times. -/
theorem time_one (t : ℕ → I) (v : P) (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    {z' : Pᵒᵈ} (q : Quiver.Path z z') (ht : t p.length = 1) :
    time t v ((p.cons f).comp (g.toPath.comp q)) =
      time (skip p.length t) v ((p.cons (f ≫ g)).comp q) := by
  have h₁ : time (skip p.length t) v p = time t v p :=
    time_congr v p fun j hj => skip_of_lt t hj
  have h₂ : (fun j => skip p.length t ((p.cons (f ≫ g)).length + j)) =
      fun j => t ((p.cons f).length + (g.toPath.length + j)) := funext fun j => by
    rw [skip_of_le t (by simp only [Quiver.Path.length_cons]; omega)]
    congr 1
    simp only [Quiver.Path.length_cons, Quiver.Path.length_toPath]
    omega
  rw [time_comp, time_comp, time_comp, h₂, time, time, h₁, ht, ite_self, mul_one,
    skip_of_le t le_rfl, Quiver.Hom.toPath, time, time, one_mul, mul_assoc]
  rfl

/-- An identity after a morphism does not change the times. -/
theorem time_id_later (t : ℕ → I) (v : P) (p : Quiver.Path w x) (f : x ⟶ y)
    (q : Quiver.Path y z) : time t v ((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)) =
      time (merge p.length t) v ((p.cons f).comp q) := by
  have h₁ : time (merge p.length t) v p = time t v p :=
    time_congr v p fun j hj => merge_of_lt t hj
  have h₂ : (fun j => merge p.length t ((p.cons f).length + j)) =
      fun j => t ((p.cons f).length + ((𝟙 y : y ⟶ y).toPath.length + j)) := funext fun j => by
    rw [merge_of_gt t (by simp only [Quiver.Path.length_cons]; omega)]
    congr 1
    simp only [Quiver.Path.length_cons, Quiver.Path.length_toPath]
    omega
  rw [time_comp, time_comp, time_comp, h₂, time, time, h₁, merge_self, Quiver.Hom.toPath, time,
    time, one_mul]
  split_ifs <;> simp [mul_assoc]

/-- The times are continuous in the parameters. -/
theorem continuous_time (v : P) (p : Quiver.Path x y) : Continuous fun t => time t v p := by
  induction p with
  | nil => exact continuous_const
  | cons p f ih =>
    refine ih.mul ?_
    split_ifs
    · exact continuous_apply _
    · exact continuous_const

end Time

section Objects

/-- A sequence of morphisms ends at an element below the first. -/
theorem le_of_path (p : Quiver.Path x y) : ofDual y ≤ ofDual x := by
  induction p with
  | nil => exact le_rfl
  | @cons b c p f ih => exact (show ofDual c ≤ ofDual b from leOfHom f).trans ih

/-- A sequence of morphisms that does not end at a smaller element ends at the first. -/
theorem eq_of_path (p : Quiver.Path x y) (h : ¬ ofDual y < ofDual x) : x = y :=
  ((le_of_path p).eq_of_not_lt h).symm

/-- The objects of a sequence of morphisms, without the first. -/
def objects : ∀ {y : Pᵒᵈ}, Quiver.Path x y → Set P
  | _, .nil => ∅
  | y, .cons p _ => insert (ofDual y) (objects p)

/-- A sequence of morphisms has finitely many objects. -/
theorem finite_objects (p : Quiver.Path x y) : (objects p).Finite := by
  induction p with
  | nil => exact Set.finite_empty
  | cons p f ih => exact ih.insert _

/-- The objects of a concatenation. -/
theorem objects_comp (p : Quiver.Path x y) (q : Quiver.Path y z) :
    objects (p.comp q) = objects q ∪ objects p := by
  induction q with
  | nil => exact (Set.empty_union _).symm
  | cons q f ih => rw [Quiver.Path.comp_cons, objects, ih, objects, Set.insert_union]

/-- The objects of a sequence of morphisms lie between its ends. -/
theorem le_of_mem_objects {v : P} (p : Quiver.Path x y) (hv : v ∈ objects p) :
    ofDual y ≤ v ∧ v ≤ ofDual x := by
  induction p with
  | nil => exact absurd hv (Set.notMem_empty v)
  | @cons b c p f ih =>
    rcases hv with rfl | hv
    · exact ⟨le_rfl, le_of_path (p.cons f)⟩
    · exact ⟨(show ofDual c ≤ ofDual b from leOfHom f).trans (ih hv).1, (ih hv).2⟩

/-- The objects of a sequence of morphisms are comparable. -/
theorem objects_le_or_le (p : Quiver.Path x y) :
    ∀ a ∈ objects p, ∀ b ∈ objects p, a ≤ b ∨ b ≤ a := by
  induction p with
  | nil => exact fun a ha => absurd ha (Set.notMem_empty a)
  | @cons b c p f ih =>
    have h {v} (hv : v ∈ objects (p.cons f)) : ofDual c ≤ v := (le_of_mem_objects _ hv).1
    intro a ha a' ha'
    rcases ha with rfl | ha₁
    · exact .inl (h ha')
    · rcases ha' with rfl | ha₂
      · exact .inr (h (.inr ha₁))
      · exact ih a ha₁ a' ha₂

/-- The objects of a sequence of morphisms that satisfy a condition form a decreasing list. -/
theorem exists_list (p : Quiver.Path x y) (φ : P → Prop) : ∃ (m : ℕ) (c : Fin m → P),
    IsListIn φ c ∧ ∀ v, v ∈ Set.range c ↔ v ∈ objects p ∧ φ v := by
  have hs : (objects p ∩ {v | φ v}).Finite := (finite_objects p).inter_of_left _
  obtain ⟨m, c, hc, h⟩ := exists_isListIn φ hs.toFinset
    (fun v hv => (hs.mem_toFinset.1 hv).2) fun a ha b hb =>
      objects_le_or_le p a (hs.mem_toFinset.1 ha).1 b (hs.mem_toFinset.1 hb).1
  rw [hs.coe_toFinset] at h
  exact ⟨m, c, hc, fun v => h ▸ Iff.rfl⟩

/-- The time of an element that is no object of the sequence is `1`. -/
theorem time_eq_one (t : ℕ → I) {v : P} (p : Quiver.Path x y) (hv : v ∉ objects p) :
    time t v p = 1 := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    rw [objects, Set.mem_insert_iff, not_or] at hv
    rw [time, ih hv.2, if_neg hv.1, mul_one]

/-- Above the middle of a concatenation the times are those of the first part. -/
theorem time_comp_left (t : ℕ → I) {v : P} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (hv : ofDual y < v) : time t v (p.comp q) = time t v p := by
  rw [time_comp, time_eq_one _ q fun h => hv.not_ge (le_of_mem_objects q h).2, mul_one]

/-- Below the middle of a concatenation the times are those of the second part. -/
theorem time_comp_right (t : ℕ → I) {v : P} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (hv : v < ofDual y) : time t v (p.comp q) = time (fun j => t (p.length + j)) v q := by
  rw [time_comp, time_eq_one _ p fun h => hv.not_ge (le_of_mem_objects p h).1, one_mul]

/-- The last object of a sequence with different ends, and its time if the last parameter is `0`. -/
theorem time_last (p : Quiver.Path x y) (h : ofDual y ≠ ofDual x) :
    ofDual y ∈ objects p ∧ ∀ t : ℕ → I, t (p.length - 1) = 0 → time t (ofDual y) p = 0 := by
  cases p with
  | nil => exact absurd rfl h
  | cons p f =>
    refine ⟨Set.mem_insert _ _, fun t ht => ?_⟩
    rw [time, if_pos rfl]
    exact (congrArg _ ht).trans (mul_zero _)

variable {m : ℕ} {c : Fin m → P} (hc : ∀ i j, i < j → c j < c i) (i : Fin m) {v : P}
  (hv : v ∈ Set.range c)

include hc hv

/-- The members of a decreasing list above one of them. -/
theorem mem_range_before (h : c i < v) : v ∈ Set.range (c ∘ Fin.castLE i.isLt.le) := by
  obtain ⟨k, rfl⟩ := hv
  have hk : k < i := by
    by_contra hk
    rcases (not_lt.1 hk).lt_or_eq with hk | rfl
    · exact lt_asymm h (hc i k hk)
    · exact lt_irrefl _ h
  exact ⟨⟨k, hk⟩, rfl⟩

/-- The members of a decreasing list below one of them. -/
theorem mem_range_after (h : v < c i) :
    v ∈ Set.range fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩ := by
  obtain ⟨k, rfl⟩ := hv
  have hk : i < k := by
    by_contra hk
    rcases (not_lt.1 hk).lt_or_eq with hk | rfl
    · exact lt_asymm h (hc k i hk)
    · exact lt_irrefl _ h
  have hk' : (i : ℕ) < k := hk
  exact ⟨⟨k - (i + 1), by omega⟩, congrArg c (Fin.ext (by simp only; omega))⟩

end Objects

section Diagram

variable (D : Canon.LinkHomology.HomotopyCoherentDiagram P)

/-- The map of a diagram for a sequence of morphisms that ends at a smaller element: the map of the
chain of the objects in between, at their times. -/
noncomputable def chainMap (p : Quiver.Path x y) (h : ofDual y < ofDual x) :
    C((ℕ → I) × D.space (ofDual x), D.space (ofDual y)) :=
  let e := exists_list p fun v => v < ofDual x ∧ ofDual y < v
  (D.map (e.choose_spec.choose_spec.1.isChainBetween h)).comp
    ⟨fun q => (fun i => time q.1 (e.choose_spec.choose i) p, q.2),
      (continuous_pi fun _ => (continuous_time _ p).comp continuous_fst).prodMk continuous_snd⟩

/-- The map for a sequence of morphisms is that of every chain which contains all the elements of a
time different from `1`. -/
theorem chainMap_eq (p : Quiver.Path x y) (h : ofDual y < ofDual x) {m : ℕ} {c : Fin m → P}
    (hc : IsChainBetween (ofDual x) c (ofDual y)) (T : P → I) (t : ℕ → I)
    (hT : ∀ v, v < ofDual x → ofDual y < v → T v = time t v p)
    (hcp : ∀ v, v < ofDual x → ofDual y < v → T v ≠ 1 → v ∈ Set.range c)
    (a : D.space (ofDual x)) : chainMap D p h (t, a) = D.map hc (T ∘ c, a) := by
  have e := exists_list p fun v => v < ofDual x ∧ ofDual y < v
  have he := e.choose_spec.choose_spec
  have hne {v} (h₁ : v < ofDual x) (h₂ : ofDual y < v) (h : T v ≠ 1) : v ∈ objects p := by
    by_contra hv
    exact h ((hT v h₁ h₂).trans (time_eq_one t p hv))
  have key : (fun i => time t (e.choose_spec.choose i) p) = T ∘ e.choose_spec.choose :=
    funext fun i => (hT _ (he.1.1 i).1 (he.1.1 i).2).symm
  refine (congrArg (fun s => D.map (he.1.isChainBetween h) (s, a)) key).trans ?_
  exact eq_of_forgets_one _ (fun _ h' t => D.map (h'.isChainBetween h) (t, a))
    (fun _ h' i t ht => D.map_one _ i t ht a) T he.1 ⟨fun i => ⟨hc.2.1 i, hc.2.2.1 i⟩, hc.2.2.2⟩
    (fun i hi => hcp _ (he.1.1 i).1 (he.1.1 i).2 hi)
    fun i hi => (he.2 _).2 ⟨hne (hc.2.1 i) (hc.2.2.1 i) hi, hc.2.1 i, hc.2.2.1 i⟩

/-- Sequences of morphisms with the same times have the same map. -/
theorem chainMap_congr {p p' : Quiver.Path x y} (h : ofDual y < ofDual x) {t t' : ℕ → I}
    (hT : ∀ v, v < ofDual x → ofDual y < v → time t v p = time t' v p') (a : D.space (ofDual x)) :
    chainMap D p h (t, a) = chainMap D p' h (t', a) := by
  have e := exists_list p' fun v => v < ofDual x ∧ ofDual y < v
  exact chainMap_eq D p h (e.choose_spec.choose_spec.1.isChainBetween h) (fun v => time t' v p') t
    (fun v h₁ h₂ => (hT v h₁ h₂).symm)
    (fun v h₁ h₂ hv => (e.choose_spec.choose_spec.2 v).2
      ⟨by_contra fun hv' => hv (time_eq_one t' p' hv'), h₁, h₂⟩) a

/-- The projection to the space of an element, for two names of the element. -/
def proj {A : Type} [TopologicalSpace A] (h : x = y) :
    C(A × D.space (ofDual x), D.space (ofDual y)) :=
  h ▸ ⟨Prod.snd, continuous_snd⟩

open Classical in
/-- The map of a diagram for a sequence of morphisms, which is the identity if the sequence consists
of identities. -/
noncomputable def diagramMap (p : Quiver.Path x y) :
    C((Fin (p.length - 1) → I) × D.space (ofDual x), D.space (ofDual y)) :=
  if h : ofDual y < ofDual x then (chainMap D p h).comp ⟨fun q => (extendSeq q.1, q.2),
    (continuous_extendSeq.comp continuous_fst).prodMk continuous_snd⟩
  else proj D (eq_of_path p h)

/-- The map for a sequence that ends at a smaller element. -/
theorem diagramMap_of_lt (p : Quiver.Path x y) (h : ofDual y < ofDual x) (t : ℕ → I)
    (a : D.space (ofDual x)) : diagramMap D p (fun j => t j, a) = chainMap D p h (t, a) := by
  rw [diagramMap, dif_pos h]
  exact chainMap_congr D h (fun v _ hv => time_congr_of_ne p hv.ne' fun j hj =>
    extendSeq_restrict t (by omega)) a

/-- The map for a sequence that ends where it starts. -/
theorem diagramMap_self (p : Quiver.Path x x) (t : Fin (p.length - 1) → I)
    (a : D.space (ofDual x)) : diagramMap D p (t, a) = a := by
  rw [diagramMap, dif_neg (lt_irrefl _)]
  rfl

/-- Sequences of morphisms with the same times have the same map. -/
theorem diagramMap_congr {p p' : Quiver.Path x y} {t t' : ℕ → I}
    (hT : ∀ v, v < ofDual x → ofDual y < v → time t v p = time t' v p') (a : D.space (ofDual x)) :
    diagramMap D p (fun j => t j, a) = diagramMap D p' (fun j => t' j, a) := by
  by_cases h : ofDual y < ofDual x
  · rw [diagramMap_of_lt D p h, diagramMap_of_lt D p' h, chainMap_congr D h hT]
  · obtain rfl := eq_of_path p h
    rw [diagramMap_self, diagramMap_self]

/-- Where the time of a member of a chain is `0`, the map of the chain is a composite. -/
theorem map_zero_of_times {u v w : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween u c w)
    (i : Fin m) (hv : c i = v) (T : P → I) (hT : T v = 0)
    (hb : IsChainBetween u (c ∘ Fin.castLE i.isLt.le) v)
    (ha : IsChainBetween v (fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩) w)
    (a : D.space u) : D.map hc (T ∘ c, a) =
      D.map ha (T ∘ fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩,
        D.map hb (T ∘ c ∘ Fin.castLE i.isLt.le, a)) := by
  subst hv
  exact D.map_zero hc i (T ∘ c) hT a

/-- Where a parameter is `0`, the map of a sequence of morphisms is a composite. -/
theorem diagramMap_zero (p : Quiver.Path x y) (q : Quiver.Path y z) (t : ℕ → I)
    (a : D.space (ofDual x)) (ht : t (p.length - 1) = 0) :
    diagramMap D (p.comp q) (fun j => t j, a) =
      diagramMap D q (fun j => t (p.length + j), diagramMap D p (fun j => t j, a)) := by
  by_cases hp : ofDual y < ofDual x
  swap
  · obtain rfl := eq_of_path p hp
    rw [diagramMap_self]
    exact diagramMap_congr D (fun v hv _ => time_comp_right t p q hv) a
  by_cases hq : ofDual z < ofDual y
  swap
  · obtain rfl := eq_of_path q hq
    rw [diagramMap_self]
    exact diagramMap_congr D (fun v _ hv => time_comp_left t p q hv) a
  obtain ⟨m, c, hc, hcp⟩ := exists_list (p.comp q) fun v => v < ofDual x ∧ ofDual z < v
  obtain ⟨i, hi⟩ := (hcp (ofDual y)).2 ⟨objects_comp p q ▸ .inr (time_last p hp.ne).1, hp, hq⟩
  have hC := hc.isChainBetween (hq.trans hp)
  let T : P → I := fun v => time t v (p.comp q)
  have hT : T (ofDual y) = 0 := by
    rw [show T (ofDual y) = _ from time_comp t _ p q, (time_last p hp.ne).2 t ht, zero_mul]
  have hTc (v) (h₁ : v < ofDual x) (h₂ : ofDual z < v) (h : T v ≠ 1) : v ∈ Set.range c :=
    (hcp v).2 ⟨by_contra fun hv => h (time_eq_one t _ hv), h₁, h₂⟩
  have hb : IsChainBetween (ofDual x) (c ∘ Fin.castLE i.isLt.le) (ofDual y) := hi ▸ hC.before i
  have ha : IsChainBetween (ofDual y) (fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩)
    (ofDual z) := hi ▸ hC.after i
  rw [diagramMap_of_lt D _ (hq.trans hp), diagramMap_of_lt D p hp,
    diagramMap_of_lt D q hq (fun j => t (p.length + j)),
    chainMap_eq D _ _ hC T t (fun _ _ _ => rfl) hTc, map_zero_of_times D hC i hi T hT hb ha,
    chainMap_eq D p hp hb T t (fun v _ hv => time_comp_left t p q hv) fun v h₁ h₂ h =>
      mem_range_before hc.2 i (hTc v h₁ (hq.trans h₂) h) (hi ▸ h₂),
    chainMap_eq D q hq ha T _ (fun v hv _ => time_comp_right t p q hv) fun v h₁ h₂ h =>
      mem_range_after hc.2 i (hTc v (h₁.trans hp) h₂ h) (hi ▸ h₁)]

/-- **The official diagram** of a homotopy coherent diagram on a poset, with the same spaces. -/
noncomputable def diagram : HomotopyCoherentDiagram (C := Pᵒᵈ) (fun x => D.space (ofDual x))
    fun x => D.base (ofDual x) where
  map p := diagramMap D p
  map_base {x y} p t := by
    by_cases h : ofDual y < ofDual x
    · rw [diagramMap, dif_pos h]
      exact D.map_base _ _
    · obtain rfl := eq_of_path p h
      exact diagramMap_self D p t _
  map_nil x t a := diagramMap_self D _ t a
  map_zero p q t a ht := diagramMap_zero D p q t a ht
  map_one p f g q t a ht := diagramMap_congr D (fun v _ _ => time_one t v p f g q ht) a
  map_id_first q t a := diagramMap_congr D (fun v hv _ => time_id_first t hv.ne q) a
  map_id_middle {x y z} p q t a hp _ := by
    cases p with
    | nil => exact absurd rfl hp
    | cons p f => exact diagramMap_congr D (fun v _ _ => time_id_later t v p f q) a
  map_id_last {x y} p t a := diagramMap_congr D (fun v _ hv => by
    rw [time, if_neg hv.ne', mul_one]) a

end Diagram

section Chain

/-- The sequence of morphisms through a decreasing list below an element. -/
theorem exists_path {u : P} : ∀ {m : ℕ} (c : Fin m → P), IsListIn (· < u) c →
    ∃ (y : Pᵒᵈ) (p : Quiver.Path (toDual u) y), p.length = m ∧
      (∀ v, v < u → (∀ i, v < c i) → v ≤ ofDual y) ∧ objects p = Set.range c ∧
      ∀ (t : ℕ → I) (i : Fin m), time t (c i) p = t i := by
  intro m
  induction m with
  | zero =>
    exact fun c _ => ⟨_, .nil, rfl, fun v hv _ => hv.le, (Set.range_eq_empty c).symm,
      fun t i => i.elim0⟩
  | succ m ih =>
    intro c hc
    obtain ⟨y, p, hl, hy, ho, ht⟩ := ih (c ∘ Fin.castSucc)
      ⟨fun i => hc.1 _, fun i j h => hc.2 _ _ h⟩
    have hlt (i : Fin m) : c (Fin.last m) < c i.castSucc := hc.2 _ _ (Fin.castSucc_lt_last i)
    have hle : ofDual (toDual (c (Fin.last m))) ≤ ofDual y := hy _ (hc.1 _) hlt
    refine ⟨toDual (c (Fin.last m)), p.cons (homOfLE hle), congrArg (· + 1) hl,
      fun v _ hv => (hv _).le, ?_, fun t i => ?_⟩
    · rw [objects, ho]
      ext v
      constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        induction i using Fin.lastCases with
        | last => exact .inl rfl
        | cast i => exact .inr ⟨i, rfl⟩
    · rw [time, ofDual_toDual]
      induction i using Fin.lastCases with
      | last =>
        rw [time_eq_one t p, one_mul, if_pos rfl, hl]
        · rfl
        · rw [ho]
          rintro ⟨i, hi⟩
          exact (hlt i).ne' hi
      | cast i => rw [if_neg (hlt i).ne', mul_one]; exact ht t i

/-- **The maps of chains.**  The official diagram has the map of a chain as the map of the sequence
of morphisms through the chain. -/
theorem exists_map_eq {u w : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween u c w) :
    ∃ p : Quiver.Path (toDual u) (toDual w),
      ∀ (D : Canon.LinkHomology.HomotopyCoherentDiagram P) (t : Fin m → I) (a : D.space u),
        (diagram D).map p (fun j => extendSeq t j, a) = D.map hc (t, a) := by
  obtain ⟨y, p, -, hy, ho, ht⟩ := exists_path c ⟨hc.2.1, hc.2.2.2⟩
  have hle : ofDual (toDual w) ≤ ofDual y := hy w hc.1 hc.2.2.1
  have f : y ⟶ toDual w := homOfLE hle
  refine ⟨p.cons f, fun D t a => ?_⟩
  have hv {v : P} (hv : w < v) : time (extendSeq t) v (p.cons f) = time (extendSeq t) v p := by
    rw [time, ofDual_toDual, if_neg hv.ne', mul_one]
  refine (diagramMap_of_lt D _ hc.1 _ a).trans ((chainMap_eq D _ hc.1 hc
    (fun v => time (extendSeq t) v p) _ (fun v _ h => (hv h).symm) (fun v _ _ h => ?_) a).trans ?_)
  · exact ho ▸ by_contra fun h' => h (time_eq_one _ p h')
  · exact congrArg (fun s => D.map hc (s, a)) (funext fun i =>
      (ht _ i).trans (extendSeq_of_lt t i.2))

variable {D E : Canon.LinkHomology.HomotopyCoherentDiagram P}

/-- **Strictly natural maps** between two diagrams on a poset are those between the official
diagrams, given by the same maps of the spaces. -/
noncomputable def homEquiv : D.Hom E ≃ CoherentDiagramMap (diagram D) (diagram E) where
  toFun f :=
    { toFun x := f.app (ofDual x)
      map_pt x := f.app_base (ofDual x)
      map_map {x y} p t a := by
        change diagramMap E p (t, _) = f.app _ (diagramMap D p (t, a))
        by_cases h : ofDual y < ofDual x
        · rw [diagramMap, diagramMap, dif_pos h, dif_pos h]
          exact f.natural _ _ a
        · obtain rfl := eq_of_path p h
          rw [diagramMap_self, diagramMap_self] }
  invFun φ :=
    { app x := φ.toFun (toDual x)
      app_base x := φ.map_pt (toDual x)
      natural hc t a := by
        obtain ⟨p, hp⟩ := exists_map_eq hc
        rw [← hp D, ← hp E]
        exact φ.map_map p _ a }
  left_inv _ := rfl
  right_inv _ := rfl

end Chain

section Official

variable {X : Pᵒᵈ → Type} [∀ x, TopologicalSpace (X x)] {pt : ∀ x, X x}
  (F : HomotopyCoherentDiagram X pt)

/-- A sequence of morphisms with parameters has no identities and no parameter `1`, or an official
diagram has the same map for a shorter sequence with the same times. -/
theorem exists_shorter (p : Quiver.Path x y) (t : ℕ → I) :
    (Burnside.NoIdentity p ∧ ∀ j, j + 1 < p.length → t j ≠ 1) ∨
      ∃ (q : Quiver.Path x y) (s : ℕ → I), q.length < p.length ∧
        (∀ v, v < ofDual x → ofDual y < v → time t v p = time s v q) ∧
        ∀ a, F.map p (fun j => t j, a) = F.map q (fun j => s j, a) := by
  by_cases hp : Burnside.NoIdentity p
  · by_cases ht : ∀ j, j + 1 < p.length → t j ≠ 1
    · exact .inl ⟨hp, ht⟩
    push Not at ht
    obtain ⟨j, hj, hj1⟩ := ht
    obtain ⟨w, z, p, f, q, rfl, rfl⟩ := exists_eq_cons_comp p j (by omega)
    rw [Quiver.Path.length_comp, Quiver.Path.length_cons] at hj
    obtain ⟨w', z', p', g, q, rfl, hp'⟩ := exists_eq_cons_comp q 0 (by omega)
    obtain rfl := Quiver.Path.eq_of_length_zero p' hp'
    obtain rfl := Quiver.Path.eq_nil_of_length_zero p' hp'
    refine .inr ⟨(p.cons (f ≫ g)).comp q, skip p.length t, ?_,
      fun v _ _ => time_one t v p f g q hj1, fun a => F.map_one p f g q t a hj1⟩
    simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_nil]
    omega
  · obtain ⟨w, p, q, rfl⟩ := exists_eq_comp_id_comp p hp
    by_cases hp0 : p.length = 0
    · obtain rfl := Quiver.Path.eq_of_length_zero p hp0
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p hp0
      rw [Quiver.Path.nil_comp]
      refine .inr ⟨q, skip 0 t, ?_, fun v hv _ => time_id_first t hv.ne q, F.map_id_first q t⟩
      simp only [Quiver.Path.length_comp, Quiver.Path.length_toPath]
      omega
    by_cases hq0 : q.length = 0
    · obtain rfl := Quiver.Path.eq_of_length_zero q hq0
      obtain rfl := Quiver.Path.eq_nil_of_length_zero q hq0
      refine .inr ⟨p, t, Nat.lt_succ_self _, fun v _ hv => ?_, F.map_id_last p t⟩
      change time t v (p.cons _) = _
      rw [time, if_neg hv.ne', mul_one]
    · refine .inr ⟨p.comp q, merge (p.length - 1) t, ?_, fun v _ _ => ?_,
        fun a => F.map_id_middle p q t a hp0 hq0⟩
      · simp only [Quiver.Path.length_comp, Quiver.Path.length_toPath]
        omega
      · cases p with
        | nil => exact absurd rfl hp0
        | cons p f => exact time_id_later t v p f q

/-- A sequence of morphisms without identities ends at a smaller element unless it is empty. -/
theorem lt_of_noIdentity {p : Quiver.Path x y} (hp : Burnside.NoIdentity p) (h : p.length ≠ 0) :
    ofDual y < ofDual x := by
  cases p with
  | nil => exact absurd rfl h
  | @cons b _ p f =>
    rw [Burnside.noIdentity_cons] at hp
    exact (lt_of_le_of_ne (show ofDual y ≤ ofDual b from leOfHom f) fun e =>
      hp.2 (congrArg toDual e.symm) (Subsingleton.elim _ _)).trans_le (le_of_path p)

/-- The last object but one of a sequence without identities is strictly between the ends, or it is
the first; in the first case its time is the last parameter. -/
theorem time_last_object {b : Pᵒᵈ} {p : Quiver.Path x b} {f : b ⟶ y}
    (hp : Burnside.NoIdentity (p.cons f)) (h : p.length ≠ 0) (t : ℕ → I) :
    ofDual b < ofDual x ∧ ofDual y < ofDual b ∧
      time t (ofDual b) (p.cons f) = t (p.length - 1) := by
  rw [Burnside.noIdentity_cons] at hp
  have hy : ofDual y < ofDual b := lt_of_le_of_ne (leOfHom f) fun e =>
    hp.2 (congrArg toDual e.symm) (Subsingleton.elim _ _)
  refine ⟨lt_of_noIdentity hp.1 h, hy, ?_⟩
  rw [time, if_neg hy.ne', mul_one]
  cases p with
  | nil => exact absurd rfl h
  | @cons c _ p g =>
    have hc : ofDual b < ofDual c := by
      rw [Burnside.noIdentity_cons] at hp
      exact lt_of_le_of_ne (leOfHom g) fun e =>
        hp.1.2 (congrArg toDual e.symm) (Subsingleton.elim _ _)
    rw [time, if_pos rfl, time_eq_one t p fun h => hc.not_ge (le_of_mem_objects p h).1, one_mul]
    rfl

/-- Sequences without identities and without parameters `1` that have the same times are equal. -/
theorem eq_of_times {p q : Quiver.Path x y} {t s : ℕ → I} (hp : Burnside.NoIdentity p)
    (hq : Burnside.NoIdentity q) (ht : ∀ j, j + 1 < p.length → t j ≠ 1)
    (hs : ∀ j, j + 1 < q.length → s j ≠ 1)
    (hT : ∀ v, v < ofDual x → ofDual y < v → time t v p = time s v q) :
    p = q ∧ ∀ j, j + 1 < p.length → t j = s j := by
  induction p with
  | nil =>
    have hq0 : q.length = 0 := by_contra fun h => lt_irrefl _ (lt_of_noIdentity hq h)
    exact ⟨(Quiver.Path.eq_nil_of_length_zero q hq0).symm, fun j hj => by simp at hj⟩
  | @cons b y p f ih =>
    cases q with
    | nil => exact absurd (lt_of_noIdentity hp (Nat.succ_ne_zero _)) (lt_irrefl _)
    | @cons c _ q g =>
      have key {b c : Pᵒᵈ} {p : Quiver.Path x b} {q : Quiver.Path x c} {f : b ⟶ y} {g : c ⟶ y}
          {t s : ℕ → I} (hp : Burnside.NoIdentity (p.cons f))
          (ht : ∀ j, j + 1 < (p.cons f).length → t j ≠ 1)
          (hT : ∀ v, v < ofDual x → ofDual y < v → time t v (p.cons f) = time s v (q.cons g)) :
          ofDual c ≤ ofDual b := by
        by_cases h : p.length = 0
        · obtain rfl := Quiver.Path.eq_of_length_zero p h
          exact le_of_path q
        · obtain ⟨h₁, h₂, h₃⟩ := time_last_object hp h t
          have h₄ : time s (ofDual b) (q.cons g) ≠ 1 := by
            rw [← hT _ h₁ h₂, h₃]
            exact ht _ (by rw [Quiver.Path.length_cons]; omega)
          rw [time, if_neg h₂.ne', mul_one] at h₄
          exact (le_of_mem_objects q (by_contra fun hb => h₄ (time_eq_one s q hb))).1
      obtain rfl : b = c := congrArg toDual
        ((key hq hs fun v h₁ h₂ => (hT v h₁ h₂).symm).antisymm (key hp ht hT))
      obtain rfl : f = g := Subsingleton.elim _ _
      have hpq := hp
      have hqq := hq
      rw [Burnside.noIdentity_cons] at hpq hqq
      have hy : ofDual y < ofDual b := lt_of_le_of_ne (leOfHom f) fun e =>
        hpq.2 (congrArg toDual e.symm) (Subsingleton.elim _ _)
      obtain ⟨rfl, h⟩ := ih hpq.1 hqq.1 (fun j hj => ht j (Nat.lt_succ_of_lt hj))
        (fun j hj => hs j (Nat.lt_succ_of_lt hj)) fun v h₁ h₂ => by
          have := hT v h₁ (hy.trans h₂)
          rwa [time, time, if_neg (hy.trans h₂).ne', if_neg (hy.trans h₂).ne', mul_one,
            mul_one] at this
      refine ⟨rfl, fun j hj => ?_⟩
      rw [Quiver.Path.length_cons] at hj
      by_cases hj' : j + 1 < p.length
      · exact h j hj'
      · have hp0 : p.length ≠ 0 := by omega
        obtain ⟨h₁, h₂, h₃⟩ := time_last_object hp hp0 t
        have h₄ := (time_last_object hp hp0 s).2.2
        rw [← hT _ h₁ h₂, h₃] at h₄
        rwa [show j = p.length - 1 by omega]

/-- The map of an official diagram for a sequence of morphisms depends only on the times of the
elements between its ends. -/
theorem map_eq_of_times {p q : Quiver.Path x y} {t s : ℕ → I}
    (hT : ∀ v, v < ofDual x → ofDual y < v → time t v p = time s v q) (a : X x) :
    F.map p (fun j => t j, a) = F.map q (fun j => s j, a) := by
  induction hn : p.length + q.length using Nat.strong_induction_on generalizing p q t s with
  | _ n ih =>
    rcases exists_shorter F p t with ⟨hp, ht⟩ | ⟨p', t', hl, hT', hm⟩
    · rcases exists_shorter F q s with ⟨hq, hs⟩ | ⟨q', s', hl, hT', hm⟩
      · obtain ⟨rfl, h⟩ := eq_of_times hp hq ht hs hT
        exact congrArg (fun u => F.map p (u, a)) (funext fun j => h j (by omega))
      · rw [hm]
        exact ih _ (by omega) (fun v h₁ h₂ => (hT v h₁ h₂).trans (hT' v h₁ h₂)) rfl
    · rw [hm]
      exact ih _ (by omega) (fun v h₁ h₂ => (hT' v h₁ h₂).symm.trans (hT v h₁ h₂)) rfl

/-- There is a sequence of morphisms through every chain. -/
theorem exists_chainPath {u w : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween u c w) :
    ∃ p : Quiver.Path (toDual u) (toDual w), p.length = m + 1 ∧
      (∀ v ∈ objects p, w < v → v ∈ Set.range c) ∧
        ∀ (t : ℕ → I) (i : Fin m), time t (c i) p = t i := by
  obtain ⟨y, p, hl, hy, ho, ht⟩ := exists_path c ⟨hc.2.1, hc.2.2.2⟩
  have hle : ofDual (toDual w) ≤ ofDual y := hy w hc.1 hc.2.2.1
  refine ⟨p.cons (homOfLE hle), congrArg (· + 1) hl, fun v hv hw => ?_, fun t i => ?_⟩
  · rcases hv with rfl | hv
    · exact absurd hw (lt_irrefl _)
    · exact ho ▸ hv
  · rw [time, ofDual_toDual, if_neg (hc.2.2.1 i).ne', mul_one, ht]

/-- The sequence of morphisms through a chain. -/
noncomputable def chainPath {u w : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween u c w) :
    Quiver.Path (toDual u) (toDual w) :=
  (exists_chainPath hc).choose

section ChainPath

variable {u w : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween u c w)

/-- The sequence through a chain has one morphism more than the chain has elements. -/
theorem length_chainPath : (chainPath hc).length = m + 1 :=
  (exists_chainPath hc).choose_spec.1

/-- The objects of the sequence through a chain are those of the chain. -/
theorem mem_range_of_mem_objects {v : P} (hv : v ∈ objects (chainPath hc)) (h : w < v) :
    v ∈ Set.range c :=
  (exists_chainPath hc).choose_spec.2.1 v hv h

/-- The times of the sequence through a chain are the parameters. -/
theorem time_chainPath (t : ℕ → I) (i : Fin m) : time t (c i) (chainPath hc) = t i :=
  (exists_chainPath hc).choose_spec.2.2 t i

/-- The map of an official diagram for a chain. -/
noncomputable def officialMap : C((Fin m → I) × X (toDual u), X (toDual w)) :=
  (F.map (chainPath hc)).comp ⟨fun q => (fun j => extendSeq q.1 j, q.2),
    (continuous_pi fun _ => (continuous_apply _).comp
      (continuous_extendSeq.comp continuous_fst)).prodMk continuous_snd⟩

/-- The map of a chain is that of every sequence of morphisms with the same times. -/
theorem map_eq_officialMap (p : Quiver.Path (toDual u) (toDual w)) (t : Fin m → I) (s : ℕ → I)
    (h : ∀ i, time s (c i) p = t i)
    (h' : ∀ v, v < u → w < v → v ∉ Set.range c → time s v p = 1) (a : X (toDual u)) :
    F.map p (fun j => s j, a) = officialMap F hc (t, a) := by
  refine map_eq_of_times F (fun v hu hw => ?_) a
  by_cases hv : v ∈ Set.range c
  · obtain ⟨i, rfl⟩ := hv
    rw [h, time_chainPath, extendSeq_of_lt t i.2]
  · rw [h' v hu hw hv, time_eq_one _ _ fun h => hv (mem_range_of_mem_objects hc h hw)]

end ChainPath

/-- **The diagram of the proofs** of an official diagram on a poset, with the same spaces and with
the maps of the sequences of morphisms through the chains. -/
noncomputable def ofDiagram : Canon.LinkHomology.HomotopyCoherentDiagram P where
  space v := X (toDual v)
  topologicalSpace _ := inferInstance
  base v := pt (toDual v)
  map hc := officialMap F hc
  map_base _ _ := F.map_base _ _
  map_one {x y m c} hc i t ht a := by
    refine map_eq_officialMap F (hc.removeNth i) _ _ (extendSeq t) (fun j => ?_)
      (fun v hx hy hv => ?_) a
    · exact (time_chainPath hc _ _).trans (extendSeq_of_lt t (i.succAbove j).2)
    · by_cases hv' : v ∈ Set.range c
      · obtain ⟨j, rfl⟩ := hv'
        obtain rfl | ⟨j, rfl⟩ := i.eq_self_or_eq_succAbove j
        · exact (time_chainPath hc _ _).trans ((extendSeq_of_lt t j.2).trans ht)
        · exact absurd ⟨j, rfl⟩ hv
      · exact time_eq_one _ _ fun h => hv' (mem_range_of_mem_objects hc h hy)
  map_zero {x y m c} hc i t ht a := by
    have hl := length_chainPath (hc.before i)
    have hl' := length_chainPath (hc.after i)
    have h₁ : officialMap F (hc.before i) (t ∘ Fin.castLE i.isLt.le, a) =
        F.map (chainPath (hc.before i)) (fun j => extendSeq t j, a) :=
      congrArg (fun u => F.map _ (u, a)) (funext fun j => by
        have hj : (j : ℕ) < i := by omega
        exact (extendSeq_of_lt _ hj).trans (extendSeq_of_lt t (hj.trans i.2)).symm)
    have h₂ (b) : officialMap F (hc.after i) (fun j => t ⟨i + 1 + j, by omega⟩, b) =
        F.map (chainPath (hc.after i))
          (fun j => extendSeq t ((chainPath (hc.before i)).length + j), b) :=
      congrArg (fun u => F.map _ (u, b)) (funext fun j => by
        have hj : (j : ℕ) < m - (i + 1) := by omega
        rw [hl]
        exact (extendSeq_of_lt _ hj).trans (extendSeq_of_lt t (by omega)).symm)
    have h₀ : extendSeq t ((chainPath (hc.before i)).length - 1) = 0 := by
      rw [hl]
      exact (extendSeq_of_lt t i.2).trans ht
    rw [h₁, h₂, ← F.map_zero _ _ (extendSeq t) a h₀]
    refine (map_eq_officialMap F hc _ t _ (fun j => ?_) (fun v hx hy hv => ?_) a).symm
    · rcases lt_trichotomy j i with hj | rfl | hj
      · exact (time_comp_left _ (chainPath (hc.before i)) _ (hc.2.2.2 _ _ hj)).trans
          ((time_chainPath (hc.before i) _ ⟨j, hj⟩).trans (extendSeq_of_lt t j.2))
      · refine (time_comp _ _ _ _).trans ?_
        rw [ht]
        exact (congrArg (· * _) ((time_last _ (hc.2.1 j).ne).2 _ h₀)).trans (zero_mul _)
      · have hj' : (i : ℕ) < j := hj
        have h := time_chainPath (hc.after i)
          (fun l => extendSeq t ((chainPath (hc.before i)).length + l)) ⟨j - (i + 1), by omega⟩
        simp only [hl, show (i : ℕ) + 1 + (j - (i + 1)) = j by omega] at h
        refine (time_comp_right _ _ (chainPath (hc.after i)) (hc.2.2.2 _ _ hj)).trans ?_
        rw [hl]
        exact h.trans (extendSeq_of_lt t j.2)
    · refine time_eq_one _ _ fun h => hv ?_
      rw [objects_comp] at h
      rcases h with h | h
      · obtain ⟨j, rfl⟩ := mem_range_of_mem_objects (hc.after i) h hy
        exact ⟨_, rfl⟩
      · rcases (le_of_mem_objects _ h).1.eq_or_lt with h' | h'
        · exact ⟨i, h'⟩
        · obtain ⟨j, rfl⟩ := mem_range_of_mem_objects (hc.before i) h h'
          exact ⟨_, rfl⟩

/-- **Every official diagram** on a poset is that of its diagram of the proofs. -/
theorem diagram_ofDiagram : diagram (ofDiagram F) = F := by
  have ext {G H : HomotopyCoherentDiagram X pt}
      (h : ∀ (x y : Pᵒᵈ) (p : Quiver.Path x y), G.map p = H.map p) : G = H := by
    cases G
    cases H
    congr
    exact funext fun x => funext fun y => funext fun p => h x y p
  refine ext fun x y p => ContinuousMap.ext fun ⟨t, a⟩ => ?_
  obtain ⟨t, rfl⟩ := exists_eq_restrict t
  by_cases h : ofDual y < ofDual x
  · have e := exists_list p fun v => v < ofDual x ∧ ofDual y < v
    have he := e.choose_spec.choose_spec
    exact (diagramMap_of_lt (ofDiagram F) p h t a).trans
      (map_eq_officialMap F (he.1.isChainBetween h) p _ t (fun _ => rfl)
        (fun v h₁ h₂ hv => time_eq_one t p fun hp => hv ((he.2 v).2 ⟨hp, h₁, h₂⟩)) a).symm
  · obtain rfl := eq_of_path p h
    exact (diagramMap_self (ofDiagram F) p _ a).trans
      ((map_eq_of_times F (q := .nil) (s := t) (fun v h₁ h₂ => absurd h₁ h₂.not_gt) a).trans
        (F.map_nil x _ a)).symm

/-- **Every diagram of the proofs** is that of its official diagram. -/
theorem ofDiagram_diagram (D : Canon.LinkHomology.HomotopyCoherentDiagram P) :
    ofDiagram (diagram D) = D := by
  have h {u w : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween u c w) :
      officialMap (diagram D) hc = D.map hc := by
    ext ⟨t, a⟩
    refine (diagramMap_of_lt D (chainPath hc) hc.1 (extendSeq t) a).trans
      ((chainMap_eq D _ hc.1 hc (fun v => time (extendSeq t) v (chainPath hc)) _ (fun _ _ _ => rfl)
        (fun v _ hv h => mem_range_of_mem_objects hc (by_contra fun h' => h (time_eq_one _ _ h'))
          hv) a).trans ?_)
    exact congrArg (fun s => D.map hc (s, a)) (funext fun i =>
      (time_chainPath hc _ i).trans (extendSeq_of_lt t i.2))
  have h' : (fun {u w : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween u c w) =>
      officialMap (diagram D) hc) = @D.map := by
    funext u w m c hc
    exact h hc
  cases D
  unfold ofDiagram
  congr

end Official

end Published3.Links.CoherentDiagrams
