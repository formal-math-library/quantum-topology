import Canon.Lemmas.LieSuper.ClosedDescent

/-!
# The state sum of a Jacobi diagram cut at a point of the Wilson loop

The signed state sum of a closed Jacobi diagram, with a factor `w` that depends on the labels of
the legs in their order from the cut, respects the relations of the diagrams on an interval as
soon as `w` turns the exchange of two neighbouring labels, at any place, into the contraction
with the constants. No cyclic symmetry of `w` is needed: the legs of a diagram on an interval can
be moved from the front to the end, one at a time, in the space of diagrams on an interval, so the
state sum does not depend on the cut.

## Main statements

* `Jacobi.TangleDiagram.closedSum_fuse_of_stuOn`: STU for two neighbouring legs at any place.
* `Jacobi.TangleDiagram.exists_linearMap_closedSum_interval`: the state sum is a linear form on
  the space of diagrams on an interval.
* `Jacobi.TangleDiagram.closedSum_iso_of_stuOn`: the state sum does not depend on the cut.
-/

noncomputable section

namespace Jacobi

namespace Diagram

section RotWeight

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The factor `w` read after the last label of the list is moved to the front, with the Koszul
sign of this move. -/
def rotWeight (p : ι → ZMod 2) (w : List ι → R) (m : List ι) : R :=
  match m.getLast? with
  | none => w []
  | some i => (m.dropLast.map fun j => ksgn R (p i) (p j)).prod * w (i :: m.dropLast)

/-- The factor read after the last label is moved to the front, on a list with a last label. -/
theorem rotWeight_append_singleton (p : ι → ZMod 2) (w : List ι → R) (m : List ι) (i : ι) :
    rotWeight p w (m ++ [i]) = (m.map fun j => ksgn R (p i) (p j)).prod * w (i :: m) := by
  simp [rotWeight]

/-- The exchange identity of a factor `w` for two neighbouring labels with `k` labels before them
and `r` labels after them: the difference of the values of `w` on the two orders of the labels is
the contraction of the constants with the values of `w` on the lists with one label in their
place. -/
def StuOn (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R) [Fintype ι] (w : List ι → R)
    (k r : ℕ) : Prop :=
  ∀ (m₁ : List ι) (x y : ι) (m₂ : List ι), m₁.length = k → m₂.length = r →
    ∑ i, ∑ j, ksgn R (p x) (p y) * (ksgn R (p i) (p x) * ksgn R (p i) (p y)) * Ω i j *
        F i y x * w (m₁ ++ j :: m₂) =
      w (m₁ ++ x :: y :: m₂) - ksgn R (p x) (p y) * w (m₁ ++ y :: x :: m₂)

/-- The square of a product of Koszul signs is `1`. -/
theorem prod_map_ksgn_mul_self {α : Type*} (a : ZMod 2) (q : α → ZMod 2) (ls : List α) :
    (ls.map fun y => ksgn R a (q y)).prod * (ls.map fun y => ksgn R a (q y)).prod = 1 := by
  induction ls with
  | nil => simp
  | cons y ls ih =>
    rw [List.map_cons, List.prod_cons]
    have h := ksgn_mul_self (R := R) a (q y)
    linear_combination (ls.map fun y => ksgn R a (q y)).prod *
      (ls.map fun y => ksgn R a (q y)).prod * h + ih

variable [Fintype ι]

/-- The exchange identity passes to the factor read after the last label is moved to the front:
the place of the two labels moves by one. -/
theorem stuOn_rotWeight {p : ι → ZMod 2} {Ω : ι → ι → R} {F : ι → ι → ι → R} {w : List ι → R}
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (hF0 : ∀ i j k, p i + p j + p k ≠ 0 → F i j k = 0)
    {k r : ℕ} (h : StuOn p Ω F w (k + 1) r) : StuOn p Ω F (rotWeight p w) k (r + 1) := by
  intro m₁ x y m₂ hk hr
  have hne : m₂ ≠ [] := fun e => by rw [e] at hr; simp at hr
  obtain ⟨m, c, rfl⟩ : ∃ m c, m₂ = m ++ [c] :=
    ⟨m₂.dropLast, m₂.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hm : m.length = r := by simpa using hr
  have e1 : ∀ j, rotWeight p w (m₁ ++ j :: (m ++ [c])) =
      (m₁.map fun a => ksgn R (p c) (p a)).prod * (ksgn R (p c) (p j) *
        (m.map fun a => ksgn R (p c) (p a)).prod) * w ((c :: m₁) ++ j :: m) := by
    intro j
    have : m₁ ++ j :: (m ++ [c]) = (m₁ ++ j :: m) ++ [c] := by simp
    rw [this, rotWeight_append_singleton, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons]
    rfl
  have e2 : ∀ a b, rotWeight p w (m₁ ++ a :: b :: (m ++ [c])) =
      (m₁.map fun a => ksgn R (p c) (p a)).prod * (ksgn R (p c) (p a) * (ksgn R (p c) (p b) *
        (m.map fun a => ksgn R (p c) (p a)).prod)) * w ((c :: m₁) ++ a :: b :: m) := by
    intro a b
    have : m₁ ++ a :: b :: (m ++ [c]) = (m₁ ++ a :: b :: m) ++ [c] := by simp
    rw [this, rotWeight_append_singleton, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, List.map_cons, List.prod_cons]
    rfl
  have key := h (c :: m₁) x y m (by simp [hk]) hm
  have hterm : ∀ i j, ksgn R (p x) (p y) * (ksgn R (p i) (p x) * ksgn R (p i) (p y)) * Ω i j *
      F i y x * rotWeight p w (m₁ ++ j :: (m ++ [c])) =
      ((m₁.map fun a => ksgn R (p c) (p a)).prod * (ksgn R (p c) (p x) * (ksgn R (p c) (p y) *
        (m.map fun a => ksgn R (p c) (p a)).prod))) *
      (ksgn R (p x) (p y) * (ksgn R (p i) (p x) * ksgn R (p i) (p y)) * Ω i j *
        F i y x * w ((c :: m₁) ++ j :: m)) := by
    intro i j
    by_cases hij : p i = p j
    · by_cases hF : p i + p y + p x = 0
      · have hj : p j = p x + p y := by
          have h2 : ∀ a b c : ZMod 2, a + b + c = 0 → a = c + b := by decide
          rw [← hij]
          exact h2 _ _ _ hF
        rw [e1, hj, ksgn_add_right]
        ring
      · rw [hF0 i y x hF]
        ring
    · rw [hΩ0 i j hij]
      ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [key, e2, e2]
  ring

/-- The exchange identity at a place with `s` labels before it becomes, after the last `s`
labels are moved to the front one at a time, the exchange identity of the first two labels. -/
theorem stuOn_iterate_rotWeight {p : ι → ZMod 2} {Ω : ι → ι → R} {F : ι → ι → ι → R}
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (hF0 : ∀ i j k, p i + p j + p k ≠ 0 → F i j k = 0) :
    ∀ (s : ℕ) {w : List ι → R} {r : ℕ}, StuOn p Ω F w s r →
      StuOn p Ω F ((rotWeight p)^[s] w) 0 (r + s)
  | 0, _, _, h => h
  | s + 1, w, r, h => by
    have h1 := stuOn_iterate_rotWeight hΩ0 hF0 s (stuOn_rotWeight hΩ0 hF0 h)
    rw [Function.iterate_succ_apply]
    have e : r + (s + 1) = r + 1 + s := by omega
    rw [e]
    exact h1

end RotWeight

section Loop

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {V L : Type*} [DecidableEq L]
  [Fintype V] [Fintype L] [DecidableEq V] {n : ℕ}

/-- Moving the first leg of the loop to the end does not change the state sum when the factor is
read after the last label is moved back to the front. -/
theorem loopSum_cons_eq_rotWeight (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R)
    (w : List ι → R) (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j)
    (G : Diagram V L) (e : V ≃ Fin n) {x : L} {ls : List L} (hnd : (x :: ls).Nodup)
    (hc : ∀ l, l ∈ x :: ls) :
    loopSum p Ω F w G e (x :: ls) = loopSum p Ω F (rotWeight p w) G e (ls ++ [x]) := by
  have hc' : ∀ l, l ∈ ls ++ [x] := fun l => by
    have := hc l
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  unfold loopSum
  refine Finset.sum_congr rfl fun l _ => ?_
  have e1 : (ls ++ [x]).map (fun x => l (Sum.inr x)) =
      ls.map (fun x => l (Sum.inr x)) ++ [l (Sum.inr x)] := by
    rw [List.map_append, List.map_cons, List.map_nil]
  rw [edgeWeight_reorder (listRank_injective e hc) (listRank_injective e hc') G.pair G.pair_pair
    G.pair_ne p Ω hΩ0 hΩ l, koszul_listRank_rotate e hnd hc, e1, rotWeight_append_singleton,
    List.map_map, List.map_cons]
  simp only [Function.comp_def]
  have hs := prod_map_ksgn_mul_self (R := R) (p (l (Sum.inr x))) (fun y => p (l (Sum.inr y))) ls
  linear_combination (-(edgeWeight p Ω (listRank e (x :: ls)) G.pair l *
    (∏ v : V, F (l (Sum.inl (v, 0))) (l (Sum.inl (v, 1))) (l (Sum.inl (v, 2)))) *
    w (l (Sum.inr x) :: ls.map fun x => l (Sum.inr x)))) * hs

/-- Moving the first legs of the loop to the end does not change the state sum when the factor is
read after the labels are moved back to the front, one at a time. -/
theorem loopSum_append_eq_rotWeight (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R)
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j)
    (G : Diagram V L) (e : V ≃ Fin n) :
    ∀ (l₁ l : List L) (w : List ι → R), (l₁ ++ l).Nodup → (∀ z, z ∈ l₁ ++ l) →
      loopSum p Ω F w G e (l₁ ++ l) = loopSum p Ω F ((rotWeight p)^[l₁.length] w) G e (l ++ l₁)
  | [], l, w, _, _ => by simp
  | x :: t, l, w, hnd, hc => by
    have hperm : (t ++ (l ++ [x])).Perm (x :: t ++ l) := by
      rw [← List.append_assoc]
      exact List.perm_append_singleton x (t ++ l)
    have hnd' : (t ++ (l ++ [x])).Nodup := hperm.nodup_iff.mpr hnd
    have hc' : ∀ z, z ∈ t ++ (l ++ [x]) := fun z => hperm.mem_iff.mpr (hc z)
    have h1 := loopSum_cons_eq_rotWeight p Ω F w hΩ0 hΩ G e (x := x) (ls := t ++ l) hnd hc
    rw [List.cons_append, h1, List.append_assoc,
      loopSum_append_eq_rotWeight p Ω F hΩ0 hΩ G e t (l ++ [x]) (rotWeight p w) hnd' hc',
      List.append_assoc, List.singleton_append, List.length_cons, Function.iterate_succ_apply]

end Loop

end Diagram

/-- Making the elements of a list without `q` elements of the subtype of those different from `q`
keeps the length of the list. -/
theorem length_filterMap_ne {α : Type*} [DecidableEq α] (q : α) {ls : List α} (hq : q ∉ ls) :
    (ls.filterMap fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none).length =
      ls.length := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    have ha : a ≠ q := fun e => hq (e ▸ List.mem_cons_self)
    have hq' : q ∉ ls := fun h => hq (List.mem_cons_of_mem _ h)
    rw [List.filterMap_cons_some (b := ⟨a, ha⟩) (by simp [ha]), List.length_cons, List.length_cons,
      ih hq']

namespace TangleDiagram

open Diagram

section Interval

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R) (w : List ι → R)
  (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j)
  (hF0 : ∀ i j k, p i + p j + p k ≠ 0 → F i j k = 0)
  (hF01 : ∀ i j k, F j i k = -(ksgn R (p i) (p j) * F i j k))
  (hF12 : ∀ i j k, F i k j = -(ksgn R (p j) (p k) * F i j k))
  (hJ : ∀ i j k l : ι, ∑ a : ι, ∑ b : ι, ksgn R (p a) (p i) * ksgn R (p a) (p j) * Ω a b *
      (F a i j * F b k l -
        ksgn R (p j) (p b) * ksgn R (p j) (p k) * ksgn R (p b) (p k) * (F a i k * F b j l) -
        ksgn R (p j) (p b) * (ksgn R (p j) (p k) * ksgn R (p j) (p l) * ksgn R (p k) (p l)) *
          ksgn R (p b) (p l) * (F a i l * F b k j)) = 0)

include hΩ0 hΩ hF0 in
/-- The state sum takes the same value on diagrams on an interval that are identified. -/
theorem closedSum_iso_interval {D E : TangleDiagram Unit}
    (h : Iso (fun _ => SiteKind.interval) D E) :
    closedSum p Ω F w E = closedSum p Ω F w D := by
  obtain ⟨f, g, hg, hlegs⟩ := h
  have hl : E.legs () = (D.legs ()).map g := hlegs ()
  unfold closedSum
  rw [hl, hg, loopSum_map]
  exact loopSum_numbering p Ω F w hΩ0 hΩ hF0 D.graph _ _ (D.legs_nodup ()) D.mem_legs_unit

include hΩ0 hΩ hF0 in
/-- STU for the state sum of a diagram cut at a point, for two neighbouring legs at any place,
when the factor `w` satisfies the exchange identity at that place. -/
theorem closedSum_fuse_of_stuOn (D : TangleDiagram Unit) {l₁ l₂ : List D.L} {pl ql : D.L}
    (hpq : pl ≠ ql) (hl : D.legs () = l₁ ++ pl :: ql :: l₂)
    (hstu : StuOn p Ω F w l₁.length l₂.length) :
    closedSum p Ω F w (D.fuse pl ql hpq) =
      closedSum p Ω F w D - closedSum p Ω F w (D.permLegs (Equiv.swap pl ql)) := by
  classical
  have hnd : (l₁ ++ pl :: ql :: l₂).Nodup := hl ▸ D.legs_nodup ()
  have hc : ∀ l, l ∈ l₁ ++ pl :: ql :: l₂ := fun l => hl ▸ D.mem_legs_unit l
  have hrot : (l₁ ++ pl :: ql :: l₂).IsRotated (pl :: ql :: (l₂ ++ l₁)) :=
    List.isRotated_append
  have hnd2 : (pl :: ql :: (l₂ ++ l₁)).Nodup := hrot.nodup_iff.mp hnd
  have hc2 : ∀ l, l ∈ pl :: ql :: (l₂ ++ l₁) := fun l => hrot.mem_iff.mp (hc l)
  have hp1 : pl ∉ l₁ := fun h => by
    have := (List.nodup_append.mp hnd).2.2 pl h pl (by simp)
    exact this rfl
  have hq1 : ql ∉ l₁ := fun h => by
    have := (List.nodup_append.mp hnd).2.2 ql h ql (by simp)
    exact this rfl
  have hnd3 := (List.nodup_append.mp hnd).2.1
  have hp2 : pl ∉ l₂ := fun h => (List.nodup_cons.mp hnd3).1 (List.mem_cons_of_mem _ h)
  have hq2 : ql ∉ l₂ := (List.nodup_cons.mp (List.nodup_cons.mp hnd3).2).1
  set e := Fintype.equivFin D.V with he
  set w' := (rotWeight p)^[l₁.length] w with hw'
  -- the diagram
  have eD : closedSum p Ω F w D = loopSum p Ω F w' D.graph e (pl :: ql :: (l₂ ++ l₁)) := by
    unfold closedSum
    rw [hl]
    exact loopSum_append_eq_rotWeight p Ω F hΩ0 hΩ D.graph e l₁ (pl :: ql :: l₂) w hnd hc
  -- the diagram with the two legs exchanged
  have hA : ∀ l : List D.L, pl ∉ l → ql ∉ l → l.map (Equiv.swap pl ql) = l := by
    intro l h1 h2
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun a ha => ?_
    exact Equiv.swap_apply_of_ne_of_ne (fun e => h1 (e ▸ ha)) (fun e => h2 (e ▸ ha))
  have hperm : (D.permLegs (Equiv.swap pl ql)).legs () = l₁ ++ ql :: pl :: l₂ := by
    show (D.legs ()).map (Equiv.swap pl ql) = _
    rw [hl, List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hA l₁ hp1 hq1, hA l₂ hp2 hq2]
  have eP : closedSum p Ω F w (D.permLegs (Equiv.swap pl ql)) =
      loopSum p Ω F w' D.graph e (ql :: pl :: (l₂ ++ l₁)) := by
    show loopSum p Ω F w D.graph e ((D.permLegs (Equiv.swap pl ql)).legs ()) = _
    have hndP := (D.permLegs (Equiv.swap pl ql)).legs_nodup ()
    have hcP := (D.permLegs (Equiv.swap pl ql)).mem_legs_unit
    rw [hperm] at hndP hcP
    rw [hperm]
    exact loopSum_append_eq_rotWeight p Ω F hΩ0 hΩ D.graph e l₁ (ql :: pl :: l₂) w hndP hcP
  -- the merged diagram
  set e' : Option D.V ≃ Fin (Fintype.card D.V + 1) :=
    (Equiv.optionCongr e).trans finSuccEquivLast.symm with he'
  have he'n : ((e' none : Fin (Fintype.card D.V + 1)) : ℕ) = Fintype.card D.V := by
    simp [he']
  have he's : ∀ v, ((e' (some v) : Fin (Fintype.card D.V + 1)) : ℕ) = e v := by
    intro v
    simp [he']
  set φ : D.L → Option {l : D.L // l ≠ ql} := fun l => if h : l ≠ ql then some ⟨l, h⟩ else none
    with hφ
  have eF : closedSum p Ω F w (D.fuse pl ql hpq) =
      loopSum p Ω F w' (D.fuse pl ql hpq).graph e' ((pl :: ql :: (l₂ ++ l₁)).filterMap φ) := by
    unfold closedSum
    rw [loopSum_numbering p Ω F w hΩ0 hΩ hF0 (D.fuse pl ql hpq).graph _ e'
      ((D.fuse pl ql hpq).legs_nodup ()) (D.fuse pl ql hpq).mem_legs_unit]
    have hlf : (D.fuse pl ql hpq).legs () =
        l₁.filterMap φ ++ (pl :: ql :: l₂).filterMap φ := by
      show (D.legs ()).filterMap φ = _
      rw [hl, List.filterMap_append]
    have hndF := (D.fuse pl ql hpq).legs_nodup ()
    have hcF := (D.fuse pl ql hpq).mem_legs_unit
    rw [hlf] at hndF hcF
    have h2 := loopSum_append_eq_rotWeight p Ω F hΩ0 hΩ (D.fuse pl ql hpq).graph e'
      (l₁.filterMap φ) ((pl :: ql :: l₂).filterMap φ) w hndF hcF
    have hlen : (rotWeight p)^[(l₁.filterMap φ).length] w = w' := by
      rw [length_filterMap_ne ql hq1]
    refine (congrArg (loopSum p Ω F w (D.fuse pl ql hpq).graph e') hlf).trans (h2.trans ?_)
    refine (congrArg (fun u => loopSum p Ω F u (D.fuse pl ql hpq).graph e'
      ((pl :: ql :: l₂).filterMap φ ++ l₁.filterMap φ)) hlen).trans ?_
    exact congrArg (loopSum p Ω F w' (D.fuse pl ql hpq).graph e')
      (List.filterMap_append (l := pl :: ql :: l₂) (l' := l₁) (f := φ)).symm
  rw [eD, eP, eF]
  have hstu' := stuOn_iterate_rotWeight hΩ0 hF0 l₁.length hstu
  exact loopSum_fuse p Ω F w' hΩ0 hΩ D.graph e e' he'n he's hpq hnd2 hc2
    (fun x y m hm => hstu' [] x y m rfl (by rw [hm, List.length_append]))
    (fun a => by rcases a with a | a <;> simp)
    (fun a => by
      rcases a with a | a
      · simp [D.graph.pair_ne]
      · rcases fin_two_cases a with rfl | rfl <;> simp)

include hΩ0 hΩ hF0 hF01 hF12 hJ in
/-- **The state sum of diagrams cut at a point descends to the space of diagrams on an
interval.** For constants that are even, supersymmetric and satisfy the contracted Jacobi
identity, and a factor `w` that turns the exchange of two neighbouring labels, at any place, into
the contraction with the constants, there is a linear form on the space of diagrams on an
interval whose value on the class of a diagram is its state sum. -/
theorem exists_linearMap_closedSum_interval (hstu : ∀ k r, StuOn p Ω F w k r)
    (k : Type*) [CommRing k] [Algebra k R] :
    ∃ W : TangleSpace k (fun _ : Unit => SiteKind.interval) →ₗ[k] R,
      ∀ D : TangleDiagram Unit, W (TangleSpace.of k _ D) = closedSum p Ω F w D :=
  ⟨TangleSpace.lift (closedSum p Ω F w)
    (fun _ _ h => closedSum_iso_interval p Ω F w hΩ0 hΩ hF0 h)
    (fun D v _ _ hij => closedSum_swapSlots p Ω F w hΩ0 hΩ hF01 hF12 D v hij)
    (fun D _ _ hD hvw => closedSum_ihx p Ω F w hΩ0 hΩ hF0 hJ D hD hvw)
    (fun D _ _ _ _ _ hpq _ hl => closedSum_fuse_of_stuOn p Ω F w hΩ0 hΩ hF0 D hpq hl (hstu _ _))
    (fun _ _ _ hs _ => absurd hs (by simp)),
  fun D => TangleSpace.lift_of _ _ _ _ _ _ D⟩

include hΩ0 hΩ hF0 hF01 hF12 hJ in
/-- The state sum of a diagram cut at a point does not change when the legs are listed from
another point of the loop. -/
theorem closedSum_setLegs_of_isRotated [Invertible (2 : R)] (hstu : ∀ k r, StuOn p Ω F w k r)
    (E : TangleDiagram Unit) {l l' : List E.L} (hl : l.Perm (E.legs ()))
    (hr : l.IsRotated l') :
    closedSum p Ω F w (E.setLegs () l') = closedSum p Ω F w (E.setLegs () l) := by
  obtain ⟨W, hW⟩ := exists_linearMap_closedSum_interval p Ω F w hΩ0 hΩ hF0 hF01 hF12 hJ hstu R
  refine TangleSpace.eq_of_isRotated (fun l => closedSum p Ω F w (E.setLegs () l)) (E.legs ())
    (fun x m hxm => ?_) hl hr
  rw [← hW, ← hW]
  refine congrArg W ?_
  have hnd : (x :: m).Nodup := hxm.nodup_iff.mpr (E.legs_nodup ())
  have h := TangleSpace.of_setLegs_slide_eq (k := R) (κ := fun _ : Unit => SiteKind.interval) E
    (s := ()) (Or.inl rfl) x [] m [] (by simpa using hxm) Set.univ (fun _ _ _ _ => trivial)
    (fun v => by
      constructor
      · intro hv
        exact ⟨fun e => (List.nodup_cons.mp hnd).1 (e ▸ hv), trivial⟩
      · rintro ⟨hv, -⟩
        have h1 : v ∈ x :: m := hxm.mem_iff.mpr (E.mem_legs_unit v)
        rcases List.mem_cons.mp h1 with h2 | h2
        · exact absurd h2 hv
        · exact h2)
  simpa using h.symm

include hΩ0 hΩ hF0 hF01 hF12 hJ in
/-- The state sum takes the same value on identified closed diagrams: it does not depend on the
point at which the Wilson loop is cut. -/
theorem closedSum_iso_of_stuOn [Invertible (2 : R)] (hstu : ∀ k r, StuOn p Ω F w k r)
    {D E : TangleDiagram Unit} (h : Iso (fun _ => SiteKind.circle) D E) :
    closedSum p Ω F w E = closedSum p Ω F w D := by
  obtain ⟨f, g, hg, hlegs⟩ := h
  have hrot : (E.legs ()).IsRotated ((D.legs ()).map g) := hlegs ()
  have hperm : ((D.legs ()).map g).Perm (E.legs ()) := hrot.perm.symm
  have h1 := closedSum_setLegs_of_isRotated p Ω F w hΩ0 hΩ hF0 hF01 hF12 hJ hstu E hperm hrot.symm
  rw [setLegs_self] at h1
  rw [h1]
  refine closedSum_iso_interval p Ω F w hΩ0 hΩ hF0 ⟨f, g, hg, fun _ => ?_⟩
  exact setLegs_legs_self E hperm

end Interval

end TangleDiagram

end Jacobi
