import Canon.Jacobi.SupportLift
import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.SO3Weight
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.SupportDiagrams

/-!
# The weight system of the cross product on chord diagrams with support a 1-manifold

The state sum of the alternating tensor on three colours, with a factor for every component of
the support computed from the colours of the univalent vertices met along it, respects the
identification of chord diagrams and the relations AS, IHX and STU as soon as each factor turns
the exchange of two neighbouring colours into the contraction with the alternating tensor, and
does not depend on the starting point on a circle. An entry of the product of the matrices of the
colours (`Jacobi.so3Entry`) is such a factor for an interval, and the trace (`Jacobi.so3Loop`) for
an interval or a circle. With them, two crossing chords between two intervals are told from two
parallel ones, two crossing chords on one component from two chords side by side, and the tripod
with its ends on one component from zero.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace ListedDiagram

variable {R : Type*} [CommRing R] {X : Type} [Fintype X]

/-- The state sum of a chord diagram for the alternating tensor on three colours: the sum over
the colourings of the edges of the product of the values of the tensor at the trivalent vertices
and of the factors `φ x` of the components, each evaluated on the list of the colours of the
univalent vertices on the component. -/
def so3Sum (φ : X → List (Fin 3) → R) (D : ListedDiagram X) : R :=
  ∑ c : D.L → Fin 3, D.graph.stateSum (epsilon R) c * ∏ x, φ x ((D.legs x).map c)

/-- The state sum takes the same value on identified diagrams when the factor of each circle
does not depend on the starting point. -/
theorem so3Sum_iso {closed : X → Bool} (φ : X → List (Fin 3) → R)
    (hφ : ∀ x, closed x = true → ∀ l l' : List (Fin 3), l.IsRotated l' → φ x l = φ x l')
    {D E : ListedDiagram X} (h : Iso closed D E) : so3Sum φ E = so3Sum φ D := by
  obtain ⟨f, g, hg, hl⟩ := h
  unfold so3Sum
  refine Fintype.sum_equiv (g.arrowCongr (Equiv.refl (Fin 3))).symm _ _ fun c' => ?_
  rw [hg, Diagram.stateSum_map_sumCongr]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  have h1 := hl x
  split_ifs at h1 with hx
  · rw [hφ x hx _ _ (h1.map c'), List.map_map]
    rfl
  · rw [h1, List.map_map]
    rfl

/-- AS for the state sum. -/
theorem so3Sum_swapSlots (φ : X → List (Fin 3) → R) (D : ListedDiagram X) (v : D.V)
    {i j : Fin 3} (hij : i ≠ j) : so3Sum φ (D.swapSlots v i j) = - so3Sum φ D := by
  show ∑ c : D.L → Fin 3,
    (D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).stateSum (epsilon R) c *
      ∏ x, φ x ((D.legs x).map c) = - so3Sum φ D
  unfold so3Sum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Diagram.stateSum_swap_slots _ (epsilon_swap12 R) (epsilon_swap23 R) _ _ hij, neg_mul]

/-- IHX for the state sum, in the form `I = H - X`. -/
theorem so3Sum_ihx (φ : X → List (Fin 3) → R) (D : ListedDiagram X) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    so3Sum φ D = so3Sum φ (D.ihxH v w) - so3Sum φ (D.ihxX v w) := by
  have hH : so3Sum φ (D.ihxH v w)
      = so3Sum φ (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
    rw [ListedDiagram.ihxH, so3Sum_swapSlots _ _ _ (by decide),
      so3Sum_swapSlots _ _ _ (by decide), neg_neg]
  have hX : so3Sum φ (D.ihxX v w)
      = - so3Sum φ (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) := by
    rw [ListedDiagram.ihxX, so3Sum_swapSlots _ _ _ (by decide)]
  rw [hH, hX, sub_neg_eq_add, add_comm]
  show so3Sum φ D = ∑ c : D.L → Fin 3,
    (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).stateSum (epsilon R) c *
      ∏ x, φ x ((D.legs x).map c) + ∑ c : D.L → Fin 3,
    (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).stateSum (epsilon R) c *
      ∏ x, φ x ((D.legs x).map c)
  unfold so3Sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Diagram.stateSum_ihx _ (epsilon_jacobi R) _ hvw hD, add_mul]

/-- STU for the state sum, when the factor of the component turns the exchange of two
neighbouring colours into the contraction with the alternating tensor. -/
theorem so3Sum_fuse (φ : X → List (Fin 3) → R) (D : ListedDiagram X) {s : X}
    {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q) (hl : D.legs s = l₁ ++ p :: q :: l₂)
    (hφ : ∀ (m₁ m₂ : List (Fin 3)) (a b : Fin 3),
      ∑ e, epsilon R e b a * φ s (m₁ ++ e :: m₂) =
        φ s (m₁ ++ a :: b :: m₂) - φ s (m₁ ++ b :: a :: m₂)) :
    so3Sum φ (D.fuse p q hpq) = so3Sum φ D - so3Sum φ (D.permLegs (Equiv.swap p q)) := by
  classical
  have hnd := D.legs_nodup s
  rw [hl] at hnd
  have hp1 : p ∉ l₁ := fun h => by
    have := (List.nodup_append.mp hnd).2.2 p h p (by simp)
    exact this rfl
  have hq1 : q ∉ l₁ := fun h => by
    have := (List.nodup_append.mp hnd).2.2 q h q (by simp)
    exact this rfl
  have hnd2 := (List.nodup_append.mp hnd).2.1
  have hp2 : p ∉ l₂ := fun h => by
    have := (List.nodup_cons.mp hnd2).1
    exact this (List.mem_cons_of_mem _ h)
  have hq2 : q ∉ l₂ := (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1
  have hps : p ∈ D.legs s := by rw [hl]; simp
  have hqs : q ∈ D.legs s := by rw [hl]; simp
  have hpt : ∀ t, t ≠ s → p ∉ D.legs t := fun t hts h => D.legs_disjoint t s hts h hps
  have hqt : ∀ t, t ≠ s → q ∉ D.legs t := fun t hts h => D.legs_disjoint t s hts h hqs
  have e1 : so3Sum φ D = ∑ col : HalfEdge D.V D.L → Fin 3,
      if D.graph.IsColoring col then Diagram.vertexProd (epsilon R) col *
        ∏ t, φ t ((D.legs t).map fun l => col (Sum.inr l)) else 0 :=
    Diagram.sum_stateSum_mul (epsilon R) D.graph fun c => ∏ t, φ t ((D.legs t).map c)
  have e2 : so3Sum φ (D.permLegs (Equiv.swap p q)) = ∑ col : HalfEdge D.V D.L → Fin 3,
      if D.graph.IsColoring col then Diagram.vertexProd (epsilon R) col *
        ∏ t, φ t (((D.legs t).map (Equiv.swap p q)).map fun l => col (Sum.inr l)) else 0 :=
    Diagram.sum_stateSum_mul (epsilon R) D.graph
      fun c => ∏ t, φ t (((D.legs t).map (Equiv.swap p q)).map c)
  have e3 : so3Sum φ (D.fuse p q hpq) = ∑ col : HalfEdge D.V D.L → Fin 3,
      if D.graph.IsColoring col then Diagram.vertexProd (epsilon R) col *
        ∑ e, epsilon R e (col (Sum.inr q)) (col (Sum.inr p)) *
          ∏ t, φ t (((D.fuse p q hpq).legs t).map
            fun l => Function.update (fun m => col (Sum.inr m)) p e l.1) else 0 := by
    refine (Diagram.sum_stateSum_mul (epsilon R) (D.fuse p q hpq).graph
      fun c => ∏ t, φ t (((D.fuse p q hpq).legs t).map c)).trans ?_
    exact Diagram.sum_isColoring_fuse (epsilon R) D.graph p q hpq
      (fun a => by rcases a with a | a <;> simp)
      (fun a => by
        rcases a with a | a
        · simp [D.graph.pair_ne]
        · fin_cases a <;> simp)
      fun c => ∏ t, φ t (((D.fuse p q hpq).legs t).map c)
  rw [e1, e2, e3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun col _ => ?_
  by_cases hc : D.graph.IsColoring col
  swap
  · simp [hc]
  rw [if_pos hc, if_pos hc, if_pos hc, ← mul_sub]
  congr 1
  set c : D.L → Fin 3 := fun l => col (Sum.inr l) with hc_def
  have hsplit : ∀ F : X → R, ∏ t, F t = F s * ∏ t ∈ Finset.univ.erase s, F t := fun F =>
    (Finset.mul_prod_erase Finset.univ F (Finset.mem_univ s)).symm
  have hA : ∀ l : List D.L, p ∉ l → q ∉ l → (l.map (Equiv.swap p q)).map c = l.map c := by
    intro l hp hq
    rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have h1 : a ≠ p := fun h => hp (h ▸ ha)
    have h2 : a ≠ q := fun h => hq (h ▸ ha)
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hB : ∀ (e : Fin 3) (l : List D.L), p ∉ l → q ∉ l →
      (l.filter fun a => decide (a ≠ q)).map (Function.update c p e) = l.map c := by
    intro e l hp hq
    rw [List.filter_eq_self.mpr fun a ha => by
      have h2 : a ≠ q := fun h => hq (h ▸ ha)
      simpa using h2]
    refine List.map_congr_left fun a ha => ?_
    have h1 : a ≠ p := fun h => hp (h ▸ ha)
    rw [Function.update_of_ne h1]
  have h1 : ∏ t, φ t ((D.legs t).map c) =
      φ s (l₁.map c ++ c p :: c q :: l₂.map c) *
        ∏ t ∈ Finset.univ.erase s, φ t ((D.legs t).map c) := by
    rw [hsplit, hl]
    simp
  have h2 : ∏ t, φ t (((D.legs t).map (Equiv.swap p q)).map c) =
      φ s (l₁.map c ++ c q :: c p :: l₂.map c) *
        ∏ t ∈ Finset.univ.erase s, φ t ((D.legs t).map c) := by
    rw [hsplit, hl]
    congr 1
    · rw [List.map_append, List.map_append, hA l₁ hp1 hq1]
      simp only [List.map_cons, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [hA l₂ hp2 hq2]
    · refine Finset.prod_congr rfl fun t ht => ?_
      have hts : t ≠ s := (Finset.mem_erase.mp ht).1
      rw [hA _ (hpt t hts) (hqt t hts)]
  have h3 : ∀ e : Fin 3, ∏ t, φ t (((D.fuse p q hpq).legs t).map
        fun l => Function.update c p e l.1) =
      φ s (l₁.map c ++ e :: l₂.map c) *
        ∏ t ∈ Finset.univ.erase s, φ t ((D.legs t).map c) := by
    intro e
    have hlegs : ∀ t, ((D.fuse p q hpq).legs t).map (fun l => Function.update c p e l.1) =
        ((D.legs t).filter fun a => decide (a ≠ q)).map (Function.update c p e) :=
      fun t => map_filterMap_ne q (Function.update c p e) (D.legs t)
    simp only [hlegs]
    rw [hsplit, hl]
    congr 1
    · rw [List.filter_append, List.map_append, hB e l₁ hp1 hq1]
      have : (p :: q :: l₂).filter (fun a => decide (a ≠ q)) =
          p :: l₂.filter (fun a => decide (a ≠ q)) := by
        simp [hpq]
      rw [this, List.map_cons, hB e l₂ hp2 hq2, Function.update_self]
    · refine Finset.prod_congr rfl fun t ht => ?_
      have hts : t ≠ s := (Finset.mem_erase.mp ht).1
      rw [hB e _ (hpt t hts) (hqt t hts)]
  rw [h1, h2]
  simp only [h3]
  rw [← sub_mul, ← hφ]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- The state sum as a sum over the colourings of the edges: if `q` maps the half-edges onto a
set `K` so that two half-edges have the same image exactly when they are equal or partners, then
the admissible colourings are the colourings of `K`. -/
theorem so3Sum_eq_sum_comp {K : Type*} [Fintype K] [DecidableEq K] (φ : X → List (Fin 3) → R)
    (D : ListedDiagram X) (q : HalfEdge D.V D.L → K) (hq : Function.Surjective q)
    (hq' : ∀ x y, q x = q y ↔ y = x ∨ y = D.graph.pair x) :
    so3Sum φ D = ∑ k : K → Fin 3, Diagram.vertexProd (epsilon R) (k ∘ q) *
      ∏ x, φ x ((D.legs x).map fun l => k (q (Sum.inr l))) := by
  unfold so3Sum
  simp_rw [Diagram.stateSum_eq_sum_comp (epsilon R) D.graph _ q hq hq', Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (fun l => k (q (Sum.inr l)))]
  · rw [if_pos fun _ => rfl]
  · intro c _ hc
    rw [if_neg, zero_mul]
    exact fun hh => hc (funext fun l => (hh l).symm)
  · intro hh
    exact absurd (Finset.mem_univ _) hh

/-- The state sum of a Jacobi diagram on a skeleton, seen as a chord diagram, is its state sum
as a diagram on the skeleton. -/
theorem so3Sum_toSupport (φ : X → List (Fin 3) → R) (D : TangleDiagram X) :
    so3Sum φ D.toSupport = D.so3Sum φ :=
  rfl

/-- The state sum with integral factors is the image of the integral state sum. -/
theorem so3Sum_intCast (φ : X → List (Fin 3) → ℤ) (D : ListedDiagram X) :
    so3Sum (fun x l => ((φ x l : ℤ) : R)) D = ((so3Sum φ D : ℤ) : R) := by
  unfold so3Sum
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Int.cast_mul, Int.cast_prod]
  congr 1
  have h1 := Diagram.stateSum_ringHom (Int.castRingHom R) epsilonInt D.graph c
  have h2 : epsilon ℤ = epsilonInt := by
    funext a b d
    exact Int.cast_id
  rw [h2]
  exact h1

end ListedDiagram

namespace SupportSpace

variable (R : Type*) [CommRing R] {X : Type} [Fintype X] (closed : X → Bool)

/-- The linear functional on the space of chord diagrams given by the state sum of the
alternating tensor on three colours with the factors `φ` of the components: the factor of a
circle must not depend on the starting point, and every factor must turn the exchange of two
neighbouring colours into the contraction with the alternating tensor. -/
def so3Lift (φ : X → List (Fin 3) → R)
    (hiso : ∀ x, closed x = true → ∀ l l' : List (Fin 3), l.IsRotated l' → φ x l = φ x l')
    (hstu : ∀ (x : X) (m₁ m₂ : List (Fin 3)) (a b : Fin 3),
      ∑ e, epsilon R e b a * φ x (m₁ ++ e :: m₂) =
        φ x (m₁ ++ a :: b :: m₂) - φ x (m₁ ++ b :: a :: m₂)) :
    SupportSpace R closed →ₗ[R] R :=
  lift (fun D => D.so3Sum φ) (fun _ _ h => ListedDiagram.so3Sum_iso φ hiso h)
    (fun D v _ _ hij => ListedDiagram.so3Sum_swapSlots φ D v hij)
    (fun D _ _ hvw hD => ListedDiagram.so3Sum_ihx φ D hvw hD)
    (fun D x _ _ _ _ hpq hl => ListedDiagram.so3Sum_fuse φ D hpq hl (hstu x))

/-- The functional of a state sum on the class of a chord diagram is its state sum. -/
theorem so3Lift_of (φ : X → List (Fin 3) → R) (hiso) (hstu) (D : ListedDiagram X) :
    so3Lift R closed φ hiso hstu (of R closed D) = D.so3Sum φ :=
  lift_of _ _ _ _ _ D

end SupportSpace

section twoChords

open ListedDiagram Diagram

/-- The chord of two chords between two components to which a half-edge belongs. -/
def twoChordsEdge : HalfEdge Empty (Fin 2 × Bool) → Fin 2
  | Sum.inl (v, _) => v.elim
  | Sum.inr l => l.1

/-- Each of the two chords has a half-edge. -/
theorem twoChordsEdge_surjective : Function.Surjective twoChordsEdge := by decide

/-- Two half-edges of two chords between two components lie on the same chord exactly when they
are equal or partners. -/
theorem twoChordsEdge_eq_iff : ∀ x y : HalfEdge Empty (Fin 2 × Bool),
    twoChordsEdge x = twoChordsEdge y ↔
      y = x ∨ y = Equiv.sumCongr (Equiv.refl (Empty × Fin 3))
        ((Equiv.refl (Fin 2)).prodCongr (Function.Involutive.toPerm not Bool.not_not)) x := by
  decide

/-- The integral state sum of two parallel chords between two intervals, for the entry `(0, 1)`
on both. -/
theorem so3Sum_so3Entry_twoChordsBetween_false :
    (twoChordsBetween false).so3Sum (fun _ => so3Entry ℤ 0 1) = 1 := by
  rw [ListedDiagram.so3Sum_eq_sum_comp _ (twoChordsBetween false) twoChordsEdge
    twoChordsEdge_surjective twoChordsEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

/-- The integral state sum of two crossing chords between two intervals, for the entry `(0, 1)`
on both. -/
theorem so3Sum_so3Entry_twoChordsBetween_true :
    (twoChordsBetween true).so3Sum (fun _ => so3Entry ℤ 0 1) = 0 := by
  rw [ListedDiagram.so3Sum_eq_sum_comp _ (twoChordsBetween true) twoChordsEdge
    twoChordsEdge_surjective twoChordsEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

/-- The integral state sum, with the trace along the component, of two crossing chords whose
first two univalent vertices have exchanged their places: two nested chords. -/
theorem so3Sum_so3Loop_permLegs_crossedChords :
    (SmallDiagram.crossedChords.toSupport.permLegs (Equiv.swap (0 : Fin 4) (1 : Fin 4))).so3Sum
      (fun _ => so3Loop ℤ) = 12 := by
  rw [ListedDiagram.so3Sum_eq_sum_comp _
    (SmallDiagram.crossedChords.toSupport.permLegs (Equiv.swap (0 : Fin 4) (1 : Fin 4)))
    crossedChordsEdge crossedChordsEdge_surjective crossedChordsEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

end twoChords

namespace SupportSpace

open ListedDiagram

/-- Between two intervals, two crossing chords and two parallel chords have different classes:
the weight system of the cross product, with the entry `(0, 1)` of the product of the matrices
along each interval, is `0` on the first and `1` on the second. -/
theorem of_twoChordsBetween_ne (k : Type*) [CommRing k] [Nontrivial k] :
    of k (fun _ : Bool => false) (twoChordsBetween true)
      ≠ of k (fun _ : Bool => false) (twoChordsBetween false) := by
  intro h
  have h1 := congrArg (so3Lift k (fun _ : Bool => false) (fun _ => so3Entry k 0 1)
    (fun _ hx => absurd hx (by decide)) (fun _ => so3Entry_stu k 0 1)) h
  have hφ : (fun (_ : Bool) (l : List (Fin 3)) => so3Entry k 0 1 l)
      = fun (_ : Bool) (l : List (Fin 3)) => ((so3Entry ℤ 0 1 l : ℤ) : k) :=
    funext fun _ => funext fun l => so3Entry_intCast k 0 1 l
  rw [so3Lift_of, so3Lift_of, hφ, so3Sum_intCast, so3Sum_intCast,
    so3Sum_so3Entry_twoChordsBetween_true, so3Sum_so3Entry_twoChordsBetween_false] at h1
  norm_num at h1

/-- On one component, an interval or a circle, two crossing chords and two chords side by side
have different classes in characteristic zero: the weight system of the cross product, with the
trace of the product of the matrices of the colours along the component, takes the values `6`
and `12` on them. -/
theorem of_crossedChords_ne_of_parallelChords (k : Type*) [CommRing k] [CharZero k]
    (closed : Unit → Bool) :
    of k closed SmallDiagram.crossedChords.toSupport
      ≠ of k closed SmallDiagram.parallelChords.toSupport := by
  intro h
  have h1 := congrArg (so3Lift k closed (fun _ => so3Loop k)
    (fun _ _ _ _ hl => so3Loop_rotate k hl) (fun _ => so3Loop_stu k)) h
  have hφ : (fun (_ : Unit) (l : List (Fin 3)) => so3Loop k l)
      = fun (_ : Unit) (l : List (Fin 3)) => ((so3Loop ℤ l : ℤ) : k) :=
    funext fun _ => funext fun l => so3Loop_intCast k l
  rw [so3Lift_of, so3Lift_of, hφ, so3Sum_intCast, so3Sum_intCast, so3Sum_toSupport,
    so3Sum_toSupport, so3Sum_so3Loop_crossedChords, so3Sum_so3Loop_parallelChords] at h1
  exact absurd (Int.cast_injective h1) (by decide)

/-- The diagram `S` of the STU relation on two crossing chords, a tripod with its three ends on
the component, is not zero in characteristic zero: the weight system of the cross product takes
the values `6` and `12` on the two other diagrams of the relation. -/
theorem of_fuse_crossedChords_ne_zero (k : Type*) [CommRing k] [CharZero k]
    (closed : Unit → Bool) :
    of k closed (SmallDiagram.crossedChords.toSupport.fuse (0 : Fin 4) (1 : Fin 4)
      (by decide : (0 : Fin 4) ≠ 1)) ≠ 0 := by
  intro h
  rw [of_stu (k := k) (closed := closed) SmallDiagram.crossedChords.toSupport (x := ())
    (l₁ := []) (l₂ := [(2 : Fin 4), (3 : Fin 4)]) (p := (0 : Fin 4)) (q := (1 : Fin 4))
    (by decide : (0 : Fin 4) ≠ 1) rfl] at h
  have h1 := congrArg (so3Lift k closed (fun _ => so3Loop k)
    (fun _ _ _ _ hl => so3Loop_rotate k hl) (fun _ => so3Loop_stu k)) h
  have hφ : (fun (_ : Unit) (l : List (Fin 3)) => so3Loop k l)
      = fun (_ : Unit) (l : List (Fin 3)) => ((so3Loop ℤ l : ℤ) : k) :=
    funext fun _ => funext fun l => so3Loop_intCast k l
  rw [map_sub, map_zero, so3Lift_of, so3Lift_of, hφ, so3Sum_intCast, so3Sum_intCast,
    so3Sum_toSupport, so3Sum_so3Loop_crossedChords, so3Sum_so3Loop_permLegs_crossedChords,
    ← Int.cast_sub, Int.cast_eq_zero] at h1
  exact absurd h1 (by decide)

end SupportSpace

end Jacobi
