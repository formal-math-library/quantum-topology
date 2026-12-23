import Canon.Lemmas.LMO.PairCode
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Closing `T_{2n}^n` along a matching of its legs

The element `T_{2n}^n` is the sum of the ways of joining `2n` legs in pairs. When the legs are
glued along a matching, every term closes up to circles. Summing over the term's edge at the
least leg gives the recursion `P_{n+1} = (δ + 2n) P_n`, so the closure is
`δ (δ + 2) ⋯ (δ + 2n - 2)` times the empty graph, whichever the matching.

## Main results

* `Jacobi.Diagram.glueLoops_eq_card_quot`: for a graph without vertices the circles are the
  classes of legs under the edges and the matching.
* `Jacobi.Diagram.card_quot_pair`: taking away one edge changes the number of classes by one
  exactly when the matching glues its two ends.
* `LMO.contract_forest_two_mul`: the closure of `T_{2n}^n`.
-/

noncomputable section

namespace Jacobi.Diagram

variable {L : Type*}

/-- The relation that links a leg to the other end of its edge and to the leg glued to it. -/
abbrev circleStep (f m : L → L) (x y : L) : Prop := y = f x ∨ y = m x

variable [DecidableEq L] [Fintype L]

/-- In a graph without trivalent vertices whose legs are all glued, the circles are the classes
of the legs under the edges and the gluing. -/
theorem glueLoops_eq_card_quot (D : Diagram (Fin 0) L) {f m : L → L}
    (hf : ∀ l, D.pair (Sum.inr l) = Sum.inr (f l)) (hm : ∀ l, m (m l) = l)
    (hne : ∀ l, m l ≠ l) : D.glueLoops m = Nat.card (Quot (circleStep f m)) := by
  have hff : ∀ l, f (f l) = l := fun l => Sum.inr_injective (by rw [← hf, ← hf, D.pair_pair])
  have hpinj : Function.Injective (f ∘ m) :=
    (Function.LeftInverse.injective hff).comp (Function.LeftInverse.injective hm)
  have hiter : ∀ (i : ℕ) (l : L),
      (fun z => D.pair (legMap m z))^[i] (Sum.inr l) = Sum.inr ((f ∘ m)^[i] l) := by
    intro i
    induction i with
    | zero => exact fun l => rfl
    | succ i ih =>
      intro l
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show legMap m (Sum.inr l : HalfEdge (Fin 0) L) = Sum.inr (m l) from rfl, hf]
      exact ih _
  have hmem : ∀ l l', l' ∈ D.chainLegs m l ↔
      ∃ i < Fintype.card L, (f ∘ m)^[i] l = l' ∨ (f ∘ m)^[i] l = m l' := by
    intro l l'
    simp [chainLegs, hiter]
  have hperiod : ∀ l, ∃ P, 0 < P ∧ P ≤ Fintype.card L ∧ (f ∘ m)^[P] l = l := by
    intro l
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card L + 1) => (f ∘ m)^[i.1] l) (by simp)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    refine ⟨j.1 - i.1, by have := Fin.lt_def.mp hlt; omega, by have := j.2; omega, ?_⟩
    apply hpinj.iterate i.1
    rw [← Function.iterate_add_apply, show i.1 + (j.1 - i.1) = j.1 by
      have := Fin.lt_def.mp hlt; omega]
    exact h.symm
  have hreduce : ∀ l j, ∃ i < Fintype.card L, (f ∘ m)^[i] l = (f ∘ m)^[j] l := by
    intro l j
    obtain ⟨P, hP, hPle, hPl⟩ := hperiod l
    exact ⟨j % P, lt_of_lt_of_le (Nat.mod_lt j hP) hPle,
      Function.IsPeriodicPt.iterate_mod_apply hPl j⟩
  have hclosed : ∀ l x y, circleStep f m x y → (x ∈ D.chainLegs m l ↔ y ∈ D.chainLegs m l) := by
    have key : ∀ l x, x ∈ D.chainLegs m l → f x ∈ D.chainLegs m l := by
      intro l x hx
      obtain ⟨i, -, hi | hi⟩ := (hmem l x).1 hx
      · obtain ⟨P, hP, -, hPl⟩ := hperiod l
        obtain ⟨i', hi', he⟩ := hreduce l (i + P - 1)
        refine (hmem l _).2 ⟨i', hi', Or.inr ?_⟩
        have h1 : (f ∘ m)^[i + P] l = x := by rw [Function.iterate_add_apply, hPl, hi]
        rw [show i + P = (i + P - 1) + 1 by omega, Function.iterate_succ_apply',
          Function.comp_apply, ← he] at h1
        rw [← h1, hff, hm]
      · obtain ⟨i', hi', he⟩ := hreduce l (i + 1)
        refine (hmem l _).2 ⟨i', hi', Or.inl ?_⟩
        rw [he, Function.iterate_succ_apply', Function.comp_apply, hi, hm]
    rintro l x y (rfl | rfl)
    · exact ⟨key l x, fun h => by simpa [hff] using key l _ h⟩
    · rw [hmem, hmem]
      simp [hm, or_comm]
  have hquot : ∀ l x, x ∈ D.chainLegs m l → Quot.mk (circleStep f m) x = Quot.mk _ l := by
    intro l x hx
    have hi' : ∀ i, Quot.mk (circleStep f m) ((f ∘ m)^[i] l) = Quot.mk _ l := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ← ih]
        have h1 : ∀ x, Quot.mk (circleStep f m) x = Quot.mk _ (f (m x)) := fun x =>
          (Quot.sound (r := circleStep f m) (b := m x) (Or.inr rfl)).trans
            (Quot.sound (Or.inl rfl))
        exact (h1 _).symm
    obtain ⟨i, -, hi | hi⟩ := (hmem l x).1 hx
    · rw [← hi, hi']
    · rw [← hi' i, hi]
      exact Quot.sound (Or.inr rfl)
  have hself : ∀ l, l ∈ D.chainLegs m l := fun l =>
    (hmem l l).2 ⟨0, Fintype.card_pos_iff.2 ⟨l⟩, Or.inl rfl⟩
  have hsame : ∀ l l', Quot.mk (circleStep f m) l = Quot.mk _ l' →
      D.chainLegs m l = D.chainLegs m l' := by
    intro l l' h
    have hP : ∀ a z, Quot.mk (circleStep f m) z = Quot.mk _ a → z ∈ D.chainLegs m a :=
      fun a z hz => Eq.mpr (congrArg (Quot.lift (fun w => w ∈ D.chainLegs m a)
        (fun u v huv => propext (hclosed a u v huv))) hz) (hself a)
    ext x
    exact ⟨fun hx => hP l' x ((hquot l x hx).trans h),
      fun hx => hP l x ((hquot l' x hx).trans h.symm)⟩
  let φ : Quot (circleStep f m) → Finset.univ.image (D.chainLegs m) :=
    Quot.lift (fun l => ⟨D.chainLegs m l, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩)
      fun a b hab => Subtype.ext (hsame a b (Quot.sound hab))
  have hφ : Function.Bijective φ := by
    constructor
    · intro u v huv
      induction u using Quot.ind with
      | _ a =>
        induction v using Quot.ind with
        | _ b =>
          have h : D.chainLegs m a = D.chainLegs m b := congrArg Subtype.val huv
          exact hquot b a (h ▸ hself a)
    · rintro ⟨s, hs⟩
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨Quot.mk _ l, rfl⟩
  rw [Nat.card_eq_of_bijective φ hφ, Nat.card_eq_fintype_card, Fintype.card_coe, glueLoops]
  congr 2
  refine Finset.filter_true_of_mem fun l _ => ?_
  rcases D.chase m (Fintype.card L) (Sum.inr l) with ⟨v, _⟩ | l'
  · exact v.elim0
  · exact fun h => hne l' (Sum.inr_injective h)

/-- The matching of the legs other than `a` and `b` when the edge `{a, b}` is taken away: the
partners of `a` and of `b` are glued to each other. -/
def skipLegs (m : L → L) (a b x : L) : L :=
  if m x = a then m b else if m x = b then m a else m x

omit [Fintype L] in
/-- The skipped matching stays away from `a` and `b` and glues no leg to itself. -/
theorem skipLegs_spec {m : L → L} (hm : ∀ l, m (m l) = l) (hne : ∀ l, m l ≠ l) {a b x : L}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    skipLegs m a b x ≠ a ∧ skipLegs m a b x ≠ b ∧ skipLegs m a b x ≠ x ∧
      skipLegs m a b (skipLegs m a b x) = x := by
  unfold skipLegs
  split_ifs <;> grind

/-- Taking away the edge that joins `a` and `b` loses one class exactly when the matching glues
`a` to `b`. -/
theorem card_quot_pair {f m : L → L} (hm : ∀ l, m (m l) = l) (hne : ∀ l, m l ≠ l) {a b : L}
    (hab : a ≠ b) (hfa : f a = b) (hfb : f b = a)
    {g m' : {x // x ∉ ({a, b} : Finset L)} → {x // x ∉ ({a, b} : Finset L)}}
    (hg : ∀ x, f x.1 = (g x).1) (hm' : ∀ x, (m' x).1 = skipLegs m a b x.1) :
    Nat.card (Quot (circleStep f m)) =
      Nat.card (Quot (circleStep g m')) + if m a = b then 1 else 0 := by
  have hout : ∀ x : {x // x ∉ ({a, b} : Finset L)}, x.1 ≠ a ∧ x.1 ≠ b := fun x => by
    simpa [not_or] using x.2
  have hin : ∀ {x : L}, x ≠ a → x ≠ b → x ∉ ({a, b} : Finset L) := fun h h' => by simp [h, h']
  have hback : ∀ u v : {x // x ∉ ({a, b} : Finset L)}, circleStep g m' u v →
      Quot.mk (circleStep f m) u.1 = Quot.mk _ v.1 := by
    rintro u v (rfl | rfl)
    · exact Quot.sound (Or.inl (hg u).symm)
    · rw [hm' u, skipLegs]
      split_ifs with h1 h2
      · calc Quot.mk (circleStep f m) u.1 = Quot.mk _ a := Quot.sound (Or.inr h1.symm)
          _ = Quot.mk _ b := Quot.sound (Or.inl hfa.symm)
          _ = Quot.mk _ (m b) := Quot.sound (Or.inr rfl)
      · calc Quot.mk (circleStep f m) u.1 = Quot.mk _ b := Quot.sound (Or.inr h2.symm)
          _ = Quot.mk _ a := Quot.sound (Or.inl hfb.symm)
          _ = Quot.mk _ (m a) := Quot.sound (Or.inr rfl)
      · exact Quot.sound (Or.inr rfl)
  by_cases h : m a = b
  · rw [if_pos h, ← Finite.card_option]
    have hmb : m b = a := by rw [← h, hm]
    let φ : L → Option (Quot (circleStep g m')) := fun x =>
      if hx : x = a ∨ x = b then none
      else some (Quot.mk _ ⟨x, hin (fun e => hx (Or.inl e)) (fun e => hx (Or.inr e))⟩)
    have hφ : ∀ x y, circleStep f m x y → φ x = φ y := by
      intro x y hxy
      by_cases hx : x = a ∨ x = b
      · have hy : y = a ∨ y = b := by
          rcases hx with rfl | rfl <;> rcases hxy with rfl | rfl <;> simp [hfa, hfb, h, hmb]
        simp [φ, hx, hy]
      · set u : {z // z ∉ ({a, b} : Finset L)} :=
          ⟨x, hin (fun e => hx (Or.inl e)) (fun e => hx (Or.inr e))⟩
        have hxu : φ x = some (Quot.mk _ u) := dif_neg hx
        have hval : ∀ w : {z // z ∉ ({a, b} : Finset L)}, φ w.1 = some (Quot.mk _ w) := fun w =>
          dif_neg (by rintro (e | e); exacts [(hout w).1 e, (hout w).2 e])
        rcases hxy with rfl | rfl
        · rw [hxu, show f x = (g u).1 from hg u, hval]
          exact congrArg some (Quot.sound (Or.inl rfl))
        · have he : m x = (m' u).1 := by
            rw [hm' u, skipLegs]
            have h1 : m x ≠ a := fun e => hx (Or.inr (by rw [← hm x, e, h]))
            have h2 : m x ≠ b := fun e => hx (Or.inl (by rw [← hm x, e, hmb]))
            simp [u, h1, h2]
          rw [hxu, he, hval]
          exact congrArg some (Quot.sound (Or.inr rfl))
    refine Nat.card_congr
      ⟨Quot.lift φ hφ, fun o => o.elim (Quot.mk _ a) (Quot.lift (fun u => Quot.mk _ u.1) hback),
        ?_, ?_⟩
    · intro q
      induction q using Quot.ind with
      | _ x =>
        change (φ x).elim _ _ = _
        by_cases hx : x = a ∨ x = b
        · rw [show φ x = none from dif_pos hx]
          rcases hx with rfl | rfl
          · rfl
          · exact Quot.sound (Or.inr h.symm)
        · rw [show φ x = some _ from dif_neg hx]
          rfl
    · rintro (_ | q)
      · exact dif_pos (Or.inl rfl)
      · induction q using Quot.ind with
        | _ u => exact dif_neg (by rintro (e | e); exacts [(hout u).1 e, (hout u).2 e])
  · rw [if_neg h, add_zero]
    let ua : {z // z ∉ ({a, b} : Finset L)} := ⟨m a, hin (hne a) h⟩
    let ub : {z // z ∉ ({a, b} : Finset L)} :=
      ⟨m b, hin (fun e => h (by rw [← e, hm])) (hne b)⟩
    let φ : L → Quot (circleStep g m') := fun x =>
      if hxa : x = a then Quot.mk _ ua
      else if hxb : x = b then Quot.mk _ ub else Quot.mk _ ⟨x, hin hxa hxb⟩
    have hφa : φ a = Quot.mk _ ua := dif_pos rfl
    have hφb : φ b = Quot.mk _ ub := by simp [φ, hab.symm]
    have hval : ∀ w : {z // z ∉ ({a, b} : Finset L)}, φ w.1 = Quot.mk _ w := fun w => by
      simp [φ, (hout w).1, (hout w).2]
    have hlink : φ a = φ b := by
      rw [hφa, hφb]
      refine Quot.sound (Or.inr (Subtype.ext ?_))
      rw [hm', skipLegs]
      simp [ua, ub, hm]
    have hφ : ∀ x y, circleStep f m x y → φ x = φ y := by
      intro x y hxy
      by_cases hxa : x = a
      · subst hxa
        rcases hxy with rfl | rfl
        · rw [hfa, hlink]
        · rw [hφa]
          exact (hval ua).symm
      by_cases hxb : x = b
      · subst hxb
        rcases hxy with rfl | rfl
        · rw [hfb, hlink]
        · rw [hφb]
          exact (hval ub).symm
      set u : {z // z ∉ ({a, b} : Finset L)} := ⟨x, hin hxa hxb⟩
      have hxu : φ x = Quot.mk _ u := hval u
      rcases hxy with rfl | rfl
      · rw [hxu, show f x = (g u).1 from hg u, hval]
        exact Quot.sound (Or.inl rfl)
      · by_cases h1 : m x = a
        · rw [hxu, h1, hφa]
          exact congrArg (Quot.mk _) (Subtype.ext (show x = m a by rw [← h1, hm]))
        by_cases h2 : m x = b
        · rw [hxu, h2, hφb]
          exact congrArg (Quot.mk _) (Subtype.ext (show x = m b by rw [← h2, hm]))
        have he : m x = (m' u).1 := by
          rw [hm' u, skipLegs]
          simp [u, h1, h2]
        rw [hxu, he, hval]
        exact Quot.sound (Or.inr rfl)
    refine Nat.card_congr ⟨Quot.lift φ hφ, Quot.lift (fun u => Quot.mk _ u.1) hback, ?_, ?_⟩
    · intro q
      induction q using Quot.ind with
      | _ x =>
        by_cases hxa : x = a
        · subst hxa
          change Quot.lift _ hback (φ x) = _
          rw [hφa]
          exact (Quot.sound (r := circleStep f m) (Or.inr rfl)).symm
        by_cases hxb : x = b
        · subst hxb
          change Quot.lift _ hback (φ x) = _
          rw [hφb]
          exact (Quot.sound (r := circleStep f m) (Or.inr rfl)).symm
        change Quot.lift _ hback (φ x) = _
        rw [hval ⟨x, hin hxa hxb⟩]
    · intro q
      induction q using Quot.ind with
      | _ u => exact hval u

end Jacobi.Diagram

namespace LMO

open Jacobi
open tree forest

variable (R : Type*) [CommRing R]

/-- Gluing all the legs of a graph without trivalent vertices gives the empty graph, with one
factor `δ` for every circle. -/
theorem contract_of_vertexless (δ : R) {L : Type} [DecidableEq L] [Fintype L]
    (D : Diagram (Fin 0) L) (m : L → L) (hm : ∀ l, m (m l) = l) (hne : ∀ l, m l ≠ l) :
    Space.relabelLegs R (noLegs m hne) (Space.contract R δ m hm (D.cls R)) =
      δ ^ D.glueLoops m • 1 := by
  rw [Space.contract_cls, map_smul, Space.relabelLegs_cls, Space.one_def]
  congr 2
  exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]

/-- The edge `{a, b}` beside a combination of graphs without vertices on the other legs, closed
along `m`: the closure of the combination along the skipped matching, with one more circle when
`m` glues `a` to `b`. -/
theorem contract_union_edge (δ : R) {α : Type} [DecidableEq α] [Fintype α] {m : α → α}
    (hm : ∀ l, m (m l) = l) (hne : ∀ l, m l ≠ l) {a b : α} (hab : a ≠ b)
    (E : Diagram (Fin 0) {x // x ∈ ({a, b} : Finset α)})
    (m' : {x // x ∉ ({a, b} : Finset α)} → {x // x ∉ ({a, b} : Finset α)})
    (hm₂ : ∀ x, m' (m' x) = x) (hne₂ : ∀ x, m' x ≠ x)
    (hm' : ∀ x, (m' x).1 = Diagram.skipLegs m a b x.1)
    {y : Space R {x // x ∉ ({a, b} : Finset α)}} (hy : y ∈ Space.trivalentPart R _ 0) :
    Space.relabelLegs R (noLegs m hne) (Space.contract R δ m hm
        (Space.relabelLegs R (Equiv.sumCompl (· ∈ ({a, b} : Finset α)))
          (Space.union R (E.cls R) y))) =
      δ ^ (if m a = b then 1 else 0) •
        Space.relabelLegs R (noLegs m' hne₂) (Space.contract R δ m' hm₂ y) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D₂, rfl⟩ := hy
    rw [← Diagram.cls_fin, Space.union_cls_cls, Space.relabelLegs_cls,
      ← Diagram.cls_relabel _ (Equiv.sumEmpty (Fin 0) (Fin 0)), contract_of_vertexless,
      contract_of_vertexless, smul_smul, ← pow_add]
    congr 2
    set D := ((E.sum D₂).relabelLegs (Equiv.sumCompl (· ∈ ({a, b} : Finset α)))).relabel
      (Equiv.sumEmpty (Fin 0) (Fin 0)) with hD
    have hleg : ∀ i, ∃ j, D.pair (Sum.inr i) = Sum.inr j ∧ j ≠ i ∧
        (j ∈ ({a, b} : Finset α) ↔ i ∈ ({a, b} : Finset α)) := sum_pair_mem _ E D₂
    choose f hf hfne hfmem using hleg
    have hfa : f a = b := by
      have h1 := (hfmem a).2 (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      exact h1.resolve_left (hfne a)
    have hfb : f b = a := by
      have h1 := (hfmem b).2 (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      exact h1.resolve_right (hfne b)
    let g : {x // x ∉ ({a, b} : Finset α)} → {x // x ∉ ({a, b} : Finset α)} :=
      fun x => ⟨f x.1, fun h => x.2 ((hfmem x.1).1 h)⟩
    have hg : ∀ x, D₂.pair (Sum.inr x) = Sum.inr (g x) := by
      intro x
      rcases h : D₂.pair (Sum.inr x) with ⟨v, _⟩ | z
      · exact v.elim0
      refine congrArg Sum.inr (Subtype.ext (Sum.inr_injective ((Eq.symm ?_).trans (hf x.1))))
      rw [hD, Diagram.relabel, Diagram.map_pair, Diagram.relabelLegs, Diagram.map_pair]
      have h1 : (Diagram.legEquiv (Fin 0 ⊕ Fin 0)
            (Equiv.sumCompl (· ∈ ({a, b} : Finset α)))).symm
          ((Diagram.vertexEquiv α (Equiv.sumEmpty (Fin 0) (Fin 0))).symm (Sum.inr x.1)) =
          Diagram.sumEquiv (Fin 0) (Fin 0) _ _ (Sum.inr (Sum.inr x)) := by
        rw [Equiv.symm_apply_eq]
        rfl
      rw [h1, Diagram.sum_pair_inr, h]
      rfl
    rw [Diagram.glueLoops_eq_card_quot D hf hm hne,
      Diagram.glueLoops_eq_card_quot D₂ hg hm₂ hne₂,
      Diagram.card_quot_pair hm hne hab hfa hfb (g := g) (fun _ => rfl) hm', add_comm]
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, hy, hz, smul_add]
  | smul r y _ hy => simp only [map_smul, hy, smul_comm r]

variable [Algebra ℚ R]

/-- The closure of `T_{2n}^n` along any matching of its `2n` legs is
`δ (δ + 2) ⋯ (δ + 2n - 2)` times the empty graph. -/
theorem contract_forest_two_mul (δ : R) : ∀ (n : ℕ) (α : Type) [Fintype α] [LinearOrder α]
    [DecidableEq α], Fintype.card α = 2 * n → ∀ (m : α → α) (hm : ∀ l, m (m l) = l)
    (hne : ∀ l, m l ≠ l),
    Space.relabelLegs R (noLegs m hne) (Space.contract R δ m hm (forest R n α)) =
      (∏ i ∈ Finset.range n, (δ + 2 * (i : R))) • 1 := by
  intro n
  induction n with
  | zero =>
    intro α _ _ _ hc m hm hne
    have : IsEmpty α := Fintype.card_eq_zero_iff.1 hc
    rw [Finset.prod_range_zero, one_smul, forest, dif_pos hc]
    exact contract_nil R δ m hm _ _ rfl
  | succ n ih =>
    intro α _ _ _ hc m hm hne
    have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
    set a : α := Finset.univ.min' Finset.univ_nonempty
    have ha : ∀ x, a ≤ x := fun x => Finset.min'_le _ _ (Finset.mem_univ x)
    set P : R := ∏ i ∈ Finset.range n, (δ + 2 * (i : R))
    set Φ : Finset α → Space R Empty := fun B => Space.relabelLegs R (noLegs m hne)
      (Space.contract R δ m hm (Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {x // x ∈ B}) (forest R n {x // x ∉ B})))) with hΦ
    have hterm : ∀ b ∈ Finset.univ.erase a,
        Φ {a, b} = (δ ^ (if m a = b then 1 else 0) * P) • 1 := by
      intro b hb
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      have hc₁ : Fintype.card {x // x ∈ ({a, b} : Finset α)} = 2 := by
        rw [Fintype.card_coe, Finset.card_pair hab]
      have hc₂ : Fintype.card {x // x ∉ ({a, b} : Finset α)} = 2 * n := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hab, hc]
        omega
      obtain ⟨E, hE⟩ := treeOn_two R _ hc₁
      have hout : ∀ x : {x // x ∉ ({a, b} : Finset α)}, x.1 ≠ a ∧ x.1 ≠ b := fun x => by
        simpa [not_or] using x.2
      have hs := fun x : {x // x ∉ ({a, b} : Finset α)} =>
        Diagram.skipLegs_spec hm hne hab (hout x).1 (hout x).2
      let m' : {x // x ∉ ({a, b} : Finset α)} → {x // x ∉ ({a, b} : Finset α)} :=
        fun x => ⟨Diagram.skipLegs m a b x.1, by simp [(hs x).1, (hs x).2.1]⟩
      have hne₂ : ∀ x, m' x ≠ x := fun x h => (hs x).2.2.1 (congrArg Subtype.val h)
      have hy := forest_mem_trivalentPart R n {x // x ∉ ({a, b} : Finset α)}
      rw [hc₂, Nat.sub_self] at hy
      simp only [hΦ]
      rw [hE, contract_union_edge R δ hm hne hab E m' (fun x => Subtype.ext (hs x).2.2.2) hne₂
        (fun _ => rfl) hy, ih _ hc₂ m' _ hne₂, smul_smul]
    rw [forest, map_sum, map_sum]
    change ∑ B ∈ _, Φ B = _
    have hsub : (Finset.univ.erase a).image (fun b => ({a, b} : Finset α)) ⊆
        Finset.univ.filter (fun B => 2 ≤ B.card ∧ ∀ x : α, ∃ y ∈ B, y ≤ x) := by
      intro B hB
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(Finset.card_pair (Finset.ne_of_mem_erase hb).symm).ge,
        fun x => ⟨a, by simp, ha x⟩⟩
    rw [← Finset.sum_subset hsub, Finset.sum_image, Finset.sum_congr rfl hterm,
      ← Finset.sum_smul, ← Finset.sum_mul]
    · congr 1
      have hma : m a ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hne a, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hma, if_pos rfl, pow_one,
        Finset.sum_congr rfl (g := fun _ => (1 : R)) fun b hb => by
          rw [if_neg (Finset.ne_of_mem_erase hb).symm, pow_zero],
        Finset.sum_const, Finset.card_erase_of_mem hma,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hc, nsmul_one,
        show 2 * (n + 1) - 1 - 1 = 2 * n by omega, Finset.prod_range_succ, Nat.cast_mul,
        Nat.cast_ofNat, mul_comm]
    · intro b hb b' hb' h
      replace h : ({a, b} : Finset α) = {a, b'} := h
      have h1 : b ∈ ({a, b'} : Finset α) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      exact h1.resolve_left (Finset.ne_of_mem_erase hb)
    · intro B hB hB'
      obtain ⟨h2, hmin⟩ := (Finset.mem_filter.1 hB).2
      obtain ⟨y, hy, hya⟩ := hmin a
      obtain rfl : y = a := le_antisymm hya (ha y)
      have h3 : B.card ≠ 2 := by
        intro h
        obtain ⟨b, hb⟩ : ∃ b, B.erase a = {b} :=
          Finset.card_eq_one.1 (by rw [Finset.card_erase_of_mem hy, h])
        refine hB' (Finset.mem_image.2 ⟨b, ?_, ?_⟩)
        · have hbB : b ∈ B.erase a := by rw [hb]; simp
          exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hbB, Finset.mem_univ b⟩
        · rw [show ({a, b} : Finset α) = insert a (B.erase a) by rw [hb], Finset.insert_erase hy]
      have hle := Finset.card_le_univ B
      simp only [hΦ]
      rw [forest_eq_zero R n {x // x ∉ B}
        (by rw [Fintype.card_subtype_compl, Fintype.card_coe, hc]; omega)]
      simp

end LMO

end
