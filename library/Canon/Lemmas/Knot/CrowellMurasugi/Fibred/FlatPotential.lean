/-
Values on the regions of a flat diagram for labels of its edges in a group.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.State
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Region values of a labelled flat diagram

Let the edges of a flat diagram be labelled by elements of a group such that at every crossing
the product of the two incoming labels is that of the two outgoing ones.  Then the regions have
values such that every edge has the label `a⁻¹ b`, for the values `a` on its left and `b` on its
right (`Knot.CrowellMurasugi.exists_isPotential`).

For commutative labels this is flatness.  In general, choose a set `A` of edges such that every
edge of `A` has a flow that is `1` on it and `0` on the rest of `A`, and no flow lives off `A`.
The potential of such a flow cuts the regions in two, so the values can be adjusted edge by edge
on `A`; the other edges form a forest, along whose leaves the crossing relations do the rest.
-/

open Finset

namespace Knot.CrowellMurasugi

variable {X G : Type*} [Group G]

/-- The value to the left of the edge that ends at a visit. -/
def leftValue (W S : X → G) (v : X × Bool) : G := if v.2 then S v.1 else W v.1

/-- The value to the right of the edge that ends at a visit. -/
def rightValue (S E : X → G) (v : X × Bool) : G := if v.2 then E v.1 else S v.1

/-- The values `W, S, N, E` on the west, south, north and east regions of the crossings, those
with the two strands heading north-east and north-west, agree along the edges and give the
labels `g`: left value inverse times right value. -/
structure IsPotential (σ : Equiv.Perm (X × Bool)) (g : X × Bool → G) (W S N E : X → G) : Prop where
  /-- The label of the incoming edge heading east. -/
  label_false : ∀ x, g (x, false) = (W x)⁻¹ * S x
  /-- The label of the incoming edge heading north. -/
  label_true : ∀ x, g (x, true) = (S x)⁻¹ * E x
  /-- The label of the outgoing edge heading north. -/
  label_succ_true : ∀ x, g (σ (x, true)) = (W x)⁻¹ * N x
  /-- The label of the outgoing edge heading east. -/
  label_succ_false : ∀ x, g (σ (x, false)) = (N x)⁻¹ * E x
  /-- The left side of the outgoing edge heading north is west. -/
  left_true : ∀ x, leftValue W S (σ (x, true)) = W x
  /-- The left side of the outgoing edge heading east is north. -/
  left_false : ∀ x, leftValue W S (σ (x, false)) = N x
  /-- The right side of the outgoing edge heading north is north. -/
  right_true : ∀ x, rightValue S E (σ (x, true)) = N x
  /-- The right side of the outgoing edge heading east is east. -/
  right_false : ∀ x, rightValue S E (σ (x, false)) = E x

/-- A flow on the edges: at every crossing as much leaves as arrives. -/
def IsFlow (σ : Equiv.Perm (X × Bool)) (Z : X × Bool → ℚ) : Prop :=
  ∀ x, Z (x, false) + Z (x, true) = Z (σ (x, false)) + Z (σ (x, true))

/-- Values on the regions that agree along the edges. -/
structure IsGlued {T : Type*} (σ : Equiv.Perm (X × Bool)) (W S N E : X → T)
    (l r : X × Bool → T) : Prop where
  /-- The left value. -/
  left : ∀ x, l (x, false) = W x ∧ l (x, true) = S x ∧ l (σ (x, true)) = W x ∧ l (σ (x, false)) = N x
  /-- The right value. -/
  right : ∀ x, r (x, false) = S x ∧ r (x, true) = E x ∧ r (σ (x, true)) = N x ∧ r (σ (x, false)) = E x

variable {σ : Equiv.Perm (X × Bool)} {g : X × Bool → G}

/-- Values adjusted to the edges of a set that are told apart by flows. -/
theorem exists_glued_of_flows [DecidableEq X] (hflat : IsFlat σ) (g : X × Bool → G)
    (A : Finset (X × Bool))
    (hA : ∀ e ∈ A, ∃ Z, IsFlow σ Z ∧ Z e = 1 ∧ ∀ v ∈ A, v ≠ e → Z v = 0) :
    ∃ (W S N E : X → G) (l r : X × Bool → G), IsGlued σ W S N E l r ∧
      ∀ v ∈ A, r v = l v * g v := by
  classical
  induction A using Finset.induction with
  | empty =>
    exact ⟨1, 1, 1, 1, 1, 1, ⟨fun _ => by simp, fun _ => by simp⟩, by simp⟩
  | @insert e A he ih =>
    obtain ⟨W, S, N, E, l, r, hg, hl⟩ := ih fun a ha => by
      obtain ⟨Z, hZ, h1, h0⟩ := hA a (mem_insert_of_mem ha)
      exact ⟨Z, hZ, h1, fun v hv => h0 v (mem_insert_of_mem hv)⟩
    obtain ⟨Z, hZ, hZe, hZ0⟩ := hA e (mem_insert_self e A)
    obtain ⟨L, hL⟩ := hflat Z hZ
    have hout : ∀ x, L (x, true) + Z (x, true) = L (σ (x, false)) + Z (σ (x, false)) := by
      intro x
      obtain ⟨-, h2, h3⟩ := hL x
      have := hZ x
      linarith
    -- multiply the values off the side of `e` on the left
    let f : ℚ → G → G := fun q a => if q = L e then a else l e * g e * (r e)⁻¹ * a
    refine ⟨fun x => f (L (x, false)) (W x), fun x => f (L (x, true)) (S x),
      fun x => f (L (σ (x, false))) (N x), fun x => f (L (x, true) + Z (x, true)) (E x),
      fun v => f (L v) (l v), fun v => f (L v + Z v) (r v), ⟨fun x => ?_, fun x => ?_⟩, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hg.left x
      refine ⟨by simp only [h1], by simp only [h2], by simp only [h3, (hL x).1], by simp only [h4]⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hg.right x
      refine ⟨by simp only [h1, (hL x).2.1], by simp only [h2], ?_, by simp only [h4, hout x]⟩
      simp only [h3, (hL x).1, (hL x).2.2]
    · intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · simp [f, hZe, mul_assoc]
      · have h0 : Z v = 0 := hZ0 v (mem_insert_of_mem hv) fun h => he (h ▸ hv)
        simp only [f, h0, add_zero, hl v hv]
        split_ifs <;> simp [mul_assoc]

/-- The four edges at a crossing: those that arrive and those that leave. -/
def crossingEdge (σ : Equiv.Perm (X × Bool)) (x : X) (i : Bool × Bool) : X × Bool :=
  if i.1 then σ (x, i.2) else (x, i.2)

/-- If no flow lives on a nonempty set of edges, some crossing meets it in one end of an edge. -/
theorem exists_leaf [Fintype X] [DecidableEq X] (B : Finset (X × Bool)) (hB : B.Nonempty)
    (hno : ∀ Z, IsFlow σ Z → (∀ v ∉ B, Z v = 0) → Z = 0) :
    ∃ x, (univ.filter fun i => crossingEdge σ x i ∈ B).card = 1 := by
  classical
  by_contra hcon
  push Not at hcon
  let V : Finset X := univ.filter fun x => (univ.filter fun i => crossingEdge σ x i ∈ B).card ≠ 0
  have hV : ∀ x ∉ V, ∀ i, crossingEdge σ x i ∉ B := by
    intro x hx i
    simp only [V, mem_filter, mem_univ, true_and, not_not, card_eq_zero, filter_eq_empty_iff] at hx
    exact hx trivial
  have hcount : ∑ x, (univ.filter fun i => crossingEdge σ x i ∈ B).card = 2 * B.card := by
    calc ∑ x, (univ.filter fun i => crossingEdge σ x i ∈ B).card
        = ∑ x, (((if (x, true) ∈ B then 1 else 0) + if (x, false) ∈ B then 1 else 0) +
            ((if σ (x, true) ∈ B then 1 else 0) + if σ (x, false) ∈ B then 1 else 0)) := by
          refine sum_congr rfl fun x _ => ?_
          rw [card_filter, Fintype.sum_prod_type]
          simp only [Fintype.sum_bool, crossingEdge, if_true, Bool.false_eq_true, if_false]
          exact add_comm _ _
      _ = 2 * B.card := ?_
    rw [sum_add_distrib]
    have e1 : ∀ φ : X × Bool → ℕ, ∑ x, (φ (x, true) + φ (x, false)) = ∑ v, φ v := fun φ => by
      simp [Fintype.sum_prod_type]
    rw [e1 fun v => if v ∈ B then 1 else 0, e1 fun v => if σ v ∈ B then 1 else 0,
      Equiv.sum_comp σ fun v => if v ∈ B then 1 else 0, sum_ite_mem, univ_inter, sum_const]
    simp [two_mul]
  have hVB : V.card ≤ B.card := by
    have : 2 * V.card ≤ ∑ x, (univ.filter fun i => crossingEdge σ x i ∈ B).card := by
      calc 2 * V.card = ∑ _x ∈ V, 2 := by simp [mul_comm]
        _ ≤ ∑ x ∈ V, (univ.filter fun i => crossingEdge σ x i ∈ B).card :=
          sum_le_sum fun x hx => by
            have h0 := (mem_filter.1 hx).2
            have h1 := hcon x
            omega
        _ ≤ _ := sum_le_sum_of_subset (subset_univ V)
    omega
  let ext : (↥B → ℚ) →ₗ[ℚ] (X × Bool → ℚ) :=
    { toFun := fun z v => if h : v ∈ B then z ⟨v, h⟩ else 0
      map_add' := fun z z' => funext fun v => by by_cases h : v ∈ B <;> simp [h]
      map_smul' := fun c z => funext fun v => by by_cases h : v ∈ B <;> simp [h] }
  let div : (X × Bool → ℚ) →ₗ[ℚ] (↥V → ℚ) :=
    { toFun := fun Z x => Z (x.1, false) + Z (x.1, true) - Z (σ (x.1, false)) - Z (σ (x.1, true))
      map_add' := fun Z Z' => funext fun x => by simp; ring
      map_smul' := fun c Z => funext fun x => by simp; ring }
  have hflow : ∀ z, div (ext z) = 0 → IsFlow σ (ext z) := by
    intro z hz x
    by_cases hx : x ∈ V
    · have := congrFun hz ⟨x, hx⟩
      simp only [div, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      linarith
    · have h := hV x hx
      have e : ∀ i, ext z (crossingEdge σ x i) = 0 := fun i => dif_neg (h i)
      have e1 := e (false, false); have e2 := e (false, true)
      have e3 := e (true, false); have e4 := e (true, true)
      simp only [crossingEdge, if_true, Bool.false_eq_true, if_false] at e1 e2 e3 e4
      rw [e1, e2, e3, e4]
  have hinj : Function.Injective (div ∘ₗ ext) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have := hno (ext z) (hflow z hz) fun v hv => dif_neg hv
    funext ⟨v, hv⟩
    simpa [ext, hv] using congrFun this v
  have hdim : Module.finrank ℚ (↥B → ℚ) = Module.finrank ℚ (↥V → ℚ) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
      (by simpa [Module.finrank_fintype_fun_eq_card] using hVB)
  obtain ⟨v, hv⟩ := hB
  have hVne : Nonempty ↥V := ⟨⟨v.1, mem_filter.2 ⟨mem_univ _, card_ne_zero.2
    ⟨(false, v.2), mem_filter.2 ⟨mem_univ _, by simpa [crossingEdge] using hv⟩⟩⟩⟩⟩
  obtain ⟨z, hz⟩ := ((div ∘ₗ ext).injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
    fun _ => (1 : ℚ)
  have htot : ∀ z, ∑ x : ↥V, div (ext z) x = 0 := by
    intro z
    have h1 : ∑ x : ↥V, div (ext z) x = ∑ x : X, (ext z (x, false) + ext z (x, true) -
        ext z (σ (x, false)) - ext z (σ (x, true))) := by
      refine (sum_coe_sort V fun x => ext z (x, false) + ext z (x, true) -
        ext z (σ (x, false)) - ext z (σ (x, true))).trans ?_
      refine sum_subset (subset_univ V) fun x _ hx => ?_
      have h := hV x hx
      have e : ∀ i, ext z (crossingEdge σ x i) = 0 := fun i => dif_neg (h i)
      have e1 := e (false, false); have e2 := e (false, true)
      have e3 := e (true, false); have e4 := e (true, true)
      simp only [crossingEdge, if_true, Bool.false_eq_true, if_false] at e1 e2 e3 e4
      rw [e1, e2, e3, e4]
      simp
    have h2 := Equiv.sum_comp σ (ext z)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib] at h2
    rw [h1]
    simp only [sum_sub_distrib, sum_add_distrib]
    linarith
  have h0 := htot z
  rw [show div (ext z) = fun _ => (1 : ℚ) from hz] at h0
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h0
  exact Fintype.card_ne_zero h0

/-- **A flat diagram with balanced labels has region values.** -/
theorem exists_isPotential [Fintype X] [DecidableEq X] (hflat : IsFlat σ) (g : X × Bool → G)
    (hvertex : ∀ x, g (x, false) * g (x, true) = g (σ (x, true)) * g (σ (x, false))) :
    ∃ W S N E, IsPotential σ g W S N E := by
  classical
  suffices h : ∃ (W S N E : X → G) (l r : X × Bool → G), IsGlued σ W S N E l r ∧
      ∀ v, r v = l v * g v by
    obtain ⟨W, S, N, E, l, r, hg, hr⟩ := h
    have hl : ∀ v, leftValue W S v = l v := by
      rintro ⟨x, b⟩
      cases b <;> simp [leftValue, hg.left x]
    have hr' : ∀ v, rightValue S E v = r v := by
      rintro ⟨x, b⟩
      cases b <;> simp [rightValue, hg.right x]
    have hlab : ∀ v, g v = (l v)⁻¹ * r v := fun v => by rw [hr v, inv_mul_cancel_left]
    refine ⟨W, S, N, E, ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
      fun x => ?_, fun x => ?_, fun x => ?_⟩⟩ <;>
      simp [hl, hr', hlab, hg.left x, hg.right x]
  -- a set of edges told apart by flows, with no flow off it
  obtain ⟨A, hA, hAmax⟩ : ∃ A : Finset (X × Bool),
      (∀ e ∈ A, ∃ Z, IsFlow σ Z ∧ Z e = 1 ∧ ∀ v ∈ A, v ≠ e → Z v = 0) ∧
      ∀ Z, IsFlow σ Z → (∀ v ∈ A, Z v = 0) → Z = 0 := by
    suffices key : ∀ (n : ℕ) (A : Finset (X × Bool)), Aᶜ.card ≤ n →
        (∀ e ∈ A, ∃ Z, IsFlow σ Z ∧ Z e = 1 ∧ ∀ v ∈ A, v ≠ e → Z v = 0) →
        ∃ A : Finset (X × Bool),
          (∀ e ∈ A, ∃ Z, IsFlow σ Z ∧ Z e = 1 ∧ ∀ v ∈ A, v ≠ e → Z v = 0) ∧
          ∀ Z, IsFlow σ Z → (∀ v ∈ A, Z v = 0) → Z = 0 from key _ ∅ le_rfl (by simp)
    intro n
    induction n with
    | zero =>
      intro A hn hA
      refine ⟨A, hA, fun Z _ hZ => funext fun v => hZ v ?_⟩
      rw [Nat.le_zero, card_eq_zero, compl_eq_empty_iff] at hn
      exact hn ▸ mem_univ v
    | succ n ih =>
      intro A hn hA
      by_cases h : ∀ Z, IsFlow σ Z → (∀ v ∈ A, Z v = 0) → Z = 0
      · exact ⟨A, hA, h⟩
      push Not at h
      obtain ⟨Z, hZ, hZA, hne⟩ := h
      obtain ⟨e, he⟩ : ∃ e, Z e ≠ 0 := Function.ne_iff.1 hne
      have heA : e ∉ A := fun h => he (hZA e h)
      refine ih (insert e A) ?_ fun a ha => ?_
      · rw [compl_insert, card_erase_of_mem (mem_compl.2 heA)]
        omega
      rcases mem_insert.1 ha with rfl | ha
      · refine ⟨fun v => Z v / Z a, fun x => ?_, div_self he, fun v hv hva => ?_⟩
        · simp only
          rw [← add_div, ← add_div, hZ x]
        · simp only
          rw [hZA v ((mem_insert.1 hv).resolve_left hva), zero_div]
      · obtain ⟨Y, hY, hY1, hY0⟩ := hA a ha
        refine ⟨fun v => Y v - Y e / Z e * Z v, fun x => ?_, ?_, fun v hv hva => ?_⟩
        · have h1 := hY x
          have h2 := hZ x
          simp only
          calc _ = (Y (x, false) + Y (x, true)) - Y e / Z e * (Z (x, false) + Z (x, true)) := by ring
            _ = _ := by rw [h1, h2]; ring
        · simp only
          rw [hY1, hZA a ha, mul_zero, sub_zero]
        · simp only
          rcases mem_insert.1 hv with rfl | hv
          · rw [div_mul_cancel₀ _ he, sub_self]
          · rw [hY0 v hv hva, hZA v hv, mul_zero, sub_zero]
  obtain ⟨W, S, N, E, l, r, hg, hl⟩ := exists_glued_of_flows hflat g A hA
  refine ⟨W, S, N, E, l, r, hg, ?_⟩
  -- along the leaves of the rest
  suffices key : ∀ (n : ℕ) (A : Finset (X × Bool)), Aᶜ.card ≤ n →
      (∀ Z, IsFlow σ Z → (∀ v ∈ A, Z v = 0) → Z = 0) → (∀ v ∈ A, r v = l v * g v) →
      ∀ v, r v = l v * g v from key _ A le_rfl hAmax hl
  intro n
  induction n with
  | zero =>
    intro A hn _ hl v
    rw [Nat.le_zero, card_eq_zero, compl_eq_empty_iff] at hn
    exact hl v (hn ▸ mem_univ v)
  | succ n ih =>
    intro A hn hno hl
    rcases Aᶜ.eq_empty_or_nonempty with h | hne
    · exact fun v => hl v (by rw [compl_eq_empty_iff] at h; exact h ▸ mem_univ v)
    obtain ⟨x, hx⟩ := exists_leaf Aᶜ hne fun Z hZ h0 => hno Z hZ fun v hv =>
      h0 v fun h => mem_compl.1 h hv
    obtain ⟨i, hi⟩ := card_eq_one.1 hx
    have hiA : crossingEdge σ x i ∈ Aᶜ := by
      have h := (Finset.ext_iff.1 hi i).2 (mem_singleton_self i)
      exact (mem_filter.1 h).2
    have hrest : ∀ j, j ≠ i → r (crossingEdge σ x j) = l (crossingEdge σ x j) *
        g (crossingEdge σ x j) := fun j hj => hl _ <| by
      by_contra h
      exact hj (mem_singleton.1 (hi ▸ mem_filter.2 ⟨mem_univ j, mem_compl.2 h⟩))
    have hnew : r (crossingEdge σ x i) = l (crossingEdge σ x i) * g (crossingEdge σ x i) := by
      have hv := hvertex x
      obtain ⟨l1, l2, l3, l4⟩ := hg.left x
      obtain ⟨r1, r2, r3, r4⟩ := hg.right x
      rcases i with ⟨_ | _, _ | _⟩
      · have a := hrest (false, true) (by simp)
        have b := hrest (true, false) (by simp)
        have c := hrest (true, true) (by simp)
        simp only [crossingEdge, if_true, Bool.false_eq_true, if_false, l1, l2, l3, l4, r1, r2,
          r3, r4] at a b c ⊢
        rw [← mul_left_inj (g (x, true)), ← a, b, c, mul_assoc, mul_assoc, hv]
      · have a := hrest (false, false) (by simp)
        have b := hrest (true, false) (by simp)
        have c := hrest (true, true) (by simp)
        simp only [crossingEdge, if_true, Bool.false_eq_true, if_false, l1, l2, l3, l4, r1, r2,
          r3, r4] at a b c ⊢
        rw [b, c, a, mul_assoc, mul_assoc, hv]
      · have a := hrest (false, false) (by simp)
        have b := hrest (false, true) (by simp)
        have c := hrest (true, true) (by simp)
        simp only [crossingEdge, if_true, Bool.false_eq_true, if_false, l1, l2, l3, l4, r1, r2,
          r3, r4] at a b c ⊢
        rw [b, a, c, mul_assoc, mul_assoc, hv]
      · have a := hrest (false, false) (by simp)
        have b := hrest (false, true) (by simp)
        have c := hrest (true, false) (by simp)
        simp only [crossingEdge, if_true, Bool.false_eq_true, if_false, l1, l2, l3, l4, r1, r2,
          r3, r4] at a b c ⊢
        rw [← mul_left_inj (g (σ (x, false))), ← c, b, a, mul_assoc, mul_assoc, hv]
    refine ih (insert (crossingEdge σ x i) A) ?_ (fun Z hZ h0 => hno Z hZ fun v hv =>
      h0 v (mem_insert_of_mem hv)) fun v hv => ?_
    · rw [compl_insert, card_erase_of_mem hiA]
      omega
    · rcases mem_insert.1 hv with rfl | hv
      · exact hnew
      · exact hl v hv

end Knot.CrowellMurasugi
