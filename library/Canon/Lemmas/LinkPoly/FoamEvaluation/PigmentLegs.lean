/-
Pigments on the legs of a cycle in a web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeFit
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepEuler

/-!
# Pigments on the legs of a cycle

At each point of a cycle in a web of valence three there is at most one further segment, the leg.
The flow of a pigment along it is the change of its flow along the cycle.  So for two pigments
twice the sides of the cycle on their bichrome curves, less twice the corners on them, is minus
the number of bichrome legs.

* `GlFoam.turnFlow`: the change of the flow of a pigment at a point of a cycle.
* `GlFoam.two_mul_card_sides_of_flow`: sides, corners and legs of balanced values.
* `GlFoam.two_mul_card_bichrome_sides`: those of bichrome curves.
* `GlFoam.abs_sum_turnFlow`: the leg carries one sign.
* `GlFoam.sum_pigmentFlow_membrane`: the pigments of a membrane along a side follow from the
  flow of the web there.
-/

namespace GlFoam

variable {n : ℕ} [NeZero n] {N : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ}
  {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}

/-- The flow of a pigment into the point `k` of a cycle along it less that out of the point. -/
noncomputable def turnFlow (Γ : PlaneWeb) (γ : Fin Γ.numEdges → Finset (Fin N)) (P : Fin n → ℝ × ℝ)
    (i : Fin N) (k : Fin n) : ℤ :=
  Γ.pigmentFlow γ i (P (k - 1)) (P k) - Γ.pigmentFlow γ i (P k) (P (k + 1))

namespace PlaneWeb

/-- Between two points all pigments flow the same way. -/
theorem pigmentFlow_sign (Γ : PlaneWeb) (γ : Fin Γ.numEdges → Finset (Fin N)) (p q : ℝ × ℝ) :
    (∀ i, Γ.pigmentFlow γ i p q = 0 ∨ Γ.pigmentFlow γ i p q = 1) ∨
      ∀ i, Γ.pigmentFlow γ i p q = 0 ∨ Γ.pigmentFlow γ i p q = -1 := by
  by_cases hex : ∃ e, s(Γ.tail e, Γ.head e) = s(p, q)
  · obtain ⟨e, he⟩ := hex
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl fun i => by rw [pigmentFlow_eq]; split_ifs <;> simp
    · exact Or.inr fun i => by rw [pigmentFlow_swap, pigmentFlow_eq]; split_ifs <;> simp
  · exact Or.inl fun i => Or.inl (Γ.pigmentFlow_eq_zero γ i fun e he => hex ⟨e, he⟩)

/-- The flows of a pigment out of a point towards its neighbours add up to zero. -/
theorem IsColouring.sum_pigmentFlow_out {Δ : PlaneWeb} {c : Fin Δ.numEdges → Finset (Fin N)}
    (hc : Δ.IsColouring c) (p : ℝ × ℝ) (R : Finset (ℝ × ℝ))
    (hR : ∀ e, (Δ.tail e = p → Δ.head e ∈ R) ∧ (Δ.head e = p → Δ.tail e ∈ R)) (i : Fin N) :
    ∑ r ∈ R, Δ.pigmentFlow c i p r = 0 := by
  classical
  have key : ∀ f g : Fin Δ.numEdges → ℝ × ℝ, (∀ e, f e = p → g e ∈ R) →
      ∑ r ∈ R, ∑ e ∈ Finset.univ.filter (fun e => f e = p ∧ g e = r),
          (if i ∈ c e then (1 : ℤ) else 0) =
        ∑ e, if i ∈ c e then (if f e = p then (1 : ℤ) else 0) else 0 := by
    intro f g hfg
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : f e = p
    · rw [Finset.sum_eq_single (g e) (fun r _ hr => if_neg fun a => hr a.2.symm)
        fun hr => absurd (hfg e he) hr, if_pos ⟨he, rfl⟩]
      split_ifs <;> rfl
    · rw [Finset.sum_eq_zero fun r _ => if_neg fun a => he a.1]
      split_ifs <;> rfl
  refine Eq.trans ?_ (hc.sum_out_sub_in p i)
  simp only [pigmentFlow, Finset.sum_sub_distrib]
  have hback : ∑ r ∈ R, ∑ e ∈ Finset.univ.filter (fun e => Δ.tail e = r ∧ Δ.head e = p),
      (if i ∈ c e then (1 : ℤ) else 0) =
        ∑ e, if i ∈ c e then (if Δ.head e = p then (1 : ℤ) else 0) else 0 := by
    rw [← key Δ.head Δ.tail fun e => (hR e).2]
    exact Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr (Finset.filter_congr fun e _ => and_comm) fun e _ => rfl
  rw [key Δ.tail Δ.head fun e => (hR e).1, hback, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by by_cases he : i ∈ c e <;> simp [he]

end PlaneWeb

open Classical in
/-- For values in one of three on pairs of points, balanced at the corners of a cycle by one leg
each, twice the sides where they are not zero and the corners where they change are twice the
corners that meet one of their pairs. -/
theorem two_mul_card_sides_of_flow (hP : Function.Injective P) (hn : 3 ≤ n)
    {φ : ℝ × ℝ → ℝ × ℝ → ℤ} {E : Finset (Sym2 (ℝ × ℝ))}
    (hE : ∀ p q, s(p, q) ∈ E ↔ φ p q ≠ 0) (hswap : ∀ p q, φ q p = -φ p q)
    (hφ : ∀ p q, φ p q ∈ ({-1, 0, 1} : Set ℤ))
    (hleg : ∀ k, ∃ q, φ (P (k - 1)) (P k) - φ (P k) (P (k + 1)) = φ (P k) q ∧
      ∀ r, φ (P k) r ≠ 0 → r = P (k + 1) ∨ r = P (k - 1) ∨ r = q) :
    2 * ((E ∩ polygonSides P).card : ℤ) +
        (Finset.univ.filter fun k => φ (P (k - 1)) (P k) ≠ φ (P k) (P (k + 1))).card =
      2 * (Finset.univ.filter fun k => P k ∈ pairEnds E).card := by
  let D : Fin n → ℤ := fun k => φ (P k) (P (k + 1))
  have hinj : Function.Injective fun k => s(P k, P (k + 1)) := fun k l e => by
    rcases Sym2.eq_iff.1 e with ⟨e', -⟩ | ⟨e₁, e₂⟩
    · exact hP e'
    · exact absurd (hP (by rwa [← hP e₁])) (fin_succ_ne hn l).2
  have hA : (E ∩ polygonSides P).card = (Finset.univ.filter fun k => D k ≠ 0).card := by
    rw [polygonSides, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_image,
      Finset.card_image_of_injective _ hinj]
    exact congrArg Finset.card (Finset.filter_congr fun k _ => hE _ _)
  have hpt : ∀ k, (if D k ≠ 0 then (1 : ℤ) else 0) + (if D (k - 1) ≠ 0 then 1 else 0) +
      (if φ (P (k - 1)) (P k) ≠ φ (P k) (P (k + 1)) then 1 else 0) =
        2 * if P k ∈ pairEnds E then 1 else 0 := by
    intro k
    obtain ⟨q, hq, hall⟩ := hleg k
    have hmem : P k ∈ pairEnds E ↔
        D k ≠ 0 ∨ D (k - 1) ≠ 0 ∨ φ (P (k - 1)) (P k) ≠ φ (P k) (P (k + 1)) := by
      rw [mem_pairEnds]
      constructor
      · rintro ⟨x, hx, hk⟩
        obtain ⟨r, rfl⟩ := Sym2.mem_iff_exists.1 hk
        rw [hE] at hx
        rcases hall r hx with rfl | rfl | rfl
        · exact Or.inl hx
        · refine Or.inr (Or.inl ?_)
          rw [hswap (P (k - 1)), neg_ne_zero] at hx
          simpa only [D, sub_add_cancel] using hx
        · exact Or.inr (Or.inr fun e => hx (by rw [← hq, e, sub_self]))
      · rintro (h | h | h)
        · exact ⟨_, (hE _ _).2 h, Sym2.mem_mk_left _ _⟩
        · exact ⟨_, (hE _ _).2 h, by rw [sub_add_cancel]; exact Sym2.mem_mk_right _ _⟩
        · exact ⟨_, (hE (P k) q).2 (by rw [← hq]; exact sub_ne_zero.2 h), Sym2.mem_mk_left _ _⟩
    have b₁ := hφ (P k) (P (k + 1))
    have b₀ := hφ (P (k - 1)) (P k)
    have bl := hφ (P k) q
    rw [← hq] at bl
    simp only [hmem, Set.mem_insert_iff, Set.mem_singleton_iff] at b₁ b₀ bl ⊢
    simp only [D, sub_add_cancel] at ⊢
    split_ifs <;> omega
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hpt k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    show ∑ k, (if D (k - 1) ≠ 0 then (1 : ℤ) else 0) = ∑ k, if D k ≠ 0 then (1 : ℤ) else 0 from
      Equiv.sum_comp (Equiv.subRight (1 : Fin n)) fun k => if D k ≠ 0 then (1 : ℤ) else 0] at hsum
  simp only [Finset.sum_boole] at hsum
  rw [hA]
  linarith

section Legs

variable (hP : Function.Injective P) (hn : 3 ≤ n) (hγ : Γ.IsColouring γ)
  (hval : ∀ p, Set.ncard {q | ∃ x, (unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) ∨
    (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = p)} ≤ 3)
  (hside : ∀ k, Γ.Joins (P k) (P (k + 1)) ∨ Γ'.Joins (P k) (P (k + 1)))
include hP hn hγ hval hside

/-- The changes of the flows at a point of a cycle are the flows along one segment, and all
segments there lead along the cycle or along that one. -/
theorem exists_leg (k : Fin n) :
    ∃ q, (∀ i, turnFlow Γ γ P i k = Γ.pigmentFlow γ i (P k) q) ∧
      ∀ e r, s(Γ.tail e, Γ.head e) = s(P k, r) → r = P (k + 1) ∨ r = P (k - 1) ∨ r = q := by
  classical
  set Q := {q | ∃ x, (unionTail Γ Γ' x = P k ∧ unionHead Γ Γ' x = q) ∨
    (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = P k)} with hQ
  have hfin : Q.Finite := ((Set.finite_range (unionHead Γ Γ')).union
    (Set.finite_range (unionTail Γ Γ'))).subset (by
      rintro q ⟨x, ⟨-, e⟩ | ⟨e, -⟩⟩
      exacts [Or.inl ⟨x, e⟩, Or.inr ⟨x, e⟩])
  have hj : ∀ {a b}, Γ.Joins a b ∨ Γ'.Joins a b → ∃ x,
      (unionTail Γ Γ' x = a ∧ unionHead Γ Γ' x = b) ∨
        (unionTail Γ Γ' x = b ∧ unionHead Γ Γ' x = a) := fun {a b} hab =>
    let ⟨x, hx⟩ := exists_union_of_joins hab
    ⟨x, Set.pair_eq_pair_iff.1 hx⟩
  have hnext : P (k + 1) ∈ Q := hj (hside k)
  have hprev : P (k - 1) ∈ Q := by
    have := hside (k - 1)
    rw [sub_add_cancel] at this
    obtain ⟨x, hx⟩ := hj this
    exact ⟨x, hx.symm⟩
  have e₁ : P (k + 1) ≠ P k := fun e => (fin_succ_ne hn k).1 (hP e)
  have e₂ : P (k - 1) ≠ P k := fun e => (fin_succ_ne hn (k - 1)).1 (by
    rw [sub_add_cancel]; exact (hP e).symm)
  have e₃ : P (k + 1) ≠ P (k - 1) := fun e => (fin_succ_ne hn (k - 1)).2 (by
    rw [sub_add_cancel]; exact hP e)
  have hmem : ∀ e, (Γ.tail e = P k → Γ.head e ∈ Q) ∧ (Γ.head e = P k → Γ.tail e ∈ Q) := fun e =>
    ⟨fun h => ⟨Sum.inl e, Or.inl ⟨h, rfl⟩⟩, fun h => ⟨Sum.inl e, Or.inr ⟨rfl, h⟩⟩⟩
  have hcard : (Q \ {P (k + 1), P (k - 1)}).ncard ≤ 1 := by
    rw [Set.ncard_sdiff (Set.insert_subset hnext (Set.singleton_subset_iff.2 hprev)) (Set.toFinite _),
      Set.ncard_pair e₃]
    have : Q.ncard ≤ 3 := hval (P k)
    omega
  rcases (Q \ {P (k + 1), P (k - 1)}).eq_empty_or_nonempty with he | ⟨q, hq⟩
  · refine ⟨P k, fun i => ?_, fun e r her => ?_⟩
    swap
    · have hsub : Q ⊆ {P (k + 1), P (k - 1)} := Set.sdiff_eq_empty.1 he
      rcases Sym2.eq_iff.1 her with ⟨a, rfl⟩ | ⟨rfl, b⟩
      · exact (hsub ((hmem e).1 a)).imp id Or.inl
      · exact (hsub ((hmem e).2 b)).imp id Or.inl
    have h0 := hγ.sum_pigmentFlow_out (P k) {P (k + 1), P (k - 1)} (fun e => by
      have hsub : Q ⊆ {P (k + 1), P (k - 1)} := Set.sdiff_eq_empty.1 he
      simpa using And.intro (fun h => hsub ((hmem e).1 h)) fun h => hsub ((hmem e).2 h)) i
    rw [Finset.sum_pair e₃, Γ.pigmentFlow_swap γ i (P (k - 1)) (P k)] at h0
    rw [Γ.pigmentFlow_eq_zero γ i (q := P k) fun e he => Γ.tail_ne_head e (by
      rcases Sym2.eq_iff.1 he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b])]
    unfold turnFlow
    linarith
  · have hsub : Q ⊆ {P (k + 1), P (k - 1), q} := fun r hr => by
      by_cases h2 : r ∈ ({P (k + 1), P (k - 1)} : Set (ℝ × ℝ))
      · rcases h2 with rfl | rfl <;> simp
      · obtain rfl := (Set.ncard_le_one (hfin.subset Set.sdiff_subset)).1 hcard r ⟨hr, h2⟩ q hq
        simp
    refine ⟨q, fun i => ?_, fun e r her => ?_⟩
    swap
    · rcases Sym2.eq_iff.1 her with ⟨a, rfl⟩ | ⟨rfl, b⟩
      · simpa using hsub ((hmem e).1 a)
      · simpa using hsub ((hmem e).2 b)
    have hq' := hq.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq'
    have h0 := hγ.sum_pigmentFlow_out (P k) {P (k + 1), P (k - 1), q} (fun e => by
      simpa using And.intro (fun h => hsub ((hmem e).1 h)) fun h => hsub ((hmem e).2 h)) i
    rw [Finset.sum_insert (by simp [e₃, Ne.symm hq'.1]), Finset.sum_pair (Ne.symm hq'.2),
      Γ.pigmentFlow_swap γ i (P (k - 1)) (P k)] at h0
    unfold turnFlow
    linarith

/-- The changes of the flows of all pigments at a point have one sign. -/
theorem turnFlow_sign (k : Fin n) :
    (∀ i, turnFlow Γ γ P i k = 0 ∨ turnFlow Γ γ P i k = 1) ∨
      ∀ i, turnFlow Γ γ P i k = 0 ∨ turnFlow Γ γ P i k = -1 := by
  obtain ⟨q, hq, -⟩ := exists_leg hP hn hγ hval hside k
  simp only [hq]
  exact Γ.pigmentFlow_sign γ (P k) q

/-- The absolute changes add up to the absolute value of their sum. -/
theorem abs_sum_turnFlow (s : Finset (Fin N)) (k : Fin n) :
    |∑ i ∈ s, turnFlow Γ γ P i k| = ∑ i ∈ s, |turnFlow Γ γ P i k| := by
  rcases turnFlow_sign hP hn hγ hval hside k with h | h
  · rw [Finset.abs_sum_of_nonneg fun i _ => by rcases h i with e | e <;> simp [e]]
    exact Finset.sum_congr rfl fun i _ => (abs_of_nonneg (by rcases h i with e | e <;> simp [e])).symm
  · rw [abs_of_nonpos (Finset.sum_nonpos fun i _ => by rcases h i with e | e <;> simp [e]),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (abs_of_nonpos (by rcases h i with e | e <;> simp [e])).symm

open Classical in
/-- Twice the sides of a cycle on a bichrome curve and the legs on it are twice its corners. -/
theorem two_mul_card_bichrome_sides (i j : Fin N) :
    2 * (((Γ.bichromePairs γ i j ∩ polygonSides P).card : ℤ)) +
        (Finset.univ.filter fun k => turnFlow Γ γ P i k ≠ turnFlow Γ γ P j k).card =
      2 * (Finset.univ.filter fun k => P k ∈ pairEnds (Γ.bichromePairs γ i j)).card := by
  refine Eq.trans ?_ (two_mul_card_sides_of_flow hP hn
    (φ := fun p q => Γ.pigmentFlow γ i p q - Γ.pigmentFlow γ j p q)
    (fun p q => by rw [PlaneWeb.mem_bichromePairs, sub_ne_zero])
    (fun p q => by rw [Γ.pigmentFlow_swap γ i p q, Γ.pigmentFlow_swap γ j p q]; ring)
    (fun p q => by
      rcases Γ.pigmentFlow_sign γ p q with h | h <;>
        rcases h i with e | e <;> rcases h j with e' | e' <;> simp [e, e'])
    fun k => ?_)
  · congr 3
    refine Finset.filter_congr fun k _ => ?_
    simp only [turnFlow, ne_eq]
    omega
  · obtain ⟨q, hq, hall⟩ := exists_leg hP hn hγ hval hside k
    have hi := hq i
    have hj := hq j
    simp only [turnFlow] at hi hj
    refine ⟨q, by omega, fun r hr => ?_⟩
    obtain ⟨e, he, -⟩ := (Γ.pigmentFlow_ne_iff γ i j _ _).1 (sub_ne_zero.1 hr)
    exact hall e r he

end Legs

/-- Pigments of one sign on both webs: those of the membrane flow along a side of the cycle as
much as the flow of the web there lies between none and minus the thickness. -/
theorem sum_pigmentFlow_membrane (hP : Function.Injective P) (hn : 3 ≤ n) (hγ : Γ.IsColouring γ)
    {S : Finset (Fin N)} (hstep : IsPigmentStep γ γ' S P) (k : Fin n) :
    ∑ i ∈ S, Γ.pigmentFlow γ i (P k) (P (k + 1)) =
      max (-(S.card : ℤ)) (min 0 (Γ.netFlow (P k) (P (k + 1)))) := by
  classical
  set f := fun i => Γ.pigmentFlow γ i (P k) (P (k + 1))
  have hf' : ∀ i, Γ'.pigmentFlow γ' i (P k) (P (k + 1)) = f i + if i ∈ S then 1 else 0 := fun i => by
    rw [hstep i, polygonTurns_side hP hn]
  have hsplit : ∑ i ∈ S, f i + ∑ i ∈ Sᶜ, f i = Γ.netFlow (P k) (P (k + 1)) := by
    rw [Finset.sum_add_sum_compl]
    exact Γ.sum_pigmentFlow γ hγ.1 _ _
  show ∑ i ∈ S, f i = _
  rcases Γ'.pigmentFlow_sign γ' (P k) (P (k + 1)) with h' | h' <;>
    rcases Γ.pigmentFlow_sign γ (P k) (P (k + 1)) with h | h
  · have h0 : ∑ i ∈ S, f i = 0 := Finset.sum_eq_zero fun i hi => by
      have := h' i; have := h i; rw [hf' i, if_pos hi] at *; simp only [f] at *; omega
    have : 0 ≤ ∑ i ∈ Sᶜ, f i := Finset.sum_nonneg fun i _ => by
      have := h i; simp only [f]; omega
    omega
  · have h0 : ∑ i ∈ Sᶜ, f i = 0 := Finset.sum_eq_zero fun i hi => by
      have := h' i; have := h i
      rw [hf' i, if_neg (Finset.mem_compl.1 hi)] at *; simp only [f] at *; omega
    have : ∑ i ∈ S, f i ≤ 0 := Finset.sum_nonpos fun i _ => by
      have := h i; simp only [f]; omega
    have : ∑ i ∈ S, (-1 : ℤ) ≤ ∑ i ∈ S, f i := Finset.sum_le_sum fun i _ => by
      have := h i; simp only [f]; omega
    simp at this
    omega
  · have he : S = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      have := h' i; have := h i; rw [hf' i, if_pos hi] at *; simp only [f] at *; omega
    simp [he]
  · have h0 : ∑ i ∈ S, f i = ∑ _i ∈ S, (-1 : ℤ) := Finset.sum_congr rfl fun i hi => by
      have := h' i; have := h i; rw [hf' i, if_pos hi] at *; simp only [f] at *; omega
    have : ∑ i ∈ Sᶜ, f i ≤ 0 := Finset.sum_nonpos fun i _ => by
      have := h i; simp only [f]; omega
    simp at h0
    omega


/-- The pairs of one pigment in a set of `m` and one outside that a leg parts, summed over the
pigments, if the flows of the web along the two sides at the leg are `Φ₀` and `Φ₁`. -/
def legWeight (N m : ℕ) (Φ₀ Φ₁ : ℤ) : ℤ :=
  let a := |max (-(m : ℤ)) (min 0 Φ₀) - max (-(m : ℤ)) (min 0 Φ₁)|
  a * ((N : ℤ) - m - (|Φ₀ - Φ₁| - a)) + ((m : ℤ) - a) * (|Φ₀ - Φ₁| - a)

/-- The pairs parted by a set and by values of one sign. -/
theorem card_parted_turn {d : Fin N → ℤ}
    (hd : (∀ i, d i = 0 ∨ d i = 1) ∨ ∀ i, d i = 0 ∨ d i = -1) (S : Finset (Fin N)) :
    (((pigmentPairs N).filter fun p => ¬ (p.1 ∈ S ↔ p.2 ∈ S) ∧ d p.1 ≠ d p.2).card : ℤ) =
      (∑ i ∈ S, |d i|) * ((N : ℤ) - S.card - (∑ i, |d i| - ∑ i ∈ S, |d i|)) +
        ((S.card : ℤ) - ∑ i ∈ S, |d i|) * (∑ i, |d i| - ∑ i ∈ S, |d i|) := by
  classical
  set L := Finset.univ.filter fun i => d i ≠ 0 with hL
  have hne : ∀ i j, d i ≠ d j ↔ ¬ (i ∈ L ↔ j ∈ L) := fun i j => by
    simp only [hL, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hd with h | h <;> rcases h i with a | a <;> rcases h j with b | b <;> simp [a, b]
  have habs : ∀ i, |d i| = if i ∈ L then (1 : ℤ) else 0 := fun i => by
    simp only [hL, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hd with h | h <;> rcases h i with a | a <;> simp [a]
  have ha : ∑ i ∈ S, |d i| = ((S ∩ L).card : ℤ) := by
    simp [habs]
  have hl : ∑ i, |d i| = (L.card : ℤ) := by simp [habs]
  clear_value L
  have k₁ := card_parted_pairs (X := S ∩ L) (Y := Sᶜ \ L) (by
    simp [Finset.disjoint_left]; tauto)
  have k₂ := card_parted_pairs (X := S \ L) (Y := Sᶜ ∩ L) (by
    simp [Finset.disjoint_left]; tauto)
  have hsplit : (pigmentPairs N).filter (fun p => ¬ (p.1 ∈ S ↔ p.2 ∈ S) ∧ d p.1 ≠ d p.2) =
      ((pigmentPairs N).filter fun p => (p.1 ∈ S ∩ L ∧ p.2 ∈ Sᶜ \ L) ∨
        (p.1 ∈ Sᶜ \ L ∧ p.2 ∈ S ∩ L)) ∪ ((pigmentPairs N).filter fun p =>
        (p.1 ∈ S \ L ∧ p.2 ∈ Sᶜ ∩ L) ∨ (p.1 ∈ Sᶜ ∩ L ∧ p.2 ∈ S \ L)) := by
    rw [← Finset.filter_or]
    refine Finset.filter_congr fun p _ => ?_
    simp only [hne, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl]
    by_cases a₁ : p.1 ∈ S <;> by_cases a₂ : p.2 ∈ S <;> by_cases b₁ : p.1 ∈ L <;>
      by_cases b₂ : p.2 ∈ L <;> simp [a₁, a₂, b₁, b₂]
  rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun p _ h => by
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl] at h ⊢
      rcases h with ⟨⟨h₁, -⟩, ⟨-, h₂⟩⟩ | ⟨⟨-, h₁⟩, ⟨h₂, -⟩⟩ <;> simp [h₁, h₂]), k₁, k₂]
  have e₁ := Finset.card_sdiff_add_card_inter S L
  have e₂ := Finset.card_sdiff_add_card_inter Sᶜ L
  have e₃ := Finset.card_sdiff_add_card_inter L S
  have e₄ : L \ S = Sᶜ ∩ L := by ext; simp [and_comm]
  have e₅ := Finset.card_compl_add_card S
  rw [e₄, Finset.inter_comm L S] at e₃
  rw [Fintype.card_fin] at e₅
  rw [ha, hl]
  push_cast
  have i₁ : ((S \ L).card : ℤ) = S.card - (S ∩ L).card := by omega
  have i₂ : ((Sᶜ ∩ L).card : ℤ) = L.card - (S ∩ L).card := by omega
  have i₃ : ((Sᶜ \ L).card : ℤ) = (N : ℤ) - S.card - (L.card - (S ∩ L).card) := by omega
  rw [i₁, i₂, i₃]

end GlFoam
