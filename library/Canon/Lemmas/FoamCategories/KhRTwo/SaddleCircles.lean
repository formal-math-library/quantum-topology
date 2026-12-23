/-
The circles on the two sides of a saddle between webs of thickness one.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.OnePigmentSteps
import Canon.Lemmas.FoamCategories.KhRTwo.Circles
import Canon.Lemmas.Khovanov.ArcAlgebra.PairingSaddle

/-!
# Circles at a saddle

A web of thickness one runs back along two opposite sides of a square, and after a step round the
square it runs forward along the other two.  If the two segments before the step are on one circle,
those after it are on two.

## Main definitions

* `FoamCat.KhRTwo.IsSaddle`: the two segments.

## Main results

* `FoamCat.KhRTwo.IsSaddle.exists_back`: the segments after the step.
* `FoamCat.KhRTwo.IsSaddle.ne_of_eq`: one circle becomes two.
-/

open GlFoam GlFoam.PlaneWeb Equiv

namespace FoamCat.KhRTwo

variable {Γ Γ' : PlaneWeb}

/-- A web of thickness one goes on from each segment to another, and no two segments start or end
in one point. -/
theorem exists_next (h : ∀ e, Γ.thickness e = 1) :
    ∃ π : Perm (Fin Γ.numEdges), (∀ e, Γ.tail (π e) = Γ.head e) ∧ Function.Injective Γ.tail ∧
      Function.Injective Γ.head := by
  classical
  obtain ⟨γ, hγ⟩ := FloerLinks.OnePigment.colourings_nonempty h
  obtain ⟨hcard, hhead, htail, hflow⟩ := (Finset.mem_filter.1 hγ).2
  have hmem : ∀ e, (0 : Fin 1) ∈ γ e := fun e => by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 ((hcard e).symm ▸ Γ.thickness_pos e)
    rwa [Subsingleton.elim (0 : Fin 1) x]
  have hh : Function.Injective Γ.head := fun e e' he => by_contra fun hne =>
    Finset.disjoint_left.1 (hhead e e' hne he) (hmem e) (hmem e')
  have ht : Function.Injective Γ.tail := fun e e' he => by_contra fun hne =>
    Finset.disjoint_left.1 (htail e e' hne he) (hmem e) (hmem e')
  choose next hnext using fun e => (hflow (Γ.head e) 0).1 ⟨e, rfl, hmem e⟩
  refine ⟨ofBijective next (Finite.injective_iff_bijective.1 fun a b hab => hh ?_),
    fun e => (hnext e).1, ht, hh⟩
  rw [← (hnext a).1, ← (hnext b).1, hab]

/-- Segments of one circle are in one cycle. -/
theorem sameCycle_of_eqvGen {π : Perm (Fin Γ.numEdges)} (hπ : ∀ e, Γ.tail (π e) = Γ.head e)
    (ht : Function.Injective Γ.tail) (hh : Function.Injective Γ.head)
    {e f : {e : Fin Γ.numEdges // Γ.thickness e = 1}} (h : Relation.EqvGen Touches e f) :
    π.SameCycle e.1 f.1 := by
  induction h with
  | rel e f h =>
    obtain ⟨p, he, hf⟩ := h
    rw [mem_segmentsThrough] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · rw [ht (he.trans hf.symm)]
    · rw [show e.1 = π f.1 from ht (he.trans (hf.symm.trans (hπ _).symm))]
      exact Perm.sameCycle_apply_left.2 (.refl _ _)
    · rw [show f.1 = π e.1 from ht (hf.trans (he.symm.trans (hπ _).symm))]
      exact Perm.sameCycle_apply_right.2 (.refl _ _)
    · rw [hh (he.trans hf.symm)]
  | refl e => exact .refl _ _
  | symm e f _ ih => exact ih.symm
  | trans e f g _ _ ih ih' => exact ih.trans ih'

variable {P : Fin 4 → ℝ × ℝ} {k : Fin 4}

/-- The segments `e` and `f` of thickness one run back along two opposite sides of the square `P`,
and the web does not run along the other two. -/
structure IsSaddle (P : Fin 4 → ℝ × ℝ) (k : Fin 4)
    (e f : {e : Fin Γ.numEdges // Γ.thickness e = 1}) : Prop where
  /-- The first segment starts at the end of the first side. -/
  tail_left : Γ.tail e = P (k + 1)
  /-- It ends at the start of that side. -/
  head_left : Γ.head e = P k
  /-- The second segment starts at the end of the third side. -/
  tail_right : Γ.tail f = P (k + 3)
  /-- It ends at the start of that side. -/
  head_right : Γ.head f = P (k + 2)
  /-- The web does not run along the second side. -/
  netFlow_one : Γ.netFlow (P (k + 1)) (P (k + 2)) = 0
  /-- Nor does it run along the fourth. -/
  netFlow_three : Γ.netFlow (P (k + 3)) (P k) = 0

/-- A flow one from a point to another runs along a segment. -/
theorem exists_of_netFlow_eq_one {p q : ℝ × ℝ} (h : Γ.netFlow p q = 1) :
    ∃ e : {e : Fin Γ.numEdges // Γ.thickness e = 1}, Γ.tail e = p ∧ Γ.head e = q := by
  classical
  by_cases hex : ∃ e, Γ.tail e = p ∧ Γ.head e = q
  · obtain ⟨e, ht, hh⟩ := hex
    exact ⟨⟨e, by exact_mod_cast (netFlow_eq ht hh).symm.trans h⟩, ht, hh⟩
  · exfalso
    simp only [netFlow, Finset.filter_false_of_mem fun x _ hx => hex ⟨x, hx⟩,
      Finset.sum_empty] at h
    have := Finset.sum_nonneg (s := Finset.univ.filter fun e => Γ.tail e = q ∧ Γ.head e = p)
      (f := fun e => (Γ.thickness e : ℤ)) fun e _ => Int.natCast_nonneg _
    omega

/-- The segments from the flows along the sides. -/
theorem exists_isSaddle
    (h : ∀ j, Γ.netFlow (P (k + j)) (P (k + j + 1)) = ![-1, 0, -1, 0] j) :
    ∃ e f : {e : Fin Γ.numEdges // Γ.thickness e = 1}, IsSaddle P k e f := by
  have swap : ∀ p q, Γ.netFlow q p = -Γ.netFlow p q := fun p q => by simp [netFlow]
  have e₁ : ∀ k : Fin 4, k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k + 3 ∧ k + 3 + 1 = k := by decide
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  rw [add_zero] at h₀
  rw [(e₁ k).1] at h₁
  rw [(e₁ k).2.1] at h₂
  rw [(e₁ k).2.2] at h₃
  obtain ⟨e, ht, hh⟩ := exists_of_netFlow_eq_one (Γ := Γ) (p := P (k + 1)) (q := P k) (by
    rw [swap, h₀]; rfl)
  obtain ⟨f, ht', hh'⟩ := exists_of_netFlow_eq_one (Γ := Γ) (p := P (k + 3)) (q := P (k + 2)) (by
    rw [swap, h₂]; rfl)
  exact ⟨e, f, ht, hh, ht', hh', h₁, h₃⟩

namespace IsSaddle

variable {e f : {e : Fin Γ.numEdges // Γ.thickness e = 1}} (s : IsSaddle P k e f) {left : Bool}
  (h : IsCycleStep Γ Γ' 1 P left)
include s

/-- The flows along the sides. -/
theorem netFlow_side (j : Fin 4) :
    Γ.netFlow (P (k + j)) (P (k + j + 1)) = ![-1, 0, -1, 0] j := by
  have swap : ∀ p q, Γ.netFlow q p = -Γ.netFlow p q := fun p q => by simp [netFlow]
  have e₁ : ∀ k : Fin 4, k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k + 3 ∧ k + 3 + 1 = k := by decide
  fin_cases j
  · show Γ.netFlow (P (k + 0)) (P (k + 0 + 1)) = -1
    rw [add_zero, swap, netFlow_eq s.tail_left s.head_left, e.2]
    rfl
  · show Γ.netFlow (P (k + 1)) (P (k + 1 + 1)) = 0
    rw [(e₁ k).1, s.netFlow_one]
  · show Γ.netFlow (P (k + 2)) (P (k + 2 + 1)) = -1
    rw [(e₁ k).2.1, swap, netFlow_eq s.tail_right s.head_right, f.2]
    rfl
  · show Γ.netFlow (P (k + 3)) (P (k + 3 + 1)) = 0
    rw [(e₁ k).2.2, s.netFlow_three]

include h

/-- **The segments after the step**: it is a saddle read backwards. -/
theorem exists_back : ∃ e' f' : {e : Fin Γ'.numEdges // Γ'.thickness e = 1},
    IsSaddle (P ∘ Fin.rev) (1 - k) e' f' := by
  refine exists_isSaddle fun j => ?_
  have swap : ∀ p q, Γ'.netFlow q p = -Γ'.netFlow p q := fun p q => by simp [netFlow]
  have key : ∀ k j : Fin 4,
      (1 - k + j).rev = k + (1 - j) + 1 ∧ (1 - k + j + 1).rev = k + (1 - j) := by decide
  rw [Function.comp_apply, Function.comp_apply, (key k j).1, (key k j).2, swap, h.netFlow_side,
    s.netFlow_side]
  fin_cases j <;> rfl

/-- A segment after the step starts like one before it, and ends like that or, for the two along the
square, like the other of the two. -/
theorem exists_before (thin' : ∀ e, Γ'.thickness e = 1) (x' : Fin Γ'.numEdges) :
    ∃ x, Γ.tail x = Γ'.tail x' ∧ Γ.head (swap e.1 f.1 x) = Γ'.head x' := by
  have hx : Γ'.netFlow (Γ'.tail x') (Γ'.head x') = 1 := by rw [netFlow_eq rfl rfl, thin']; rfl
  by_cases hf : ∃ j, P j = Γ'.tail x' ∧ P (j + 1) = Γ'.head x'
  · obtain ⟨j, hj, hj'⟩ := hf
    obtain ⟨i, rfl⟩ : ∃ i, k + i = j := ⟨j - k, by abel⟩
    have e₀ := h.netFlow_side (k + i)
    rw [hj, hj', hx, ← hj, ← hj', s.netFlow_side] at e₀
    have e₁ : ∀ k : Fin 4, k + 1 + 1 = k + 2 ∧ k + 3 + 1 = k := by decide
    fin_cases i
    · exact absurd e₀ (by decide)
    · exact ⟨e, s.tail_left.trans hj, by
        rw [swap_apply_left, s.head_right, ← hj']
        exact congrArg P (e₁ k).1.symm⟩
    · exact absurd e₀ (by decide)
    · exact ⟨f, s.tail_right.trans hj, by
        rw [swap_apply_right, s.head_left, ← hj']
        exact congrArg P (e₁ k).2.symm⟩
  have hb : ¬∃ j, P j = Γ'.head x' ∧ P (j + 1) = Γ'.tail x' := by
    rintro ⟨j, hj, hj'⟩
    obtain ⟨i, rfl⟩ : ∃ i, k + i = j := ⟨j - k, by abel⟩
    have e₀ := h.netFlow_side (k + i)
    have swap : Γ'.netFlow (Γ'.head x') (Γ'.tail x') = -1 := by
      rw [← hx]
      simp [netFlow]
    rw [hj, hj', swap, ← hj, ← hj', s.netFlow_side] at e₀
    revert e₀
    fin_cases i <;> decide
  have h0 : polygonTurns P (Γ'.tail x') (Γ'.head x') = 0 := Finset.sum_eq_zero fun j _ => by
    rw [if_neg fun hj => hf ⟨j, hj⟩, if_neg fun hj => hb ⟨j, hj⟩, sub_zero]
  rw [h.netFlow_eq, h0, mul_zero, add_zero] at hx
  obtain ⟨x, ht, hh⟩ := exists_of_netFlow_eq_one hx
  refine ⟨x, ht, ?_⟩
  rw [swap_apply_of_ne_of_ne, hh]
  · intro hxe
    exact hb ⟨k, by rw [← hh, hxe, s.head_left], by rw [← ht, hxe, s.tail_left]⟩
  · intro hxf
    have e₁ : ∀ k : Fin 4, k + 2 + 1 = k + 3 := by decide
    exact hb ⟨k + 2, by rw [← hh, hxf, s.head_right], by rw [e₁, ← ht, hxf, s.tail_right]⟩

/-- **One circle becomes two.** -/
theorem ne_of_eq (thin : ∀ e, Γ.thickness e = 1) (thin' : ∀ e, Γ'.thickness e = 1)
    {e' f' : {e : Fin Γ'.numEdges // Γ'.thickness e = 1}}
    (s' : IsSaddle (P ∘ Fin.rev) (1 - k) e' f')
    {C C' : Type*} {c : {e : Fin Γ.numEdges // Γ.thickness e = 1} → C} (hc : IsCircleMap c)
    {c' : {e : Fin Γ'.numEdges // Γ'.thickness e = 1} → C'} (hc' : IsCircleMap c')
    (hef : c e = c f) : c' e' ≠ c' f' := by
  intro hef'
  obtain ⟨π, hπ, ht, hh⟩ := exists_next thin
  obtain ⟨π', hπ', ht', hh'⟩ := exists_next thin'
  have hne : e.1 ≠ f.1 := fun he => by
    have e₁ : ∀ k : Fin 4, k + 1 ≠ k + 3 := by decide
    exact e₁ k (h.injective (s.tail_left.symm.trans ((congrArg Γ.tail he).trans s.tail_right)))
  refine PairingSaddle.not_sameCycle_mul_swap π hne
    (sameCycle_of_eqvGen hπ ht hh ((hc.eq_iff e f).1 hef)) ?_
  choose τ hτ hτ' using s.exists_before h thin'
  have comm : ∀ x, τ (π' x) = (π * swap e.1 f.1) (τ x) := fun x => ht (by
    rw [hτ, hπ', ← hτ', Perm.mul_apply, hπ])
  obtain ⟨m, hm⟩ :=
    (sameCycle_of_eqvGen hπ' ht' hh' ((hc'.eq_iff e' f').1 hef')).exists_nat_pow_eq
  have iter : ∀ m : ℕ, τ ((π' ^ m) e') = ((π * swap e.1 f.1) ^ m) (τ e') := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply, comm, ih, ← Perm.mul_apply, ← pow_succ']
  have key : ∀ k : Fin 4, (1 - k + 1).rev = k + 1 ∧ (1 - k + 3).rev = k + 3 := by decide
  have he : τ e' = e := ht (by rw [hτ, s'.tail_left, s.tail_left, Function.comp_apply, (key k).1])
  have hf : τ f' = f := ht (by rw [hτ, s'.tail_right, s.tail_right, Function.comp_apply, (key k).2])
  have hpow := iter m
  rw [hm, hf, he] at hpow
  exact ⟨m, by rw [zpow_natCast, ← hpow]⟩

end IsSaddle

end FoamCat.KhRTwo
