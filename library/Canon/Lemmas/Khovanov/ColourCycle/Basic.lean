/-
Chains of Lee's complex in colour coordinates: circles as cycles of permutations.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Khovanov.LeeCube
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Diagram.Dart
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Colour coordinates on circles given by a permutation

The circles of a smoothing are described by a permutation `e` of a finite set of points: a circle
is a cycle.  A chain of Lee's complex is read at colourings `κ` of the points by `±1`, and it is
divided by the product over the cycles of a square root `root (κ q)` of twice their colour.  In
these coordinates a merge and a split are the same operation, multiplication by the indicator of
equal colours and by the root, so Lee's differential becomes local.

* `KhovanovB.ColourCycle.Fil e N`: the chains on the cycles of `e` of degree at least `N`, that is
  spanned by monomials of degree `d` in the colours with `N + 2 d` at most the number of cycles.
* `KhovanovB.ColourCycle.flip_mem_fil`: a saddle between two points lowers the degree by one.
-/

namespace KhovanovB

namespace ColourCycle

open Equiv Diagram LeeCube CubeCommutes

/-- A square root of twice a colour. -/
noncomputable def root (b : Bool) : ℂ :=
  if b then (Real.sqrt 2 : ℂ) * Complex.I else (Real.sqrt 2 : ℂ)

/-- The square of the root is twice the sign. -/
theorem root_mul_root (b : Bool) : root b * root b = 2 * (sg b : ℂ) := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases b
  · simp [root, sg, h]
  · simp only [root, sg, if_true]
    rw [mul_mul_mul_comm, h, Complex.I_mul_I]
    norm_num

/-- The root is not zero. -/
theorem root_ne_zero (b : Bool) : root b ≠ 0 := by
  intro h
  have := root_mul_root b
  rw [h, mul_zero] at this
  exact mul_ne_zero two_ne_zero (Rat.cast_ne_zero.2 (sg_ne_zero b)) this.symm

variable {α : Type*}

/-- A colouring that is constant on the cycles of `e`, stated one step at a time. -/
def Invariant (e : α → α) (κ : α → Bool) : Prop :=
  ∀ x, κ (e x) = κ x

/-- A colouring invariant under a permutation is constant on each of its cycles. -/
theorem Invariant.eq_of_sameCycle [Finite α] {e : Perm α} {κ : α → Bool} (h : Invariant e κ)
    {x y : α} (hxy : e.SameCycle x y) : κ x = κ y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, h]
    exact ih ⟨n, by rw [zpow_natCast]⟩

/-- The invariance of a colouring under a permutation followed by the transposition of two points
of one colour. -/
theorem invariant_mul_swap [DecidableEq α] {e : Perm α} {κ : α → Bool} {a b : α}
    (hab : κ a = κ b) : Invariant (e * swap a b) κ ↔ Invariant e κ := by
  have key : ∀ (f : Perm α), Invariant f κ → Invariant (f * swap a b) κ := by
    intro f hf x
    rw [Perm.mul_apply, hf]
    rcases eq_or_ne x a with rfl | hxa
    · rw [swap_apply_left, hab]
    rcases eq_or_ne x b with rfl | hxb
    · rw [swap_apply_right, hab]
    rw [swap_apply_of_ne_of_ne hxa hxb]
  refine ⟨fun h => ?_, key e⟩
  have := key _ h
  rwa [mul_assoc, swap_mul_self, mul_one] at this

variable [Fintype α] [DecidableEq α]

/-- The product of a monomial in the colours of the points of a list. -/
noncomputable def mon (S : List α) (κ : α → Bool) : ℂ :=
  (S.map fun x => (sg (κ x) : ℂ)).prod

omit [Fintype α] [DecidableEq α] in
/-- The monomial of a longer list. -/
theorem mon_append (S T : List α) (κ : α → Bool) : mon (S ++ T) κ = mon S κ * mon T κ := by
  simp [mon]

/-- Lying on one cycle is decidable on a finite type. -/
local instance decidableRelSameCycleSetoid (e : Perm α) :
    DecidableRel (Perm.SameCycle.setoid e).r :=
  fun a b => inferInstanceAs (Decidable (e.SameCycle a b))

/-- The product of the roots of the colours of the cycles. -/
noncomputable def cycleRoot (e : Perm α) (κ : α → Bool) : ℂ :=
  ∏ q : Quotient (Perm.SameCycle.setoid e), root (κ q.out)

/-- The product of the roots is not zero. -/
theorem cycleRoot_ne_zero (e : Perm α) (κ : α → Bool) : cycleRoot e κ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => root_ne_zero _

/-- For the identity every point is a cycle. -/
theorem cycleRoot_one (κ : α → Bool) : cycleRoot (1 : Perm α) κ = ∏ x, root (κ x) := by
  have hb : Function.Bijective (Quotient.mk (Perm.SameCycle.setoid (1 : Perm α))) := by
    refine ⟨fun x y h => ?_, Quotient.mk_surjective⟩
    exact Perm.sameCycle_one.1 (Quotient.exact h)
  unfold cycleRoot
  rw [← hb.prod_comp]
  refine Finset.prod_congr rfl fun x _ => ?_
  congr 2
  exact hb.1 (Quotient.out_eq _)

/-- When two cycles are merged the product of the roots loses one root. -/
theorem cycleRoot_eq_mul_of_not_sameCycle (e : Perm α) {a b : α} (h : ¬ e.SameCycle a b)
    {κ : α → Bool} (he : Invariant e κ) (hab : κ a = κ b) :
    cycleRoot e κ = root (κ a) * cycleRoot (e * swap a b) κ := by
  set f := e * swap a b with hf
  have hfi : Invariant f κ := (invariant_mul_swap hab).2 he
  have hswap : f = swap (e a) (e b) * e := by
    rw [hf, swap_mul_eq_mul_swap]; simp
  have hea : e.SameCycle a (e a) := ⟨1, by simp⟩
  have heb : e.SameCycle b (e b) := ⟨1, by simp⟩
  have hne : ¬ e.SameCycle (e a) (e b) := fun hh => h (hea.trans (hh.trans heb.symm))
  have hg := Perm.sameCycle_swap_mul_of_not_sameCycle e hne
  have hle := Perm.sameCycle_setoid_le_swap_mul e hg
  rw [← hswap] at hg hle
  have hab' : f.SameCycle a b := (hle hea).trans (hg.trans (hle heb).symm)
  set φ : α → Quotient (Perm.SameCycle.setoid e) := Quotient.mk _
  set ψ : α → Quotient (Perm.SameCycle.setoid f) := Quotient.mk _
  have hR : Refines φ ψ a b := by
    refine ⟨fun hh => h (Quotient.exact hh), Quotient.sound hab', fun u v => ⟨fun huv => ?_, ?_⟩⟩
    · have huv' : (swap (e a) (e b) * e).SameCycle u v := hswap ▸ Quotient.exact huv
      rcases Perm.merge_of_sameCycle_swap_mul e _ _ _ le_rfl huv' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Quotient.sound h1)
      · exact Or.inr ⟨Or.inl (Quotient.sound (h1.trans hea.symm)),
          Or.inr (Quotient.sound (h2.trans heb.symm))⟩
      · exact Or.inr ⟨Or.inr (Quotient.sound (h1.trans heb.symm)),
          Or.inl (Quotient.sound (h2.trans hea.symm))⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Quotient.sound (hle (Quotient.exact h1))
      · have key : ∀ w, φ w = φ a ∨ φ w = φ b → ψ w = ψ a := by
          rintro w (h3 | h3)
          · exact Quotient.sound (hle (Quotient.exact h3))
          · exact (Quotient.sound (hle (Quotient.exact h3))).trans (Quotient.sound hab').symm
        exact (key u h1).trans (key v h2).symm
  have hφ : ∀ z, root (κ (φ z).out) = root (κ z) := fun z =>
    congrArg root (he.eq_of_sameCycle (Quotient.mk_out (s := Perm.SameCycle.setoid e) z))
  have hψ : ∀ z, root (κ (ψ z).out) = root (κ z) := fun z =>
    congrArg root (hfi.eq_of_sameCycle (Quotient.mk_out (s := Perm.SameCycle.setoid f) z))
  unfold cycleRoot
  rw [prod_fine hR Quotient.mk_surjective Quotient.mk_surjective
      (fun q => root (κ q.out)) (fun q => root (κ q.out)) (fun z _ => by rw [hφ, hψ]),
    ← Finset.mul_prod_erase Finset.univ (fun q => root (κ q.out)) (Finset.mem_univ (ψ a)),
    hφ, hφ, hψ, ← hab]
  ring

/-- The chains of degree at least `N` on the cycles of a permutation, in colour coordinates:
spanned by the monomials of degree `d` with `N + 2 d` at most the number of cycles, divided by
the product of the roots and supported on the invariant colourings. -/
noncomputable def Fil (e : Perm α) (N : ℤ) : Submodule ℂ ((α → Bool) → ℂ) :=
  Submodule.span ℂ {v | ∃ S : List α, N + 2 * S.length ≤ numCycles e ∧
    v = {κ | Invariant e κ}.indicator fun κ => mon S κ / cycleRoot e κ}

/-- The degree can be lowered. -/
theorem fil_antitone (e : Perm α) {M N : ℤ} (h : M ≤ N) : Fil e N ≤ Fil e M :=
  Submodule.span_mono fun v ⟨S, hS, hv⟩ => ⟨S, by omega, hv⟩

/-- The chain of the identity with the trivial monomial. -/
theorem inv_prod_root_mem_fil :
    (fun κ : α → Bool => (∏ x, root (κ x))⁻¹) ∈ Fil (1 : Perm α) (Fintype.card α) := by
  refine Submodule.subset_span ⟨[], ?_, ?_⟩
  · rw [numCycles_eq_natCard, Perm.card_cycles_one, Nat.card_eq_fintype_card]
    simp
  · funext κ
    rw [Set.indicator_of_mem (show κ ∈ {κ | Invariant (1 : Perm α) κ} from fun x => rfl),
      cycleRoot_one]
    simp [mon]

/-- A chain is supported on the invariant colourings. -/
theorem eq_zero_of_mem_fil {e : Perm α} {N : ℤ} {v : (α → Bool) → ℂ} (hv : v ∈ Fil e N)
    {κ : α → Bool} (hκ : ¬ Invariant e κ) : v κ = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, -, rfl⟩ := hx
    exact Set.indicator_of_notMem (by exact hκ) _
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- Multiplication by a monomial lowers the degree by twice its length. -/
theorem mon_mul_mem_fil {e : Perm α} {N : ℤ} {v : (α → Bool) → ℂ} (hv : v ∈ Fil e N)
    (T : List α) : (fun κ => mon T κ * v κ) ∈ Fil e (N - 2 * T.length) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, hS, rfl⟩ := hx
    refine Submodule.subset_span ⟨T ++ S, ?_, ?_⟩
    · rw [List.length_append]; push_cast; omega
    · funext κ
      by_cases hκ : Invariant e κ
      · rw [Set.indicator_of_mem (by exact hκ), Set.indicator_of_mem (by exact hκ), mon_append,
          mul_div_assoc]
      · rw [Set.indicator_of_notMem (by exact hκ), Set.indicator_of_notMem (by exact hκ), mul_zero]
  | zero =>
    convert Submodule.zero_mem _ using 1
    funext κ
    exact mul_zero _
  | add x y _ _ hx hy =>
    convert (Fil e _).add_mem hx hy using 1
    funext κ
    exact mul_add _ _ _
  | smul c x _ hx =>
    convert (Fil e _).smul_mem c hx using 1
    funext κ
    exact mul_left_comm _ _ _

/-- The factor of a saddle between two points in colour coordinates. -/
noncomputable def flip (a b : α) (κ : α → Bool) : ℂ :=
  if κ a = κ b then root (κ a) else 0

/-- **A saddle lowers the degree by one**, whether it merges two cycles or splits one. -/
theorem flip_mem_fil {e : Perm α} {N : ℤ} {v : (α → Bool) → ℂ} (hv : v ∈ Fil e N) {a b : α}
    (hab : a ≠ b) : (fun κ => flip a b κ * v κ) ∈ Fil (e * swap a b) (N - 1) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, hS, rfl⟩ := hx
    rw [numCycles_eq_natCard] at hS
    by_cases hsc : e.SameCycle a b
    · have hcard := Perm.card_cycles_mul_swap_of_sameCycle e hsc hab
      have hdiff : ¬ (e * swap a b).SameCycle a b := by
        intro hh
        have h1 := Perm.card_cycles_mul_swap_of_sameCycle (e * swap a b) hh hab
        rw [mul_assoc, swap_mul_self, mul_one] at h1
        omega
      have mem : ∀ p : α, ({κ | Invariant (e * swap a b) κ}.indicator fun κ =>
          mon (p :: S) κ / cycleRoot (e * swap a b) κ) ∈ Fil (e * swap a b) (N - 1) := by
        intro p
        refine Submodule.subset_span ⟨p :: S, ?_, rfl⟩
        rw [numCycles_eq_natCard, hcard, List.length_cons]
        push_cast
        omega
      have key : (fun κ => flip a b κ *
          ({κ | Invariant e κ}.indicator fun κ => mon S κ / cycleRoot e κ) κ) =
          ({κ | Invariant (e * swap a b) κ}.indicator fun κ =>
              mon (a :: S) κ / cycleRoot (e * swap a b) κ) +
            {κ | Invariant (e * swap a b) κ}.indicator fun κ =>
              mon (b :: S) κ / cycleRoot (e * swap a b) κ := by
        funext κ
        rw [Pi.add_apply]
        by_cases hk : κ a = κ b
        · have hiff := invariant_mul_swap (e := e) hk
          by_cases hi : Invariant e κ
          · rw [Set.indicator_of_mem (by exact hi), Set.indicator_of_mem (by exact hiff.2 hi),
              Set.indicator_of_mem (by exact hiff.2 hi)]
            have h1 := cycleRoot_eq_mul_of_not_sameCycle (e * swap a b) hdiff (hiff.2 hi) hk
            rw [mul_assoc e, swap_mul_self, mul_one] at h1
            have h2 := root_mul_root (κ a)
            have h3 := cycleRoot_ne_zero e κ
            have h4 := root_ne_zero (κ a)
            rw [h1, flip, if_pos hk]
            simp only [mon, List.map_cons, List.prod_cons, ← hk]
            field_simp
            linear_combination ((S.map fun x => (sg (κ x) : ℂ)).prod) * h2
          · rw [Set.indicator_of_notMem (by exact hi),
              Set.indicator_of_notMem (by exact mt hiff.1 hi),
              Set.indicator_of_notMem (by exact mt hiff.1 hi)]
            simp
        · rw [flip, if_neg hk, zero_mul]
          by_cases hi : Invariant (e * swap a b) κ
          · rw [Set.indicator_of_mem (by exact hi), Set.indicator_of_mem (by exact hi)]
            simp only [mon, List.map_cons, List.prod_cons]
            revert hk
            cases κ a <;> cases κ b <;> simp [sg] <;> ring
          · rw [Set.indicator_of_notMem (by exact hi), Set.indicator_of_notMem (by exact hi)]
            simp
      rw [key]
      exact Submodule.add_mem _ (mem a) (mem b)
    · have hcard := Perm.card_cycles_mul_swap_of_not_sameCycle e hsc
      refine Submodule.subset_span ⟨S, ?_, ?_⟩
      · rw [numCycles_eq_natCard]
        omega
      · funext κ
        by_cases hk : κ a = κ b
        · have hiff := invariant_mul_swap (e := e) hk
          by_cases hi : Invariant e κ
          · rw [Set.indicator_of_mem (by exact hi), Set.indicator_of_mem (by exact hiff.2 hi),
              cycleRoot_eq_mul_of_not_sameCycle e hsc hi hk, flip, if_pos hk]
            have := root_ne_zero (κ a)
            field_simp
          · rw [Set.indicator_of_notMem (by exact hi),
              Set.indicator_of_notMem (by exact mt hiff.1 hi), mul_zero]
        · rw [flip, if_neg hk, zero_mul, Set.indicator_of_notMem]
          intro hi
          apply hk
          have h1 := Perm.card_cycles_mul_swap_of_not_sameCycle e hsc
          exact Invariant.eq_of_sameCycle hi (by
            by_contra hh
            have h2 := Perm.card_cycles_mul_swap_of_not_sameCycle (e * swap a b) hh
            rw [mul_assoc, swap_mul_self, mul_one] at h2
            omega)
  | zero =>
    convert Submodule.zero_mem _ using 1
    funext κ
    exact mul_zero _
  | add x y _ _ hx hy =>
    convert (Fil _ _).add_mem hx hy using 1
    funext κ
    exact mul_add _ _ _
  | smul c x _ hx =>
    convert (Fil _ _).smul_mem c hx using 1
    funext κ
    exact mul_left_comm _ _ _

end ColourCycle

end KhovanovB
