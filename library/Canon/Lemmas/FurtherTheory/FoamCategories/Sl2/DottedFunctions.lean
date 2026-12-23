/-
Functions of dotted cobordisms that respect the local relations.
-/
import Canon.Lemmas.BarNatan.DottedHandle
import Canon.Lemmas.BarNatan.DottedSpan

/-!
# Functions that respect the relations of dotted cobordisms

A function of the dotted cobordisms between two smoothings that respects the local relations is
determined by its values on families of disks with at most one dot each.

* `FurtherTheory.DottedFunction`: the functions with values in an abelian group that respect the
  relations.
* `FurtherTheory.DottedFunction.mem_closure`: the values are sums and differences of those on disks.
-/

open BarNatan

namespace FurtherTheory

variable {k : ℕ} {O O' : Smoothing k} {M : Type*} [AddCommGroup M]

/-- A function of the dotted cobordisms from `O` to `O'` respects the local relations: spheres,
dotted spheres, two dots on a component, and necks. -/
structure DottedFunction (f : DottedCobordism O O' → M) : Prop where
  /-- A sphere is `0`. -/
  sphere : ∀ C : DottedCobordism O O', f (C.addClosed 0 0) = 0
  /-- A sphere with one dot can be removed. -/
  dotted_sphere : ∀ C : DottedCobordism O O', f (C.addClosed 0 1) = f C
  /-- Two dots on a component are `0`. -/
  two_dots : ∀ C : DottedCobordism O O', ((∃ q, 1 < C.dots q) ∨ ∃ c ∈ C.closed, 1 < c.2) → f C = 0
  /-- Necks are cut. -/
  neck : ∀ D : DottedCobordism (O.addLoops 2) O', f ((DottedCobordism.neck O).comp D) =
    f ((DottedCobordism.caps O ![1, 0]).comp D) + f ((DottedCobordism.caps O ![0, 1]).comp D)

namespace DottedFunction

variable {f : DottedCobordism O O' → M} (hf : DottedFunction f)

include hf

/-- A handle is twice a dot. -/
theorem addHandle (C : DottedCobordism O O') (x : Port O O') :
    f (C.addHandle x) = 2 • f (C.addDots x 1) := by
  rw [← DottedCobordism.neckOff_withHoles, ← DottedCobordism.neck_comp, hf.neck,
    DottedCobordism.caps_comp, DottedCobordism.caps_comp, DottedCobordism.capOff_withHoles,
    DottedCobordism.capOff_withHoles, two_smul]
  rfl

/-- A handle on a closed component is twice a dot. -/
theorem addClosed_succ (C : DottedCobordism O O') (g d : ℕ) :
    f (C.addClosed (g + 1) d) = 2 • f (C.addClosed g (d + 1)) := by
  rw [← DottedCobordism.neckOff_withNeck, ← DottedCobordism.neck_comp, hf.neck,
    DottedCobordism.caps_comp, DottedCobordism.caps_comp, DottedCobordism.capOff_withNeck,
    DottedCobordism.capOff_withNeck, two_smul]
  rfl

/-- A closed component is `2` to the power of its genus, if genus and dots add up to `1`, and `0`
otherwise. -/
theorem addClosed (C : DottedCobordism O O') (g d : ℕ) :
    f (C.addClosed g d) = (if g + d = 1 then 2 ^ g else 0) • f C := by
  induction g generalizing d with
  | zero =>
    rcases Nat.lt_trichotomy d 1 with hd | rfl | hd
    · obtain rfl : d = 0 := by omega
      simpa using hf.sphere C
    · simpa using hf.dotted_sphere C
    · rw [if_neg (by omega), zero_smul]
      exact hf.two_dots _ (Or.inr ⟨(0, d), Multiset.mem_cons_self _ _, hd⟩)
  | succ g ih =>
    rw [hf.addClosed_succ, ih (d + 1), smul_smul]
    congr 1
    by_cases h : g + (d + 1) = 1
    · rw [if_pos h, if_pos (by omega), pow_succ, mul_comm]
    · rw [if_neg h, if_neg (by omega), mul_zero]

/-- **The values on disks with at most one dot generate all values.** -/
theorem mem_closure (C : DottedCobordism O O') :
    f C ∈ AddSubgroup.closure {x | ∃ D : DottedCobordism O O', D.IsDisks ∧ f D = x} := by
  suffices H : ∀ (n : ℕ) (C : DottedCobordism O O'),
      2 * C.excess + Multiset.card C.closed = n →
        f C ∈ AddSubgroup.closure {x | ∃ D : DottedCobordism O O', D.IsDisks ∧ f D = x} from
    H _ C rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hn
    by_cases hcl : C.closed = 0
    · by_cases hex : ∃ x, ¬ C.IsDiskAt x
      · obtain ⟨x, hx⟩ := hex
        have hlt : ∀ e : Fin 2 → ℕ, 2 * ((C.cutCircle x).capOff e).excess +
            Multiset.card ((C.cutCircle x).capOff e).closed < n := by
          intro e
          have h1 := C.excess_capOff_cutCircle_lt hx e
          have h2 := C.card_closed_capOff_cutCircle_le x e
          rw [hcl, Multiset.card_zero] at h2 hn
          omega
        rw [← C.neckOff_cutCircle x, ← DottedCobordism.neck_comp, hf.neck,
          DottedCobordism.caps_comp, DottedCobordism.caps_comp]
        exact add_mem (ih _ (hlt _) _ rfl) (ih _ (hlt _) _ rfl)
      · by_cases hd : ∃ y, 1 < C.dots y
        · rw [hf.two_dots C (Or.inl hd)]
          exact zero_mem _
        · push Not at hex hd
          exact AddSubgroup.subset_closure ⟨C, ⟨hcl, fun y => ⟨hex y, hd y⟩⟩, rfl⟩
    · obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hcl
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hc
      have hC : C = (C.withClosed t).addClosed c.1 c.2 :=
        DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) ht
      rw [hC, hf.addClosed]
      refine nsmul_mem (ih _ ?_ _ rfl) _
      rw [C.excess_withClosed t, ← hn, ht, Multiset.card_cons]
      exact Nat.lt_succ_self _

/-- Pairs of values respect the relations. -/
theorem prod {N : Type*} [AddCommGroup N] {g : DottedCobordism O O' → N} (hg : DottedFunction g) :
    DottedFunction fun C => (f C, g C) where
  sphere C := Prod.ext (hf.sphere C) (hg.sphere C)
  dotted_sphere C := Prod.ext (hf.dotted_sphere C) (hg.dotted_sphere C)
  two_dots C h := Prod.ext (hf.two_dots C h) (hg.two_dots C h)
  neck D := Prod.ext (hf.neck D) (hg.neck D)

end DottedFunction

/-- Bar-Natan's category respects the relations. -/
theorem dottedFunction_homMk (R : Type) [CommRing R] :
    DottedFunction (Cob3Dotl.homMk R : DottedCobordism O O' → _) where
  sphere _ := Cob3Dotl.homMk_eq_zero_of_sphere R _ (Multiset.mem_cons_self _ _)
  dotted_sphere := Cob3Dotl.homMk_addClosed_zero_one R
  two_dots C := by
    rintro (⟨q, h⟩ | ⟨c, hc, h⟩)
    · exact Cob3Dotl.homMk_eq_zero_of_two_le_dots R C q h
    · exact Cob3Dotl.homMk_eq_zero_of_two_le_closed R C c hc h
  neck := Cob3Dotl.homMk_neck_comp R

end FurtherTheory
