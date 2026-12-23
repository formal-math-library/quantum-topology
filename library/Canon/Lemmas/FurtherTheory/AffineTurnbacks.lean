/-
Annular diagrams of straight strands and turnbacks, and the algebra of cyclic turnback relations.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Elementary
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Straight diagrams with turnbacks

A diagram from `N` to `N` points is straight with the pairing `σ` if a point fixed by `σ` runs
radially to the point with the same number and any other point turns back to its image under `σ`,
in the same way on both circles. Such diagrams multiply by composing the pairings when the paired
points are disjoint, so turnbacks at distinct pairs of neighbours commute.

The algebra on generators indexed by `ZMod N` with the relations of the cyclic turnbacks maps
uniquely to every algebra with such a periodic family, onto the subalgebra that it generates.

## Main results

* `FurtherTheory.IsStraight.comp`: straight diagrams with disjoint turnbacks compose.
* `FurtherTheory.IsStraight.comp_comm`: they commute, and no circle is erased.
* `FurtherTheory.IsStraight.conj`: turning a straight diagram turns its pairing.
* `FurtherTheory.pairAt_disjoint`: pairs of neighbours two or more apart are disjoint.
* `FurtherTheory.existsUnique_cyclicAlgHom`: the universal map of the presented algebra.
-/

namespace FurtherTheory

open AnnularTL Sum

variable {N : ℕ}

/-- `D` has a through strand at each point that `σ` fixes and a turnback to `σ x` at every other
point `x`, on both circles, and no closed curve. -/
structure IsStraight (D : Diagram N N) (σ : Point N → Point N) : Prop where
  arc_inl : ∀ x, D.arc (inl x) = if σ x = x then inr x else inl (σ x)
  arc_inr : ∀ x, D.arc (inr x) = if σ x = x then inl x else inr (σ x)
  loops : D.loops = 0

namespace IsStraight

variable {D E : Diagram N N} {σ τ : Point N → Point N}

/-- A straight diagram is determined by its pairing. -/
theorem ext (hD : IsStraight D σ) (hE : IsStraight E σ) : D = E := by
  refine Diagram.ext (funext fun x => ?_) (hD.loops.trans hE.loops.symm)
  rcases x with x | x
  · rw [hD.arc_inl, hE.arc_inl]
  · rw [hD.arc_inr, hE.arc_inr]

/-- The reflection of a straight diagram is the diagram itself. -/
theorem adjoint (hD : IsStraight D σ) : D.adjoint = D := by
  refine Diagram.ext (funext fun x => ?_) rfl
  rcases x with x | x
  · show (D.arc (inr x)).swap = _
    rw [hD.arc_inr, hD.arc_inl]
    split_ifs <;> rfl
  · show (D.arc (inl x)).swap = _
    rw [hD.arc_inl, hD.arc_inr]
    split_ifs <;> rfl

/-- The pairing is an involution. -/
theorem involutive (hD : IsStraight D σ) (x : Point N) : σ (σ x) = x := by
  by_cases h : σ x = x
  · rw [h, h]
  · have e : D.arc (inl x) = inl (σ x) := by rw [hD.arc_inl, if_neg h]
    have e' : D.arc (inl (σ x)) = inl x := by rw [← e, D.arc_arc]
    rw [hD.arc_inl] at e'
    split_ifs at e' with h'
    · exact Sum.inl_injective e'

/-- If the turnbacks of the two factors are disjoint, the composite has the turnbacks of both,
and no circle is erased. -/
theorem comp (hE : IsStraight E σ) (hD : IsStraight D τ) (hd : ∀ x, σ x = x ∨ τ x = x) :
    IsStraight (E.comp D) (fun x => if σ x = x then τ x else σ x) ∧ E.circles D = 0 := by
  have hσ : ∀ x, σ x ≠ x → τ (σ x) = σ x := fun x h => by
    refine (hd (σ x)).resolve_left ?_
    rw [hE.involutive]
    exact Ne.symm h
  have hτ : ∀ x, τ x ≠ x → σ (τ x) = τ x := fun x h => by
    refine (hd (τ x)).resolve_right ?_
    rw [hD.involutive]
    exact Ne.symm h
  have hwalk : ∀ u, ∃ k ≤ 2, ∃ b, Gluing.walk E D k (inr (u, true)) = inl b := by
    intro u
    by_cases h : σ u = u
    · exact ⟨1, by omega, inr u, by simp [Gluing.walk, Gluing.step, hE.arc_inl, h]⟩
    · exact ⟨2, le_rfl, inl (σ u),
        by simp [Gluing.walk, Gluing.step, hE.arc_inl, hD.arc_inr, h, hσ u h]⟩
  have hclosed : ∀ i, ¬ Gluing.IsClosedAt E D i := by
    intro i hi
    obtain ⟨k, hk, b, hb⟩ := hwalk (0, i)
    have hN : k ≤ 2 * N := by have := i.pos; omega
    unfold Gluing.IsClosedAt at hi
    rw [← Nat.sub_add_cancel hN, Gluing.walk_add, hb, Gluing.walk_inl] at hi
    exact absurd hi nofun
  refine ⟨⟨fun x => ?_, fun x => ?_, ?_⟩, ?_⟩
  · refine (Gluing.eq_arc_of_walk (k := 2) ?_).symm
    by_cases h₁ : τ x = x <;> by_cases h₂ : σ x = x
    all_goals
      simp [Gluing.start, Gluing.walk, Gluing.step, hD.arc_inl, hD.arc_inr, hE.arc_inl, h₁, h₂]
    · simp [hσ x h₂]
    · exact absurd (hd x) (by simp [h₁, h₂])
  · refine (Gluing.eq_arc_of_walk (k := 2) ?_).symm
    by_cases h₂ : σ x = x <;> by_cases h₁ : τ x = x
    all_goals
      simp [Gluing.start, Gluing.walk, Gluing.step, hD.arc_inr, hE.arc_inl, hE.arc_inr, h₁, h₂]
    · simp [hτ x h₁]
  · show D.loops + E.loops + Gluing.essentialCircles E D = 0
    rw [hD.loops, hE.loops, Gluing.essentialCircles,
      Finset.filter_eq_empty_iff.2 fun i _ hi => hclosed i hi.1]
    rfl
  · show Gluing.contractibleCircles E D = 0
    rw [Gluing.contractibleCircles, Finset.filter_eq_empty_iff.2 fun i _ hi => hclosed i hi.1]
    rfl

/-- Straight diagrams with disjoint turnbacks commute, and neither order erases a circle. -/
theorem comp_comm (hE : IsStraight E σ) (hD : IsStraight D τ) (hd : ∀ x, σ x = x ∨ τ x = x) :
    E.comp D = D.comp E ∧ E.circles D = 0 ∧ D.circles E = 0 := by
  obtain ⟨h₁, c₁⟩ := hE.comp hD hd
  obtain ⟨h₂, c₂⟩ := hD.comp hE fun x => (hd x).symm
  have e : (fun x => if σ x = x then τ x else σ x) = fun x => if τ x = x then σ x else τ x := by
    funext x
    rcases hd x with h | h
    · by_cases h' : τ x = x <;> simp [h, h']
    · by_cases h' : σ x = x <;> simp [h, h']
  exact ⟨h₁.ext (e ▸ h₂), c₁, c₂⟩

/-- A straight diagram between a rotation and its inverse is straight with the turned pairing. -/
theorem conj (hD : IsStraight D σ) (c : ℤ) :
    IsStraight ((Diagram.rotation N c).comp (D.comp (Diagram.rotation N (-c))))
      (fun x => (σ (x.shift (-c))).shift c) := by
  have hR : (Diagram.rotation N (-c)).adjoint = Diagram.rotation N c := by
    refine Diagram.ext (funext fun x => ?_) rfl
    rcases x with x | x <;>
      simp [Diagram.adjoint, Diagram.rotation, Diagram.shiftInner, Diagram.id, Boundary.shiftInner]
  have h : (Diagram.rotation N c).comp (D.comp (Diagram.rotation N (-c))) =
      ((D.shiftInner (-c)).adjoint.shiftInner (-c)).adjoint := by
    rw [(Diagram.comp_rotation D (-c)).1,
      ← (Diagram.comp_rotation ((D.shiftInner (-c)).adjoint) (-c)).1, Diagram.adjoint_comp,
      Diagram.adjoint_adjoint, hR]
  have hfix : ∀ x : Point N, (σ (x.shift (-c))).shift c = x ↔ σ (x.shift (-c)) = x.shift (-c) := by
    intro x
    constructor <;> intro e
    · have := congrArg (Point.shift (-c)) e
      rwa [Point.shift_shift, add_neg_cancel, Point.shift_zero] at this
    · rw [e, Point.shift_shift, neg_add_cancel, Point.shift_zero]
  rw [h]
  refine ⟨fun x => ?_, fun x => ?_, hD.loops⟩
  · by_cases e : σ (x.shift (-c)) = x.shift (-c)
    · simp [Diagram.adjoint, Diagram.shiftInner, Boundary.shiftInner, hD.arc_inl, e,
        Point.shift_shift, Point.shift_zero]
    · simp [Diagram.adjoint, Diagram.shiftInner, Boundary.shiftInner, hD.arc_inl, e, hfix x]
  · by_cases e : σ (x.shift (-c)) = x.shift (-c)
    · simp [Diagram.adjoint, Diagram.shiftInner, Boundary.shiftInner, hD.arc_inr, e,
        Point.shift_shift, Point.shift_zero]
    · simp [Diagram.adjoint, Diagram.shiftInner, Boundary.shiftInner, hD.arc_inr, e, hfix x]

end IsStraight

/-- The pairing of the two neighbours numbered `i` and `i + 1` and of their lifts: the first moves
one point forward, the second one back, all others stay. -/
def pairAt (N : ℕ) (i : ℤ) (x : Point N) : Point N :=
  if (N : ℤ) ∣ x.pos - i then x.shift 1
  else if (N : ℤ) ∣ x.pos - i - 1 then x.shift (-1) else x

/-- The pairing only depends on `i` modulo `N`. -/
theorem pairAt_add_period (i m : ℤ) : pairAt N (i + m * N) = pairAt N i := by
  funext x
  have h₁ : (N : ℤ) ∣ x.pos - (i + m * N) ↔ (N : ℤ) ∣ x.pos - i := by
    rw [show x.pos - (i + m * N) = (x.pos - i) + (-m) * N by ring]
    exact dvd_add_left (Dvd.intro_left _ rfl)
  have h₂ : (N : ℤ) ∣ x.pos - (i + m * N) - 1 ↔ (N : ℤ) ∣ x.pos - i - 1 := by
    rw [show x.pos - (i + m * N) - 1 = (x.pos - i - 1) + (-m) * N by ring]
    exact dvd_add_left (Dvd.intro_left _ rfl)
  simp only [pairAt, h₁, h₂]

/-- Turning the pairing at `i` by `c` gives the pairing at `i + c`. -/
theorem pairAt_conj (i c : ℤ) (x : Point N) :
    (pairAt N i (x.shift (-c))).shift c = pairAt N (i + c) x := by
  simp only [pairAt, Point.pos_shift, show x.pos + -c - i = x.pos - (i + c) by ring]
  split_ifs
  all_goals simp [Point.shift_shift, Point.shift_zero, add_comm]

/-- Pairs of neighbours whose first points are at least two apart in both directions around the
circle have no point in common. -/
theorem pairAt_disjoint {i j : ℤ} (h₀ : ¬ (N : ℤ) ∣ j - i) (h₁ : ¬ (N : ℤ) ∣ j - i - 1)
    (h₂ : ¬ (N : ℤ) ∣ j - i + 1) (x : Point N) : pairAt N i x = x ∨ pairAt N j x = x := by
  by_cases hi : (N : ℤ) ∣ x.pos - i ∨ (N : ℤ) ∣ x.pos - i - 1
  · refine Or.inr ?_
    have key : ∀ {a b : ℤ}, (N : ℤ) ∣ a → (N : ℤ) ∣ b → (N : ℤ) ∣ a - b :=
      fun ha hb => dvd_sub ha hb
    have hj₀ : ¬ (N : ℤ) ∣ x.pos - j := fun hj => by
      rcases hi with h | h
      · exact h₀ (by have := key h hj; rwa [show x.pos - i - (x.pos - j) = j - i by ring] at this)
      · exact h₁ (by
          have := key h hj; rwa [show x.pos - i - 1 - (x.pos - j) = j - i - 1 by ring] at this)
    have hj₁ : ¬ (N : ℤ) ∣ x.pos - j - 1 := fun hj => by
      rcases hi with h | h
      · exact h₂ (by
          have := key h hj; rwa [show x.pos - i - (x.pos - j - 1) = j - i + 1 by ring] at this)
      · exact h₀ (by
          have := key h hj; rwa [show x.pos - i - 1 - (x.pos - j - 1) = j - i by ring] at this)
    simp [pairAt, hj₀, hj₁]
  · push Not at hi
    simp [pairAt, hi.1, hi.2]

/-- A pairing of the first two points of every period that fixes all others is the pairing at
`0`. -/
theorem pairAt_zero {n : ℕ} (x : Point (n + 2)) :
    pairAt (n + 2) 0 x =
      if 2 ≤ x.2.val then x else (x.1, ⟨1 - x.2.val, by omega⟩) := by
  obtain ⟨q, r, hr⟩ := x
  have hd : ∀ a : ℤ, ((n + 2 : ℕ) : ℤ) ∣ q * (n + 2 : ℕ) + a ↔ ((n + 2 : ℕ) : ℤ) ∣ a := fun a =>
    dvd_add_right (Dvd.intro_left _ rfl)
  simp only [pairAt, Point.pos, sub_zero, hd, add_sub_assoc]
  rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with rfl | rfl | h
  · rw [if_pos (by simp), if_neg (by omega)]
    refine Point.pos_injective ?_
    rw [Point.pos_shift]
    simp [Point.pos]
  · rw [if_neg, if_pos (by simp), if_neg (by omega)]
    · refine Point.pos_injective ?_
      rw [Point.pos_shift]
      simp [Point.pos]
    · exact fun h => absurd (Int.le_of_dvd (by norm_num) h) (by omega)
  · rw [if_neg, if_neg, if_pos h]
    · exact fun e => absurd (Int.le_of_dvd (by omega) e) (by omega)
    · exact fun e => absurd (Int.le_of_dvd (by omega) e) (by omega)

/-! ### The presented algebra -/

/-- The relations of `N` cyclic turnbacks: a square is `δ` times the generator, a generator
absorbs either neighbour between two of its copies, and others commute. -/
inductive CyclicRel (δ : ℂ) (N : ℕ) :
    FreeAlgebra ℂ (ZMod N) → FreeAlgebra ℂ (ZMod N) → Prop
  | sq (i : ZMod N) :
      CyclicRel δ N (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ i) (δ • FreeAlgebra.ι ℂ i)
  | absorb (i j : ZMod N) (h : j = i + 1 ∨ i = j + 1) :
      CyclicRel δ N (FreeAlgebra.ι ℂ i * (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i))
        (FreeAlgebra.ι ℂ i)
  | comm (i j : ZMod N) (h₀ : i ≠ j) (h₁ : j ≠ i + 1) (h₂ : i ≠ j + 1) :
      CyclicRel δ N (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j)
        (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i)

/-- A periodic family in an algebra that satisfies the relations receives exactly one algebra map
from the presented algebra taking the generators to it; its range is the subalgebra that the
family generates. -/
theorem existsUnique_cyclicAlgHom {A : Type*} [Ring A] [Algebra ℂ A] (δ : ℂ) (N : ℕ) [NeZero N]
    (F : ℤ → A) (hper : ∀ i m, F (i + m * N) = F i) (hsq : ∀ i, F i * F i = δ • F i)
    (habs : ∀ i, F i * (F (i + 1) * F i) = F i ∧ F (i + 1) * (F i * F (i + 1)) = F (i + 1))
    (hcomm : ∀ i j : ℤ, ¬ (N : ℤ) ∣ j - i → ¬ (N : ℤ) ∣ j - i - 1 → ¬ (N : ℤ) ∣ j - i + 1 →
      F i * F j = F j * F i) :
    ∃! φ : RingQuot (CyclicRel δ N) →ₐ[ℂ] A,
      (∀ i : ℤ, φ (RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ (i : ZMod N))) = F i) ∧
        φ.range = Algebra.adjoin ℂ (Set.range F) := by
  have hmod : ∀ a b : ℤ, (a : ZMod N) = b ↔ (N : ℤ) ∣ b - a := fun a b =>
    ZMod.intCast_eq_intCast_iff_dvd_sub a b N
  have hwell : ∀ a b : ℤ, (a : ZMod N) = b → F a = F b := by
    intro a b h
    obtain ⟨m, hm⟩ := (hmod a b).1 h
    rw [show b = a + m * N by linarith, hper]
  let g : ZMod N → A := fun k => F (k.val : ℤ)
  have hg : ∀ a : ℤ, g (a : ZMod N) = F a := fun a => hwell _ _ (by simp)
  have hcast : ∀ k : ZMod N, ∃ a : ℤ, (a : ZMod N) = k := fun k => ⟨k.val, by simp⟩
  have hrel : ∀ ⦃x y⦄, CyclicRel δ N x y → FreeAlgebra.lift ℂ g x = FreeAlgebra.lift ℂ g y := by
    intro x y h
    cases h with
    | sq i =>
      obtain ⟨a, rfl⟩ := hcast i
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, hg, hsq]
    | absorb i j h =>
      obtain ⟨a, rfl⟩ := hcast i
      obtain ⟨b, rfl⟩ := hcast j
      simp only [map_mul, FreeAlgebra.lift_ι_apply, hg]
      rcases h with h | h
      · rw [hwell b (a + 1) (by push_cast; exact h)]
        exact (habs a).1
      · rw [hwell a (b + 1) (by push_cast; exact h)]
        exact (habs b).2
    | comm i j h₀ h₁ h₂ =>
      obtain ⟨a, rfl⟩ := hcast i
      obtain ⟨b, rfl⟩ := hcast j
      simp only [map_mul, FreeAlgebra.lift_ι_apply, hg]
      refine hcomm a b (fun e => h₀ ((hmod a b).2 e)) (fun e => h₁ ?_) fun e => h₂ ?_
      · have := (hmod (a + 1) b).2 (by rwa [← sub_sub])
        push_cast at this
        exact this.symm
      · have := (hmod (b + 1) a).2 (by rwa [← dvd_neg, show -(a - (b + 1)) = b - a + 1 by ring])
        push_cast at this
        exact this.symm
  refine ⟨RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ g, hrel⟩, ⟨fun i => ?_, ?_⟩, fun ψ hψ => ?_⟩
  · rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, hg]
  · refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (CyclicRel δ N) x
      simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingQuot.liftAlgHom_mkAlgHom_apply]
      induction x using FreeAlgebra.induction with
      | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
      | grade1 k =>
        rw [FreeAlgebra.lift_ι_apply]
        exact Algebra.subset_adjoin ⟨_, rfl⟩
      | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
    · rintro _ ⟨i, rfl⟩
      refine ⟨RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ (i : ZMod N)), ?_⟩
      simp [RingQuot.liftAlgHom_mkAlgHom_apply, hg]
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun k => ?_))
    obtain ⟨a, rfl⟩ := hcast k
    simp [RingQuot.liftAlgHom_mkAlgHom_apply, hg, hψ.1 a]

end FurtherTheory
