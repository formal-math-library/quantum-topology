/-
Cubes of circles given by the cycles of permutations, with coefficients modulo two.
-/
import Canon.Lemmas.Khovanov.CubeFace
import Canon.Lemmas.Perm.CycleCount
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Cubes of circles given by permutations

When the arcs of a link diagram are directed alternately, its circles in every state are the
cycles of a permutation of the arcs: the arcs of the diagram with every crossing smoothed by `0`
follow one another by a permutation `flow`, and changing the smoothing at a crossing exchanges
the successors of the two arcs that enter it.  Every edge of such a cube merges two circles or
splits one, so Khovanov's incidence numbers square to zero; this file reads them modulo two.

## Main definitions and results

* `KhovanovB.PermCube`: the permutation and the two arcs that enter each crossing.
* `KhovanovB.PermCube.step`, `KhovanovB.PermCube.circ`: the permutation of a state and the
  circle of an arc.
* `KhovanovB.PermCube.mergeOrSplit`: every edge merges or splits.
* `KhovanovB.PermCube.mat`, `KhovanovB.PermCube.mat_mul_self`: the differential modulo two.
-/

namespace KhovanovB

open Function Equiv CubeCommutes ReidemeisterII

/-- A cube of circles on `n` crossings given by a permutation: the arcs `Pt`, the successor
`flow` of every arc when all crossings are smoothed by `0`, and at every crossing the two arcs
that enter it, all different. -/
structure PermCube (n : ℕ) where
  /-- The arcs. -/
  Pt : Type
  [fintypePt : Fintype Pt]
  [decidableEqPt : DecidableEq Pt]
  /-- The successor of an arc when every crossing is smoothed by `0`. -/
  flow : Perm Pt
  /-- The two arcs that enter each crossing. -/
  mark : Fin n × Bool → Pt
  mark_injective : Injective mark

namespace PermCube

variable {n : ℕ} (C : PermCube n)

/-- The arcs form a finite type. -/
instance : Fintype C.Pt := C.fintypePt

/-- Equality of arcs is decidable. -/
instance : DecidableEq C.Pt := C.decidableEqPt

/-- The first arc that enters a crossing. -/
abbrev fst (c : Fin n) : C.Pt := C.mark (c, false)

/-- The second arc that enters a crossing. -/
abbrev snd (c : Fin n) : C.Pt := C.mark (c, true)

/-- The exchange of the two arcs at the crossings smoothed by `1`, on the names of the arcs that
enter crossings. -/
def turnMark (s : Fin n → Bool) : Perm (Fin n × Bool) :=
  Involutive.toPerm (fun x => (x.1, x.2 ^^ s x.1)) fun x => by
    rcases x with ⟨c, b⟩
    simp

/-- The exchange of the two arcs at every crossing smoothed by `1`. -/
def exchange (s : Fin n → Bool) : Perm C.Pt :=
  (turnMark s).viaFintypeEmbedding ⟨C.mark, C.mark_injective⟩

/-- The successor of an arc in the state `s`. -/
def step (s : Fin n → Bool) : Perm C.Pt := C.flow * C.exchange s

theorem exchange_mark (s : Fin n → Bool) (c : Fin n) (b : Bool) :
    C.exchange s (C.mark (c, b)) = C.mark (c, b ^^ s c) :=
  Perm.viaFintypeEmbedding_apply_image (turnMark s) ⟨C.mark, C.mark_injective⟩ (c, b)

theorem exchange_of_forall_ne (s : Fin n → Bool) {x : C.Pt} (hx : ∀ m, C.mark m ≠ x) :
    C.exchange s x = x :=
  Perm.viaFintypeEmbedding_apply_notMem_range (turnMark s) ⟨C.mark, C.mark_injective⟩
    fun ⟨m, hm⟩ => hx m hm

theorem step_mark (s : Fin n → Bool) (c : Fin n) (b : Bool) :
    C.step s (C.mark (c, b)) = C.flow (C.mark (c, b ^^ s c)) :=
  congrArg C.flow (C.exchange_mark s c b)

theorem step_of_forall_ne (s : Fin n → Bool) {x : C.Pt} (hx : ∀ m, C.mark m ≠ x) :
    C.step s x = C.flow x :=
  congrArg C.flow (C.exchange_of_forall_ne s hx)

theorem step_zero : C.step (fun _ => false) = C.flow := by
  refine Equiv.ext fun x => ?_
  by_cases hx : ∃ m, C.mark m = x
  · obtain ⟨⟨c, b⟩, rfl⟩ := hx
    rw [step_mark, Bool.xor_false]
  · exact C.step_of_forall_ne _ fun m hm => hx ⟨m, hm⟩

/-- Changing the smoothing at one crossing multiplies the permutation by a transposition. -/
theorem step_update (s : Fin n → Bool) (c : Fin n) :
    C.step (update s c (!s c)) = C.step s * swap (C.fst c) (C.snd c) := by
  refine Equiv.ext fun x => ?_
  rw [Perm.mul_apply]
  by_cases hx : ∃ m, C.mark m = x
  · obtain ⟨⟨c', b⟩, rfl⟩ := hx
    rw [step_mark]
    by_cases hc : c' = c
    · subst hc
      have hs : swap (C.fst c') (C.snd c') (C.mark (c', b)) = C.mark (c', !b) := by
        cases b <;> simp [fst, snd]
      rw [hs, step_mark, update_self]
      cases b <;> cases s c' <;> rfl
    · have hne : ∀ b', C.mark (c', b) ≠ C.mark (c, b') := fun b' h =>
        hc (congrArg Prod.fst (C.mark_injective h))
      rw [swap_apply_of_ne_of_ne (hne false) (hne true), step_mark, update_of_ne hc]
  · have hne : ∀ m, C.mark m ≠ x := fun m hm => hx ⟨m, hm⟩
    rw [swap_apply_of_ne_of_ne (hne _).symm (hne _).symm, step_of_forall_ne _ _ hne,
      step_of_forall_ne _ _ hne]

theorem step_update_true {s : Fin n → Bool} {c : Fin n} (hc : s c = false) :
    C.step (update s c true) = C.step s * swap (C.fst c) (C.snd c) := by
  rw [← C.step_update s c, hc, Bool.not_false]

/-- The circles of a state: the cycles of its permutation. -/
abbrev Circle (s : Fin n → Bool) : Type := Quotient (Perm.SameCycle.setoid (C.step s))

/-- The circle through an arc. -/
def circ (s : Fin n → Bool) (x : C.Pt) : C.Circle s := Quotient.mk _ x

theorem circ_surjective (s : Fin n → Bool) : Surjective (C.circ s) := Quotient.mk_surjective

theorem circ_eq_iff {s : Fin n → Bool} {x y : C.Pt} :
    C.circ s x = C.circ s y ↔ (C.step s).SameCycle x y :=
  Quotient.eq

/-- Multiplying a permutation by the transposition of two points of different cycles joins the
two cycles and keeps all others. -/
theorem refines_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α] (f : Perm α) {a b : α}
    (h : ¬ f.SameCycle a b) :
    Refines (fun x => Quotient.mk (Perm.SameCycle.setoid f) x)
      (fun x => Quotient.mk (Perm.SameCycle.setoid (f * swap a b)) x) a b := by
  set g := f * swap a b with hg'
  have hswap : g = swap (f a) (f b) * f := mul_swap_eq_swap_mul f a b
  have hfa : f.SameCycle a (f a) := ⟨1, by simp⟩
  have hfb : f.SameCycle b (f b) := ⟨1, by simp⟩
  have hg := Perm.sameCycle_swap_mul_of_not_sameCycle f
    fun hh => h (hfa.trans (hh.trans hfb.symm))
  have hle := Perm.sameCycle_setoid_le_swap_mul f hg
  rw [← hswap] at hg hle
  have hab : g.SameCycle a b := (hle hfa).trans (hg.trans (hle hfb).symm)
  refine ⟨fun hh => h (Quotient.exact hh), Quotient.sound hab, fun u v => ⟨fun huv => ?_, ?_⟩⟩
  · have huv' : (swap (f a) (f b) * f).SameCycle u v := hswap ▸ Quotient.exact huv
    rcases Perm.merge_of_sameCycle_swap_mul f _ _ _ le_rfl huv' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Quotient.sound h1)
    · exact Or.inr ⟨Or.inl (Quotient.sound (h1.trans hfa.symm)),
        Or.inr (Quotient.sound (h2.trans hfb.symm))⟩
    · exact Or.inr ⟨Or.inr (Quotient.sound (h1.trans hfb.symm)),
        Or.inl (Quotient.sound (h2.trans hfa.symm))⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Quotient.sound (hle (Quotient.exact h1))
    · have key : ∀ w, (Quotient.mk (Perm.SameCycle.setoid f) w = Quotient.mk _ a ∨
          Quotient.mk (Perm.SameCycle.setoid f) w = Quotient.mk _ b) → g.SameCycle w a := by
        rintro w (h3 | h3)
        · exact hle (Quotient.exact h3)
        · exact (hle (Quotient.exact h3)).trans hab.symm
      exact Quotient.sound ((key u h1).trans (key v h2).symm)

/-- **Every edge merges two circles or splits one.** -/
theorem mergeOrSplit {s : Fin n → Bool} {c : Fin n} (hc : s c = false) :
    MergeOrSplit (C.circ s) (C.circ (update s c true)) (C.fst c) (C.snd c) := by
  classical
  by_cases h : (C.step s).SameCycle (C.fst c) (C.snd c)
  · right
    have hne : C.fst c ≠ C.snd c := fun e =>
      Bool.false_ne_true (congrArg Prod.snd (C.mark_injective e))
    have h' : ¬ (C.step (update s c true)).SameCycle (C.fst c) (C.snd c) := by
      rw [C.step_update_true hc, mul_swap_eq_swap_mul]
      intro hh
      have key := Perm.not_sameCycle_swap_mul_of_sameCycle (C.step s)
        (Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_right.2 h))
        ((C.step s).injective.ne hne)
      apply key
      have e1 : (swap (C.step s (C.fst c)) (C.step s (C.snd c)) * C.step s) (C.fst c) =
          C.step s (C.snd c) := by simp
      have e2 : (swap (C.step s (C.fst c)) (C.step s (C.snd c)) * C.step s) (C.snd c) =
          C.step s (C.fst c) := by simp
      have h3 := Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_right.2 hh)
      rw [e1, e2] at h3
      exact h3.symm
    have hstep : C.step s = C.step (update s c true) * swap (C.fst c) (C.snd c) := by
      rw [C.step_update_true hc, mul_assoc, swap_mul_self, mul_one]
    have key := refines_of_not_sameCycle (C.step (update s c true)) h'
    rw [← hstep] at key
    exact key
  · left
    have key := refines_of_not_sameCycle (C.step s) h
    rw [← C.step_update_true hc] at key
    exact key

/-- Equality of circles is decidable. -/
noncomputable instance (s : Fin n → Bool) : DecidableEq (C.Circle s) := Classical.decEq _

/-- The circles of a state form a finite type. -/
noncomputable instance (s : Fin n → Bool) : Fintype (C.Circle s) :=
  Fintype.ofSurjective _ (C.circ_surjective s)

/-- The generators: a state and labels of its circles. -/
abbrev Gen : Type := ReidemeisterII.Gen C.Circle

/-- The differential modulo two. -/
noncomputable def mat : Matrix C.Gen C.Gen (ZMod 2) :=
  Matrix.of fun x y => (cubeIncidence C.circ C.fst C.snd mulCoeff comulCoeff x y : ZMod 2)

theorem mat_mul_self : C.mat * C.mat = 0 := by
  ext x z
  have h := cubeIncidence_comp_self_aux C.circ C.fst C.snd C.circ_surjective
    (fun s s' c hc hs' => hs' ▸ C.mergeOrSplit hc) x z
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h1 := congrArg (Int.cast : ℤ → ZMod 2) h
  rw [Int.cast_sum, Int.cast_zero] at h1
  simpa [mat] using h1

theorem edgeSign_cast (s : Fin n → Bool) (c : Fin n) :
    ((CubeCommutes.edgeSign s c : ℤ) : ZMod 2) = 1 := by
  have h : ∀ a : ℤ, a = 1 ∨ a = -1 → (a : ZMod 2) = 1 := by
    rintro a (rfl | rfl) <;> decide
  apply h
  unfold CubeCommutes.edgeSign
  exact neg_one_pow_eq_or ℤ _

/-- The product of the labels modulo two. -/
def mul₂ (a b c : Bool) : ZMod 2 := (mulCoeff a b c : ℤ)

/-- The coproduct of the labels modulo two. -/
def comul₂ (a b c : Bool) : ZMod 2 := (comulCoeff a b c : ℤ)

theorem mul₂_comm : ∀ a b c, mul₂ a b c = mul₂ b a c := by decide

theorem comul₂_comm : ∀ a b c, comul₂ a b c = comul₂ a c b := by decide

theorem isUnital : IsUnital mul₂ comul₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The entries of the differential form an incidence function all of whose signs are `1`. -/
theorem isCubeIncidence :
    IsCubeIncidence C.circ C.fst C.snd mul₂ comul₂ (fun _ _ => 1)
      (fun x y => C.mat x y) := by
  have h := CubeFace.isCubeIncidence_cubeIncidence C.circ C.fst C.snd mulCoeff comulCoeff
  refine ⟨fun x y hxy => h.support x y fun h0 => hxy ?_, fun x y c hc hy hag => ?_,
    fun x y c hc hy hag hpq => ?_, fun x y c hc hy hag hpq => ?_⟩
  · simp [mat, h0]
  · simp [mat, h.of_not_agree x y c hc hy hag]
  · simp [mat, h.split x y c hc hy hag hpq, edgeSign_cast, comul₂]
  · simp [mat, h.merge x y c hc hy hag hpq, edgeSign_cast, mul₂]

end PermCube

end KhovanovB
