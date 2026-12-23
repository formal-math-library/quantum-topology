/-
The operation of a Kirby diagram on layered states.
-/
import Canon.Kirby.TangleCategory
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Program

/-!
# The operation of a Kirby diagram on layered states

A crossing of bundles is a composite of crossings, and a dotted unknot around `n` strands is the
band of `n` chords with an integral element, inserted on their left and closed onto them by `n`
nested maxima.

## Main definitions

* `HandleCalculus.FreeBP.bundleProg`, `nestedCapProg`, `nestedCupProg`: crossings of bundles and
  nested maxima and minima.
* `HandleCalculus.FreeBP.diagProg`: the program of a diagram.
* `HandleCalculus.FreeBP.LayeredOps.op`: its operation.
* `HandleCalculus.FreeBP.LayeredOps.Sem`: diagrams with equal operations at every offset.
-/

open Kirby

namespace HandleCalculus.FreeBP

/-- A strand passes to the right of `n` strands, over them if the flag is true. -/
def passProg (o : Bool) : ℕ → Prog
  | 0 => []
  | n + 1 => passProg o n ++ [(n, .gen (.cross o))]

/-- A bundle of `a` strands passes to the right of `b` strands, over them if the flag is true. -/
def bundleProg (o : Bool) : ℕ → ℕ → Prog
  | 0, _ => []
  | a + 1, b => (passProg o b).shift a ++ bundleProg o a b

/-- Nested maxima of `n + n` ends, the innermost first. -/
def nestedCapProg : ℕ → Prog
  | 0 => []
  | n + 1 => (n, .gen .cap) :: nestedCapProg n

/-- Nested minima of `n + n` ends, the outermost first. -/
def nestedCupProg : ℕ → Prog
  | 0 => []
  | n + 1 => nestedCupProg n ++ [(n, .gen .cup)]

/-- The program of a diagram. -/
def diagProg : {a b : ℕ} → KirbyDiagram a b → Prog
  | _, _, .id _ => []
  | _, _, .comp f g => diagProg f ++ diagProg g
  | _, _, @KirbyDiagram.tensor _ b _ _ f g => diagProg f ++ (diagProg g).shift b
  | _, _, .crossing a b => bundleProg true a b
  | _, _, .crossingInv a b => bundleProg false b a
  | _, _, .cup => [(0, .gen .cup)]
  | _, _, .cap => [(0, .gen .cap)]
  | _, _, .ring n => (0, .band n) :: (nestedCapProg n).shift n

theorem fits_passProg (o : Bool) : ∀ n : ℕ, Prog.Fits (n + 1) (passProg o n) (n + 1)
  | 0 => .nil _
  | n + 1 => by
    have h := (fits_passProg o n).shift 0 1
    rw [Prog.shift_zero, Nat.zero_add] at h
    exact h.append (Prog.Fits.single (Nat.le_refl _))

theorem fits_bundleProg (o : Bool) : ∀ a b : ℕ, Prog.Fits (a + b) (bundleProg o a b) (b + a)
  | 0, b => by
    rw [Nat.zero_add]
    exact .nil b
  | a + 1, b => by
    have h₁ := (fits_passProg o b).shift a 0
    rw [Nat.add_zero] at h₁
    have h₂ := (fits_bundleProg o a b).shift 0 1
    rw [Prog.shift_zero, Nat.zero_add, Nat.zero_add] at h₂
    rw [show a + 1 + b = a + (b + 1) by omega, show b + (a + 1) = b + a + 1 by omega]
    refine h₁.append ?_
    rwa [show a + (b + 1) = a + b + 1 by omega]

theorem fits_nestedCapProg : ∀ n : ℕ, Prog.Fits (n + n) (nestedCapProg n) 0
  | 0 => .nil _
  | n + 1 => by
    refine .cons (by simp only [Piece.arity, Gen.arity]; omega) ?_
    rw [show n + 1 + (n + 1) + (Piece.gen Gen.cap).coarity - (Piece.gen Gen.cap).arity = n + n by
      simp only [Piece.arity, Piece.coarity, Gen.arity, Gen.coarity]; omega]
    exact fits_nestedCapProg n

theorem fits_nestedCupProg : ∀ n : ℕ, Prog.Fits 0 (nestedCupProg n) (n + n)
  | 0 => .nil _
  | n + 1 => by
    refine (fits_nestedCupProg n).append ?_
    rw [show n + 1 + (n + 1) = n + n + (Piece.gen Gen.cup).coarity - (Piece.gen Gen.cup).arity by
      simp only [Piece.arity, Piece.coarity, Gen.arity, Gen.coarity]; omega]
    exact Prog.Fits.single (by simp only [Piece.arity, Gen.arity]; omega)

theorem fits_diagProg : ∀ {a b : ℕ} (f : KirbyDiagram a b), Prog.Fits a (diagProg f) b := by
  intro a b f
  induction f with
  | id a => exact .nil a
  | comp f g ihf ihg => exact ihf.append ihg
  | @tensor a b c d f g ihf ihg =>
    have h₁ := ihf.shift 0 c
    rw [Prog.shift_zero, Nat.zero_add, Nat.zero_add] at h₁
    have h₂ := ihg.shift b 0
    simp only [Nat.add_zero] at h₂
    exact h₁.append h₂
  | crossing a b => exact fits_bundleProg true a b
  | crossingInv a b => exact fits_bundleProg false b a
  | cup => exact Prog.Fits.single (Nat.le_refl _)
  | cap => exact Prog.Fits.single (Nat.le_refl _)
  | ring n =>
    refine .cons (by simp only [Piece.arity]; omega) ?_
    rw [show n + (Piece.band n).coarity - (Piece.band n).arity = n + (n + n) + 0 by
      simp only [Piece.arity, Piece.coarity]; omega]
    exact (fits_nestedCapProg n).shift n 0

theorem diagProg_strands {a b : ℕ} (h : a = b) : diagProg (KirbyDiagram.strands h) = [] := by
  subst h
  rfl

theorem diagProg_nestedCap : ∀ n : ℕ, diagProg (KirbyDiagram.nestedCap n) = nestedCapProg n
  | 0 => rfl
  | n + 1 => by
    simp [KirbyDiagram.nestedCap, diagProg, diagProg_strands, nestedCapProg,
      diagProg_nestedCap n]

theorem diagProg_nestedCup : ∀ n : ℕ, diagProg (KirbyDiagram.nestedCup n) = nestedCupProg n
  | 0 => rfl
  | n + 1 => by
    simp [KirbyDiagram.nestedCup, diagProg, diagProg_strands, nestedCupProg,
      diagProg_nestedCup n]

theorem diagProg_bundleCrossing (o : Bool) (a b : ℕ) :
    diagProg (KirbyDiagram.bundleCrossing o a b) = bundleProg o a b := by
  cases o <;> rfl

namespace LayeredOps

variable (O : LayeredOps)

/-- The operation of a diagram at an offset. -/
def op {a b : ℕ} (f : KirbyDiagram a b) (l : ℕ) (s : O.St) : O.St :=
  O.run (diagProg f) l s

/-- Two diagrams operate alike at every offset on every state with enough ends. -/
def Sem {a b : ℕ} (f g : KirbyDiagram a b) : Prop :=
  ∀ (l : ℕ) (s : O.St), l + a ≤ O.size s → O.op f l s = O.op g l s

theorem op_id (a l : ℕ) (s : O.St) : O.op (KirbyDiagram.id a) l s = s := rfl

theorem op_strands {a b : ℕ} (h : a = b) (l : ℕ) (s : O.St) :
    O.op (KirbyDiagram.strands h) l s = s := by
  rw [op, diagProg_strands]
  rfl

theorem op_comp {a b c : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c) (l : ℕ) (s : O.St) :
    O.op (f.comp g) l s = O.op g l (O.op f l s) :=
  O.runProg_append _ _ l s

theorem op_tensor {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d) (l : ℕ)
    (s : O.St) : O.op (f.tensor g) l s = O.op g (l + b) (O.op f l s) := by
  change O.run (diagProg f ++ (diagProg g).shift b) l s = _
  rw [O.runProg_append, O.runProg_shift]
  rfl

theorem op_ring (n l : ℕ) (s : O.St) :
    O.op (KirbyDiagram.ring n) l s = O.run (nestedCapProg n) (l + n) (O.band n l s) := by
  change O.run ((0, .band n) :: (nestedCapProg n).shift n) l s = _
  rw [O.runProg_cons, O.runProg_shift]
  rfl

theorem op_crossing (a b l : ℕ) (s : O.St) :
    O.op (KirbyDiagram.crossing a b) l s = O.run (bundleProg true a b) l s := rfl

theorem op_crossingInv (a b l : ℕ) (s : O.St) :
    O.op (KirbyDiagram.crossingInv a b) l s = O.run (bundleProg false b a) l s := rfl

theorem op_cup (l : ℕ) (s : O.St) : O.op KirbyDiagram.cup l s = O.cup l s := rfl

theorem op_cap (l : ℕ) (s : O.St) : O.op KirbyDiagram.cap l s = O.cap l s := rfl

end LayeredOps

namespace LayeredLaws

variable {O : LayeredOps} (L : LayeredLaws O)

include L

theorem size_op {a b : ℕ} (f : KirbyDiagram a b) {l : ℕ} {s : O.St} (h : l + a ≤ O.size s) :
    O.size (O.op f l s) = O.size s + b - a :=
  L.size_run' (fits_diagProg f) h

/-- Diagrams beside each other commute. -/
theorem op_op {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d) (l : ℕ) (s : O.St)
    (h : l + a + c ≤ O.size s) :
    O.op g (l + b) (O.op f l s) = O.op f l (O.op g (l + a) s) :=
  L.runProg_comm (fits_diagProg f) (fits_diagProg g) l 0 s (by omega)

theorem sem_comp_congr {a b c : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram b c}
    (hf : O.Sem f f') (hg : O.Sem g g') : O.Sem (f.comp g) (f'.comp g') := by
  intro l s h
  rw [O.op_comp, O.op_comp, hf l s h, hg l _ (by rw [L.size_op f' h]; omega)]

theorem sem_tensor_congr {a b c d : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram c d}
    (hf : O.Sem f f') (hg : O.Sem g g') : O.Sem (f.tensor g) (f'.tensor g') := by
  intro l s h
  rw [O.op_tensor, O.op_tensor, hf l s (by omega),
    hg (l + b) _ (by rw [L.size_op f' (by omega)]; omega)]

end LayeredLaws

end HandleCalculus.FreeBP
