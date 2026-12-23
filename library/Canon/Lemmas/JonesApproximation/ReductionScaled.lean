import Canon.Lemmas.JonesApproximation.Hardness
import Canon.Lemmas.JonesApproximation.StrandPerm

/-!
# The reduction to instances with an orientation and an accuracy

The approximation problem for the Jones polynomial of a plat closure with the window scaled by
`d ^ (n - 1)` takes instances made of an accuracy, a braid word and an orientation of the plat
closure of the word (`JonesApproximation.instanceCode`). The reduction of a promise problem of
bounded-error quantum polynomial time to this problem sends an input string to such an instance:
a fixed accuracy, the braid word of `JonesApproximation.reduction`, and the numbers of an
orientation, which a list function `orient` computes from the number of pairs of strands and the
letters of the word. This file defines that reduction for any such function, shows that a stack
machine computes it in polynomial time when `orient` is computed in polynomial time on numbers in
unary, and shows that its value is the code of an instance as soon as `orient` gives the numbers
of an orientation.

* `JonesApproximation.reductionScaled`: the reduction.
* `JonesApproximation.polyFun_reductionScaled`: it is computed in polynomial time.
* `JonesApproximation.exists_instanceCode_eq_reductionScaled`: its value is the code of an
  instance.
* `JonesApproximation.platPerm_reductionWordNat`: the strands of the braid word of the reduction
  come back to their positions when those of the word `L` do.
-/

namespace JonesApproximation

open Complexity Quantum

/-! ### The reduction -/

/-- The reduction to instances with an orientation and an accuracy: the input string `x` of
length `n` is sent to the unary code of the accuracy `M`, followed by the code of the braid word
of `JonesApproximation.reduction` on `4 * (q + 3)` strands, `q = n + a(n)`, followed by the unary
code of the numbers that the function `orient` gives for `2 * (q + 3)` pairs of strands and the
letters of that word. -/
def reductionScaled {K : ℕ} (k : ℕ) (G : Fin K → Gate) (δ : ℕ → List (Fin K × ℕ))
    (a : Polynomial ℕ) (bw : Fin (K + 1) → ℕ → List (ℕ × Bool)) (lw : ℕ → List (ℕ × Bool))
    (orient : ℕ → List (ℕ × Bool) → List ℕ) (M : ℕ) (x : List Bool) : List Bool :=
  wordCode.unaryCode [M] ++ reduction k G δ a bw lw x ++
    wordCode.unaryCode (orient (2 * (x.length + a.eval x.length + 3))
      (reductionWordNat k bw lw
        (reductionSteps G (x.length + a.eval x.length) (δ x.length) x)))

/-- The strands of the braid word of the reduction come back to their positions when those of
every word `lw m` do. -/
theorem platPerm_reductionWordNat {ι : Type*} (k : ℕ) (bw : ι → ℕ → List (ℕ × Bool))
    {lw : ℕ → List (ℕ × Bool)} (h : ∀ m, Braid.platPerm ((lw m).map Prod.fst) = 1)
    (c : List (ι × ℕ)) :
    Braid.platPerm ((reductionWordNat k bw lw c).map Prod.fst) = 1 :=
  platPerm_queryWordNat _ (h _) c

/-- **The value of the reduction is the code of an instance.** The value of the reduction on an
input `x` is made of the accuracy `M`, a braid word `W` on `2 * (2 * Q)` strands,
`Q = |x| + a(|x|) + 3`, whose letters are those of the word `P⁻¹ L P` of the steps of the
reduction, and the numbers that `orient` gives for `W`. So it is the code of the instance made
of `W`, any orientation of the plat closure of `W` whose numbers are those that `orient` gives,
and `M`. -/
theorem exists_instanceCode_eq_reductionScaled {K : ℕ} (k : ℕ) (G : Fin K → Gate)
    (δ : ℕ → List (Fin K × ℕ)) (a : Polynomial ℕ)
    (comp : ∀ i, ℕ → List (Fin (4 * ((reductionGates G i).1 + 2) - 1) × Bool))
    (lw : ℕ → List (Fin (4 * (1 + 2) - 1) × Bool)) (orient : ℕ → List (ℕ × Bool) → List ℕ)
    (M : ℕ) (x : List Bool) :
    ∃ W : List (Fin (2 * (2 * (x.length + a.eval x.length + 3)) - 1) × Bool),
      natWord W = reductionWordNat k (fun i m => natWord (comp i m)) (fun m => natWord (lw m))
          (reductionSteps G (x.length + a.eval x.length) (δ x.length) x) ∧
        ∀ o : (Braid.platClosure (2 * (x.length + a.eval x.length + 3)) W).Orientation,
          instanceCode.orientationNumbers o =
              orient (2 * (x.length + a.eval x.length + 3)) (natWord W) →
            reductionScaled k G δ a (fun i m => natWord (comp i m)) (fun m => natWord (lw m))
                orient M x =
              instanceCode (2 * (x.length + a.eval x.length + 3)) W o M := by
  obtain ⟨W, hW, hred⟩ := exists_wordCode_eq_reduction k G δ a comp lw x
  refine ⟨W, hW, fun o ho => ?_⟩
  rw [reductionScaled, instanceCode, hred, ho, hW]

/-! ### The reduction as a list program -/

/-- The braid word of the reduction as a program on lists, every number in unary: the word
`P⁻¹ L P` of the steps of the reduction, with the block words at the accuracy fixed by the
number of steps. The arguments are those of `JonesApproximation.reductionU`. -/
def reductionQueryU {K : ℕ} (k : ℕ) (arity : Fin K → List Unit)
    (stepsU : List Unit → List (Fin K × List Unit)) (aU : List Unit → List Unit)
    (bwU : Fin (K + 1) → List Unit → List (List Unit × Bool))
    (lwU : List Unit → List (List Unit × Bool)) (x : List Bool) : List (List Unit × Bool) :=
  queryWordU
    (fun i => bwU i (accuracyU k (reductionStepsU arity
      ((x.map fun _ => ()) ++ aU (x.map fun _ => ())) (stepsU (x.map fun _ => ())) x)))
    (lwU (accuracyU k (reductionStepsU arity
      ((x.map fun _ => ()) ++ aU (x.map fun _ => ())) (stepsU (x.map fun _ => ())) x)))
    (reductionStepsU arity
      ((x.map fun _ => ()) ++ aU (x.map fun _ => ())) (stepsU (x.map fun _ => ())) x)

/-- The list program computes the braid word of the reduction, in unary. -/
theorem reductionQueryU_eq {K : ℕ} (k : ℕ) (G : Fin K → Gate) (δ : ℕ → List (Fin K × ℕ))
    (a : Polynomial ℕ) (bw : Fin (K + 1) → ℕ → List (ℕ × Bool)) (lw : ℕ → List (ℕ × Bool))
    (x : List Bool) :
    reductionQueryU k (fun i => List.replicate (G i).1 ()) (fun u => unarySteps (δ u.length))
        (fun u => List.replicate (a.eval u.length) ()) (fun i u => unaryWord (bw i u.length))
        (fun u => unaryWord (lw u.length)) x =
      unaryWord (reductionWordNat k bw lw
        (reductionSteps G (x.length + a.eval x.length) (δ x.length) x)) := by
  have hn : (x.map fun _ => ()) = List.replicate x.length () :=
    List.eq_replicate_iff.2 ⟨List.length_map _, fun _ _ => rfl⟩
  have hq : List.replicate x.length () ++ List.replicate (a.eval x.length) () =
      List.replicate (x.length + a.eval x.length) () := (List.replicate_add ..).symm
  unfold reductionQueryU reductionWordNat
  simp only [hn, List.length_replicate, hq, reductionStepsU_eq, accuracyU_eq]
  rw [queryWordU_unarySteps]
  simp [unarySteps]

/-- The reduction to instances with an orientation and an accuracy as a program on lists, every
number in unary: `orientU` gives the numbers of the orientation, in unary, from the number of
pairs of strands and the word, both in unary; the other arguments are those of
`JonesApproximation.reductionU`. -/
def reductionScaledU {K : ℕ} (k : ℕ) (arity : Fin K → List Unit)
    (stepsU : List Unit → List (Fin K × List Unit)) (aU : List Unit → List Unit)
    (bwU : Fin (K + 1) → List Unit → List (List Unit × Bool))
    (lwU : List Unit → List (List Unit × Bool))
    (orientU : List Unit × List (List Unit × Bool) → List (List Unit)) (M : ℕ)
    (x : List Bool) : List Bool :=
  unaryCodeU [List.replicate M ()] ++ reductionU k arity stepsU aU bwU lwU x ++
    unaryCodeU (orientU
      (((x.map fun _ => ()) ++ aU (x.map fun _ => ()) ++ [(), (), ()]) ++
          ((x.map fun _ => ()) ++ aU (x.map fun _ => ()) ++ [(), (), ()]),
        reductionQueryU k arity stepsU aU bwU lwU x))

/-- The list program computes the reduction to instances with an orientation and an accuracy,
when the numbers of the orientation in unary are those that `orient` gives. -/
theorem reductionScaledU_eq {K : ℕ} (k : ℕ) (G : Fin K → Gate) (δ : ℕ → List (Fin K × ℕ))
    (a : Polynomial ℕ) (bw : Fin (K + 1) → ℕ → List (ℕ × Bool)) (lw : ℕ → List (ℕ × Bool))
    (orient : ℕ → List (ℕ × Bool) → List ℕ) (M : ℕ) (x : List Bool) :
    reductionScaledU k (fun i => List.replicate (G i).1 ()) (fun u => unarySteps (δ u.length))
        (fun u => List.replicate (a.eval u.length) ()) (fun i u => unaryWord (bw i u.length))
        (fun u => unaryWord (lw u.length))
        (fun p => (orient p.1.length (p.2.map fun a => (a.1.length, a.2))).map
          fun j => List.replicate j ()) M x =
      reductionScaled k G δ a bw lw orient M x := by
  have hn : (x.map fun _ => ()) = List.replicate x.length () :=
    List.eq_replicate_iff.2 ⟨List.length_map _, fun _ _ => rfl⟩
  have hlen : (((x.map fun _ => ()) ++ List.replicate (a.eval (x.map fun _ => ()).length) () ++
      [(), (), ()]) ++ ((x.map fun _ => ()) ++
        List.replicate (a.eval (x.map fun _ => ()).length) () ++ [(), (), ()])).length =
      2 * (x.length + a.eval x.length + 3) := by
    simp only [List.length_append, List.length_map, List.length_replicate, List.length_cons,
      List.length_nil]
    omega
  have hword : ∀ W : List (ℕ × Bool), ((unaryWord W).map fun a => (a.1.length, a.2)) = W := by
    intro W
    simp [unaryWord, Function.comp_def]
  have hM : unaryCodeU [List.replicate M ()] = wordCode.unaryCode [M] := unaryCodeU_map [M]
  unfold reductionScaledU reductionScaled
  rw [reductionU_eq, reductionQueryU_eq, hM]
  beta_reduce
  rw [hlen, hword, unaryCodeU_map]

/-! ### The list program is computed in polynomial time -/

/-- The list program of the braid word of the reduction is computed in polynomial time, when
the circuit for an input length, the number of further qubits and the block words at an accuracy
are. -/
theorem polyTime_reductionQueryU {K : ℕ} (k : ℕ) (arity : Fin K → List Unit)
    {stepsU : List Unit → List (Fin K × List Unit)} {aU : List Unit → List Unit}
    {bwU : Fin (K + 1) → List Unit → List (List Unit × Bool)}
    {lwU : List Unit → List (List Unit × Bool)} (hsteps : PolyTime stepsU) (ha : PolyTime aU)
    (hbw : ∀ i, PolyTime (bwU i)) (hlw : PolyTime lwU) :
    PolyTime (reductionQueryU k arity stepsU aU bwU lwU) := by
  have hn : PolyTime fun x : List Bool => x.map fun _ => () := by fun_prop
  have hq : PolyTime fun x : List Bool => (x.map fun _ => ()) ++ aU (x.map fun _ => ()) := by
    fun_prop
  have hall : PolyTime fun x : List Bool => reductionStepsU arity
      ((x.map fun _ => ()) ++ aU (x.map fun _ => ())) (stepsU (x.map fun _ => ())) x :=
    polyTime_reductionStepsU arity hq (hsteps.comp hn) polyTime_id
  have hm : PolyTime fun x : List Bool => accuracyU k (reductionStepsU arity
      ((x.map fun _ => ()) ++ aU (x.map fun _ => ())) (stepsU (x.map fun _ => ())) x) :=
    polyTime_accuracyU k hall
  exact polyTime_queryWordU (fun i => (hbw i).comp hm) (hlw.comp hm) hall

/-- The list program of the reduction to instances with an orientation and an accuracy is
computed in polynomial time, when the circuit for an input length, the number of further
qubits, the block words at an accuracy and the numbers of the orientation are. -/
theorem polyTime_reductionScaledU {K : ℕ} (k : ℕ) (arity : Fin K → List Unit)
    {stepsU : List Unit → List (Fin K × List Unit)} {aU : List Unit → List Unit}
    {bwU : Fin (K + 1) → List Unit → List (List Unit × Bool)}
    {lwU : List Unit → List (List Unit × Bool)}
    {orientU : List Unit × List (List Unit × Bool) → List (List Unit)} (M : ℕ)
    (hsteps : PolyTime stepsU) (ha : PolyTime aU) (hbw : ∀ i, PolyTime (bwU i))
    (hlw : PolyTime lwU) (horient : PolyTime orientU) :
    PolyTime (reductionScaledU k arity stepsU aU bwU lwU orientU M) := by
  have h₁ : PolyTime (reductionU k arity stepsU aU bwU lwU) :=
    polyTime_reductionU k arity hsteps ha hbw hlw
  have h₂ : PolyTime (reductionQueryU k arity stepsU aU bwU lwU) :=
    polyTime_reductionQueryU k arity hsteps ha hbw hlw
  have hq3 : PolyTime fun x : List Bool =>
      (x.map fun _ => ()) ++ aU (x.map fun _ => ()) ++ [(), (), ()] := by fun_prop
  have h₃ : PolyTime fun x : List Bool => orientU
      (((x.map fun _ => ()) ++ aU (x.map fun _ => ()) ++ [(), (), ()]) ++
          ((x.map fun _ => ()) ++ aU (x.map fun _ => ()) ++ [(), (), ()]),
        reductionQueryU k arity stepsU aU bwU lwU x) :=
    horient.comp ((PolyTime.append hq3 hq3).prodMk h₂)
  unfold reductionScaledU
  fun_prop

/-- **The reduction is computed in polynomial time.** A stack machine computes the reduction to
instances with an orientation and an accuracy in polynomial time, when the circuits of the
family are written in polynomial time, the block words are computed in polynomial time from the
accuracy in unary, and the numbers of the orientation are computed in polynomial time from the
number of pairs of strands and the word, all numbers in unary. -/
theorem polyFun_reductionScaled {K : ℕ} (k : ℕ) (G : Fin K → Gate)
    {δ : ℕ → List (Fin K × ℕ)}
    (hδ : InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ) (a : Polynomial ℕ)
    {d : Fin (K + 1) → ℕ} (comp : ∀ i, ℕ → List (Fin (d i) × Bool))
    (hcomp : ∀ i, PolyTime fun l : List Unit => comp i l.length) {e : ℕ}
    (lw : ℕ → List (Fin e × Bool)) (hlw : PolyTime fun l : List Unit => lw l.length)
    (orient : ℕ → List (ℕ × Bool) → List ℕ)
    (horient : PolyTime fun p : List Unit × List (List Unit × Bool) =>
      (orient p.1.length (p.2.map fun a => (a.1.length, a.2))).map fun j => List.replicate j ())
    (M : ℕ) :
    PolyFun (reductionScaled k G δ a (fun i m => natWord (comp i m)) (fun m => natWord (lw m))
      orient M) := by
  have hval : ∀ n : ℕ, PolyTime fun w : List (Fin n × Bool) => unaryWord (natWord w) := by
    intro n
    have h₁ : PolyTime fun i : Fin n => List.replicate (i : ℕ) () := PolyTime.of_fin _
    have h₂ : PolyTime fun p : List (Fin n × Bool) × Fin n × Bool =>
        (List.replicate (p.2.1 : ℕ) (), p.2.2) :=
      (h₁.comp (PolyTime.fst'.comp PolyTime.snd')).prodMk (PolyTime.snd'.comp PolyTime.snd')
    have h₃ : PolyTime fun w : List (Fin n × Bool) =>
        w.map fun a => (List.replicate (a.1 : ℕ) (), a.2) := PolyTime.map h₂ polyTime_id
    exact h₃.congr fun w => by simp [unaryWord, natWord]
  have h := polyTime_reductionScaledU k (fun i => List.replicate (G i).1 ())
    (bwU := fun i u => unaryWord (natWord (comp i u.length)))
    (lwU := fun u => unaryWord (natWord (lw u.length))) M
    (polyTime_circuit_of_inFP hδ) (polyTime_unary_eval a)
    (fun i => (hval _).comp (hcomp i)) ((hval _).comp hlw) horient
  exact (h.congr fun x => reductionScaledU_eq k G δ a (fun i m => natWord (comp i m))
    (fun m => natWord (lw m)) orient M x).polyFun

end JonesApproximation
