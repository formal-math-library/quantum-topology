import Canon.Lemmas.KLR.CrossingOperator
import Mathlib.SetTheory.Cardinal.Order

/-!
# The polynomial representation of the ring `R(ν)` of a graph

Let `G` be a simple graph on `I` with an orientation of its edges, given by a relation `o` on
`I` of which exactly one of `o c d`, `o d c` holds for every edge. The ring
`KLRAlgebra (graphDatum G) ν` of Khovanov and Lauda acts on the sum over the sequences
`i : Seq ν` of polynomial rings in `|ν|` variables (Khovanov–Lauda I, Proposition 2.3): the
idempotent `1_i` projects to the summand of `i`, a dot on the strand `a` multiplies by the
variable `X a`, and the crossing `τ_{a,i}` takes a polynomial `f` of the summand of `i` to the
polynomial `crossOp G o a i f` of the summand of `s_a i`: the divided difference of `f` in
`X a`, `X (a+1)` if `i_a = i_{a+1}`, and otherwise `s_a f`, multiplied by `X a + X (a+1)` when
`i_a`, `i_{a+1}` are joined by an edge oriented from `i_a` to `i_{a+1}`.

## Main definitions and results

* `KLRAlgebra.crossOp`: the operator of the crossing `τ_{a,i}` on polynomials.
* `KLRAlgebra.polyRep`: the representation, with its values on the idempotents, the dots and
  the crossings (`polyRep_idem_apply`, `polyRep_dotSum`, `polyRep_cross_apply`).
* `KLRAlgebra.exists_orientation`: every graph has an orientation.
-/

universe u v

open MvPolynomial

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (G : SimpleGraph I) (o : I → I → Prop)
  {ν : Multiset I}

/-- Every simple graph has an orientation: a relation of which exactly one of `o c d`, `o d c`
holds for every edge. -/
theorem exists_orientation : ∃ o : I → I → Prop, ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c) := by
  refine ⟨WellOrderingRel, fun c d h => ⟨fun h1 h2 => asymm h1 h2, fun h1 => ?_⟩⟩
  rcases trichotomous_of WellOrderingRel c d with h2 | h2 | h2
  · exact h2
  · exact absurd h2 (G.ne_of_adj h)
  · exact absurd h2 h1

/-- The operator on polynomials in `|ν|` variables by which the crossing `τ_{a,i}` of the
strands `a`, `a + 1` of the sequence `i` acts: the operator `colourOp` of the colours `i_a`,
`i_{a+1}` in the variables `X a`, `X (a+1)`. -/
noncomputable def crossOp (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    MvPolynomial (Fin (Multiset.card ν)) k →ₗ[k] MvPolynomial (Fin (Multiset.card ν)) k :=
  colourOp G o (i (lo a)) (i (hi a)) (lo a) (hi a)

open Classical in
/-- The projection of the families of polynomials indexed by `Seq ν` to the summand of `i`. -/
noncomputable def polIdem (i : Seq ν) :
    Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :=
  (LinearMap.single k (fun _ : Seq ν => MvPolynomial (Fin (Multiset.card ν)) k) i).comp
    (LinearMap.proj i)

/-- The multiplication of every summand of the families of polynomials indexed by `Seq ν` by
the variable `X a`. -/
noncomputable def polDot (a : Fin (Multiset.card ν)) :
    Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :=
  LinearMap.pi fun j => (LinearMap.mulLeft k (X a)).comp (LinearMap.proj j)

/-- The operator of the crossings of the strands `a`, `a + 1` on the families of polynomials
indexed by `Seq ν`: the summand of `i` is taken to the summand of `s_a i` by `crossOp G o a i`. -/
noncomputable def polCross (a : Fin (Multiset.card ν - 1)) :
    Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :=
  LinearMap.pi fun j => (crossOp G o a (j.swap a)).comp (LinearMap.proj (j.swap a))

open Classical in
/-- The projection `polIdem i` takes a family `f` of polynomials to the family with the entry `f i`
at `i` and zero elsewhere. -/
theorem polIdem_apply (i : Seq ν) (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :
    polIdem i f = Pi.single i (f i) := rfl

/-- The operator `polDot a` multiplies the entry of a family of polynomials at every sequence `j` by
the variable `X a`. -/
theorem polDot_apply (a : Fin (Multiset.card ν))
    (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) (j : Seq ν) :
    polDot a f j = X a * f j := rfl

/-- The entry at `j` of the image of a family `f` under `polCross G o a` is the image of the entry
of `f` at `j.swap a` under the crossing operator `crossOp G o a (j.swap a)`. -/
theorem polCross_apply (a : Fin (Multiset.card ν - 1))
    (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) (j : Seq ν) :
    polCross G o a f j = crossOp G o a (j.swap a) (f (j.swap a)) := rfl

open Classical in
/-- The operator `polDot a` takes the family with the single entry `g` at `i` to the family with the
single entry `X a * g` at `i`. -/
theorem polDot_single (a : Fin (Multiset.card ν)) (i : Seq ν)
    (g : MvPolynomial (Fin (Multiset.card ν)) k) :
    polDot a (Pi.single i g) = Pi.single i (X a * g) := by
  funext j
  rw [polDot_apply]
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]

open Classical in
/-- The operator `polCross G o a` takes the family with the single entry `g` at `i` to the family
with the single entry `crossOp G o a i g` at `i.swap a`. -/
theorem polCross_single (a : Fin (Multiset.card ν - 1)) (i : Seq ν)
    (g : MvPolynomial (Fin (Multiset.card ν)) k) :
    polCross G o a (Pi.single i g) = Pi.single (i.swap a) (crossOp G o a i g) := by
  funext j
  rw [polCross_apply]
  by_cases h : j = i.swap a
  · subst h
    rw [Seq.swap_swap, Pi.single_eq_same, Pi.single_eq_same]
  · have h' : j.swap a ≠ i := fun h' => h (by rw [← h', Seq.swap_swap])
    rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h, map_zero]

section Relations

open Classical in
/-- The value of the polynomial `Q c d` of a graph, `c ≠ d`: `x + y` for an edge and `1`
otherwise. -/
theorem evalTwo_graphDatum {A : Type*} [Semiring A] [Algebra k A] {c d : I} (h : c ≠ d)
    (e x y : A) :
    evalTwo (graphDatum (k := k) G c d) e x y = if G.Adj c d then e * x + e * y else e := by
  by_cases h' : G.Adj c d
  · simp [graphDatum, h, h', evalTwo_add]
  · simp [graphDatum, h, h']

open Classical in
/-- The divided difference of the polynomial `Q c d` of a graph, `c ≠ d`: `1` for an edge and
`0` otherwise. -/
theorem divDiff_graphDatum {A : Type*} [Semiring A] [Algebra k A] {c d : I} (h : c ≠ d)
    (e x y z : A) :
    divDiff (graphDatum (k := k) G c d) e x y z = if G.Adj c d then e else 0 := by
  by_cases h' : G.Adj c d
  · simp [graphDatum, h, h', divDiff_add]
  · simp [graphDatum, h, h']

variable {G o}

/-- The operators of the crossings of the strands `a`, `a + 1` and `a + 1`, `a + 2` on the
sequences which occur in the braid relation, by the colours `i_a`, `i_{a+1}`, `i_{a+2}`. -/
theorem crossOp_braid_aux {a b : Fin (Multiset.card ν - 1)} (hab : b.1 = a.1 + 1) (i : Seq ν) :
    crossOp (k := k) G o b (i.swap a) = colourOp G o (i (lo a)) (i (hi b)) (hi a) (hi b) ∧
    crossOp (k := k) G o a ((i.swap a).swap b) =
      colourOp G o (i (hi a)) (i (hi b)) (lo a) (hi a) ∧
    crossOp (k := k) G o b i = colourOp G o (i (hi a)) (i (hi b)) (hi a) (hi b) ∧
    crossOp (k := k) G o a (i.swap b) = colourOp G o (i (lo a)) (i (hi b)) (lo a) (hi a) ∧
    crossOp (k := k) G o b ((i.swap b).swap a) =
      colourOp G o (i (lo a)) (i (hi a)) (hi a) (hi b) := by
  have hb : lo b = hi a := Fin.ext (by simp [hab])
  have h12 : lo a ≠ hi a := lo_ne_hi a
  have h13 : lo a ≠ hi b := fun h' => by
    have := congrArg Fin.val h'
    simp only [lo_val, hi_val] at this
    omega
  have h23 : hi a ≠ hi b := fun h' => by
    have := congrArg Fin.val h'
    simp only [hi_val] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [crossOp, hb, Equiv.swap_apply_of_ne_of_ne, h12, h13, h13.symm, h23.symm]

open Classical in
/-- Two operators agree after the projection to the summand of `i` if they agree on the
polynomials of the summand of `i`. -/
theorem mul_polIdem_ext {L R : Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)}
    {i : Seq ν} (h : ∀ g, L (Pi.single i g) = R (Pi.single i g)) :
    L * polIdem i = R * polIdem i := by
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, polIdem_apply, h]

/-- The projection `polIdem i` to the summand of a sequence `i` is idempotent. -/
theorem polIdem_mul_self (i : Seq ν) : polIdem (k := k) i * polIdem i = polIdem i := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, polIdem_apply, polIdem_apply, Pi.single_eq_same]

/-- The projections `polIdem i`, `polIdem j` to the summands of two different sequences are
orthogonal. -/
theorem polIdem_mul_of_ne {i j : Seq ν} (h : i ≠ j) : polIdem (k := k) i * polIdem j = 0 := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, polIdem_apply, polIdem_apply, Pi.single_eq_of_ne h, Pi.single_zero,
    LinearMap.zero_apply]

/-- The projections `polIdem i` to the summands of all the sequences `i : Seq ν` sum to the
identity. -/
theorem sum_polIdem : ∑ i : Seq ν, polIdem (k := k) i = 1 := by
  classical
  refine LinearMap.ext fun f => funext fun j => ?_
  simp only [LinearMap.sum_apply, Finset.sum_apply, polIdem_apply, Module.End.one_apply]
  rw [Finset.sum_eq_single j (fun i _ hi => Pi.single_eq_of_ne (Ne.symm hi) _)
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]

/-- The operator `polDot a` of a strand commutes with the projection `polIdem i` to the summand of a
sequence. -/
theorem polDot_mul_polIdem (a : Fin (Multiset.card ν)) (i : Seq ν) :
    polDot (k := k) a * polIdem i = polIdem i * polDot a := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, polIdem_apply, polIdem_apply, polDot_single,
    polDot_apply]

/-- The operator `polCross G o a` carries the summand of `i` to the summand of `i.swap a`: `polCross
G o a * polIdem i` is `polIdem (i.swap a) * polCross G o a`. -/
theorem polCross_mul_polIdem (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    polCross G o a * polIdem (k := k) i = polIdem (i.swap a) * polCross G o a := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, polIdem_apply, polIdem_apply, polCross_single,
    polCross_apply, Seq.swap_swap]

/-- The operators `polDot a`, `polDot b` of two strands commute. -/
theorem polDot_comm (a b : Fin (Multiset.card ν)) :
    polDot (k := k) (ν := ν) a * polDot b = polDot b * polDot a := by
  refine LinearMap.ext fun f => funext fun j => ?_
  simp only [Module.End.mul_apply, polDot_apply]
  ring

/-- On the summand of a sequence `i` whose strands `a`, `a + 1` have the same colour, the square of
`polCross G o a` is zero. -/
theorem polCross_sq_of_eq {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) = i (hi a)) : polCross G o a * polCross G o a * polIdem (k := k) i = 0 := by
  classical
  rw [← zero_mul (polIdem i)]
  refine mul_polIdem_ext fun g => ?_
  rw [Module.End.mul_apply, polCross_single, polCross_single, Seq.swap_swap,
    Seq.swap_eq_self h, LinearMap.zero_apply, crossOp, h,
    colourOp_colourOp_self G o _ (lo_ne_hi a), Pi.single_zero]

/-- On the summand of a sequence `i` whose strands `a`, `a + 1` have different colours, the square
of `polCross G o a` is the value `evalTwo` of the polynomial `graphDatum G (i (lo a)) (i (hi a))` at
the projection `polIdem i` and the operators `polDot (lo a)`, `polDot (hi a)`. -/
theorem polCross_sq_of_ne (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c))
    {a : Fin (Multiset.card ν - 1)} {i : Seq ν} (h : i (lo a) ≠ i (hi a)) :
    polCross G o a * polCross G o a * polIdem (k := k) i =
      evalTwo (graphDatum (k := k) G (i (lo a)) (i (hi a))) (polIdem i) (polDot (lo a))
        (polDot (hi a)) := by
  classical
  rw [evalTwo_graphDatum G h]
  refine LinearMap.ext fun f => ?_
  have h1 : (polCross G o a * polCross G o a * polIdem (k := k) i :
      Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)) f = Pi.single i
      ((if G.Adj (i (lo a)) (i (hi a)) then X (lo a) + X (hi a) else 1) * f i) := by
    rw [Module.End.mul_apply, Module.End.mul_apply, polIdem_apply, polCross_single,
      polCross_single, Seq.swap_swap, crossOp, crossOp, Seq.swap_apply_lo, Seq.swap_apply_hi,
      colourOp_colourOp_of_ne ho h]
  rw [h1]
  split_ifs with hadj
  · rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, polIdem_apply,
      polIdem_apply, polDot_apply, polDot_apply, ← Pi.single_add, add_mul]
  · rw [polIdem_apply, one_mul]

/-- On the summand of a sequence `i`, the operators `polCross G o a`, `polCross G o b` of the
crossings of distant strands, `a + 1 < b`, commute. -/
theorem polCross_comm_far {a b : Fin (Multiset.card ν - 1)} (i : Seq ν) (h : a.1 + 1 < b.1) :
    polCross G o a * polCross G o b * polIdem (k := k) i =
      polCross G o b * polCross G o a * polIdem i := by
  classical
  have ne : ∀ {x y : Fin (Multiset.card ν)}, x.1 ≠ y.1 → x ≠ y :=
    fun h e => h (congrArg Fin.val e)
  have h1 : lo a ≠ lo b := ne (by simp only [lo_val]; omega)
  have h2 : lo a ≠ hi b := ne (by simp only [lo_val, hi_val]; omega)
  have h3 : hi a ≠ lo b := ne (by simp only [lo_val, hi_val]; omega)
  have h4 : hi a ≠ hi b := ne (by simp only [hi_val]; omega)
  refine mul_polIdem_ext fun g => ?_
  have e1 : crossOp (k := k) G o a (i.swap b) = crossOp G o a i := by
    unfold crossOp
    rw [Seq.swap_apply_of_ne i h1 h2, Seq.swap_apply_of_ne i h3 h4]
  have e2 : crossOp (k := k) G o b (i.swap a) = crossOp G o b i := by
    unfold crossOp
    rw [Seq.swap_apply_of_ne i h1.symm h3.symm, Seq.swap_apply_of_ne i h2.symm h4.symm]
  rw [Module.End.mul_apply, Module.End.mul_apply, polCross_single, polCross_single,
    polCross_single, polCross_single, Seq.swap_swap_far h i, e1, e2]
  unfold crossOp
  rw [colourOp_comm_of_disjoint G o _ _ _ _ (lo_ne_hi a) (lo_ne_hi b) h1 h2 h3 h4]

/-- On the summand of a sequence `i`, the operator `polCross G o a` of a crossing commutes with the
operator `polDot b` of a strand `b` other than the two strands `lo a`, `hi a` of the crossing. -/
theorem polCross_mul_polDot_far {a : Fin (Multiset.card ν - 1)} {b : Fin (Multiset.card ν)}
    (i : Seq ν) (h1 : b ≠ lo a) (h2 : b ≠ hi a) :
    polCross G o a * polDot b * polIdem (k := k) i = polDot b * polCross G o a * polIdem i := by
  classical
  refine mul_polIdem_ext fun g => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, polDot_single, polCross_single,
    polCross_single, polDot_single, crossOp, colourOp_X_mul_of_ne G o _ _ (lo_ne_hi a) h1 h2]

/-- On the summand of a sequence `i` whose strands `a`, `a + 1` have different colours, a dot on the
strand `lo a` slides through the crossing to the strand `hi a`: `polCross G o a * polDot (lo a)` is
`polDot (hi a) * polCross G o a` there. -/
theorem polCross_mul_polDot_lo_of_ne {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) ≠ i (hi a)) :
    polCross G o a * polDot (lo a) * polIdem (k := k) i =
      polDot (hi a) * polCross G o a * polIdem i := by
  classical
  refine mul_polIdem_ext fun g => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, polDot_single, polCross_single,
    polCross_single, polDot_single, crossOp, colourOp_X_left_mul_of_ne G o h]

/-- On the summand of a sequence `i` whose strands `a`, `a + 1` have different colours, a dot on the
strand `hi a` slides through the crossing to the strand `lo a`: `polCross G o a * polDot (hi a)` is
`polDot (lo a) * polCross G o a` there. -/
theorem polCross_mul_polDot_hi_of_ne {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) ≠ i (hi a)) :
    polCross G o a * polDot (hi a) * polIdem (k := k) i =
      polDot (lo a) * polCross G o a * polIdem i := by
  classical
  refine mul_polIdem_ext fun g => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, polDot_single, polCross_single,
    polCross_single, polDot_single, crossOp, colourOp_X_right_mul_of_ne G o h]

/-- On the summand of a sequence `i` whose strands `a`, `a + 1` have the same colour, `polCross G o
a * polDot (lo a)` is the sum of `polDot (hi a) * polCross G o a` and the projection `polIdem i`. -/
theorem polCross_mul_polDot_lo_of_eq {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) = i (hi a)) :
    polCross G o a * polDot (lo a) * polIdem (k := k) i =
      polDot (hi a) * polCross G o a * polIdem i + polIdem i := by
  classical
  have e : polDot (hi a) * polCross G o a * polIdem (k := k) i + polIdem i =
      (polDot (hi a) * polCross G o a + 1) * polIdem i := by rw [add_mul, one_mul]
  rw [e]
  refine mul_polIdem_ext fun g => ?_
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.one_apply,
    polDot_single, polCross_single, polCross_single, polDot_single, Seq.swap_eq_self h,
    ← Pi.single_add, crossOp, h, colourOp_X_left_mul_self G o _ (lo_ne_hi a)]

/-- On the summand of a sequence `i` whose strands `a`, `a + 1` have the same colour, the sum of
`polCross G o a * polDot (hi a)` and the projection `polIdem i` is `polDot (lo a) * polCross G o a`.
-/
theorem polCross_mul_polDot_hi_of_eq {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) = i (hi a)) :
    polCross G o a * polDot (hi a) * polIdem (k := k) i + polIdem i =
      polDot (lo a) * polCross G o a * polIdem i := by
  classical
  have e : polCross G o a * polDot (hi a) * polIdem (k := k) i + polIdem i =
      (polCross G o a * polDot (hi a) + 1) * polIdem i := by rw [add_mul, one_mul]
  rw [e]
  refine mul_polIdem_ext fun g => ?_
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.one_apply,
    polDot_single, polCross_single, polCross_single, polDot_single, Seq.swap_eq_self h,
    ← Pi.single_add, crossOp, h, colourOp_X_right_mul_self G o _ (lo_ne_hi a)]

/-- On the summand of a sequence `i`, the operators `polCross G o a`, `polCross G o b` of the
neighbouring crossings, `b = a + 1`, satisfy the braid relation, unless the strands `a`, `a + 2`
have the same colour and the strand `a + 1` has another one. -/
theorem polCross_braid {a b : Fin (Multiset.card ν - 1)} (i : Seq ν) (hab : b.1 = a.1 + 1)
    (h : ¬ (i (lo a) = i (hi b) ∧ i (lo a) ≠ i (hi a))) :
    polCross G o a * polCross G o b * polCross G o a * polIdem (k := k) i =
      polCross G o b * polCross G o a * polCross G o b * polIdem i := by
  classical
  have h13 : lo a ≠ hi b := fun h' => by
    have := congrArg Fin.val h'
    simp only [lo_val, hi_val] at this
    omega
  have h23 : hi a ≠ hi b := fun h' => by
    have := congrArg Fin.val h'
    simp only [hi_val] at this
    omega
  obtain ⟨e1, e2, e3, e4, e5⟩ := crossOp_braid_aux (k := k) (G := G) (o := o) hab i
  refine mul_polIdem_ext fun g => ?_
  simp only [Module.End.mul_apply, polCross_single]
  rw [Seq.swap_braid hab i, e1, e2, e3, e4, e5, crossOp,
    colourOp_braid G o (lo_ne_hi a) h13 h23 h]

/-- On the summand of a sequence `i` whose strands `a`, `a + 2` have the same colour and whose
strand `a + 1` has another one, the two sides of the braid relation of `polCross G o a`, `polCross G
o b`, `b = a + 1`, differ by the divided difference `divDiff` of the polynomial `graphDatum G (i (lo
a)) (i (hi a))` at the projection `polIdem i` and the operators `polDot (lo a)`, `polDot (hi a)`,
`polDot (hi b)`. -/
theorem polCross_braid_of_eq (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c))
    {a b : Fin (Multiset.card ν - 1)} (i : Seq ν) (hab : b.1 = a.1 + 1)
    (h1 : i (lo a) = i (hi b)) (h2 : i (lo a) ≠ i (hi a)) :
    polCross G o a * polCross G o b * polCross G o a * polIdem (k := k) i =
      polCross G o b * polCross G o a * polCross G o b * polIdem i +
        divDiff (graphDatum (k := k) G (i (lo a)) (i (hi a))) (polIdem i) (polDot (lo a))
          (polDot (hi a)) (polDot (hi b)) := by
  classical
  have h13 : lo a ≠ hi b := fun h' => by
    have := congrArg Fin.val h'
    simp only [lo_val, hi_val] at this
    omega
  have h23 : hi a ≠ hi b := fun h' => by
    have := congrArg Fin.val h'
    simp only [hi_val] at this
    omega
  obtain ⟨e1, e2, e3, e4, e5⟩ := crossOp_braid_aux (k := k) (G := G) (o := o) hab i
  rw [divDiff_graphDatum G h2]
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, polIdem_apply, polCross_single]
  rw [← Seq.swap_braid hab i, Seq.swap_swap_swap_eq_self hab h1, e1, e2, e3, e4, e5, crossOp,
    ← h1, colourOp_braid_of_eq ho (lo_ne_hi a) h13 h23 h2, Pi.single_add]
  congr 1
  split_ifs with hadj
  · rw [polIdem_apply]
  · rw [LinearMap.zero_apply, Pi.single_zero]

/-- The operators `polIdem`, `polDot`, `polCross` satisfy the defining relations of the ring
`R(ν)` of the graph (Khovanov–Lauda I, Proposition 2.3). -/
theorem polyRep_rel (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c))
    ⦃p q : FreeAlgebra k (Gen ν)⦄ (h : Rel (graphDatum (k := k) G) ν p q) :
    FreeAlgebra.lift k (genMap (polIdem (k := k)) polDot (polCross G o)) p =
      FreeAlgebra.lift k (genMap (polIdem (k := k)) polDot (polCross G o)) q := by
  have := genMap_rel (graphDatum (k := k) G) (polIdem (k := k) (ν := ν)) polDot (polCross G o) 1
    polIdem_mul_self (fun _ _ h' => polIdem_mul_of_ne h') sum_polIdem polDot_mul_polIdem
    polCross_mul_polIdem (fun a b i => by rw [polDot_comm])
    (fun _ _ h' => polCross_sq_of_eq h') (fun _ _ h' => polCross_sq_of_ne ho h')
    (fun _ _ i h' => polCross_comm_far i h') (fun _ _ i h1 h2 => polCross_mul_polDot_far i h1 h2)
    (fun _ _ h' => polCross_mul_polDot_lo_of_ne h') (fun _ _ h' => polCross_mul_polDot_hi_of_ne h')
    (fun _ _ h' => polCross_mul_polDot_lo_of_eq h') (fun _ _ h' => polCross_mul_polDot_hi_of_eq h')
    (fun _ _ i hab h' => polCross_braid i hab h')
    (fun _ _ i hab h1 h2 => polCross_braid_of_eq ho i hab h1 h2) h
  simpa using this

end Relations

/-- The polynomial representation of the ring `R(ν)` of a graph `G` with an orientation `o` of
its edges, on the families of polynomials in `|ν|` variables indexed by the sequences in
`Seq ν` (Khovanov–Lauda I, Proposition 2.3). -/
noncomputable def polyRep (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c)) :
    KLRAlgebra (graphDatum (k := k) G) ν →ₐ[k]
      Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :=
  lift (graphDatum G) _ (polyRep_rel ho)

variable {G o}

/-- The polynomial representation `polyRep` takes the idempotent `idem (graphDatum G) i` to the
projection `polIdem i`. -/
theorem polyRep_idem (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c)) (i : Seq ν) :
    polyRep (k := k) G o ho (idem (graphDatum G) i) = polIdem i := by
  simp [polyRep, genMap]

/-- The polynomial representation `polyRep` takes the dot `dot (graphDatum G) a i` on the strand `a`
of the sequence `i` to `polDot a * polIdem i`. -/
theorem polyRep_dot (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c)) (a : Fin (Multiset.card ν))
    (i : Seq ν) :
    polyRep (k := k) G o ho (dot (graphDatum G) a i) = polDot a * polIdem i := by
  simp [polyRep, genMap]

/-- The polynomial representation `polyRep` takes the crossing `cross (graphDatum G) a i` of the
strands `a`, `a + 1` of the sequence `i` to `polCross G o a * polIdem i`. -/
theorem polyRep_cross (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c))
    (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    polyRep (k := k) G o ho (cross (graphDatum G) a i) = polCross G o a * polIdem i := by
  simp [polyRep, genMap]

open Classical in
/-- The idempotent `1_i` acts as the projection to the summand of `i`. -/
theorem polyRep_idem_apply (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c)) (i : Seq ν)
    (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :
    polyRep G o ho (idem (graphDatum G) i) f = Pi.single i (f i) := by
  rw [polyRep_idem, polIdem_apply]

open Classical in
/-- The crossing `τ_{a,i}` takes the summand of `i` to the summand of `s_a i` by the operator
`crossOp G o a i`. -/
theorem polyRep_cross_apply (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c))
    (a : Fin (Multiset.card ν - 1)) (i : Seq ν)
    (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :
    polyRep G o ho (cross (graphDatum G) a i) f =
      Pi.single (i.swap a) (crossOp G o a i (f i)) := by
  rw [polyRep_cross, Module.End.mul_apply, polIdem_apply, polCross_single]

/-- The sum `x_a` of the dots on the strand `a` acts as the multiplication by `X a`. -/
theorem polyRep_dotSum (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c))
    (a : Fin (Multiset.card ν)) :
    polyRep (k := k) G o ho (dotSum (graphDatum G) a) = polDot a := by
  rw [dotSum, map_sum]
  simp only [polyRep_dot]
  rw [← Finset.mul_sum, sum_polIdem, mul_one]

end KLRAlgebra
