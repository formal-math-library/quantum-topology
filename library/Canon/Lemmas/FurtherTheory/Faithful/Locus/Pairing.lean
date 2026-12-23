import Canon.Lemmas.Goldman.Symplectic.HandleDuality
import Canon.QuantumRep.SUn.Moduli
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The pairing of Atiyah and Bott on cohomology classes

The pairing of two cocycles at a representation of the surface group is the value of their cup
product on the fundamental class, written handle by handle.  Hence it is bilinear, it vanishes on
infinitesimal conjugations, and a cocycle that pairs to zero with all cocycles is an infinitesimal
conjugation.

## Main definitions

* `FurtherTheory.Faithful.skewTraceFree`: the skew-Hermitian matrices of trace zero.
* `FurtherTheory.Faithful.adjointAction`: the adjoint action of a representation on them.
* `FurtherTheory.Faithful.coboundary`: the infinitesimal conjugations.
* `FurtherTheory.Faithful.pairingForm`: the pairing as a bilinear form.

## Main results

* `FurtherTheory.Faithful.atiyahBottPairing_eq_handleSum`: the pairing as a cup product.
* `FurtherTheory.Faithful.atiyahBottPairing_coboundary`,
  `FurtherTheory.Faithful.exists_coboundary_of_atiyahBottPairing_eq_zero`: its radical.
* `FurtherTheory.Faithful.exists_tangentCocycle`: the values of cocycles at the generators.
-/

open FlatConnection QuantumRep.SUn Goldman Matrix
open scoped Real commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

section Word

variable {S M : Type*} [AddCommGroup M]

/-- The sum over the letters of a word of the values of a function at the initial subword before
the letter and the letter. -/
def prefixSum (f : FreeGroup S → FreeGroup S → M) (L : List (S × Bool)) : M :=
  ∑ l ∈ Finset.range L.length, f (FreeGroup.mk (L.take l))
    ((FreeGroup.mk (L.take l))⁻¹ * FreeGroup.mk (L.take (l + 1)))

/-- The sum of a word with one more letter. -/
theorem prefixSum_concat (f : FreeGroup S → FreeGroup S → M) (L : List (S × Bool))
    (y : S × Bool) :
    prefixSum f (L ++ [y]) = prefixSum f L + f (FreeGroup.mk L) (FreeGroup.mk [y]) := by
  rw [prefixSum, List.length_append, List.length_singleton, Finset.sum_range_succ, prefixSum]
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    rw [List.take_append_of_le_length hl.le, List.take_append_of_le_length hl]
  · rw [List.take_left, List.take_of_length_le (by simp), ← FreeGroup.mul_mk, inv_mul_cancel_left]

variable {g : ℕ}

/-- The first generators of the handles. -/
def handleA (i : Fin g) : FreeGroup (Fin g × Fin 2) := FreeGroup.of (i, 0)

/-- The second generators of the handles. -/
def handleB (i : Fin g) : FreeGroup (Fin g × Fin 2) := FreeGroup.of (i, 1)

/-- The word of the first handles. -/
def handleWord (g n : ℕ) : List ((Fin g × Fin 2) × Bool) :=
  ((List.finRange g).take n).flatMap fun i =>
    [((i, 0), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]

/-- The word of one more handle. -/
theorem handleWord_succ (i : Fin g) : handleWord g (i + 1) = handleWord g i ++
    [((i, 0), true)] ++ [((i, 1), true)] ++ [((i, 0), false)] ++ [((i, 1), false)] := by
  have h : (i : ℕ) < (List.finRange g).length := by simp
  rw [handleWord, List.take_succ_eq_append_getElem h, List.flatMap_append, handleWord]
  simp

/-- The word of the first handles is the product of their commutators. -/
theorem mk_handleWord {n : ℕ} (hn : n ≤ g) :
    FreeGroup.mk (handleWord g n) = commutatorPrefix handleA handleB n := by
  induction n with
  | zero => simp [handleWord, ← FreeGroup.one_eq_mk]
  | succ n ih =>
    rw [handleWord_succ ⟨n, hn⟩, commutatorPrefix_succ handleA handleB ⟨n, hn⟩,
      ← ih (Nat.le_of_succ_le hn), commutatorElement_def]
    simp only [← FreeGroup.mul_mk, mul_assoc]
    rfl

/-- The relator is the word of all handles. -/
theorem handleWord_self : handleWord g g = surfaceWord g := by
  rw [handleWord, List.take_of_length_le (by simp), surfaceWord]

/-- The sum over the letters of the relator is the value on the fundamental chain plus the values
at the pairs of a generator and its inverse. -/
theorem prefixSum_surfaceWord (f : FreeGroup (Fin g × Fin 2) → FreeGroup (Fin g × Fin 2) → M) :
    prefixSum f (surfaceWord g) = handleSum handleA handleB f +
      ∑ i : Fin g, (f (handleA i) (handleA i)⁻¹ + f (handleB i) (handleB i)⁻¹) := by
  let T : Fin g → M := fun i =>
    f (commutatorPrefix handleA handleB i) (handleA i) +
      f (commutatorPrefix handleA handleB i * handleA i) (handleB i) +
      f (commutatorPrefix handleA handleB i * handleA i * handleB i) (handleA i)⁻¹ +
      f (commutatorPrefix handleA handleB i * handleA i * handleB i * (handleA i)⁻¹) (handleB i)⁻¹
  have key : ∀ n, n ≤ g → prefixSum f (handleWord g n) =
      ∑ i ∈ Finset.range n, if h : i < g then T ⟨i, h⟩ else 0 := by
    intro n hn
    induction n with
    | zero => simp [handleWord, prefixSum]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hn), dif_pos (show n < g from hn),
        handleWord_succ ⟨n, hn⟩]
      simp only [prefixSum_concat, ← FreeGroup.mul_mk, mk_handleWord (Nat.le_of_succ_le hn)]
      simp only [T, add_assoc]
      rfl
  rw [← handleWord_self, key g le_rfl, Finset.sum_range, handleSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]
  simp only [T]
  abel

/-- A cocycle of a free group has arbitrary values at the generators. -/
theorem exists_freeCocycle {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (R : Representation k (FreeGroup S) V) (ξ : S → V) :
    ∃ u : FreeGroup S → V, (∀ x y, u (x * y) = u x + R x (u y)) ∧
      ∀ s, u (FreeGroup.of s) = ξ s := by
  let act : FreeGroup S →* MulAut (Multiplicative V) :=
    { toFun := fun w => AddEquiv.toMultiplicative
        { toFun := R w
          invFun := R w⁻¹
          left_inv := fun z => by simp
          right_inv := fun z => by simp
          map_add' := map_add _ }
      map_one' := by
        ext z
        exact congrArg Multiplicative.ofAdd (by simp)
      map_mul' := fun v w => by
        ext z
        exact congrArg Multiplicative.ofAdd (by simp) }
  let F : FreeGroup S →* Multiplicative V ⋊[act] FreeGroup S :=
    FreeGroup.lift fun s => ⟨Multiplicative.ofAdd (ξ s), FreeGroup.of s⟩
  have hF : ∀ w, (F w).right = w := fun w => by
    refine DFunLike.congr_fun (?_ : SemidirectProduct.rightHom.comp F = MonoidHom.id _) w
    ext i
    simp [F]
  refine ⟨fun w => Multiplicative.toAdd (F w).left, fun v w => ?_, fun s => ?_⟩
  · show Multiplicative.toAdd (F (v * w)).left = _
    rw [map_mul, SemidirectProduct.mul_left, toAdd_mul, hF]
    rfl
  · simp [F]

end Word

section Pairing

variable {g n : ℕ} {d : ZMod n}

variable (n) in
/-- The skew-Hermitian matrices of trace zero. -/
def skewTraceFree : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | star X = -X ∧ Matrix.trace X = 0}
  add_mem' := fun {X Y} hX hY => ⟨by rw [star_add, hX.1, hY.1, neg_add], by
    rw [trace_add, hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := fun r X hX => ⟨by rw [star_smul, star_trivial, hX.1, smul_neg], by
    rw [trace_smul, hX.2, smul_zero]⟩

variable (n) in
/-- The real part of the trace of a product, on the skew-Hermitian matrices of trace zero. -/
def skewTraceForm : LinearMap.BilinForm ℝ (skewTraceFree n) :=
  LinearMap.mk₂ ℝ (fun X Y => (Matrix.trace (X.1 * Y.1)).re)
    (fun X X' Y => by simp [add_mul]) (fun r X Y => by simp [trace_smul])
    (fun X Y Y' => by simp [mul_add]) (fun r X Y => by simp [trace_smul])

/-- The trace form is symmetric. -/
theorem skewTraceForm_comm (X Y : skewTraceFree n) :
    skewTraceForm n X Y = skewTraceForm n Y X :=
  congrArg Complex.re (trace_mul_comm X.1 Y.1)

/-- The trace form is negative definite. -/
theorem eq_zero_of_skewTraceForm_self {X : skewTraceFree n} (h : skewTraceForm n X X = 0) :
    X = 0 := by
  have h1 : (Matrix.trace (X.1 * star X.1)).re = 0 := by
    rw [X.2.1, mul_neg, trace_neg, Complex.neg_re, neg_eq_zero]
    exact h
  have h2 : (Matrix.trace (X.1 * star X.1)).re = ∑ i, ∑ j, Complex.normSq (X.1 i j) := by
    simp [Matrix.trace, Matrix.mul_apply, Complex.mul_conj]
  rw [h2] at h1
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (X.1 i j)).1 h1 i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    Complex.normSq_nonneg (X.1 i j)).1 h3 j (Finset.mem_univ j))

variable (n) in
/-- The trace form is nondegenerate. -/
theorem nondegenerate_skewTraceForm : (skewTraceForm n).Nondegenerate :=
  ⟨fun X h => eq_zero_of_skewTraceForm_self (h X), fun X h => eq_zero_of_skewTraceForm_self (h X)⟩

variable (ρ : IrreducibleRep g n d)

/-- The value of a representation at an inverse word. -/
theorem holonomy_inv (w : FreeGroup (Fin g × Fin 2)) : ρ.holonomy w⁻¹ = star (ρ.holonomy w) := by
  simp only [IrreducibleRep.holonomy, map_inv]
  rfl

/-- The adjoint action of a representation on the skew-Hermitian matrices of trace zero. -/
def adjointAction : Representation ℝ (FreeGroup (Fin g × Fin 2)) (skewTraceFree n) where
  toFun w :=
    { toFun := fun X => ⟨ρ.holonomy w * X.1 * star (ρ.holonomy w), by
        rw [StarMul.star_mul, StarMul.star_mul, star_star, X.2.1]
        simp [mul_assoc], by
        rw [trace_mul_cycle, ← holonomy_inv, ← ρ.holonomy_mul, inv_mul_cancel]
        simpa [IrreducibleRep.holonomy] using X.2.2⟩
      map_add' := fun X Y => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun r X => Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun X => Subtype.ext (by simp [IrreducibleRep.holonomy])
  map_mul' v w := LinearMap.ext fun X => Subtype.ext (by simp [ρ.holonomy_mul, mul_assoc])

variable {ρ}

/-- The adjoint action preserves the trace form. -/
theorem skewTraceForm_adjointAction (w : FreeGroup (Fin g × Fin 2)) (X Y : skewTraceFree n) :
    skewTraceForm n (adjointAction ρ w X) (adjointAction ρ w Y) = skewTraceForm n X Y := by
  have hu : star (ρ.holonomy w) * ρ.holonomy w = 1 := mul_eq_one_comm.1 (ρ.holonomy_mul_star w)
  show (Matrix.trace (ρ.holonomy w * X.1 * star (ρ.holonomy w) *
    (ρ.holonomy w * Y.1 * star (ρ.holonomy w)))).re = (Matrix.trace (X.1 * Y.1)).re
  rw [show ρ.holonomy w * X.1 * star (ρ.holonomy w) * (ρ.holonomy w * Y.1 * star (ρ.holonomy w)) =
      ρ.holonomy w * (X.1 * Y.1) * star (ρ.holonomy w) by
    simp only [mul_assoc]; rw [← mul_assoc (star (ρ.holonomy w)), hu, one_mul],
    trace_mul_cycle, hu, one_mul]

/-- The values of a cocycle, in the skew-Hermitian matrices of trace zero. -/
def cocycleValue (c : ρ.tangentCocycles) (w : FreeGroup (Fin g × Fin 2)) : skewTraceFree n :=
  ⟨c.1 w, c.2.1 w⟩

/-- The values of a cocycle satisfy the cocycle identity. -/
theorem cocycleValue_mul (c : ρ.tangentCocycles) (v w : FreeGroup (Fin g × Fin 2)) :
    cocycleValue c (v * w) = cocycleValue c v + adjointAction ρ v (cocycleValue c w) :=
  Subtype.ext (c.2.2.1 v w)

/-- **The pairing of Atiyah and Bott** is the cup product of the cocycles evaluated on the
fundamental chain. -/
theorem atiyahBottPairing_eq_handleSum (c c' : ρ.tangentCocycles) :
    atiyahBottPairing c c' = 1 / (8 * π ^ 2) * handleSum handleA handleB fun x y =>
      skewTraceForm n (cocycleValue c x) (adjointAction ρ x (cocycleValue c' y)) := by
  set f : FreeGroup (Fin g × Fin 2) → FreeGroup (Fin g × Fin 2) → ℝ := fun x y =>
    skewTraceForm n (cocycleValue c x) (adjointAction ρ x (cocycleValue c' y)) with hf
  set f' : FreeGroup (Fin g × Fin 2) → FreeGroup (Fin g × Fin 2) → ℝ := fun x y =>
    skewTraceForm n (cocycleValue c' x) (adjointAction ρ x (cocycleValue c y)) with hf'
  let t : FreeGroup (Fin g × Fin 2) → ℝ := fun x =>
    skewTraceForm n (cocycleValue c x) (cocycleValue c' x)
  have hB := skewTraceForm_adjointAction (ρ := ρ)
  -- the pairing in terms of the letters
  have h1 : atiyahBottPairing c c' =
      1 / (16 * π ^ 2) * (prefixSum f (surfaceWord g) - prefixSum f' (surfaceWord g)) := by
    rw [atiyahBottPairing, prefixSum, prefixSum, ← Finset.sum_sub_distrib, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    set v := FreeGroup.mk ((surfaceWord g).take l)
    set w := FreeGroup.mk ((surfaceWord g).take (l + 1))
    have e : w = v * (v⁻¹ * w) := (mul_inv_cancel_left v w).symm
    have e1 := congrArg (skewTraceForm n (cocycleValue c v)) (cocycleValue_mul c' v (v⁻¹ * w))
    have e2 := congrArg (skewTraceForm n (cocycleValue c' v)) (cocycleValue_mul c v (v⁻¹ * w))
    rw [← e, map_add] at e1 e2
    rw [trace_sub, Complex.sub_re]
    have e3 := skewTraceForm_comm (cocycleValue c v) (cocycleValue c' v)
    show skewTraceForm n (cocycleValue c v) (cocycleValue c' w) -
      skewTraceForm n (cocycleValue c' v) (cocycleValue c w) = _
    rw [e1, e2, e3, hf, hf']
    ring
  -- the two cup products differ by a coboundary
  have h2 : prefixSum f (surfaceWord g) + prefixSum f' (surfaceWord g) =
      -prefixSum (fun _ y => t y) (surfaceWord g) := by
    have hs : ∀ x y, f x y + f' x y = (t (x * y) - t x) - t y := fun x y => by
      simp only [f, f', t, cocycleValue_mul, map_add, LinearMap.add_apply, hB]
      rw [skewTraceForm_comm (adjointAction ρ x (cocycleValue c y))]
      ring
    have h0 : ∀ c : ρ.tangentCocycles, cocycleValue c 1 = 0 := fun c => by
      simpa using cocycleValue_mul c 1 1
    have hR : cocycleValue c (FreeGroup.mk (surfaceWord g)) = 0 := Subtype.ext c.2.2.2
    have hsum := Finset.sum_range_sub (fun l => t (FreeGroup.mk ((surfaceWord g).take l)))
      (surfaceWord g).length
    rw [List.take_length, List.take_zero, ← FreeGroup.one_eq_mk] at hsum
    simp only [t, hR, h0, map_zero, LinearMap.zero_apply, sub_zero] at hsum
    simp only [prefixSum, ← Finset.sum_add_distrib, hs, Finset.sum_sub_distrib,
      mul_inv_cancel_left]
    simp only [← Finset.sum_sub_distrib, t]
    rw [Finset.sum_sub_distrib, hsum, zero_sub]
  have hinv : ∀ (c : ρ.tangentCocycles) x,
      cocycleValue c x⁻¹ = -adjointAction ρ x⁻¹ (cocycleValue c x) := fun c x =>
    cocycle_inv (cocycleValue_mul c) x
  have ht : ∀ x, t x⁻¹ = t x := fun x => by
    simp only [t, hinv, map_neg, LinearMap.neg_apply, neg_neg, hB]
  have hfi : ∀ x, f x x⁻¹ = -t x := fun x => by
    simp only [f, t, hinv, map_neg, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  have h3 := prefixSum_surfaceWord f
  have h4 := prefixSum_surfaceWord fun (_ : FreeGroup (Fin g × Fin 2)) y => t y
  have h5 : handleSum handleA handleB (fun (_ : FreeGroup (Fin g × Fin 2)) y => t y) =
      ∑ i : Fin g, (t (handleA i) + t (handleB i)) :=
    Finset.sum_congr rfl fun i _ => by
      dsimp only
      rw [ht, ht]
      ring
  simp only [hfi, ht, ← neg_add, Finset.sum_neg_distrib] at h3 h4
  rw [h1, eq_sub_of_add_eq' h2, h4, h5, h3]
  ring

/-- The pairing is antisymmetric. -/
theorem atiyahBottPairing_swap (c c' : ρ.tangentCocycles) :
    atiyahBottPairing c' c = -atiyahBottPairing c c' := by
  simp only [atiyahBottPairing, ← mul_neg, ← Complex.neg_re, ← Finset.sum_neg_distrib,
    ← trace_neg, neg_sub]

/-- The pairing is additive in the first cocycle. -/
theorem atiyahBottPairing_add_left (c₁ c₂ c' : ρ.tangentCocycles) :
    atiyahBottPairing (c₁ + c₂) c' = atiyahBottPairing c₁ c' + atiyahBottPairing c₂ c' := by
  simp only [atiyahBottPairing, Submodule.coe_add, Pi.add_apply, add_mul, mul_add,
    ← mul_add (1 / (16 * π ^ 2)), ← Complex.add_re, ← Finset.sum_add_distrib, trace_sub, trace_add]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The pairing is homogeneous in the first cocycle. -/
theorem atiyahBottPairing_smul_left (r : ℝ) (c c' : ρ.tangentCocycles) :
    atiyahBottPairing (r • c) c' = r * atiyahBottPairing c c' := by
  simp only [atiyahBottPairing, Submodule.coe_smul, Pi.smul_apply, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, trace_smul, ← Finset.smul_sum, Complex.smul_re]
  ring

variable (ρ) in
/-- The pairing of Atiyah and Bott as a bilinear form on the cocycles. -/
def pairingForm : LinearMap.BilinForm ℝ ρ.tangentCocycles :=
  LinearMap.mk₂ ℝ atiyahBottPairing atiyahBottPairing_add_left atiyahBottPairing_smul_left
    (fun c c₁ c₂ => by
      rw [atiyahBottPairing_swap, atiyahBottPairing_add_left, neg_add, ← atiyahBottPairing_swap,
        ← atiyahBottPairing_swap])
    (fun r c c' => by
      rw [atiyahBottPairing_swap, atiyahBottPairing_smul_left, ← mul_neg,
        ← atiyahBottPairing_swap, smul_eq_mul])

variable (ρ) in
/-- The infinitesimal conjugation by a skew-Hermitian matrix, as a cocycle. -/
def coboundary (X : skewTraceFree n) : ρ.tangentCocycles :=
  ⟨fun w => (X - adjointAction ρ w X).1, fun w => (X - adjointAction ρ w X).2, fun v w => by
    have h : X - adjointAction ρ (v * w) X =
        X - adjointAction ρ v X + adjointAction ρ v (X - adjointAction ρ w X) := by
      rw [map_mul, Module.End.mul_apply, map_sub]
      abel
    exact congrArg Subtype.val h, by
    show X.1 - ρ.holonomy _ * X.1 * star (ρ.holonomy _) = 0
    obtain ⟨s, hs⟩ : ∃ s : ℂ, ρ.holonomy (FreeGroup.mk (surfaceWord g)) = s • 1 :=
      ⟨_, ρ.holonomy_relator⟩
    have h := ρ.holonomy_mul_star (FreeGroup.mk (surfaceWord g))
    rw [show ρ.holonomy (FreeGroup.mk (surfaceWord g)) * X.1 =
      X.1 * ρ.holonomy (FreeGroup.mk (surfaceWord g)) by rw [hs]; simp, mul_assoc, h, mul_one,
      sub_self]⟩

/-- An infinitesimal conjugation pairs to zero with every cocycle. -/
theorem atiyahBottPairing_coboundary (X : skewTraceFree n) (c' : ρ.tangentCocycles) :
    atiyahBottPairing (coboundary ρ X) c' = 0 := by
  have hl : ∀ x, leftTranslated (adjointAction ρ) (cocycleValue (coboundary ρ X)) x =
      adjointAction ρ x⁻¹ X - X := fun x => by
    have h : cocycleValue (coboundary ρ X) x = X - adjointAction ρ x X := rfl
    simp [leftTranslated, h]
  have hR : relatorDifferential (adjointAction ρ) handleA handleB
      (cocycleValue c' ∘ handleA, cocycleValue c' ∘ handleB) = 0 := by
    rw [← relatorDifferential_apply_cocycle (cocycleValue_mul c'), ← mk_handleWord le_rfl,
      handleWord_self]
    exact Subtype.ext c'.2.2.2
  have h := relatorDifferential_adjoint (skewTraceForm_adjointAction (ρ := ρ))
    (a := handleA) (b := handleB) (cocycleValue c' ∘ handleA, cocycleValue c' ∘ handleB) X
  rw [hR, map_zero, LinearMap.zero_apply] at h
  rw [atiyahBottPairing_eq_handleSum, handleSum_cup (skewTraceForm_adjointAction (ρ := ρ))
    (cocycleValue_mul _) (cocycleValue_mul c')]
  simp only [hl, sub_sub_sub_cancel_right]
  refine mul_eq_zero_of_right _ (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm)
  rw [skewTraceForm_comm, skewTraceForm_comm _ (cocycleValue c' (handleB i))]
  rfl

/-- A cocycle is determined by its values at the generators. -/
theorem tangentCocycles_ext {c c' : ρ.tangentCocycles}
    (h : ∀ x, c.1 (FreeGroup.of x) = c'.1 (FreeGroup.of x)) : c = c' := by
  have h1 : ∀ w, cocycleValue c w = cocycleValue c' w := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => rw [cocycle_one (cocycleValue_mul c), cocycle_one (cocycleValue_mul c')]
    | of x => exact Subtype.ext (h x)
    | inv_of x hx =>
      rw [cocycle_inv (cocycleValue_mul c), cocycle_inv (cocycleValue_mul c'), hx]
    | mul v w hv hw => rw [cocycleValue_mul, cocycleValue_mul, hv, hw]
  exact Subtype.ext (funext fun w => congrArg Subtype.val (h1 w))

variable (ρ) in
/-- Every solution of the linearised relation is the tuple of values of a cocycle. -/
theorem exists_tangentCocycle (ξ : (Fin g → skewTraceFree n) × (Fin g → skewTraceFree n))
    (hξ : relatorDifferential (adjointAction ρ) handleA handleB ξ = 0) :
    ∃ c : ρ.tangentCocycles, ∀ i, cocycleValue c (handleA i) = ξ.1 i ∧
      cocycleValue c (handleB i) = ξ.2 i := by
  obtain ⟨u, hu, hux⟩ := exists_freeCocycle (adjointAction ρ)
    fun x : Fin g × Fin 2 => if x.2 = 0 then ξ.1 x.1 else ξ.2 x.1
  have hA : ∀ i, u (handleA i) = ξ.1 i := fun i => hux (i, 0)
  have hB : ∀ i, u (handleB i) = ξ.2 i := fun i => hux (i, 1)
  refine ⟨⟨fun w => (u w).1, fun w => (u w).2, fun v w => congrArg Subtype.val (hu v w), ?_⟩,
    fun i => ⟨hA i, hB i⟩⟩
  have h : (u ∘ handleA, u ∘ handleB) = ξ := Prod.ext (funext hA) (funext hB)
  have hR := relatorDifferential_apply_cocycle hu (a := handleA) (b := handleB)
  rw [h, hξ, ← mk_handleWord le_rfl, handleWord_self] at hR
  exact congrArg Subtype.val hR

/-- **A cocycle that pairs to zero with every cocycle is an infinitesimal conjugation.** -/
theorem exists_coboundary_of_atiyahBottPairing_eq_zero {c : ρ.tangentCocycles}
    (h : ∀ c', atiyahBottPairing c c' = 0) : ∃ X : skewTraceFree n, c = coboundary ρ X := by
  obtain ⟨z, hz⟩ := exists_coboundary_of_handleSum_cup_eq_zero
    (skewTraceForm_adjointAction (ρ := ρ)) (nondegenerate_skewTraceForm n) skewTraceForm_comm
    (cocycleValue_mul c) (a := handleA) (b := handleB) fun ξ hξ => by
      obtain ⟨c', hc'⟩ := exists_tangentCocycle ρ ξ hξ
      have h1 := h c'
      rw [atiyahBottPairing_eq_handleSum, handleSum_cup (skewTraceForm_adjointAction (ρ := ρ))
        (cocycleValue_mul c) (cocycleValue_mul c')] at h1
      simp only [hc'] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by positivity)
  refine ⟨-z, tangentCocycles_ext fun x => ?_⟩
  have hx : cocycleValue c (FreeGroup.of x) = -z - adjointAction ρ (FreeGroup.of x) (-z) := by
    rw [map_neg, sub_neg_eq_add, neg_add_eq_sub]
    obtain ⟨i, k⟩ := x
    fin_cases k
    · exact (hz i).1
    · exact (hz i).2
  exact congrArg Subtype.val hx

end Pairing

end FurtherTheory.Faithful
