import Canon.Lemmas.KLR.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Pi

/-!
# Examples of Khovanov–Lauda–Rouquier algebras

Small cases and representations used to show that elements of `KLRAlgebra Q ν` do not vanish:
`R(0) = k`, `R(i) = k[x]`, a representation of `R(2i)` by `2 × 2` matrices, the relations
(2.16) of Khovanov and Lauda for a graph, and a representation on functions on sequences when
the entries of `ν` are pairwise different.
-/

section PartExamples

/-!
## The smallest Khovanov–Lauda–Rouquier algebras

`R(0) = k`, `R(i) = k[x]`, a representation of `R(2i)` on `k²`, and the value of a double
crossing for the matrix of a graph.
-/

universe u v

open Finset

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

section Zero

theorem forall_eq_zero : ∀ x ∈ (0 : Multiset I), ∀ y ∈ (0 : Multiset I), x = y :=
  fun x hx => absurd hx (Multiset.notMem_zero x)

theorem not_fin_zero (a : Fin (Multiset.card (0 : Multiset I))) : False := by
  have := a.2
  simp at this

theorem not_fin_zero_pred (a : Fin (Multiset.card (0 : Multiset I) - 1)) : False := by
  have := a.2
  simp at this

/-- The homomorphism `R(0) → k`. -/
noncomputable def toBase : KLRAlgebra Q (0 : Multiset I) →ₐ[k] k :=
  liftNil Q forall_eq_zero (fun a => (not_fin_zero a).elim) (fun a => (not_fin_zero_pred a).elim)
    (fun a => (not_fin_zero a).elim) (fun a => (not_fin_zero_pred a).elim)
    (fun a => (not_fin_zero_pred a).elim) (fun a => (not_fin_zero_pred a).elim)
    (fun a => (not_fin_zero_pred a).elim) (fun a => (not_fin_zero_pred a).elim)
    (fun a => (not_fin_zero_pred a).elim)

/-- `R(0) = k`: the structure map of `R(0)` is bijective. -/
theorem algebraMap_zero_bijective :
    Function.Bijective (algebraMap k (KLRAlgebra Q (0 : Multiset I))) := by
  constructor
  · intro c d h
    have := congrArg (toBase Q) h
    simpa using this
  · intro x
    have hx : x ∈ (⊥ : Subalgebra k (KLRAlgebra Q (0 : Multiset I))) :=
      mem_of_generators Q ⊥
        (fun s => by rw [idem_eq_one_of_forall_eq Q forall_eq_zero]; exact Subalgebra.one_mem _)
        (fun a => (not_fin_zero a).elim) (fun a => (not_fin_zero_pred a).elim) x
    exact Algebra.mem_bot.1 hx

end Zero

section One

variable (i : I)

theorem forall_eq_singleton : ∀ x ∈ ({i} : Multiset I), ∀ y ∈ ({i} : Multiset I), x = y :=
  fun _ hx _ hy => (Multiset.mem_singleton.1 hx).trans (Multiset.mem_singleton.1 hy).symm

theorem not_fin_singleton (a : Fin (Multiset.card ({i} : Multiset I) - 1)) : False := by
  have := a.2
  simp at this

/-- The homomorphism `R(i) → k[x]` sending the dot to `x`. -/
noncomputable def toPolynomial : KLRAlgebra Q ({i} : Multiset I) →ₐ[k] Polynomial k :=
  liftNil Q (forall_eq_singleton i) (fun _ => Polynomial.X) (fun _ => 0)
    (fun _ _ => rfl) (fun _ => zero_mul 0) (fun _ _ _ => rfl)
    (fun a => (not_fin_singleton i a).elim) (fun a => (not_fin_singleton i a).elim)
    (fun a => (not_fin_singleton i a).elim) (fun a => (not_fin_singleton i a).elim)

/-- `R(i) = k[x]`: evaluation of polynomials at the dot is bijective. -/
theorem aeval_dot_bijective (a : Fin (Multiset.card ({i} : Multiset I)))
    (s : Seq ({i} : Multiset I)) :
    Function.Bijective (Polynomial.aeval (dot Q a s) : Polynomial k → KLRAlgebra Q {i}) := by
  constructor
  · intro p q h
    have := congrArg (toPolynomial Q i) h
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at this
    simpa [toPolynomial] using this
  · intro x
    have hx : x ∈ (Polynomial.aeval (dot Q a s) : Polynomial k →ₐ[k] KLRAlgebra Q {i}).range :=
      mem_of_generators Q _
        (fun s' => by
          rw [idem_eq_one_of_forall_eq Q (forall_eq_singleton i)]; exact Subalgebra.one_mem _)
        (fun a' s' => by
          have hs : s' = s := (Seq.subsingleton_of_forall_eq (forall_eq_singleton i)).elim _ _
          have ha : a' = a := Fin.ext (by
            have h1 := a.2; have h2 := a'.2
            simp only [Multiset.card_singleton] at h1 h2
            omega)
          rw [hs, ha]
          exact ⟨Polynomial.X, by simp⟩)
        (fun a' => (not_fin_singleton i a').elim) x
    exact hx

end One

section Two

variable (i : I)

theorem forall_eq_pair : ∀ x ∈ ({i, i} : Multiset I), ∀ y ∈ ({i, i} : Multiset I), x = y := by
  intro x hx y hy
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self]
    at hx hy
  rw [hx, hy]

theorem card_pair : Multiset.card ({i, i} : Multiset I) = 2 := rfl

/-- The matrix of the divided difference operator on the coinvariants of two variables. -/
def nilT : Matrix (Fin 2) (Fin 2) k := !![0, 1; 0, 0]

/-- The matrix of multiplication by the first variable on the coinvariants of two variables. -/
def nilX : Matrix (Fin 2) (Fin 2) k := !![0, 0; 1, 0]

theorem nilT_mul_nilT : (nilT : Matrix (Fin 2) (Fin 2) k) * nilT = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [nilT, Matrix.mul_apply, Fin.sum_univ_two]

theorem nilX_mul_nilX : (nilX : Matrix (Fin 2) (Fin 2) k) * nilX = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [nilX, Matrix.mul_apply, Fin.sum_univ_two]

theorem nilT_mul_nilX : (nilT : Matrix (Fin 2) (Fin 2) k) * nilX = -nilX * nilT + 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [nilT, nilX, Matrix.mul_apply, Fin.sum_univ_two]

theorem nilT_mul_neg_nilX : (nilT : Matrix (Fin 2) (Fin 2) k) * -nilX + 1 = nilX * nilT := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [nilT, nilX, Matrix.mul_apply, Fin.sum_univ_two]

/-- The representation of `R(2i)` on `k²` (the coinvariants `k[x₁, x₂] / (x₁ + x₂, x₁ x₂)` with
basis `1`, `x₁`): the crossing acts as the divided difference, the dots as `x₁` and
`x₂ = -x₁`. -/
noncomputable def nilRep : KLRAlgebra Q ({i, i} : Multiset I) →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  liftNil Q (forall_eq_pair i) (fun a => if a.1 = 0 then nilX else -nilX) (fun _ => nilT)
    (fun a b => by split_ifs <;> simp [nilX_mul_nilX])
    (fun _ => nilT_mul_nilT)
    (fun a b h => by
      exfalso; have ha := a.2; have hb := b.2; have hc := card_pair i; omega)
    (fun a b h1 h2 => by
      exfalso
      have ha := a.2; have hb := b.2; have hc := card_pair i
      by_cases h : b.1 = 0
      · exact h1 (Fin.ext (by simp only [lo_val]; omega))
      · exact h2 (Fin.ext (by simp only [hi_val]; omega)))
    (fun a => by
      have ha := a.2
      have hc := card_pair i
      have h0 : (lo a : Fin (Multiset.card ({i, i} : Multiset I))).1 = 0 := by
        simp only [lo_val]; omega
      have h1 : (hi a : Fin (Multiset.card ({i, i} : Multiset I))).1 ≠ 0 := by
        simp only [hi_val]; omega
      rw [if_pos h0, if_neg h1]
      exact nilT_mul_nilX)
    (fun a => by
      have ha := a.2
      have hc := card_pair i
      have h0 : (lo a : Fin (Multiset.card ({i, i} : Multiset I))).1 = 0 := by
        simp only [lo_val]; omega
      have h1 : (hi a : Fin (Multiset.card ({i, i} : Multiset I))).1 ≠ 0 := by
        simp only [hi_val]; omega
      rw [if_pos h0, if_neg h1]
      exact nilT_mul_neg_nilX)
    (fun a b h => by
      exfalso; have ha := a.2; have hb := b.2; have hc := card_pair i; omega)

@[simp]
theorem nilRep_idem (s : Seq ({i, i} : Multiset I)) : nilRep Q i (idem Q s) = 1 :=
  liftNil_idem ..

@[simp]
theorem nilRep_cross (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    (s : Seq ({i, i} : Multiset I)) : nilRep Q i (cross Q a s) = nilT :=
  liftNil_cross ..

theorem nilRep_dot (a : Fin (Multiset.card ({i, i} : Multiset I)))
    (s : Seq ({i, i} : Multiset I)) :
    nilRep Q i (dot Q a s) = if a.1 = 0 then nilX else -nilX :=
  liftNil_dot ..

/-- In `R(2i)` the idempotent `1_{ii}` is not zero. -/
theorem idem_pair_ne_zero [Nontrivial k] (s : Seq ({i, i} : Multiset I)) : idem Q s ≠ 0 := by
  intro h
  have := congrArg (nilRep Q i) h
  rw [nilRep_idem, map_zero] at this
  exact one_ne_zero this

/-- In `R(2i)` the crossing is not zero. -/
theorem cross_pair_ne_zero [Nontrivial k] (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    (s : Seq ({i, i} : Multiset I)) : cross Q a s ≠ 0 := by
  intro h
  have := congrArg (nilRep Q i) h
  rw [nilRep_cross, map_zero] at this
  have h2 := congrFun (congrFun this 0) 1
  simp [nilT] at h2

end Two

section Graph

variable (G : SimpleGraph I) {ν : Multiset I}

/-- A double crossing of strands of the same colour vanishes, for the matrix of a graph. -/
theorem cross_mul_cross_graph_of_eq {a : Fin (Multiset.card ν - 1)} {s : Seq ν}
    (h : s (lo a) = s (hi a)) :
    cross (graphDatum (k := k) G) a (s.swap a) * cross (graphDatum G) a s = 0 :=
  cross_mul_cross_of_eq _ h

/-- A double crossing of strands whose colours are not joined by an edge is `1_i`. -/
theorem cross_mul_cross_graph_of_not_adj {a : Fin (Multiset.card ν - 1)} {s : Seq ν}
    (h : s (lo a) ≠ s (hi a)) (h' : ¬ G.Adj (s (lo a)) (s (hi a))) :
    cross (graphDatum (k := k) G) a (s.swap a) * cross (graphDatum G) a s =
      idem (graphDatum G) s := by
  rw [cross_mul_cross_of_ne _ h]
  simp [graphDatum, h, h']

/-- A double crossing of strands whose colours are joined by an edge is `x_a + x_{a+1}`. -/
theorem cross_mul_cross_graph_of_adj {a : Fin (Multiset.card ν - 1)} {s : Seq ν}
    (h : G.Adj (s (lo a)) (s (hi a))) :
    cross (graphDatum (k := k) G) a (s.swap a) * cross (graphDatum G) a s =
      dot (graphDatum G) (lo a) s + dot (graphDatum G) (hi a) s := by
  rw [cross_mul_cross_of_ne _ h.ne]
  simp [graphDatum, h.ne, h, evalTwo_add]

end Graph

end KLRAlgebra

end PartExamples

section PartPermRep

/-!
## Khovanov–Lauda–Rouquier algebras of pairwise different colours

If `ν` has no repeated element and `Q i j = 1` for all `i ≠ j`, the algebra `KLRAlgebra Q ν`
acts on the functions on `Seq ν`: `1_s` is the projection to the coordinate `s`, the crossings
permute the coordinates and the dots act by zero (`KLRAlgebra.permRep`). In particular no `1_s`
and no product of two crossings vanishes.
-/

universe u v

open Finset

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

open Classical in
/-- The projection of the functions on `Seq ν` to the coordinate `s`. -/
noncomputable def coordProj (s : Seq ν) : Module.End k (Seq ν → k) :=
  (LinearMap.single k (fun _ : Seq ν => k) s).comp (LinearMap.proj s)

/-- The permutation of the coordinates of the functions on `Seq ν` given by `Seq.swap a`. -/
noncomputable def coordSwap (a : Fin (Multiset.card ν - 1)) : Module.End k (Seq ν → k) :=
  LinearMap.funLeft k k (Seq.swap a)

open Classical in
theorem coordProj_apply (s : Seq ν) (g : Seq ν → k) (t : Seq ν) :
    coordProj s g t = if t = s then g s else 0 := by
  simp [coordProj, Pi.single_apply]

theorem coordSwap_apply (a : Fin (Multiset.card ν - 1)) (g : Seq ν → k) (t : Seq ν) :
    coordSwap a g t = g (t.swap a) := rfl

theorem coordProj_mul_self (s : Seq ν) : (coordProj s : Module.End k (Seq ν → k)) * coordProj s =
    coordProj s := by
  classical
  refine LinearMap.ext fun g => funext fun t => ?_
  simp only [Module.End.mul_apply, coordProj_apply]
  split_ifs <;> rfl

theorem coordProj_mul_of_ne {s t : Seq ν} (h : s ≠ t) :
    (coordProj s : Module.End k (Seq ν → k)) * coordProj t = 0 := by
  classical
  refine LinearMap.ext fun g => funext fun u => ?_
  simp only [Module.End.mul_apply, coordProj_apply, LinearMap.zero_apply, Pi.zero_apply]
  split_ifs with h1 <;> rfl

theorem sum_coordProj : ∑ s : Seq ν, (coordProj s : Module.End k (Seq ν → k)) = 1 := by
  classical
  refine LinearMap.ext fun g => funext fun t => ?_
  simp only [LinearMap.sum_apply, Finset.sum_apply, coordProj_apply, Module.End.one_apply]
  rw [Finset.sum_eq_single t (fun s _ hs => if_neg (Ne.symm hs))
    (fun h => absurd (Finset.mem_univ t) h), if_pos rfl]

theorem coordSwap_mul_coordProj (a : Fin (Multiset.card ν - 1)) (s : Seq ν) :
    (coordSwap a : Module.End k (Seq ν → k)) * coordProj s = coordProj
        (s.swap a) * coordSwap a := by
  classical
  refine LinearMap.ext fun g => funext fun t => ?_
  simp only [Module.End.mul_apply, coordProj_apply, coordSwap_apply, Seq.swap_swap]
  by_cases h : t = s.swap a
  · rw [if_pos h, if_pos (by rw [h, Seq.swap_swap])]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h', Seq.swap_swap]))]

theorem coordSwap_mul_self (a : Fin (Multiset.card ν - 1)) :
    (coordSwap a : Module.End k (Seq ν → k)) * coordSwap a = 1 := by
  refine LinearMap.ext fun g => funext fun t => ?_
  simp only [Module.End.mul_apply, coordSwap_apply, Seq.swap_swap, Module.End.one_apply]

variable (hν : ν.Nodup) (hQ : ∀ i j, i ≠ j → Q i j = 1)

include hν hQ in
theorem permRep_rel ⦃p q : FreeAlgebra k (Gen ν)⦄ (h : Rel Q ν p q) :
    FreeAlgebra.lift k (genMap (fun s : Seq ν => (coordProj s : Module.End k (Seq ν → k)))
      (fun _ => 0) coordSwap) p =
    FreeAlgebra.lift k (genMap (fun s : Seq ν => (coordProj s : Module.End k (Seq ν → k)))
      (fun _ => 0) coordSwap) q := by
  have inj : ∀ (s : Seq ν) (a : Fin (Multiset.card ν - 1)), s (lo a) ≠ s (hi a) := fun s a h' =>
    lo_ne_hi a (Seq.injective_of_nodup hν s h')
  have := genMap_rel Q (fun s : Seq ν => (coordProj s : Module.End k (Seq ν → k)))
    (fun _ => 0) coordSwap 1 coordProj_mul_self (fun _ _ h' => coordProj_mul_of_ne h')
    sum_coordProj (fun _ _ => by rw [zero_mul, mul_zero]) coordSwap_mul_coordProj
    (fun _ _ _ => rfl) (fun a s h' => absurd h' (inj s a))
    (fun a s h' => by rw [hQ _ _ h', evalTwo_one, coordSwap_mul_self, one_mul])
    (fun a b s h' => by
      congr 1
      refine LinearMap.ext fun g => funext fun t => ?_
      simp only [Module.End.mul_apply, coordSwap_apply, Seq.swap_swap_far h'])
    (fun _ _ _ _ _ => by rw [mul_zero, zero_mul, zero_mul, zero_mul])
    (fun _ _ _ => by rw [mul_zero, zero_mul, zero_mul, zero_mul])
    (fun _ _ _ => by rw [mul_zero, zero_mul, zero_mul, zero_mul])
    (fun a s h' => absurd h' (inj s a)) (fun a s h' => absurd h' (inj s a))
    (fun a b s h' _ => by
      congr 1
      refine LinearMap.ext fun g => funext fun t => ?_
      simp only [Module.End.mul_apply, coordSwap_apply, Seq.swap_braid h'])
    (fun a b s h' h1 _ => by
      exfalso
      have := Seq.injective_of_nodup hν s h1
      have := congrArg Fin.val this
      simp only [lo_val, hi_val] at this
      omega) h
  simpa using this

/-- The representation of `KLRAlgebra Q ν` on the functions on `Seq ν`, for `ν` without repeated
elements and `Q i j = 1` for `i ≠ j`. -/
noncomputable def permRep : KLRAlgebra Q ν →ₐ[k] Module.End k (Seq ν → k) :=
  lift Q _ (permRep_rel Q hν hQ)

@[simp]
theorem permRep_idem (s : Seq ν) : permRep Q hν hQ (idem Q s) = coordProj s := by
  simp [permRep, genMap]

@[simp]
theorem permRep_cross (a : Fin (Multiset.card ν - 1)) (s : Seq ν) :
    permRep Q hν hQ (cross Q a s) = coordSwap a * coordProj s := by
  simp [permRep, genMap]

include hν hQ in
/-- For pairwise different colours with `Q i j = 1`, no product of two crossings vanishes. -/
theorem cross_mul_cross_ne_zero_of_nodup [Nontrivial k] (a b : Fin (Multiset.card ν - 1))
    (s : Seq ν) : cross Q a (s.swap b) * cross Q b s ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (permRep Q hν hQ) h
  rw [map_mul, permRep_cross, permRep_cross, map_zero] at h1
  have h2 := congrFun (congrArg (fun f : Module.End k (Seq ν → k) => f (Pi.single s 1)) h1)
    ((s.swap b).swap a)
  simp only [Module.End.mul_apply, coordSwap_apply, coordProj_apply, Seq.swap_swap, if_true,
    Pi.single_eq_same, LinearMap.zero_apply, Pi.zero_apply] at h2
  exact one_ne_zero h2

include hν hQ in
/-- For pairwise different colours with `Q i j = 1`, no idempotent `1_s` vanishes. -/
theorem idem_ne_zero_of_nodup [Nontrivial k] (s : Seq ν) : idem Q s ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (permRep Q hν hQ) h
  rw [permRep_idem, map_zero] at h1
  have h2 := congrFun (congrArg (fun f : Module.End k (Seq ν → k) => f (Pi.single s 1)) h1) s
  simp only [coordProj_apply, if_true, Pi.single_eq_same, LinearMap.zero_apply,
    Pi.zero_apply] at h2
  exact one_ne_zero h2

end KLRAlgebra

end PartPermRep
