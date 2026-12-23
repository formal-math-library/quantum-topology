/-
Computation rules for the morphisms of type DA bimodules.
-/
import Canon.Lemmas.BorderedKnot.Duality.BarWords
import Canon.Lemmas.BorderedKnot.Duality.Convolution
import Canon.Published2.DABimodule.Morphism

/-!
# Computation rules for the morphisms of type DA bimodules

Composition of morphisms is associative and additive, the identity is neutral, and the differential
is a derivation.

## Main results

* `Published2.DABimodule.comp_assoc`, `Published2.DABimodule.identity_comp`,
  `Published2.DABimodule.comp_identity`
* `Published2.DABimodule.differential_comp`: the differential of a composite.
-/

namespace Published2.DABimodule

open BorderedKnot SliceAlgebra DAOperations Coefficients

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {X Y Z W : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- Idempotents are idempotent. -/
theorem idempotent_mul_self {m k : ℕ} {S : Finset ℕ} (s : IdemState m k) :
    (idempotent s : SliceAlgebra m k S) * idempotent s = idempotent s := by
  refine idem_mul_of_left fun p hp => ?_
  by_contra hne
  refine hp (Finsupp.single_eq_of_ne fun he => hne ?_)
  rw [he]
  rfl

/-- A value of a morphism is fixed by the idempotents of its generators. -/
theorem idem_mul {h : MapFamily X Y} (hh : h ∈ morphisms X Y) (x as y) :
    idempotent (X.left x) * h x as y = h x as y ∧ h x as y * idempotent (Y.left y) = h x as y := by
  have h2 := (hh x as y).2
  constructor
  · rw [← h2, ← mul_assoc, ← mul_assoc, idempotent_mul_self]
  · rw [← h2, mul_assoc, idempotent_mul_self]

/-- The composite of two morphisms is a morphism. -/
theorem comp_mem {f : MapFamily X Y} {g : MapFamily Y Z} (hf : f ∈ morphisms X Y)
    (hg : g ∈ morphisms Y Z) : comp g f ∈ morphisms X Z := by
  intro x as z
  constructor
  · intro hne
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [← List.take_append_drop j as]
    exact Duality.composable_append_iff.2 ⟨_, (hf _ _ _).1 (left_ne_zero_of_mul hy),
      (hg _ _ _).1 (right_ne_zero_of_mul hy)⟩
  · simp only [comp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, (idem_mul hf _ _ _).1, mul_assoc, (idem_mul hg _ _ _).2]

/-- The identity is neutral on the left. -/
theorem identity_comp {f : MapFamily X Y} (hf : f ∈ morphisms X Y) : comp (identity Y) f = f := by
  classical
  funext x as y
  unfold comp
  rw [Finset.sum_eq_single as.length, Finset.sum_eq_single y]
  · rw [List.take_length, List.drop_length, identity, if_pos ⟨rfl, rfl⟩]
    exact (idem_mul hf _ _ _).2
  · intro z _ hz
    rw [identity, if_neg fun h => hz h.2, mul_zero]
  · simp
  · intro j hj hne
    have hd : as.drop j ≠ [] := fun h0 => by
      have h1 := List.drop_eq_nil_iff.1 h0
      have h2 := Finset.mem_range.1 hj
      omega
    exact Finset.sum_eq_zero fun z _ => by rw [identity, if_neg fun h => hd h.1, mul_zero]
  · simp

/-- The identity is neutral on the right. -/
theorem comp_identity {f : MapFamily X Y} (hf : f ∈ morphisms X Y) : comp f (identity X) = f := by
  classical
  funext x as y
  unfold comp
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single x]
  · rw [List.take_zero, List.drop_zero, identity, if_pos ⟨rfl, rfl⟩]
    exact (idem_mul hf _ _ _).1
  · intro z _ hz
    rw [identity, if_neg fun h => hz h.2.symm, zero_mul]
  · simp
  · intro j hj hne
    have hd : as.take j ≠ [] := fun h0 => by
      rcases List.take_eq_nil_iff.1 h0 with h1 | h1
      · exact hne h1
      · have h2 := Finset.mem_range.1 hj
        simp [h1] at h2
        exact hne h2
    exact Finset.sum_eq_zero fun z _ => by rw [identity, if_neg fun h => hd h.1, zero_mul]
  · simp

/-- Composition is associative. -/
theorem comp_assoc (h : MapFamily Z W) (g : MapFamily Y Z) (f : MapFamily X Y) :
    comp h (comp g f) = comp (comp h g) f := by
  funext x as w
  let T : ℕ → ℕ → SliceAlgebra m₂ k₂ S₂ := fun i j => ∑ y : Y.Gen, ∑ z : Z.Gen,
    f x (as.take i) y * g y ((as.drop i).take (j - i)) z * h z (as.drop j) w
  have h1 : comp h (comp g f) x as w =
      ∑ j ∈ Finset.range (as.length + 1), ∑ i ∈ Finset.range (j + 1), T i j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ as.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [comp, Finset.sum_mul, List.length_take, min_eq_left hj']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Finset.sum_comm]
    simp only [T, List.take_take, min_eq_left hi', List.drop_take]
  have h2 : comp (comp h g) f x as w =
      ∑ i ∈ Finset.range (as.length + 1), ∑ k ∈ Finset.range (as.length - i + 1), T i (i + k) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [comp, Finset.mul_sum, List.length_drop]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [T, List.drop_drop, Nat.add_sub_cancel_left, mul_assoc]
  rw [h1, h2]
  clear_value T
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 - p.2⟩) (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨a, b⟩ hab
    simp only [Finset.mem_sigma, Finset.mem_range] at hab ⊢
  · omega
  · omega
  · rw [Nat.add_sub_cancel' (by omega)]
  · rw [Nat.add_sub_cancel_left]
  · rw [Nat.add_sub_cancel' (by omega)]

/-- The part of the differential which comes from the algebras in terms of the bar differential. -/
theorem boundary_apply (h : MapFamily X Y) (x as y) : boundary h x as y =
    Duality.boundary (fun (_ : Unit) w (_ : Unit) => h x w y) () as () := by
  have hext : ∀ (f : PureElement m₁ k₁ S₁ → SliceAlgebra m₂ k₂ S₂) (a : SliceAlgebra m₁ k₁ S₁),
      toFinsupp (extend f a) = spread (fun b => toFinsupp (f b)) (toFinsupp a) := fun f a => by
    induction a using SliceAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single p r => simp [map_smul, spread, Finsupp.linearCombination_single]
  refine toFinsupp.injective ?_
  simp only [boundary, Duality.boundary, map_add, Duality.evalAt_eq_spread, barD,
    spread_dList_eq_sum, spread_pList_eq_sum, hext, map_sum]
  simp only [diffCoef, mulCoef, mul_def, mulHom_basisElem]
  abel

/-- The part of the differential which comes from the algebras is a derivation. -/
theorem boundary_comp (g : MapFamily Y Z) (f : MapFamily X Y) :
    boundary (comp g f) = comp (boundary g) f + comp g (boundary f) := by
  funext x as z
  have h1 : (fun (_ : Unit) w (_ : Unit) => comp g f x w z) = ∑ y : Y.Gen, Duality.compose
      (fun (_ : Unit) w (_ : Unit) => f x w y) (fun (_ : Unit) w (_ : Unit) => g y w z) := by
    funext _ w _
    simp only [comp, Finset.sum_apply, Duality.compose, splitSum_eq_sum, Finset.univ_unique,
      Finset.sum_singleton]
    exact Finset.sum_comm
  have h2 : ∀ φ : Y.Gen → Duality.Family Unit m₂ k₂ S₂ m₁ k₁ S₁,
      Duality.boundary (∑ y, φ y) = ∑ y, Duality.boundary (φ y) := fun φ =>
    map_sum (AddMonoidHom.mk' Duality.boundary Duality.boundary_add) φ _
  rw [boundary_apply, h1, h2]
  simp only [Duality.boundary_compose]
  simp only [Finset.sum_apply, Pi.add_apply, comp, boundary_apply, Duality.compose, splitSum_eq_sum,
    Finset.univ_unique, Finset.sum_singleton, Finset.sum_add_distrib]
  rw [Finset.sum_comm, add_comm]
  congr 1
  exact Finset.sum_comm

/-- The coefficients have characteristic two. -/
theorem add_self (h : MapFamily X Y) : h + h = 0 := by
  funext x as y
  exact ZModModule.add_self _

/-- The part of the differential which comes from the algebras is additive. -/
theorem boundary_add (h h' : MapFamily X Y) : boundary (h + h') = boundary h + boundary h' := by
  funext x as y
  have h1 := congrFun (congrFun (congrFun (Duality.boundary_add
    (fun (_ : Unit) w (_ : Unit) => h x w y) (fun (_ : Unit) w (_ : Unit) => h' x w y)) ()) as) ()
  simp only [Pi.add_apply, boundary_apply] at h1 ⊢
  exact h1

/-- Composition is additive in the morphism that acts first. -/
theorem comp_add (g : MapFamily Y Z) (f f' : MapFamily X Y) :
    comp g (f + f') = comp g f + comp g f' := by
  funext x as z
  simp only [comp, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Composition is additive in the morphism that acts second. -/
theorem add_comp (g g' : MapFamily Y Z) (f : MapFamily X Y) :
    comp (g + g') f = comp g f + comp g' f := by
  funext x as z
  simp only [comp, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The differential is a derivation. -/
theorem differential_comp (g : MapFamily Y Z) (f : MapFamily X Y) :
    differential (comp g f) = comp (differential g) f + comp g (differential f) := by
  unfold differential
  simp only [boundary_comp, comp_add, add_comp, comp_assoc]
  generalize comp (comp g Y.op) f = a, comp (boundary g) f = b, comp g (boundary f) = c,
    comp (comp g f) X.op = d, comp (comp Z.op g) f = e
  have h2 : b + a + e + (c + d + a) = b + c + d + e + (a + a) := by abel
  rw [h2, add_self, add_zero]

/-- Composites with the zero morphism vanish. -/
theorem comp_zero (g : MapFamily Y Z) : comp g (0 : MapFamily X Y) = 0 := by
  funext x as z
  simp [comp]

/-- Composites with the zero morphism vanish. -/
theorem zero_comp (f : MapFamily X Y) : comp (0 : MapFamily Y Z) f = 0 := by
  funext x as z
  simp [comp]

/-- The differential is additive. -/
theorem differential_add (h h' : MapFamily X Y) :
    differential (h + h') = differential h + differential h' := by
  simp only [differential, boundary_add, comp_add, add_comp]
  abel

end Published2.DABimodule
