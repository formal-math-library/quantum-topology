/-
The two checkerboard forms of a diagram with any determinant.
-/
import Canon.Lemmas.Diagram.CheckerState
import Canon.Lemmas.Goeritz.ResolveSignature
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The two checkerboard forms of any diagram

A checkerboard colouring of a diagram gives two graphs with one edge at each crossing.  The
differences of the values of a function along the edges give two spaces of functions on the
crossings; their dimensions add up to the number of crossings, by planarity, and they are
orthogonal for the diagonal form of the weights of one colour, which restricts to the form of one
graph on the first space and to the opposite of that of the other graph on the second.  So the
signature of one graph exceeds that of the other by the sum of its weights, also when the
determinant of the diagram is zero.

## Main results

* `Goeritz.sig_eq_add_of_orthogonal`: two orthogonal subspaces of complementary dimensions;
* `Goeritz.checkerSig_sub_checkerSig_not_eq_sum`: the two checkerboard signatures;
* `Goeritz.exists_cutMap_eq`: what is orthogonal to the differences along one graph is a
  difference along the other, over any field;
* `Goeritz.cornerSig_eq_sum_sub_checkerSig`: the corner signature from one graph.
-/

open Diagram QuadraticMap Module Function

namespace Goeritz

section Orthogonal

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Two orthogonal subspaces bound the largest dimension of a positive definite subspace by the
parts of the first that are not positive and the negative part of the second. -/
theorem sigPos_add_le_of_orthogonal (Q : QuadraticForm ℝ V) (C₁ C₂ : Submodule ℝ V)
    (h : ∀ x ∈ C₁, ∀ y ∈ C₂, polar Q x y = 0) :
    sigPos Q + sigNeg (Q.restrict C₁) + finrank ℝ (Q.restrict C₁).radical +
      sigNeg (Q.restrict C₂) ≤ finrank ℝ V := by
  obtain ⟨N₁, hN₁, hneg₁⟩ := exists_finrank_eq_sigNeg_and_negDef (Q.restrict C₁)
  obtain ⟨N₂, hN₂, hneg₂⟩ := exists_finrank_eq_sigNeg_and_negDef (Q.restrict C₂)
  set R₁ := (Q.restrict C₁).radical
  have hrad : ∀ (a : C₁), ∀ r ∈ R₁, Q.restrict C₁ (a + r) = Q.restrict C₁ a := by
    intro a r hr
    rw [QuadraticMap.map_add (Q.restrict C₁), hr.1,
      show polar (Q.restrict C₁) a r = 0 by
        rw [polar_comm]; exact LinearMap.congr_fun hr.2 a]
    simp
  have hdisj : Disjoint N₁ R₁ := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    by_contra hne
    have := hneg₁ ⟨x, hx⟩ (by simpa using hne)
    simp only [restrict_apply, _root_.neg_apply] at this
    have h0 : Q.restrict C₁ x = 0 := hx'.1
    rw [restrict_apply] at h0
    linarith
  let f : (N₁ ⊔ R₁ : Submodule ℝ C₁) × N₂ →ₗ[ℝ] V :=
    (C₁.subtype.comp (N₁ ⊔ R₁).subtype).coprod (C₂.subtype.comp N₂.subtype)
  have hle : ∀ a : (N₁ ⊔ R₁ : Submodule ℝ C₁), Q ((a : C₁) : V) ≤ 0 := by
    rintro ⟨a, ha⟩
    obtain ⟨m, hm, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
    have e := hrad m r hr
    simp only [restrict_apply] at e
    rw [e]
    by_cases h0 : m = 0
    · simp [h0]
    · have := hneg₁ ⟨m, hm⟩ (by simpa using h0)
      simp only [restrict_apply, _root_.neg_apply] at this
      linarith
  have hle₂ : ∀ b : N₂, b ≠ 0 → Q ((b : C₂) : V) < 0 := by
    intro b hb
    have := hneg₂ b hb
    simp only [restrict_apply, _root_.neg_apply] at this
    linarith
  have hval : ∀ p, Q (f p) = Q ((p.1 : C₁) : V) + Q ((p.2 : C₂) : V) := by
    intro p
    show Q (((p.1 : C₁) : V) + ((p.2 : C₂) : V)) = _
    rw [QuadraticMap.map_add Q, h _ (p.1 : C₁).2 _ (p.2 : C₂).2, add_zero]
  have hinj : Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    have e : ((a : C₁) : V) = -((b : C₂) : V) := eq_neg_of_add_eq_zero_left hab
    have hb : b = 0 := by
      by_contra hb
      -- the common vector is orthogonal to itself
      have hpol := h _ (a : C₁).2 _ (b : C₂).2
      rw [e, polar_neg_left, polar_self, neg_eq_zero] at hpol
      have := hle₂ b hb
      simp at hpol
      linarith
    subst hb
    simpa using e
  have hbound := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q)
    (V := LinearMap.range f) (by
      rintro _ ⟨p, rfl⟩
      rw [hval]
      by_cases hb : p.2 = 0
      · simpa [hb] using hle p.1
      · linarith [hle p.1, hle₂ p.2 hb])
  rw [LinearMap.finrank_range_of_inj hinj, finrank_prod] at hbound
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq N₁ R₁
  rw [disjoint_iff.1 hdisj, finrank_bot, add_zero, hN₁] at hsup
  rw [hsup, hN₂] at hbound
  omega

/-- **Two orthogonal subspaces of complementary dimensions.**  If the form is nondegenerate, its
signature is the sum of the signatures of its restrictions to two orthogonal subspaces whose
dimensions add up to that of the space, whether or not they meet in zero only. -/
theorem sig_eq_add_of_orthogonal (Q : QuadraticForm ℝ V) (hQ : Q.radical = ⊥)
    (C₁ C₂ : Submodule ℝ V) (h : ∀ x ∈ C₁, ∀ y ∈ C₂, polar Q x y = 0)
    (hdim : finrank ℝ C₁ + finrank ℝ C₂ = finrank ℝ V) :
    sig Q = sig (Q.restrict C₁) + sig (Q.restrict C₂) := by
  have hsw : ∀ x ∈ C₂, ∀ y ∈ C₁, polar Q x y = 0 := fun x hx y hy => by
    rw [polar_comm]; exact h y hy x hx
  have hneg : ∀ {A B : Submodule ℝ V}, (∀ x ∈ A, ∀ y ∈ B, polar Q x y = 0) →
      ∀ x ∈ A, ∀ y ∈ B, polar (-Q) x y = 0 := by
    intro A B hAB x hx y hy
    rw [FunLike.coe_neg, polar_neg, hAB x hx y hy, neg_zero]
  have hrN : ∀ A : Submodule ℝ V, sigNeg ((-Q).restrict A) = sigPos (Q.restrict A) ∧
      finrank ℝ ((-Q).restrict A).radical = finrank ℝ (Q.restrict A).radical := by
    intro A
    have e : (-Q).restrict A = -(Q.restrict A) := rfl
    have h1 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (-Q).restrict A)
    have h2 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.restrict A)
    rw [e, sigPos_neg, sigNeg_neg] at h1
    rw [e, sigNeg_neg]
    omega
  have a := sigPos_add_le_of_orthogonal Q C₁ C₂ h
  have b := sigPos_add_le_of_orthogonal Q C₂ C₁ hsw
  have c := sigPos_add_le_of_orthogonal (-Q) C₁ C₂ (hneg h)
  have d := sigPos_add_le_of_orthogonal (-Q) C₂ C₁ (hneg hsw)
  rw [sigPos_neg, (hrN C₁).1, (hrN C₂).1, (hrN C₁).2] at c
  rw [sigPos_neg, (hrN C₁).1, (hrN C₂).1, (hrN C₂).2] at d
  have n0 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hQ, finrank_bot, add_zero] at n0
  have n1 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.restrict C₁)
  have n2 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.restrict C₂)
  unfold sig
  omega

end Orthogonal

section Cut

variable {K : Type*} [Field K] {I E : Type*} (u v : E → I)

/-- The differences of the values at the two ends of the edges. -/
def cutMap : (I → K) →ₗ[K] (E → K) :=
  LinearMap.pi fun e =>
    (LinearMap.proj (u e) : (I → K) →ₗ[K] K) - LinearMap.proj (v e)

/-- The value of `cutMap`. -/
theorem cutMap_apply (x : I → K) (e : E) : cutMap u v x e = x (u e) - x (v e) :=
  rfl

variable [Fintype I]

/-- The space of the differences has the dimension of the number of vertices minus the number of
components of the graph. -/
theorem finrank_range_cutMap_add :
    finrank K (LinearMap.range (cutMap (K := K) u v)) +
      Nat.card (Quotient (Relation.EqvGen.setoid fun a b : I => ∃ e, a = u e ∧ b = v e)) =
        Fintype.card I := by
  classical
  let S := Relation.EqvGen.setoid fun a b : I => ∃ e, a = u e ∧ b = v e
  have : Fintype (Quotient S) := Fintype.ofFinite _
  let f : (Quotient S → K) →ₗ[K] (I → K) := LinearMap.funLeft K K (Quotient.mk S)
  have hf : Injective f :=
    LinearMap.funLeft_injective_of_surjective K K _ Quotient.mk_surjective
  have hker : LinearMap.ker (cutMap (K := K) u v) = LinearMap.range f := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      have hstep : ∀ a b : I, S a b → x a = x b := by
        intro a b hab
        induction hab with
        | rel a b hab =>
          obtain ⟨e, rfl, rfl⟩ := hab
          exact sub_eq_zero.1 (congrFun hx e)
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
      exact ⟨Quotient.lift x hstep, rfl⟩
    · rintro ⟨g, rfl⟩
      funext e
      show g (Quotient.mk S (u e)) - g (Quotient.mk S (v e)) = 0
      rw [sub_eq_zero]
      exact congrArg g (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩))
  have h := (cutMap (K := K) u v).finrank_range_add_finrank_ker
  rw [hker, LinearMap.finrank_range_of_inj hf, finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card (α := Quotient S)] at h
  exact h

omit [Fintype I] in
/-- The form of a graph is the diagonal form of the weights on the differences. -/
theorem edgeForm_eq_comp_cutMap [Fintype E] (w : E → ℝ) :
    edgeForm u v w = (weightedSumSquares ℝ w).comp (cutMap (K := ℝ) u v) := by
  refine QuadraticMap.ext fun x => ?_
  rw [edgeForm_apply, QuadraticMap.comp_apply, weightedSumSquares_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [cutMap_apply, smul_eq_mul]
  ring

end Cut

/-- The signature of a diagonal form with all weights `± 1` is the sum of the weights. -/
theorem sig_weightedSumSquares_of_cases {E : Type*} [Fintype E] (w : E → ℝ)
    (hw : ∀ e, w e = 1 ∨ w e = -1) : (sig (weightedSumSquares ℝ w) : ℝ) = ∑ e, w e := by
  classical
  unfold sig
  rw [QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
    Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    Set.toFinset_ofPred, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases hw e with h | h <;> norm_num [h]

variable {D : PD} {χ : D.Dart → Bool}

/-- The sign of a dart in a colouring. -/
def colourSign {R : Type*} [One R] [Neg R] (χ : D.Dart → Bool) (d : D.Dart) : R :=
  if χ d = true then 1 else -1

/-- A sign is its own inverse. -/
theorem colourSign_mul_self {R : Type*} [Ring R] (χ : D.Dart → Bool) (d : D.Dart) :
    (colourSign χ d : R) * colourSign χ d = 1 := by
  unfold colourSign
  split_ifs <;> simp

/-- A function constant on the circles of a state takes at a crossing the same sum at the two
darts of either pair of opposite darts. -/
theorem add_eq_add_of_smooth {R : Type*} [AddCommMonoid R] (t : D.State) {G : D.Dart → R}
    (hG : ∀ d, G (D.smooth t d) = G d) (c : D.Crossing) :
    G (c, 0) + G (c, 2) = G (c, 1) + G (c, 3) := by
  have o2 : D.isOver (c, 2) = D.isOver (c, 0) := by
    rw [show (2 : ZMod 4) = 0 + 1 + 1 from rfl, D.isOver_rot, D.isOver_rot, Bool.not_not]
  have g0 := hG (c, 0)
  have g2 := hG (c, 2)
  simp only [PD.smooth, o2] at g0 g2
  split_ifs at g0 g2 <;>
    simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
      show (0 : ZMod 4) - 1 = 3 from rfl, show (2 : ZMod 4) - 1 = 1 from rfl] at g0 g2 <;>
    rw [← g0, ← g2]
  exact add_comm _ _

/-- At a crossing, a function constant on the circles of a state and a function with equal sums
on the two pairs of opposite darts pair into the product of two differences. -/
theorem sum_colourSign_mul_at {R : Type*} [CommRing R] (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (t : D.State) {G y : D.Dart → R}
    (hG : ∀ d, G (D.smooth t d) = G d) (c : D.Crossing)
    (hy : y (c, 0) + y (c, 2) = y (c, 1) + y (c, 3)) :
    ∑ i, colourSign χ (c, i) * (G (c, i) * y (c, i)) =
      colourSign χ (c, 0) * ((G (c, 0) - G (c, 2)) * (y (c, 0) - y (D.smooth t (c, 0)))) := by
  have hc : ∀ i, (colourSign χ (c, i + 1) : R) = -colourSign χ (c, i) := fun i => by
    have h : χ (c, i + 1) = !χ (c, i) := D.checkerboard_rot h1 h2 (c, i)
    unfold colourSign
    rw [h]
    cases χ (c, i) <;> simp
  have s1 := hc 0
  have s2 := hc 1
  have s3 := hc 2
  rw [show (0 : ZMod 4) + 1 = 1 from rfl] at s1
  rw [show (1 : ZMod 4) + 1 = 2 from rfl, s1] at s2
  rw [show (2 : ZMod 4) + 1 = 3 from rfl, s2] at s3
  have o2 : D.isOver (c, 2) = D.isOver (c, 0) := by
    rw [show (2 : ZMod 4) = 0 + 1 + 1 from rfl, D.isOver_rot, D.isOver_rot, Bool.not_not]
  have g0 := hG (c, 0)
  have g2 := hG (c, 2)
  simp only [PD.smooth, o2] at g0 g2 ⊢
  have hsum : ∀ f : ZMod 4 → R, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  rw [hsum, s1, s2, s3]
  split_ifs at g0 g2 ⊢ <;>
    simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
      show (0 : ZMod 4) - 1 = 3 from rfl, show (2 : ZMod 4) - 1 = 1 from rfl] at g0 g2 ⊢ <;>
    rw [g0, g2] <;>
    linear_combination (colourSign χ (c, 0) * G (c, 2)) * hy

/-- The signed sum, over all darts, of the products of two functions constant on the edges
vanishes. -/
theorem sum_colourSign_mul_eq_zero {R : Type*} [CommRing R] (h2 : ∀ d, χ (D.edge d) = !χ d)
    {G y : D.Dart → R} (hG : ∀ d, G (D.edge d) = G d) (hy : ∀ d, y (D.edge d) = y d) :
    ∑ d, colourSign χ d * (G d * y d) = 0 := by
  refine Finset.sum_involution (fun d _ => D.edge d) (fun d _ => ?_)
    (fun d _ _ => D.edge_ne d) (fun d _ => Finset.mem_univ _) (fun d _ => D.edge_edge d)
  simp only [hG, hy, colourSign, h2]
  cases χ d <;> simp

/-- Labels of the circles of a state do not change along an edge. -/
theorem circleLabel_edge {I : Type*} {t : D.State} {r : D.Dart → I} (hr : D.IsCircleLabel t r)
    (d : D.Dart) : r (D.edge d) = r d :=
  (hr _ _).2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel d _ (Or.inl rfl)))

/-- The pairing of the differences along the two graphs vanishes. -/
theorem sum_colourSign_mul_sub_mul_sub {R : Type*} [CommRing R]
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) {I J : Type*}
    {t : D.State} {r : D.Dart → I} {r' : D.Dart → J} (hr : D.IsCircleLabel t r)
    (hr' : D.IsCircleLabel (D.compState t) r') (g : I → R) (k : J → R) :
    ∑ c, colourSign χ (c, 0) *
      ((g (r (c, 0)) - g (r (c, 2))) * (k (r' (c, 0)) - k (r' (c, 2)))) = 0 := by
  rw [← sum_colourSign_mul_eq_zero h2 (G := fun d => g (r d)) (y := fun d => k (r' d))
    (fun d => congrArg g (circleLabel_edge hr d)) (fun d => congrArg k (circleLabel_edge hr' d)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hk := fun d => congrArg k (hr'.apply_smooth d)
  rw [sum_colourSign_mul_at h1 h2 t (G := fun d => g (r d)) (y := fun d => k (r' d))
    (fun d => congrArg g (hr.apply_smooth d)) c (add_eq_add_of_smooth (G := fun d => k (r' d)) _ hk c)]
  have o2 : D.isOver (c, 2) = D.isOver (c, 0) := by
    rw [show (2 : ZMod 4) = 0 + 1 + 1 from rfl, D.isOver_rot, D.isOver_rot, Bool.not_not]
  have k2 := hk (c, 2)
  congr 2
  simp only [PD.smooth, PD.compState, o2] at k2 ⊢
  rcases Bool.eq_false_or_eq_true (D.isOver (c, 0)) with ho | ho <;>
    rcases Bool.eq_false_or_eq_true (t c) with ht | ht <;>
    simp only [ho, ht, Bool.not_false, Bool.not_true, reduceCtorEq, if_true, if_false,
      show (0 : ZMod 4) + 1 = 1 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
      show (0 : ZMod 4) - 1 = 3 from rfl, show (2 : ZMod 4) - 1 = 1 from rfl] at k2 ⊢ <;>
    rw [k2]

/-- **The two graphs have complementary spaces of differences**, by planarity. -/
theorem finrank_range_cutMap_add_range_cutMap {K : Type*} [Field K]
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) {I J : Type*}
    [Fintype I] [Fintype J] {r : D.Dart → I} {r' : D.Dart → J}
    (hr : D.IsCircleLabel (D.checkerState χ) r) (hs : Surjective r)
    (hr' : D.IsCircleLabel (D.compState (D.checkerState χ)) r') (hs' : Surjective r') :
    finrank K (LinearMap.range (cutMap (K := K) (fun c => r (c, 0)) fun c => r (c, 2))) +
      finrank K (LinearMap.range (cutMap (K := K) (fun c => r' (c, 0)) fun c => r' (c, 2))) =
        Fintype.card D.Crossing := by
  classical
  obtain ⟨h1', h2'⟩ := not_checkerboard h1 h2
  have ht' : D.checkerState (fun d => !χ d) = D.compState (D.checkerState χ) :=
    checkerState_not D χ
  have a := finrank_range_cutMap_add (K := K) (fun c => r (c, 0)) fun c => r (c, 2)
  have b := finrank_range_cutMap_add (K := K) (fun c => r' (c, 0)) fun c => r' (c, 2)
  have eq1 := hr.natCard_quotient_add Finset.univ
  have eq2 := hr'.natCard_quotient_add Finset.univ
  have cV := hr.card_eq hs
  have cV' := hr'.card_eq hs'
  have f1 := D.numCircles_checkerFlip h1 h2 Finset.univ
  have f2 := D.numCircles_checkerFlip (χ := fun d => !χ d) h1' h2' Finset.univ
  have g1 : D.checkerFlip χ Finset.univ = D.compState (D.checkerState χ) := by
    funext c; simp [PD.checkerFlip, PD.compState]
  have g2 : D.checkerFlip (fun d => !χ d) Finset.univ = D.checkerState χ := by
    funext c; simp [PD.checkerFlip, ht', PD.compState]
  rw [g1, D.numCircles_eq, D.numCircles_eq, Finset.card_univ] at f1
  rw [g2, D.numCircles_eq, D.numCircles_eq, Finset.card_univ, ht', PD.compState_compState] at f2
  simp only [Finset.mem_univ, true_and, Nat.card_eq_fintype_card (α := I)] at eq1
  simp only [Finset.mem_univ, true_and, Nat.card_eq_fintype_card (α := J),
    PD.compState_compState] at eq2
  omega

/-- **The orthogonal of the differences along one graph.**  Over a field, what is orthogonal to
the differences along the graph of the complementary state, for the signs of the colours, is a
difference along the graph of the state of the colouring. -/
theorem exists_cutMap_eq {K : Type*} [Field K] (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) {I J : Type*} [Fintype I] [Fintype J] {r : D.Dart → I}
    {r' : D.Dart → J} (hr : D.IsCircleLabel (D.checkerState χ) r) (hs : Surjective r)
    (hr' : D.IsCircleLabel (D.compState (D.checkerState χ)) r') (hs' : Surjective r')
    (x : D.Crossing → K)
    (hx : ∀ k : J → K,
      ∑ c, colourSign χ (c, 0) * (x c * (k (r' (c, 0)) - k (r' (c, 2)))) = 0) :
    ∃ g : I → K, cutMap (fun c => r (c, 0)) (fun c => r (c, 2)) g = x := by
  classical
  let u := fun c : D.Crossing => r (c, 0)
  let v := fun c : D.Crossing => r (c, 2)
  set C' := LinearMap.range (cutMap (K := K) (fun c => r' (c, 0)) fun c => r' (c, 2)) with hC'
  let ε : D.Crossing → K := fun c => colourSign χ (c, 0)
  let pair : (D.Crossing → K) →ₗ[K] Module.Dual K C' :=
    (LinearMap.lcomp K K C'.subtype).comp
      ((dotProductEquiv K D.Crossing).toLinearMap.comp
        (LinearMap.pi fun c => ε c • LinearMap.proj c))
  have hp : ∀ z (y : C'), pair z y = ∑ c, ε c * (z c * (y : D.Crossing → K) c) := fun z y => by
    simp [pair, dotProduct, mul_assoc]
  have hsur : Surjective pair := by
    intro φ
    obtain ⟨ψ, hψ⟩ := φ.exists_extend
    refine ⟨fun c => ε c * (dotProductEquiv K D.Crossing).symm ψ c, ?_⟩
    refine LinearMap.ext fun y => ?_
    rw [hp, ← hψ]
    conv_rhs => rw [← (dotProductEquiv K D.Crossing).apply_symm_apply ψ]
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, dotProductEquiv_apply_apply,
      dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show ε c * (ε c * (dotProductEquiv K D.Crossing).symm ψ c * (y : D.Crossing → K) c) =
      ε c * ε c * ((dotProductEquiv K D.Crossing).symm ψ c * (y : D.Crossing → K) c) by ring,
      colourSign_mul_self, one_mul]
  have hle : LinearMap.range (cutMap u v) ≤ LinearMap.ker pair := by
    rintro _ ⟨g, rfl⟩
    refine LinearMap.mem_ker.2 (LinearMap.ext ?_)
    rintro ⟨_, k, rfl⟩
    rw [hp]
    exact sum_colourSign_mul_sub_mul_sub h1 h2 hr hr' g k
  have hdim := finrank_range_cutMap_add_range_cutMap (K := K) h1 h2 hr hs hr' hs'
  have hrk := pair.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsur, finrank_top, Subspace.dual_finrank_eq,
    finrank_fintype_fun_eq_card] at hrk
  have hmem : x ∈ LinearMap.ker pair := by
    refine LinearMap.mem_ker.2 (LinearMap.ext ?_)
    rintro ⟨_, k, rfl⟩
    rw [hp]
    exact hx k
  rw [← hC'] at hdim
  rw [← Submodule.eq_of_le_of_finrank_eq hle (by simp only [u, v] at hdim ⊢; omega)] at hmem
  exact hmem

/-- **The two checkerboard signatures.**  The signature of the graph of one colour exceeds that
of the other by the sum of its weights, whatever the determinant. -/
theorem checkerSig_sub_checkerSig_not_eq_sum (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) :
    ((checkerSig D χ : ℝ) - checkerSig D fun d => !χ d) =
      ∑ k, stateWeight (D.checkerState χ k) := by
  classical
  obtain ⟨h1', h2'⟩ := not_checkerboard h1 h2
  set t := D.checkerState χ with ht
  have ht' : D.checkerState (fun d => !χ d) = D.compState t := checkerState_not D χ
  let V := Quotient (StateCircles.circleSetoid D.edge (D.smooth t))
  let V' := Quotient (StateCircles.circleSetoid D.edge (D.smooth (D.compState t)))
  have : Fintype V := Fintype.ofFinite V
  have : Fintype V' := Fintype.ofFinite V'
  let r : D.Dart → V := Quotient.mk _
  let r' : D.Dart → V' := Quotient.mk _
  have hr : D.IsCircleLabel t r := fun _ _ => Quotient.eq
  have hr' : D.IsCircleLabel (D.compState t) r' := fun _ _ => Quotient.eq
  let u : D.Crossing → V := fun c => r (c, 0)
  let v : D.Crossing → V := fun c => r (c, 2)
  let u' : D.Crossing → V' := fun c => r' (c, 0)
  let v' : D.Crossing → V' := fun c => r' (c, 2)
  let w : D.Crossing → ℝ := fun c => stateWeight (t c)
  let s : D.Crossing → ℝ := fun c => w c * colourSign χ (c, 0)
  let Q := weightedSumSquares ℝ w
  let T := cutMap (K := ℝ) u v
  let T' : (V' → ℝ) →ₗ[ℝ] (D.Crossing → ℝ) :=
    (LinearMap.pi fun c => s c • LinearMap.proj c).comp (cutMap (K := ℝ) u' v')
  have hw : ∀ c, w c = 1 ∨ w c = -1 := fun c => (stateWeight_cases _).1
  have hsq : ∀ c, s c * s c = 1 := fun c => by
    simp only [s, colourSign]
    rcases hw c with h | h <;> rw [h] <;> split_ifs <;> norm_num
  -- the two spaces of differences have complementary dimensions
  have hdim : finrank ℝ (LinearMap.range T) + finrank ℝ (LinearMap.range T') =
      finrank ℝ (D.Crossing → ℝ) := by
    have hT' : finrank ℝ (LinearMap.range T') =
        finrank ℝ (LinearMap.range (cutMap (K := ℝ) u' v')) := by
      rw [LinearMap.range_comp]
      refine finrank_map_of_injOn _ _ fun x _ hx => funext fun c => ?_
      have h : s c * x c = 0 := by simpa using congrFun hx c
      rcases mul_eq_zero.1 h with h | h
      · have := hsq c
        rw [h, mul_zero] at this
        exact absurd this zero_ne_one
      · exact h
    rw [hT', finrank_fintype_fun_eq_card]
    exact finrank_range_cutMap_add_range_cutMap h1 h2 hr Quotient.mk_surjective hr'
      Quotient.mk_surjective
  -- and they are orthogonal
  have horth : ∀ x ∈ LinearMap.range T, ∀ y ∈ LinearMap.range T', polar Q x y = 0 := by
    rintro _ ⟨g, rfl⟩ _ ⟨k, rfl⟩
    have h := sum_colourSign_mul_sub_mul_sub h1 h2 hr hr' g k
    simp only [polar, Q, weightedSumSquares_apply, ← Finset.sum_sub_distrib, Pi.add_apply,
      smul_eq_mul]
    calc _ = ∑ c, 2 * (colourSign χ (c, 0) *
          ((g (r (c, 0)) - g (r (c, 2))) * (k (r' (c, 0)) - k (r' (c, 2))))) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [T, T', LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.smul_apply,
            LinearMap.proj_apply, cutMap_apply, smul_eq_mul, u, v, u', v', s]
          rcases hw c with e | e <;> rw [e] <;> ring
      _ = 0 := by rw [← Finset.mul_sum, h, mul_zero]
  have hrad : Q.radical = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    funext c
    have h := LinearMap.congr_fun hx.2 (Pi.single c 1)
    rw [polarBilin_apply_apply] at h
    simp only [polar, Q, weightedSumSquares_apply, ← Finset.sum_sub_distrib, Pi.add_apply,
      smul_eq_mul, LinearMap.zero_apply] at h
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same] at h
    rcases hw c with e | e <;> rw [e] at h <;> simp only [Pi.zero_apply] <;> linarith
  have key := sig_eq_add_of_orthogonal Q hrad _ _ horth hdim
  have e1 : sig (Q.restrict (LinearMap.range T)) = checkerSig D χ := by
    rw [checkerSig_eq hr,
      show taitForm D (D.checkerState χ) r = Q.comp T from edgeForm_eq_comp_cutMap u v w,
      show Q.comp T = (Q.restrict (LinearMap.range T)).comp T.rangeRestrict from
        QuadraticMap.ext fun x => rfl,
      sig_comp_of_surjective _ _ T.surjective_rangeRestrict]
  have e2 : sig (Q.restrict (LinearMap.range T')) = -checkerSig D fun d => !χ d := by
    have hlab : D.IsCircleLabel (D.checkerState fun d => !χ d) r' := by rw [ht']; exact hr'
    have hQ : Q.comp T' = -(taitForm D (D.checkerState fun d => !χ d) r') := by
      refine QuadraticMap.ext fun k => ?_
      simp only [_root_.neg_apply, taitForm, edgeForm_apply, QuadraticMap.comp_apply, Q,
        weightedSumSquares_apply, smul_eq_mul, ht', ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [T', LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, cutMap_apply, smul_eq_mul, PD.compState, (stateWeight_cases _).2,
        u', v']
      rw [show stateWeight (t c) = w c from rfl]
      linear_combination (w c * (k (r' (c, 0)) - k (r' (c, 2))) ^ 2) * hsq c
    rw [checkerSig_eq hlab, ← sig_neg, ← hQ,
      show Q.comp T' = (Q.restrict (LinearMap.range T')).comp T'.rangeRestrict from
        QuadraticMap.ext fun x => rfl,
      sig_comp_of_surjective _ _ T'.surjective_rangeRestrict]
  rw [e1, e2] at key
  rw [← sig_weightedSumSquares_of_cases w hw, key]
  push_cast
  ring

/-- The corner signature from one checkerboard graph, whatever the determinant. -/
theorem cornerSig_eq_sum_sub_checkerSig (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) :
    (cornerSig D : ℝ) = ∑ k, stateWeight (D.checkerState χ k) - 2 * checkerSig D χ := by
  rw [cornerSig_eq_neg_checkerSig_add h1 h2, ← checkerSig_sub_checkerSig_not_eq_sum h1 h2]
  push_cast
  ring

end Goeritz
