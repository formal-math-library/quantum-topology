/-
The standard Heegaard splitting of the boundary of the four-dimensional model.
-/
import Canon.Lemmas.HandleCalculus.Model.Basic
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Manifold3.Heegaard

/-!
# The two halves of the boundary of the model

The hyperplane `q₃ = 0` cuts the boundary of `Trisection.model k` in the standard surface of genus
`k`.  Forgetting `q₃` carries each half of the boundary onto the standard handlebody of genus `k`,
so the two halves form a Heegaard splitting of genus `k`.

## Main results

* `HandleCalculus.Model.isHeegaardSplitting_halves`.
-/

open Set Metric Topology

noncomputable section

namespace HandleCalculus.Model

open Surface.StandardModel Manifold3

/-- The points of the boundary of the model on the side `0 ≤ s q₃`. -/
def half (k : ℕ) (s : ℝ) : Set (frontier (Trisection.model k)) :=
  {x | 0 ≤ s * (x : EuclideanSpace ℝ (Fin 4)) 3}

/-- Forget the last coordinate. -/
def dropLast (q : EuclideanSpace ℝ (Fin 4)) : (EuclideanSpace ℝ (Fin 3)) :=
  !₂[q 0, q 1, q 2]

/-- The point of the boundary over a point of the handlebody, on the side of the sign `s`. -/
def lift (k : ℕ) (s : ℝ) (y : (EuclideanSpace ℝ (Fin 3))) : EuclideanSpace ℝ (Fin 4) :=
  !₂[y 0, y 1, y 2, s * Real.sqrt (profile k (y 0) (y 1) - y 2 ^ 2)]

/-- A half of the boundary is homeomorphic to the standard handlebody, the equator going to the
surface, by forgetting the last coordinate. -/
theorem exists_homeomorph_half (k : ℕ) {s : ℝ} (hs : s ^ 2 = 1) :
    ∃ e : half k s ≃ₜ smoothHandlebody k, (∀ x, (e x : (EuclideanSpace ℝ (Fin 3))) = dropLast ((x : frontier (Trisection.model k)) : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ x : half k s, ((x : frontier (Trisection.model k)) : EuclideanSpace ℝ (Fin 4)) 3 = 0 ↔
        (e x : (EuclideanSpace ℝ (Fin 3))) ∈ frontier (smoothHandlebody k) := by
  have hz : ∀ q : frontier (Trisection.model k),
      (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = profile k ((q : EuclideanSpace ℝ (Fin 4)) 0) ((q : EuclideanSpace ℝ (Fin 4)) 1) := fun q => by
    exact sub_eq_zero.1 ((Set.ext_iff.1 (frontier_model k) _).1 q.2)
  have hmem : ∀ x : half k s, dropLast ((x : frontier (Trisection.model k)) : EuclideanSpace ℝ (Fin 4)) ∈ smoothHandlebody k := fun x => by
    show _ ≤ profile k _ _
    simp only [dropLast, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    nlinarith [hz x.1, sq_nonneg (((x : frontier (Trisection.model k)) : EuclideanSpace ℝ (Fin 4)) 3)]
  have hlift : ∀ y : smoothHandlebody k, lift k s y ∈ frontier (Trisection.model k) := fun y => by
    have hy : (y : (EuclideanSpace ℝ (Fin 3))) 2 ^ 2 ≤ profile k ((y : (EuclideanSpace ℝ (Fin 3))) 0) ((y : (EuclideanSpace ℝ (Fin 3))) 1) := y.2
    rw [frontier_model]
    show height k (lift k s y) = 0
    simp [height, lift, mul_pow, hs, Real.sq_sqrt (sub_nonneg.2 hy)]
  have hside : ∀ y : smoothHandlebody k, (⟨_, hlift y⟩ : frontier _) ∈ half k s := fun y => by
    show 0 ≤ s * (lift k s y) 3
    simp only [lift, PiLp.toLp_apply, Matrix.cons_val]
    nlinarith [Real.sqrt_nonneg (profile k ((y : (EuclideanSpace ℝ (Fin 3))) 0) ((y : (EuclideanSpace ℝ (Fin 3))) 1) - (y : (EuclideanSpace ℝ (Fin 3))) 2 ^ 2)]
  have hc1 : Continuous fun x : half k s => dropLast ((x : frontier (Trisection.model k)) : EuclideanSpace ℝ (Fin 4)) := by
    unfold dropLast; fun_prop
  have hc2 : Continuous fun y : smoothHandlebody k => lift k s y := by
    unfold lift profile; fun_prop
  refine ⟨{
    toFun := fun x => ⟨_, hmem x⟩
    invFun := fun y => ⟨⟨_, hlift y⟩, hside y⟩
    left_inv := fun x => ?_
    right_inv := fun y => ?_
    continuous_toFun := hc1.subtype_mk _
    continuous_invFun := (hc2.subtype_mk _).subtype_mk _ }, fun x => rfl, fun x => ?_⟩
  · obtain ⟨⟨q, hq⟩, hx⟩ := x
    have h := hz ⟨q, hq⟩
    have hx' : 0 ≤ s * q 3 := hx
    apply Subtype.ext; apply Subtype.ext
    have hsq : Real.sqrt (profile k (q 0) (q 1) - q 2 ^ 2) = s * q 3 := by
      rw [show profile k (q 0) (q 1) - q 2 ^ 2 = (s * q 3) ^ 2 by rw [mul_pow, hs]; linarith,
        Real.sqrt_sq hx']
    ext i
    fin_cases i <;> simp [lift, dropLast, hsq, ← mul_assoc, ← pow_two, hs]
  · apply Subtype.ext
    ext i
    fin_cases i <;> simp [lift, dropLast]
  · rw [frontier_smoothHandlebody]
    show ((x : frontier (Trisection.model k)) : EuclideanSpace ℝ (Fin 4)) 3 = 0 ↔
      ((x : frontier (Trisection.model k)) : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 =
        profile k (((x : frontier (Trisection.model k)) : EuclideanSpace ℝ (Fin 4)) 0)
          (((x : frontier (Trisection.model k)) : EuclideanSpace ℝ (Fin 4)) 1)
    constructor
    · intro h; have := hz x.1; simp only [h] at this; linarith
    · intro h
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith [hz x.1])

/-- The two halves of the boundary of the model form a Heegaard splitting of genus `k`, whose
surface is the standard surface in the hyperplane `q₃ = 0`. -/
theorem isHeegaardSplitting_halves (k : ℕ) :
    IsHeegaardSplitting k (half k 1) (half k (-1)) ∧
      half k 1 ∩ half k (-1) = {x : frontier (Trisection.model k) | (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} := by
  have hone : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  obtain ⟨e₀, he₀⟩ := exists_homeomorph_smoothHandlebody_handlebody k
  obtain ⟨e₁, -, h₁⟩ := exists_homeomorph_half k (one_pow 2)
  obtain ⟨e₂, -, h₂⟩ := exists_homeomorph_half k hone
  have hmem : ∀ (x : frontier (Trisection.model k)),
      (x ∈ half k 1 ↔ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3) ∧ (x ∈ half k (-1) ↔ (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0) := fun x => by
    simp [half]
  refine ⟨⟨?_, ⟨e₁.trans e₀, fun x => ?_⟩, ⟨e₂.trans e₀, fun x => ?_⟩⟩, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases le_total 0 ((x : EuclideanSpace ℝ (Fin 4)) 3) with h | h
    · exact Or.inl ((hmem x).1.2 h)
    · exact Or.inr ((hmem x).2.2 h)
  · refine Iff.trans ?_ ((h₁ x).trans (he₀ _))
    rw [(hmem x).2]
    exact ⟨fun h => le_antisymm h ((hmem x).1.1 x.2), fun h => h.le⟩
  · refine Iff.trans ?_ ((h₂ x).trans (he₀ _))
    rw [(hmem x).1]
    exact ⟨fun h => le_antisymm ((hmem x).2.1 x.2) h, fun h => h.ge⟩
  · ext x
    simp only [mem_inter_iff, (hmem x).1, (hmem x).2, mem_ofPred_eq]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

end HandleCalculus.Model
