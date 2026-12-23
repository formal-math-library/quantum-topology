/-
The signs of the trajectories along the edges of a square of the cube.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.MatrixSums
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.SideSigns
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.TurningSigns

/-!
# Signs of the edges of a square

The trajectories along the edges of a square of the cube have one sign each, for given framings of
the operators of the four critical points.  With the factors of the differential the products of the
signs along the two ways round the square cancel.

## Main definition

* `TorusCube.edgeFactor`: the factor of the sign of an edge in the differential.

## Main results

* `TorusCube.isFraming_edgeBorder`: the borders of the edges.
* `TorusCube.exists_trajectorySigns_edges`: **the relation**.
-/

open scoped Manifold ContDiff RealInnerProductSpace Quaternion
open Function MonopoleFloer Manifold Manifold.FlatTorus
open FurtherProofs.MonopoleKnot
open Supplements (IsGluingSign)
open SingularInstanton (Border)

noncomputable section

namespace FurtherTheory.TorusCube

/-- The factor of the sign of a trajectory in the differential: the border `f` frames the operator
of its start, and the coefficient of the normal equation moves from `a` to `b`. -/
def edgeFactor (f : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) (a b : ℝ) :
    ℤ :=
  if 0 < a ∧ b < 0 then (-1) ^ (f.n + f.m) else edgeSign a b

variable {ν m : Fin 3 → ℝ} {β s : ℝ} {k l : Fin 3} {q : ℍ[ℝ]} {χ : ℝ → ℝ}

/-- The factor in terms of the border of the edge. -/
theorem edgeFactor_eq (f : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)))
    (a b : ℝ) (χ : ℝ → ℝ) (q : ℍ[ℝ]) (k : Fin 3) :
    edgeFactor f a b = (-1) ^ ((edgeBorder χ q k a b).m * (f.m + f.n)) * edgeSign a b := by
  by_cases h : 0 < a ∧ b < 0
  · simp [edgeFactor, edgeBorder, edgeSign, h, h.1.not_gt, cubeBorder, Border.m, add_comm]
  · by_cases h' : a < 0 ∧ 0 < b <;> simp [edgeFactor, edgeBorder, h, h', cubeBorder, Border.m]

/-- The sign of an edge squares to one. -/
theorem edgeSign_mul_self (a b : ℝ) : edgeSign a b * edgeSign a b = 1 := by
  rw [edgeSign]
  split_ifs <;> rfl

/-- The parities square to one. -/
theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Two products of signs cancel if the product of all is `-1`. -/
private theorem add_eq_zero_of_mul {σ₁ σ₂ σ₃ σ₄ p₁ p₂ p₃ p₄ e₁ e₂ e₃ e₄ : ℤ} (h₁ : p₁ * p₁ = 1)
    (h₂ : p₂ * p₂ = 1) (h₃ : p₃ * p₃ = 1) (h₄ : p₄ * p₄ = 1) (h₅ : e₁ * e₁ = 1) (h₆ : e₂ * e₂ = 1)
    (h₇ : e₃ * e₃ = 1) (h₈ : e₄ * e₄ = 1)
    (h : σ₂ * σ₁ * (σ₃ * σ₄) = p₂ * p₁ * (p₃ * p₄) * -(e₁ * e₂ * (e₃ * e₄))) :
    p₁ * e₁ * σ₁ * (p₂ * e₂ * σ₂) + p₃ * e₃ * σ₃ * (p₄ * e₄ * σ₄) = 0 := by
  have h9 : p₁ * e₁ * σ₁ * (p₂ * e₂ * σ₂) * (p₃ * e₃ * σ₃ * (p₄ * e₄ * σ₄)) = -1 := by
    calc _ = p₁ * p₂ * p₃ * p₄ * (e₁ * e₂ * e₃ * e₄) * (σ₂ * σ₁ * (σ₃ * σ₄)) := by ring
      _ = -(p₁ * p₁ * (p₂ * p₂) * (p₃ * p₃) * (p₄ * p₄) *
          (e₁ * e₁ * (e₂ * e₂) * (e₃ * e₃) * (e₄ * e₄))) := by
        rw [h]
        ring
      _ = -1 := by simp [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.1 h9 with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h, h'] <;> rfl

variable (h0 : HasRates ν β) (hm : ∀ j, m j ^ 2 = 1) (hq : ‖q‖ = 1)
  (hs : unitI * q * unitI = s • q) (hχ : IsCutoff χ)
include h0 hm hq hs hχ

/-- **The border frames the equation** along an edge. -/
theorem isFraming_edgeBorder {a b : ℝ} (ea : s + ν ⬝ᵥ update m k (-1) + β = a)
    (eb : s + ν ⬝ᵥ update m k 1 + β = b) :
    (edgeBorder χ q k a b).IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation ν β) (crossPath m k q) fun _ => 0) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) := by
  obtain ⟨h, hr⟩ := exists_hasRatesAt_cross ν m β s k
  have hs2 := sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hq ▸ one_ne_zero)) hs
  have ha : a ≠ 0 := ea ▸ h0 _ _ (update_sq_eq_one hm k (by norm_num)) hs2
  have hb : b ≠ 0 := eb ▸ h0 _ _ (update_sq_eq_one hm k (by norm_num)) hs2
  rw [ea, eb] at hr
  have hw (y : Fin 1 → ℝ) : ∃ b c : ℝ, ∀ a : (Fin 3 → ℝ) × ℍ[ℝ],
      (a.1 k = b ∧ (False → inner ℝ q a.2 = c)) ↔
        ∀ i, (![(Pi.single k 1, 0)] i : (Fin 3 → ℝ) × ℍ[ℝ]).1 ⬝ᵥ a.1 +
          inner ℝ (![(Pi.single k 1, 0)] i : (Fin 3 → ℝ) × ℍ[ℝ]).2 a.2 = y i :=
    ⟨y 0, 0, fun a => by simp⟩
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb <;>
    simp only [edgeBorder, ha, hb, ha.not_gt, hb.not_gt, and_true, and_false, if_true, if_false]
  · exact isFraming_crossPath hm hq hs (fun j => j.elim0)
      (hr.isSolved (mul_pos_of_neg_of_neg ha hb) id) hw
  · exact isFraming_crossPath hm hq hs (fun j => j.elim0) (hr.isSolved_initial ha hb trivial)
      fun y => ⟨y 0, -y 1, fun a => by simp [Fin.forall_fin_two, neg_eq_iff_eq_neg]⟩
  · exact isFraming_crossPath hm hq hs (χ := ![χ]) (fun j => by simpa using hχ.isSlow.1)
      (hr.isSolved_unknown ha hb id hχ.isSlow.1 hχ.2.2.1 hχ.2.2.2) hw
  · exact isFraming_crossPath hm hq hs (fun j => j.elim0) (hr.isSolved (mul_pos ha hb) id) hw

/-- **The signs of the four edges of a square**, with the factors of the differential: the products
along the two ways round the square cancel. -/
theorem exists_trajectorySigns_edges (hkl : k ≠ l) (h1 : χ 0 ≠ 0) {a b c c' : ℝ}
    (ea : s + ν ⬝ᵥ update (update m l (-1)) k (-1) + β = a)
    (ec : s + ν ⬝ᵥ update (update m l (-1)) k 1 + β = c)
    (ec' : s + ν ⬝ᵥ update (update m l 1) k (-1) + β = c')
    (eb : s + ν ⬝ᵥ update (update m l 1) k 1 + β = b)
    {fa fb fc fc' : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (la : fa.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint (update (update m l (-1)) k (-1)) 0 q)) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)))
    (lc : fc.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint (update (update m l (-1)) k 1) 0 q)) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)))
    (lc' : fc'.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint (update (update m l 1) k (-1)) 0 q)) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)))
    (lb : fb.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint (update (update m l 1) k 1) 0 q)) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3))) :
    ∃ σ₁ σ₂ σ₃ σ₄ : ℤ,
      ((∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (crossPath (update m l (-1)) k q) (edgeBorder χ q k a c) fa fc σ ↔ σ = σ₁) ∧
      (∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (crossPath (update m k 1) l q) (edgeBorder χ q l c b) fc fb σ ↔ σ = σ₂) ∧
      (∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (crossPath (update m k (-1)) l q) (edgeBorder χ q l a c') fa fc' σ ↔ σ = σ₃) ∧
      ∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (crossPath (update m l 1) k q) (edgeBorder χ q k c' b) fc' fb σ ↔ σ = σ₄) ∧
      edgeFactor fa a c * σ₁ * (edgeFactor fc c b * σ₂) +
        edgeFactor fa a c' * σ₃ * (edgeFactor fc' c' b * σ₄) = 0 := by
  have hs2 := sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hq ▸ one_ne_zero)) hs
  have hu {x y : ℝ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
      s + ν ⬝ᵥ update (update m l y) k x + β ≠ 0 :=
    h0 _ _ (update_sq_eq_one (update_sq_eq_one hm l hy) k hx) hs2
  have hn : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have e1 (x : ℝ) : (fun t : ℝ => cubePoint (update (update m l (crossTime t)) k x) 0 q) =
      crossPath (update m k x) l q :=
    funext fun t => congrArg (cubePoint · 0 q) (update_comm hkl.symm _ _ _)
  obtain ⟨σ₂, σ₃, σ₁, σ₄, ⟨h2, h3, h4, h5⟩, h6⟩ := exists_trajectorySigns_cube (ν := ν) (β := β)
    (k := k) (m := fun b => update m l (crossTime b)) (p := fun _ => q)
    (isConverging_comp isConverging_crossTime (contDiff_update _ _ _)) (.const q) (fun _ => hq) h0
    (update_sq_eq_one hm l hn) (update_sq_eq_one hm l (one_pow 2)) hs hs (fun _ _ => rfl)
    (b := edgeBorder χ q l c b) (c := edgeBorder χ q l a c') (f := edgeBorder χ q k a c)
    (g := edgeBorder χ q k c' b) (f₀₀ := fa) (f₁₀ := fc) (f₀₁ := fc') (f₁₁ := fb)
    (by
      rw [show crossTime ⊤ = 1 from rfl, e1]
      exact isFraming_edgeBorder h0 (update_sq_eq_one hm k (one_pow 2)) hq hs hχ
        (by rw [update_comm hkl, ec]) (by rw [update_comm hkl, eb]))
    (by
      rw [show crossTime ⊥ = -1 from rfl, e1]
      exact isFraming_edgeBorder h0 (update_sq_eq_one hm k hn) hq hs hχ
        (by rw [update_comm hkl, ea]) (by rw [update_comm hkl, ec']))
    (isFraming_edgeBorder h0 (update_sq_eq_one hm l hn) hq hs hχ ea ec)
    (isFraming_edgeBorder h0 (update_sq_eq_one hm l (one_pow 2)) hq hs hχ ec' eb)
    la lc lc' lb
    (eventually_mul_signs_edgeBorder hkl hm hq hs hχ.2.2.1 hχ.1 hχ.2.1 h1 ea eb (ea ▸ hu hn hn)
      (eb ▸ hu (one_pow 2) (one_pow 2)) (ec ▸ hu (one_pow 2) hn) (ec' ▸ hu hn (one_pow 2)))
  rw [show crossTime ⊤ = 1 from rfl, e1] at h2
  rw [show crossTime ⊥ = -1 from rfl, e1] at h3
  refine ⟨σ₁, σ₂, σ₃, σ₄, ⟨h4, h2, h3, h5⟩, ?_⟩
  rw [pow_add, pow_add, pow_add] at h6
  rw [edgeFactor_eq fa _ _ χ q k, edgeFactor_eq fc _ _ χ q l, edgeFactor_eq fa _ _ χ q l,
    edgeFactor_eq fc' _ _ χ q k]
  exact add_eq_zero_of_mul (neg_one_pow_mul_self _) (neg_one_pow_mul_self _)
    (neg_one_pow_mul_self _) (neg_one_pow_mul_self _) (edgeSign_mul_self _ _)
    (edgeSign_mul_self _ _) (edgeSign_mul_self _ _) (edgeSign_mul_self _ _) h6

end FurtherTheory.TorusCube
