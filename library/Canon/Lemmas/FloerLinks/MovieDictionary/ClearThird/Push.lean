/-
Pushes of strands across the plane.
-/
import Canon.Lemmas.FloerLinks.MovieDictionary.ClearThird.Finger
import Canon.Lemmas.FloerLinks.MovieDictionary.ClearThird.Picture
import Canon.Lemmas.FloerLinks.MovieDictionary.ClearThird.Profile

/-!
# Pushes of strands

In oblique coordinates of the plane a strand at certain heights is pushed along the second axis, by
an amount that depends on the first coordinate, up to a cutoff.

## Main definitions

* `FloerLinks.ClearThird.amount`: the amount by which a point of space is pushed.

## Main results

* `FloerLinks.ClearThird.IsCutProfile.isSlow`: no two points are identified.
* `FloerLinks.ClearThird.deriv_fingerLink`: the velocity of a pushed link.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real
open Diagram (vertProj vertProjL)
open Knot (Link)

namespace FloerLinks.ClearThird

variable {n : ℕ} {A : Axes} {x : EuclideanSpace ℝ (Fin 2)} {f C χ : ℝ → ℝ}

/-- The horizontal vector of space over the vector of the second axis. -/
def Axes.lift (A : Axes) : EuclideanSpace ℝ (Fin 3) := !₂[A.e₂ 0, A.e₂ 1, 0]

/-- The vector projects to that of the second axis. -/
theorem Axes.vertProj_lift (A : Axes) : vertProj A.lift = A.e₂ := by
  ext i
  fin_cases i <;> simp [Axes.lift, vertProj]

/-- The amount by which a point of space is pushed: `f` of the first coordinate, cut off by `C` of
the second and `χ` of the height. -/
def amount (A : Axes) (x : EuclideanSpace ℝ (Fin 2)) (f C χ : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f (A.fst x p) * C (A.snd x p) * χ (p 2)

/-- Pushing keeps the first coordinate. -/
theorem fst_finger (g : EuclideanSpace ℝ (Fin 3) → ℝ) (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    A.fst x (finger g A.lift a p) = A.fst x p := by
  show A.along (vertProjL (p + (a * g p) • A.lift) - x) = A.along (vertProjL p - x)
  rw [map_add, map_smul, Diagram.vertProjL_apply A.lift, A.vertProj_lift, add_sub_right_comm,
    map_add, map_smul, A.along_e₂, smul_zero, add_zero]

/-- Pushing moves the second coordinate by the amount. -/
theorem snd_finger (g : EuclideanSpace ℝ (Fin 3) → ℝ) (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    A.snd x (finger g A.lift a p) = A.snd x p + a * g p := by
  show A.across (vertProjL (p + (a * g p) • A.lift) - x) = A.across (vertProjL p - x) + a * g p
  rw [map_add, map_smul, Diagram.vertProjL_apply A.lift, A.vertProj_lift, add_sub_right_comm,
    map_add, map_smul, A.across_e₂, smul_eq_mul, mul_one]

/-- Pushing keeps the height. -/
theorem finger_apply_two (g : EuclideanSpace ℝ (Fin 3) → ℝ) (a : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : finger g A.lift a p 2 = p 2 := by
  simp [finger, Axes.lift]

/-- A profile with a cutoff that changes slowly. -/
structure IsCutProfile (f C : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  nonneg : ∀ y, 0 ≤ f y
  contDiff_cutoff : ContDiff ℝ ∞ C
  mem_Icc : ∀ y, C y ∈ Icc (0 : ℝ) 1
  slow : ∀ y z t, f y * |C (z + t) - C z| ≤ |t| / 2

/-- Pushing by such an amount identifies no points. -/
theorem IsCutProfile.isSlow (h : IsCutProfile f C) (hχ : ContDiff ℝ ∞ χ)
    (hχ' : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (A : Axes) (x : EuclideanSpace ℝ (Fin 2)) :
    IsSlow (amount A x f C χ) A.lift where
  contDiff := ((h.contDiff.comp (A.along.contDiff.comp
    (vertProjL.contDiff.sub contDiff_const))).mul (h.contDiff_cutoff.comp (A.across.contDiff.comp
      (vertProjL.contDiff.sub contDiff_const)))).mul
        (hχ.comp (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (2 : Fin 3))))
  nonneg p := mul_nonneg (mul_nonneg (h.nonneg _) (h.mem_Icc _).1) (hχ' _).1
  abs_sub_le p t := by
    have e : p + t • A.lift = finger (fun _ => t) A.lift 1 p := by rw [finger, one_mul]
    have h1 := h.slow (A.fst x p) (A.snd x p) t
    rw [e, amount, fst_finger, snd_finger, finger_apply_two, one_mul, amount, ← sub_mul, ← mul_sub,
      abs_mul, abs_mul, abs_of_nonneg (h.nonneg _), abs_of_nonneg (hχ' _).1]
    exact (mul_le_of_le_one_right (mul_nonneg (h.nonneg _) (abs_nonneg _)) (hχ' _).2).trans h1

variable {g : EuclideanSpace ℝ (Fin 3) → ℝ}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The velocity of a pushed link. -/
theorem deriv_fingerLink {W : EuclideanSpace ℝ (Fin 3)} (h : IsSlow g W) (a : Icc (0 : ℝ) 1)
    (l : Fin n) (τ : ℝ) : deriv (fingerLink h a L l) τ =
      deriv (L l) τ + (a * deriv (fun τ => g (L l τ)) τ) • W := by
  have hL : DifferentiableAt ℝ (L l) τ := (L.contDiff l).differentiable (by simp) τ
  have hg : DifferentiableAt ℝ (fun τ => g (L l τ)) τ :=
    (h.contDiff.differentiable (by simp) (L l τ)).comp τ hL
  exact (hL.hasDerivAt.add ((hg.hasDerivAt.const_mul (a : ℝ)).smul_const W)).deriv

/-- The coordinates of two pushed points over one point of the plane. -/
theorem coords_eq (h : IsSlow g A.lift) {a : Icc (0 : ℝ) 1} {l m : Fin n} {τ σ : ℝ}
    (he : vertProj (fingerLink h a L l τ) = vertProj (fingerLink h a L m σ)) :
    A.fst x (L l τ) = A.fst x (L m σ) ∧
      A.snd x (L l τ) + a * g (L l τ) = A.snd x (L m σ) + a * g (L m σ) := by
  rw [← fst_finger g a (L l τ), ← fst_finger g a (L m σ), ← snd_finger g a (L l τ),
    ← snd_finger g a (L m σ)]
  exact ⟨congrArg (fun p => A.along (p - x)) he, congrArg (fun p => A.across (p - x)) he⟩

/-- Where the amount is zero, it is so to first order. -/
theorem IsSlow.deriv_eq_zero {W : EuclideanSpace ℝ (Fin 3)} (h : IsSlow g W) {l : Fin n} {τ : ℝ}
    (h0 : g (L l τ) = 0) : deriv (fun τ => g (L l τ)) τ = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => by
    show g (L l τ) ≤ g (L l t)
    rw [h0]
    exact h.nonneg _)

/-- Where the amount is zero, the velocity stays. -/
theorem deriv_fingerLink_of_eq_zero {W : EuclideanSpace ℝ (Fin 3)} (h : IsSlow g W)
    (a : Icc (0 : ℝ) 1) {l : Fin n} {τ : ℝ} (h0 : g (L l τ) = 0) :
    deriv (fingerLink h a L l) τ = deriv (L l) τ := by
  rw [deriv_fingerLink, h.deriv_eq_zero h0, mul_zero, zero_smul, add_zero]

/-- The first coordinate of the velocity stays. -/
theorem along_deriv_fingerLink (h : IsSlow g A.lift) (a : Icc (0 : ℝ) 1) (l : Fin n) (τ : ℝ) :
    A.along (vertProj (deriv (fingerLink h a L l) τ)) = A.along (vertProj (deriv (L l) τ)) := by
  rw [deriv_fingerLink]
  show A.along (vertProjL (_ + _ • A.lift)) = A.along (vertProjL _)
  rw [map_add, map_smul, Diagram.vertProjL_apply A.lift, A.vertProj_lift, map_add, map_smul,
    A.along_e₂, smul_zero, add_zero]

/-- The second coordinate of the velocity changes by the derivative of the amount. -/
theorem across_deriv_fingerLink (h : IsSlow g A.lift) (a : Icc (0 : ℝ) 1) (l : Fin n) (τ : ℝ) :
    A.across (vertProj (deriv (fingerLink h a L l) τ)) =
      A.across (vertProj (deriv (L l) τ)) + a * deriv (fun τ => g (L l τ)) τ := by
  rw [deriv_fingerLink]
  show A.across (vertProjL (_ + _ • A.lift)) = A.across (vertProjL _) + _
  rw [map_add, map_smul, Diagram.vertProjL_apply A.lift, A.vertProj_lift, map_add, map_smul,
    A.across_e₂, smul_eq_mul, mul_one]

/-- Where both cutoffs are `1` only the profile changes. -/
theorem IsCutProfile.deriv_amount (h : IsCutProfile f C) (hχ : ContDiff ℝ ∞ χ)
    (hχ' : ∀ y, χ y ∈ Icc (0 : ℝ) 1) {l : Fin n} {τ : ℝ} (h₁ : C (A.snd x (L l τ)) = 1)
    (h₂ : χ (L l τ 2) = 1) : deriv (fun τ => amount A x f C χ (L l τ)) τ =
      deriv f (A.fst x (L l τ)) * A.along (vertProj (deriv (L l) τ)) := by
  have hL : DifferentiableAt ℝ (L l) τ := (L.contDiff l).differentiable (by simp) τ
  have hp : HasDerivAt (fun τ => vertProj (L l τ) - x) (vertProj (deriv (L l) τ)) τ :=
    (vertProjL.hasFDerivAt.comp_hasDerivAt τ hL.hasDerivAt).sub_const x
  have d₁ : HasDerivAt (fun τ => f (A.fst x (L l τ)))
      (deriv f (A.fst x (L l τ)) * A.along (vertProj (deriv (L l) τ))) τ :=
    HasDerivAt.comp τ (h.contDiff.differentiable (by simp) _).hasDerivAt
      (A.along.hasFDerivAt.comp_hasDerivAt τ hp)
  have d₂ : HasDerivAt (fun τ => C (A.snd x (L l τ))) 0 τ := by
    have hd : DifferentiableAt ℝ (fun τ => C (A.snd x (L l τ))) τ :=
      (h.contDiff_cutoff.differentiable (by simp) _).comp τ
        (A.across.hasFDerivAt.comp_hasDerivAt τ hp).differentiableAt
    have h0 : deriv (fun τ => C (A.snd x (L l τ))) τ = 0 :=
      IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t => by
        show C (A.snd x (L l t)) ≤ C (A.snd x (L l τ))
        rw [h₁]
        exact (h.mem_Icc _).2)
    exact h0 ▸ hd.hasDerivAt
  have d₃ : HasDerivAt (fun τ => χ (L l τ 2)) 0 τ := by
    have hz : DifferentiableAt ℝ (fun τ => L l τ 2) τ :=
      ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (n := 1) (i := (2 : Fin 3))).differentiable
        (by simp) _).comp τ hL
    have hd : DifferentiableAt ℝ (fun τ => χ (L l τ 2)) τ :=
      (hχ.differentiable (by simp) _).comp τ hz
    have h0 : deriv (fun τ => χ (L l τ 2)) τ = 0 :=
      IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t => by
        show χ (L l t 2) ≤ χ (L l τ 2)
        rw [h₂]
        exact (hχ' _).2)
    exact h0 ▸ hd.hasDerivAt
  refine ((d₁.mul d₂).mul d₃).deriv.trans ?_
  simp only [h₁, h₂]
  ring

end FloerLinks.ClearThird

end
