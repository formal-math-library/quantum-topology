/-
Reversing the direction of the geodesic of a tube end of a hyperbolic structure.
-/
import Canon.Hyperbolic.ComplexLength
import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Hyperbolic.CuspTubeLift

/-!
# Reversing the direction of a geodesic

A coordinate `g` of hyperbolic 3-space moves the vertical geodesic from `0` to `∞` to a geodesic
with a direction. The coordinate `g * inversionMatrix` gives the same geodesic with the opposite
direction.

* `Hyperbolic.image_mul_inversionMatrix_axis`: the two coordinates give the same geodesic.
* `Hyperbolic.DevelopingPair.exists_continuousOn_log_mul_inversionMatrix`: a continuous
  logarithm of the complex coordinate of a developing map in the coordinate `g` gives one in the
  coordinate `g * inversionMatrix`; complex lengths along the geodesic and the shifts of the
  logarithm change their signs.
-/

noncomputable section

namespace Hyperbolic

open Complex Matrix Topology

/-- The inversion `z ↦ -1 / z` maps the vertical geodesic from `0` to `∞` onto itself. -/
theorem image_inversionMatrix_axis :
    (fun p : UpperHalfSpace => inversionMatrix • p) '' {p | p.z = 0} = {p | p.z = 0} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    show (inversionMatrix • p : UpperHalfSpace).z = 0
    rw [inversionMatrix_smul_z, show p.z = 0 from hp]
    simp
  · intro hq
    have hq' : q.z = 0 := hq
    refine ⟨UpperHalfSpace.mk 0 (1 / q.t) (one_div_pos.2 q.t_pos), UpperHalfSpace.mk_z _ _ _, ?_⟩
    refine UpperHalfSpace.ext ?_ ?_
    · show (inversionMatrix • UpperHalfSpace.mk 0 (1 / q.t) (one_div_pos.2 q.t_pos) :
        UpperHalfSpace).z = q.z
      rw [inversionMatrix_smul_z, UpperHalfSpace.mk_z, hq']
      simp
    · show (inversionMatrix • UpperHalfSpace.mk 0 (1 / q.t) (one_div_pos.2 q.t_pos) :
        UpperHalfSpace).t = q.t
      rw [inversionMatrix_smul_t, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t]
      have := q.t_pos
      simp
      field_simp

/-- The inverse of the inversion acts as the inversion. -/
theorem inversionMatrix_inv_smul (x : UpperHalfSpace) :
    inversionMatrix⁻¹ • x = inversionMatrix • x := by
  have h : inversionMatrix⁻¹ = -inversionMatrix := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_neg]
    show Matrix.adjugate (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = -!![0, -1; 1, 0]
    rw [Matrix.adjugate_fin_two_of]
    simp
  rw [h, UpperHalfSpace.sl_neg_smul]

/-- In the coordinate `g * inversionMatrix` the geodesic of the coordinate `g` is the same set,
with the opposite direction: the inversion `z ↦ -1 / z` exchanges the ends `0` and `∞` of the
vertical geodesic. -/
theorem image_mul_inversionMatrix_axis (g : SpecialLinearGroup (Fin 2) ℂ) :
    (fun p : UpperHalfSpace => (g * inversionMatrix) • p) '' {p | p.z = 0} =
      (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} := by
  have hcomp : (fun p : UpperHalfSpace => (g * inversionMatrix) • p) =
      (fun p : UpperHalfSpace => g • p) ∘ fun p : UpperHalfSpace => inversionMatrix • p :=
    funext fun p => mul_smul _ _ _
  rw [hcomp, Set.image_comp, image_inversionMatrix_axis]

namespace DevelopingPair

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- Reversing the direction of the geodesic: if the complex coordinate of the developing map
in the coordinate `g` has the continuous logarithm `ζ` on `N`, then in the coordinate
`g * inversionMatrix`, which gives the same geodesic with the opposite direction, it has a
continuous logarithm `ζ'` on `N`; a covering transformation whose holonomy has the complex
length `L` along the geodesic in the first coordinate has the complex length `-L` in the second,
and where it adds `L` to `ζ` it adds `-L` to `ζ'`. -/
theorem exists_continuousOn_log_mul_inversionMatrix {P : DevelopingPair S.homeomorph}
    {g : SpecialLinearGroup (Fin 2) ℂ} {N : Set UpperHalfSpace} {ζ : UpperHalfSpace → ℂ}
    (hc : ContinuousOn ζ N) (he : ∀ p ∈ N, (g⁻¹ • P.dev p).z = exp (ζ p)) :
    ∃ ζ' : UpperHalfSpace → ℂ, ContinuousOn ζ' N ∧
      (∀ p ∈ N, ((g * inversionMatrix)⁻¹ • P.dev p).z = exp (ζ' p)) ∧
      ∀ (γ : S.Γ) (L : ℂ), (∀ p, P.hol γ (g • p) = g • UpperHalfSpace.axial L p) →
        (∀ p, P.hol γ ((g * inversionMatrix) • p) =
          (g * inversionMatrix) • UpperHalfSpace.axial (-L) p) ∧
        ∀ p, ζ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = ζ p + L →
          ζ' ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = ζ' p + -L := by
  have key : ∀ (w : ℂ) (p : UpperHalfSpace),
      UpperHalfSpace.axial w (inversionMatrix • p) =
        inversionMatrix • UpperHalfSpace.axial (-w) p := by
    intro w p
    rw [axial_eq_affineMatrix_smul, axial_eq_affineMatrix_smul, ← mul_smul, ← mul_smul,
      inversionMatrix_mul_affineMatrix, neg_neg]
  have hinv : ∀ x : UpperHalfSpace,
      (g * inversionMatrix)⁻¹ • x = inversionMatrix • (g⁻¹ • x) := by
    intro x
    rw [_root_.mul_inv_rev, mul_smul, inversionMatrix_inv_smul]
  have hq : ∀ (γ : S.Γ) (L : ℂ),
      (∀ p, P.hol γ (g • p) = g • UpperHalfSpace.axial L p) → ∀ p : UpperHalfSpace,
        g⁻¹ • P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
          UpperHalfSpace.axial L (g⁻¹ • P.dev p) := by
    intro γ L hγ p
    rw [show P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = P.hol γ (P.dev p) from
      P.dev_apply γ p, inv_smul_eq_iff, ← hγ, smul_inv_smul]
  have hpos : ∀ x : UpperHalfSpace, 0 < normSq x.z + x.t ^ 2 := fun x => by
    have := normSq_nonneg x.z
    have := x.t_pos
    positivity
  have hshift : ∀ (γ : S.Γ) (L : ℂ),
      (∀ p, P.hol γ (g • p) = g • UpperHalfSpace.axial L p) → ∀ p : UpperHalfSpace,
        ζ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = ζ p + L →
        (starRingEnd ℂ) (ζ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) + Real.pi * I -
            ((Real.log (normSq (g⁻¹ • P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)).z +
              (g⁻¹ • P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)).t ^ 2) : ℝ) : ℂ) =
          (starRingEnd ℂ) (ζ p) + Real.pi * I -
            ((Real.log (normSq (g⁻¹ • P.dev p).z + (g⁻¹ • P.dev p).t ^ 2) : ℝ) : ℂ) + -L := by
    intro γ L hγ p hζ
    have hn : normSq (UpperHalfSpace.axial L (g⁻¹ • P.dev p)).z +
        (UpperHalfSpace.axial L (g⁻¹ • P.dev p)).t ^ 2 =
          Real.exp (2 * L.re) * (normSq (g⁻¹ • P.dev p).z + (g⁻¹ • P.dev p).t ^ 2) := by
      rw [show (UpperHalfSpace.axial L (g⁻¹ • P.dev p)).z = exp L * (g⁻¹ • P.dev p).z from
          UpperHalfSpace.mk_z _ _ _,
        show (UpperHalfSpace.axial L (g⁻¹ • P.dev p)).t = Real.exp L.re * (g⁻¹ • P.dev p).t from
          UpperHalfSpace.mk_t _ _ _, normSq_mul, normSq_eq_norm_sq (exp L),
        Complex.norm_exp, two_mul, Real.exp_add]
      ring
    rw [hq γ L hγ p, hn, Real.log_mul (Real.exp_pos _).ne' (hpos _).ne', Real.log_exp, hζ,
      map_add]
    push_cast
    apply Complex.ext <;> simp <;> ring
  refine ⟨fun p => (starRingEnd ℂ) (ζ p) + Real.pi * I -
      ((Real.log (normSq (g⁻¹ • P.dev p).z + (g⁻¹ • P.dev p).t ^ 2) : ℝ) : ℂ), ?_, fun p hp => ?_,
    fun γ L hγ => ⟨fun p => ?_, fun p hp => hshift γ L hγ p hp⟩⟩
  · have hcoord : Continuous fun p : UpperHalfSpace => UpperHalfSpace.coords (g⁻¹ • P.dev p) :=
      UpperHalfSpace.continuous_coords.comp ((continuous_const_smul g⁻¹).comp P.continuous_dev)
    have hlog : Continuous fun p : UpperHalfSpace =>
        Real.log (normSq (g⁻¹ • P.dev p).z + (g⁻¹ • P.dev p).t ^ 2) :=
      Real.continuousOn_log.comp_continuous
        ((Complex.continuous_normSq.comp (continuous_fst.comp hcoord)).add
          ((continuous_snd.comp hcoord).pow 2)) fun p => (hpos _).ne'
    exact ((Complex.continuous_conj.comp_continuousOn hc).add continuousOn_const).sub
      (Complex.continuous_ofReal.comp hlog).continuousOn
  · rw [hinv, inversionMatrix_smul_z, Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I,
      ← Complex.ofReal_exp, Real.exp_log (hpos _), Complex.exp_conj, ← he p hp]
    ring
  · rw [mul_smul, hγ, key, mul_smul]

end DevelopingPair

end Hyperbolic

end
