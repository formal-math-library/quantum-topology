/-
The framed knots of vertical annuli and the blackboard framing.
-/
import Canon.Knot.Framed
import Canon.Lemmas.Skein.VerticalAnnulus

/-!
# The framed knots of vertical annuli

The vertical segments over a simple closed curve of the plane form an annulus in space, with the
framed knot `Skein.VerticalAnnulus.framedKnot`.  These framed knots have the blackboard framing: up
to isotopy the official condition `Knot.FramedLink.IsBlackboard` holds, it holds exactly for
segments of length `2`, and every knot with the blackboard framing and a simple closed projection is
one of them.

## Main results

* `Published2.Links.VerticalAnnulus.isBlackboard_framedKnot_iff`
* `Published2.Links.VerticalAnnulus.exists_isBlackboard_isotopicB`
* `Published2.Links.VerticalAnnulus.exists_eq_framedKnot`
-/

open Diagram (vertProj vertProjL vertProjL_apply vertical)
open Set
open scoped Manifold ContDiff

namespace Published2.Links.VerticalAnnulus

open Skein.VerticalAnnulus

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ηlo ηhi : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ)
  (hper : ∀ τ, γ (τ + 1) = γ τ) (hγ' : ∀ τ, deriv γ τ ≠ 0)
  (hinj : ∀ τ τ', γ τ = γ τ' → ∃ k : ℤ, τ' = τ + k)
  (hηlo : ContDiff ℝ ∞ ηlo) (hηhi : ContDiff ℝ ∞ ηhi) (hlt : ∀ τ, ηlo τ < ηhi τ)
  (hplo : ∀ τ, ηlo (τ + 1) = ηlo τ) (hphi : ∀ τ, ηhi (τ + 1) = ηhi τ)

/-- The curve of the framed knot of a vertical annulus. -/
theorem framedKnot_toFun (i : Fin 1) (t : ℝ) :
    (framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).toFun i t = core γ ηlo ηhi t :=
  rfl

/-- The field of the framed knot of a vertical annulus. -/
theorem framedKnot_framing (i : Fin 1) (t : ℝ) :
    (framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).framing i t = field ηlo ηhi t :=
  rfl

/-- The framed knot of a vertical annulus has the official blackboard framing exactly when all
vertical segments have length `2`. -/
theorem isBlackboard_framedKnot_iff :
    (framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).IsBlackboard ↔
      ∀ τ, ηhi τ - ηlo τ = 2 := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  constructor
  · intro h τ
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (h 0 (τ * (2 * Real.pi)))
    simp only [framedKnot_framing] at h'
    rw [field_apply_two, mul_div_cancel_right₀ _ hpi] at h'
    simp at h'
    linarith
  · intro h i t
    rw [framedKnot_framing, field, h, div_self two_ne_zero, one_smul, vertical]

include hγ hγ' hηlo hηhi in
/-- No velocity of the curve of the middles of a vertical annulus is vertical. -/
theorem smul_vertical_ne {m : ℝ} (hm : m ≠ 0) (t c : ℝ) :
    m • vertical ≠ c • deriv (core γ ηlo ηhi) t := by
  intro h
  have h' := congrArg vertProjL h
  have h₀ : vertProj vertical = 0 := by
    ext i
    fin_cases i <;> simp [vertProj, vertical]
  rw [map_smul, map_smul, vertProjL_apply, vertProjL_apply, h₀, smul_zero] at h'
  rw [(smul_eq_zero.1 h'.symm).resolve_right (vertProj_deriv_core_ne_zero hγ hγ' hηlo hηhi t),
    zero_smul] at h
  have h₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  exact hm (by simpa [vertical] using h₂)

/-- **The framed knot of a vertical annulus has the blackboard framing** up to isotopy: it is
isotopic to the same knot with the official blackboard framing. -/
theorem exists_isBlackboard_isotopicB :
    ∃ L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, L.IsBlackboard ∧
      L.toLink = (framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).toLink ∧
      (framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).IsotopicB L := by
  refine ⟨Knot.FramedLink.blackboard (framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).toLink
    vertical fun _ t c h => smul_vertical_ne hγ hγ' hηlo hηhi one_ne_zero t c
      ((one_smul ℝ vertical).trans h), fun _ _ => rfl, rfl, ?_⟩
  refine Knot.FramedLink.isotopic_of_framing_segment _ _ (fun _ _ => rfl) fun u hu i t c h => ?_
  have hpos : 0 < (ηhi (t / (2 * Real.pi)) - ηlo (t / (2 * Real.pi))) / 2 := by
    linarith [hlt (t / (2 * Real.pi))]
  refine smul_vertical_ne hγ hγ' hηlo hηhi (m := (1 - u) *
    ((ηhi (t / (2 * Real.pi)) - ηlo (t / (2 * Real.pi))) / 2) + u) ?_ t c (Eq.trans ?_ h)
  · rcases hu.1.eq_or_lt with rfl | h₀
    · simpa using hpos.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) hpos.le) h₀).ne'
  · change _ = (1 - u) • field ηlo ηhi t + u • vertical
    rw [field, smul_smul, ← add_smul]

/-- Every knot with the official blackboard framing whose projection is a regular simple closed
curve is the framed knot of a vertical annulus. -/
theorem exists_eq_framedKnot {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : L.IsBlackboard)
    (hreg : ∀ t, vertProj (deriv (L.toLink 0) t) ≠ 0)
    (hsimple : ∀ s t, vertProj (L.toLink 0 s) = vertProj (L.toLink 0 t) →
      ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ηlo ηhi : ℝ → ℝ) (hγ : ContDiff ℝ ∞ γ)
      (hper : ∀ τ, γ (τ + 1) = γ τ) (hγ' : ∀ τ, deriv γ τ ≠ 0)
      (hinj : ∀ τ τ', γ τ = γ τ' → ∃ k : ℤ, τ' = τ + k)
      (hηlo : ContDiff ℝ ∞ ηlo) (hηhi : ContDiff ℝ ∞ ηhi) (hlt : ∀ τ, ηlo τ < ηhi τ)
      (hplo : ∀ τ, ηlo (τ + 1) = ηlo τ) (hphi : ∀ τ, ηhi (τ + 1) = ηhi τ),
      L = framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hK : ContDiff ℝ ∞ (L.toLink 0) := (L.toLink.contMDiff' 0).contDiff
  have hm : ContDiff ℝ ∞ fun τ : ℝ => 2 * Real.pi * τ := contDiff_const.mul contDiff_id
  have hp (τ : ℝ) : L.toLink 0 (2 * Real.pi * (τ + 1)) = L.toLink 0 (2 * Real.pi * τ) := by
    rw [mul_add, mul_one]
    exact L.toLink.periodic' 0 _
  have hz : ContDiff ℝ ∞ fun τ => L.toLink 0 (2 * Real.pi * τ) 2 :=
    (contDiff_euclidean.1 hK 2).comp hm
  have hg : ContDiff ℝ ∞ fun τ => vertProj (L.toLink 0 (2 * Real.pi * τ)) :=
    vertProjL.contDiff.comp (hK.comp hm)
  refine ⟨fun τ => vertProj (L.toLink 0 (2 * Real.pi * τ)),
    fun τ => L.toLink 0 (2 * Real.pi * τ) 2 - 1, fun τ => L.toLink 0 (2 * Real.pi * τ) 2 + 1,
    hg, fun τ => by simp only [hp], fun τ h => ?_, fun τ τ' h => ?_, hz.sub contDiff_const,
    hz.add contDiff_const, fun τ => by linarith, fun τ => by simp only [hp],
    fun τ => by simp only [hp], Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_⟩
  · have h₁ : HasDerivAt (fun s => vertProj (L.toLink 0 s))
        (vertProj (deriv (L.toLink 0) (2 * Real.pi * τ))) (2 * Real.pi * τ) :=
      vertProjL.hasFDerivAt.comp_hasDerivAt _ (hK.differentiable (by simp) _).hasDerivAt
    have h₂ := h₁.scomp τ ((hasDerivAt_id τ).const_mul (2 * Real.pi))
    rw [mul_one] at h₂
    exact smul_ne_zero hpi (hreg _) (h₂.deriv.symm.trans h)
  · obtain ⟨k, hk⟩ := hsimple _ _ h
    refine ⟨-k, mul_left_cancel₀ hpi ?_⟩
    push_cast
    linarith
  · obtain rfl := Subsingleton.elim 0 i
    rw [framedKnot_toFun]
    ext j
    fin_cases j <;> simp [core, vertProj, mul_div_cancel₀ _ hpi]
  · rw [framedKnot_framing, hL i t, field]
    ext j
    fin_cases j <;> simp [vertical]

end Published2.Links.VerticalAnnulus
