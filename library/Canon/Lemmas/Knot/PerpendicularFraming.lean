/-
Framed links whose field is perpendicular to the link.
-/
import Canon.Lemmas.Knot.Framed
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Framings perpendicular to the link

A framing is a smooth field that is nowhere tangent to the link.  Some authors ask instead for
non-zero vectors perpendicular to the link.  Up to isotopy both give the same framed links.

## Main definitions

* `Knot.FramedLink.perpendicular`: a framed link with the part of its field perpendicular to it.

## Main results

* `Knot.FramedLink.exists_isotopicB_perpendicular`: every framed link is isotopic to one with a
  perpendicular field along the same curves, and isotopies between such links may be taken through
  such links.
-/

open scoped ContDiff InnerProductSpace

namespace Knot.FramedLink

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- The framed link `K` with the field `u` of the way from its field to the part of it that is
perpendicular to the link. -/
noncomputable def towardsPerpendicular (K : FramedLink F n) (u : ℝ) : FramedLink F n :=
  have hd (i : Fin n) : ContDiff ℝ ∞ (deriv (K.toFun i)) :=
    (contDiff_infty_iff_deriv.1 (K.toLink.contDiff i)).2
  have hper (i : Fin n) (t : ℝ) : deriv (K.toFun i) (t + 2 * Real.pi) = deriv (K.toFun i) t := by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · t) (funext (K.toLink.periodic i))
  withFraming K.toLink
    (fun i t => K.framing i t - (u * (⟪K.framing i t, deriv (K.toFun i) t⟫_ℝ /
      ⟪deriv (K.toFun i) t, deriv (K.toFun i) t⟫_ℝ)) • deriv (K.toFun i) t)
    (fun i => (K.contDiff_framing i).sub ((contDiff_const.mul
      (((K.contDiff_framing i).inner ℝ (hd i)).div ((hd i).inner ℝ (hd i)) fun t =>
        inner_self_ne_zero.2 (K.toLink.deriv_ne_zero i t))).smul (hd i)))
    (fun i t => by simp only [K.periodic_framing i t, hper i t])
    fun i t c h => K.not_tangent i t _ (sub_eq_iff_eq_add.1 h |>.trans (add_smul _ _ _).symm)

/-- The framed link `K` with the part of its field that is perpendicular to the link. -/
noncomputable abbrev perpendicular (K : FramedLink F n) : FramedLink F n :=
  K.towardsPerpendicular 1

variable (K : FramedLink F n)

/-- The perpendicular part is perpendicular to the link. -/
theorem inner_perpendicular (i : Fin n) (t : ℝ) :
    ⟪K.perpendicular.framing i t, deriv (K.toFun i) t⟫_ℝ = 0 := by
  refine (inner_sub_left _ _ _).trans ?_
  rw [real_inner_smul_left, one_mul,
    div_mul_cancel₀ _ (inner_self_ne_zero.2 (K.toLink.deriv_ne_zero i t)), sub_self]

/-- A perpendicular field stays as it is. -/
theorem towardsPerpendicular_eq_self {u : ℝ}
    (h : ∀ i t, u * ⟪K.framing i t, deriv (K.toFun i) t⟫_ℝ = 0) : K.towardsPerpendicular u = K :=
  ext' (fun _ _ => rfl) fun i t => by
    simp [towardsPerpendicular, ← mul_div_assoc, h i t]

/-- **A framing is a field perpendicular to the link**, up to isotopy: every framed link is isotopic
to one with a perpendicular field along the same curves, and isotopic framed links with
perpendicular fields are isotopic through such framed links. -/
theorem exists_isotopicB_perpendicular :
    (∀ K : FramedLink F n, ∃ K' : FramedLink F n, K'.toLink = K.toLink ∧
      (∀ i t, ⟪K'.framing i t, deriv (K'.toFun i) t⟫_ℝ = 0) ∧ K.IsotopicB K') ∧
    ∀ K K' : FramedLink F n, (∀ i t, ⟪K.framing i t, deriv (K.toFun i) t⟫_ℝ = 0) →
      (∀ i t, ⟪K'.framing i t, deriv (K'.toFun i) t⟫_ℝ = 0) → K.IsotopicB K' →
        ∃ G : ℝ → FramedLink F n, (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).toFun i p.2) ∧
          (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).framing i p.2) ∧ G 0 = K ∧ G 1 = K' ∧
            ∀ u i t, ⟪(G u).framing i t, deriv ((G u).toFun i) t⟫_ℝ = 0 := by
  have key (G : ℝ → FramedLink F n) (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r)
      (h : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).toFun i p.2)
      (h' : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).framing i p.2) (i : Fin n) :
      ContDiff ℝ ∞ fun p : ℝ × ℝ => ((G p.1).towardsPerpendicular (r p.1)).framing i p.2 := by
    have hd := contDiff_deriv_slice (Γ := fun u t => (G u).toFun i t) (h i)
    exact (h' i).sub (((hr.comp contDiff_fst).mul (((h' i).inner ℝ hd).div (hd.inner ℝ hd)
      fun p => inner_self_ne_zero.2 ((G p.1).toLink.deriv_ne_zero i p.2))).smul hd)
  refine ⟨fun K => ⟨K.perpendicular, rfl, K.inner_perpendicular, fun u => K.towardsPerpendicular u,
    fun i => (K.toLink.contDiff i).comp contDiff_snd,
    key (fun _ => K) id contDiff_id (fun i => (K.toLink.contDiff i).comp contDiff_snd)
      fun i => (K.contDiff_framing i).comp contDiff_snd,
    K.towardsPerpendicular_eq_self fun i t => zero_mul _, rfl⟩, ?_⟩
  rintro K K' hK hK' ⟨G, h, h', rfl, rfl⟩
  exact ⟨fun u => (G u).perpendicular, h, key G 1 contDiff_const h h',
    (G 0).towardsPerpendicular_eq_self fun i t => by rw [hK, mul_zero],
    (G 1).towardsPerpendicular_eq_self fun i t => by rw [hK', mul_zero],
    fun u => (G u).inner_perpendicular⟩

end Knot.FramedLink
