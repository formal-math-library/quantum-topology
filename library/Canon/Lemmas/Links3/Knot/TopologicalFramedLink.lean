/-
Solid tori used to test topological framed links.
-/
import Canon.FiniteTypeFoundations.FiniteType.Surgery
import Canon.Lemmas.Knot.TubeProduct
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Solid tori around parallel circles in space

* `Published3.discTorus`: the solid torus over the open unit disc as `S¹ × ℂ`.
* `Published3.stackedTorus i`: the solid torus around the unit circle at the height `i π` in space,
  given as `ℂ × ℝ`.
* `Published3.isOpenEmbedding_stackedTorus`, `Published3.disjoint_range_stackedTorus`: they are
  disjoint open solid tori.
-/

open Topology Real Set Metric

namespace Published3

/-- The circle `ℝ` modulo `2π` and the open unit disc as the plane: the map from the open solid
torus over the unit disc to `S¹ × ℂ`. -/
noncomputable def discTorus (q : ℝ × ℂ) : Circle × ℂ :=
  (Circle.exp q.1, (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm q.2)

/-- The open solid torus over the unit disc covers `S¹ × ℂ`. -/
theorem isOpenQuotientMap_discTorus :
    IsOpenQuotientMap ((univ ×ˢ ball (0 : ℂ) 1).domRestrict discTorus) := by
  set e := (OpenPartialHomeomorph.refl ℝ).prod (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm
  have h : IsOpenQuotientMap (Prod.map Circle.exp (id : ℂ → ℂ)) :=
    IsOpenQuotientMap.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      isLocalHomeomorph_circleExp.isOpenMap⟩ .id
  refine ⟨?_, h.continuous.comp e.isOpenEmbedding_restrict.continuous,
    h.isOpenMap.comp e.isOpenEmbedding_restrict.isOpenMap⟩
  rintro ⟨z, w⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨⟨(t, OpenPartialHomeomorph.univUnitBall w), trivial,
    OpenPartialHomeomorph.univUnitBall.map_source (x := w) trivial⟩, ?_⟩
  exact Prod.ext rfl (OpenPartialHomeomorph.univUnitBall.left_inv (x := w) trivial)

/-- Two points of the open solid torus over the unit disc have the same image when they agree up to
full turns. -/
theorem discTorus_eq_iff {q q' : ℝ × ℂ} (h : q ∈ univ ×ˢ ball (0 : ℂ) 1)
    (h' : q' ∈ univ ×ˢ ball (0 : ℂ) 1) : discTorus q = discTorus q' ↔
      q.2 = q'.2 ∧ Complex.exp (q.1 * Complex.I) = Complex.exp (q'.1 * Complex.I) := by
  rw [discTorus, discTorus, Prod.mk.injEq, and_comm]
  refine and_congr ⟨fun h1 => ?_, fun h1 => by rw [h1]⟩ ?_
  · exact (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm.injOn h.2 h'.2 h1
  · rw [← Circle.coe_exp, ← Circle.coe_exp, Circle.coe_inj]

/-- Polar coordinates embed the product of the circle and the line in the plane. -/
theorem isOpenEmbedding_exp_mul_circle :
    IsOpenEmbedding fun p : Circle × ℝ => ((exp p.2 : ℝ) : ℂ) * p.1 := by
  refine .of_continuous_injective_isOpenMap (by fun_prop) ?_ ?_
  · rintro ⟨z, s⟩ ⟨w, t⟩ h
    have h2 : ((exp s : ℝ) : ℂ) * z = ((exp t : ℝ) : ℂ) * w := h
    have h1 : exp s = exp t := by
      have h3 := congrArg norm h2
      rwa [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, norm_of_nonneg (exp_pos s).le,
        norm_of_nonneg (exp_pos t).le] at h3
    rw [h1] at h2
    exact Prod.ext (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (exp_pos t).ne') h2))
      (exp_injective h1)
  · refine IsOpenMap.of_comp (f := fun p : ℂ => ((Circle.exp p.im, p.re) : Circle × ℝ))
      (by fun_prop) ?_ ?_
    · rintro ⟨z, s⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨⟨s, t⟩, rfl⟩
    · convert Complex.isOpenMap_exp using 1
      funext p
      simp only [Function.comp_apply, Circle.coe_exp, Complex.ofReal_exp]
      rw [← Complex.exp_add, Complex.re_add_im]

/-- The arc tangent embeds the line in itself. -/
theorem isOpenEmbedding_arctan : IsOpenEmbedding arctan :=
  tanPartialHomeomorph.symm.isOpenEmbedding rfl

/-- The solid torus around the unit circle at the height `i π` in the space `ℂ × ℝ`. -/
noncomputable def stackedTorus (i : ℕ) (p : Circle × ℂ) : ℂ × ℝ :=
  (((exp p.2.re : ℝ) : ℂ) * p.1, π * i + arctan p.2.im)

/-- The solid tori around the parallel circles are open embeddings. -/
theorem isOpenEmbedding_stackedTorus (i : ℕ) : IsOpenEmbedding (stackedTorus i) := by
  have h := isOpenEmbedding_exp_mul_circle.prodMap
    ((Homeomorph.addLeft (π * i)).isOpenEmbedding.comp isOpenEmbedding_arctan)
  exact h.comp (((Homeomorph.refl Circle).prodCongr
    Complex.equivRealProdCLM.toHomeomorph).trans
      (Homeomorph.prodAssoc Circle ℝ ℝ).symm).isOpenEmbedding

/-- Wrapping the circle twice around itself is a local homeomorphism of `S¹ × ℂ`. -/
theorem isLocalHomeomorph_sq_prodMap :
    IsLocalHomeomorph fun p : Circle × ℂ => (p.1 ^ 2, p.2) := by
  have h : IsLocalHomeomorph (Prod.map Circle.exp (id : ℂ → ℂ)) := .mk _ fun p => by
    obtain ⟨e, he, h⟩ := isLocalHomeomorph_circleExp p.1
    exact ⟨e.prod (.refl ℂ), ⟨he, trivial⟩, fun q _ => by rw [h]; rfl⟩
  have h1 : IsLocalHomeomorph ((fun p : Circle × ℂ => (p.1 ^ 2, p.2)) ∘
      Prod.map Circle.exp (id : ℂ → ℂ)) := by
    have h2 := h.comp ((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).prodCongr
      (Homeomorph.refl ℂ)).isLocalHomeomorph
    convert h2 using 1
    funext p
    exact Prod.ext (by simp [two_mul, Circle.exp_add, sq]) rfl
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at h h1 ⊢
  have h2 := h1.of_comp_right h
  rwa [image_univ, (Circle.exp_surjective.prodMap Function.surjective_id).range_eq] at h2

/-- The solid tori around the parallel circles are disjoint. -/
theorem disjoint_range_stackedTorus {i j : ℕ} (h : i ≠ j) :
    Disjoint (Set.range (stackedTorus i)) (Set.range (stackedTorus j)) := by
  wlog hij : i < j generalizing i j
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hij) h.symm)).symm
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 : π * j + arctan q.2.im = π * i + arctan p.2.im := congrArg Prod.snd hq
  have h2 : ((i : ℝ) + 1) ≤ j := by exact_mod_cast hij
  nlinarith [neg_pi_div_two_lt_arctan q.2.im, arctan_lt_pi_div_two p.2.im, pi_pos]

end Published3
