/-
The curves `z ↦ (z ^ p, z ^ q)` of the torus as links, and the resolution of the crossing of the
horizontal with the vertical circle.
-/
import Canon.Lemmas.FurtherTheory.CutGraphExamples
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.FurtherTheorems.TorusSkein.Coordinate
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.TorusThreaded
import Canon.Lemmas.Surface.LevelLink
import Canon.Lemmas.Torus.Automorphism

/-!
# Slope curves of the torus as links

* `FurtherTheorems.TorusSkein.exists_link_slope`: the curve `z ↦ (z ^ p, z ^ q)` for coprime `p`, `q`.
* `FurtherTheorems.TorusSkein.exists_isSkeinTriple_circles`: the framed links over the horizontal and
  the vertical circle, over the diagonal and over the antidiagonal give a skein triple.
* `FurtherTheorems.TorusSkein.curveClass_diagonal_ne`: the classes of the diagonal and of the
  antidiagonal are different.
-/

open Set Skein
open scoped Manifold

namespace FurtherTheorems.TorusSkein

/-- For coprime `p` and `q` the curve `z ↦ (z ^ p, z ^ q)` of the torus is a smooth simple closed
curve. -/
theorem exists_link_slope {p q : ℤ} (h : IsCoprime p q) :
    ∃ K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1, K.carrier = torusCurve p q := by
  obtain ⟨a, b, hab⟩ := h
  have hdet : b * q - p * -a = 1 := by linear_combination hab
  refine ⟨(Surface.LevelLink.longitudeLink 1).mapDiffeo (Torus.linDiffeomorph hdet), ?_⟩
  rw [Knot.Link.carrier_mapDiffeo, Surface.LevelLink.carrier_longitudeLink,
    ← Torus.range_slopeMap_zero_one]
  have := Torus.linMap_image_range_slopeMap b p (-a) q 0 1
  simp only [mul_one, mul_zero, zero_add] at this
  exact this

/-- **The crossing of the horizontal with the vertical circle.**  Let `V K` be the framed link that
stands vertically over the simple closed curve `K` of the torus.  For the standard orientation of
the torus, the link `V K₁` over the horizontal circle, stacked above the link `V K₂` over the
vertical circle, and the links over the diagonal and the antidiagonal are isotopic to the three
links of a skein triple.  With the vertical circle above, the diagonal and the antidiagonal are
exchanged. -/
theorem exists_isSkeinTriple_circles :
    ∃ K₁ K₂ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1,
      (K₁.carrier = torusCurve 1 0 ∧ K₂.carrier = torusCurve 0 1 ∧ K₃.carrier = torusCurve 1 1 ∧
        K₄.carrier = torusCurve 1 (-1)) ∧ Surface.CrossOnce K₁.carrier K₂.carrier ∧
      ∀ V : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1 →
          FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
        (∀ K, V K = FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
          (inwardCopy ((𝓡 1).prod (𝓡 1)) K.carrier ×ˢ Icc (-1 : ℝ) 1)) →
        (∃ Lp L0 Li : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
          IsSkeinTriple (thickenedOrientation Surface.torusOrientation) Lp L0 Li ∧
            ((V K₁).stack (V K₂)).IsotopicB Lp ∧ (V K₃).IsotopicB L0 ∧ (V K₄).IsotopicB Li) ∧
          ∃ Lp L0 Li : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
            IsSkeinTriple (thickenedOrientation Surface.torusOrientation) Lp L0 Li ∧
              ((V K₂).stack (V K₁)).IsotopicB Lp ∧ (V K₄).IsotopicB L0 ∧ (V K₃).IsotopicB Li := by
  obtain ⟨K₁, h₁⟩ := exists_link_slope (p := 1) (q := 0) isCoprime_one_left
  obtain ⟨K₂, h₂⟩ := exists_link_slope (p := 0) (q := 1) isCoprime_one_right
  obtain ⟨K₃, h₃⟩ := exists_link_slope (p := 1) (q := 1) isCoprime_one_left
  obtain ⟨K₄, h₄⟩ := exists_link_slope (p := 1) (q := -1) isCoprime_one_left
  refine ⟨K₁, K₂, K₃, K₄, ⟨h₁, h₂, h₃, h₄⟩, ?_, fun V hV => ?_⟩
  · rw [h₁, h₂]
    exact Canon.CutGraphExamples.crossOnce_slope rfl
  have hI : (-1 : ℝ) < 1 := by norm_num
  have key {K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} {p q : ℤ} (hco : IsCoprime p q)
      (hK : K.carrier = torusCurve p q) :
      (V K : Set ((Circle × Circle) × ℝ)) = torusCurve p q ×ˢ Icc (-1 : ℝ) 1 := by
    rw [hV, inwardCopy_of_boundaryless, hK]
    exact coe_ofSet_torusCurve_prod_Icc hco hI
  have triple {K K' L L' : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} {p q r s : ℤ}
      (h : p * s - q * r = 1) (hK : K.carrier = torusCurve p q) (hK' : K'.carrier = torusCurve r s)
      (hL : L.carrier = torusCurve (p + r) (q + s))
      (hL' : L'.carrier = torusCurve (p - r) (q - s)) :=
    exists_isSkeinTriple_torusCurve h (L := (V K).stack (V K')) (L0 := V L) (Li := V L')
      (a := Real.exp (-1)) (b := Real.exp 1) (c := -Real.exp (- -1)) (d := -Real.exp (-1))
      (Real.exp_lt_exp.2 hI) (neg_lt_neg (Real.exp_lt_exp.2 (by norm_num)))
      (by linarith [Real.exp_pos (-1 : ℝ)]) hI hI
      (by rw [FramedLink.coe_stack, key ⟨s, -r, by linarith⟩ hK, key ⟨-q, p, by linarith⟩ hK',
        prodMap_image_prod, prodMap_image_prod, image_id, image_id, Height.image_up_Icc,
        Height.image_down_Icc])
      (key ⟨s, -r, by linarith⟩ hL) (key ⟨s, -r, by linarith⟩ hL')
  exact ⟨triple (p := 1) (q := 0) (r := 0) (s := 1) (by norm_num) h₁ h₂ h₃ h₄,
    triple (p := 0) (q := 1) (r := -1) (s := 0) (by norm_num) h₂
      (h₁.trans (torusCurve_neg_neg 1 0).symm) (h₄.trans (torusCurve_neg_neg 1 (-1)).symm) h₃⟩

/-- The classes of the diagonal and of the antidiagonal in the skein algebra of the torus are
different. -/
theorem curveClass_diagonal_ne (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) :
    curveClass Surface.torusOrientation R A (torusCurve 1 1) ≠
      curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) := fun h => by
  have hr (q : ℤ) : TorusProductToSum.IsRep (1, q) ∧ IsCoprime (1 : ℤ) q :=
    ⟨Or.inl one_pos, isCoprime_one_left⟩
  have h' := (linearIndependent_one_pow_curveClass_torusCurve R A).injective
    (a₁ := some (⟨(1, 1), hr 1⟩, 0)) (a₂ := some (⟨(1, -1), hr (-1)⟩, 0)) (by simpa using h)
  simp at h'

end FurtherTheorems.TorusSkein
