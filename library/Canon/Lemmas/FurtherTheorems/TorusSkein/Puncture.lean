/-
Finitely many simple closed curves of the torus are moved off the neutral element by a translation.
-/
import Canon.Knot.Basic
import Canon.Surface.PuncturedTorus
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.FillPunctures.Push
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Moving curves of the torus off a point

The once-punctured torus `Surface.puncturedTorus` is the torus `Circle × Circle` without its
neutral element.  Finitely many links of the torus miss a common point `p`, because the image of a
smooth curve in a surface has empty interior.  The translation `x ↦ p⁻¹ x` carries them to links
which miss the neutral element, that is, to links of the punctured torus.

## Main results

* `FurtherTheorems.TorusSkein.exists_forall_notMem_carrier`: finitely many links of the torus miss a
  common point.
* `FurtherTheorems.TorusSkein.exists_link_puncturedTorus`: a link of the torus which misses the point
  `p` is carried by the translation by `p⁻¹` to a link of the punctured torus.
-/

open scoped Manifold ContDiff
open Set

namespace FurtherTheorems.TorusSkein

/-- Finitely many links of the torus miss a common point. -/
theorem exists_forall_notMem_carrier {ι : Type*} [Finite ι] {n : ℕ}
    (K : ι → Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n) :
    ∃ p : Circle × Circle, ∀ i, p ∉ (K i).carrier := by
  have hfin : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := by
    simp
  have hcomp : ∀ p : ι × Fin n, IsCompact (range (K p.1 p.2)) := fun p => by
    have h := ((K p.1).periodic p.2).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0
    rw [← h]
    exact isCompact_Icc.image ((K p.1).contMDiff p.2).continuous
  have hd : Dense (⋂ p : ι × Fin n, (range (K p.1 p.2))ᶜ) :=
    dense_iInter_of_isOpen (fun p => (hcomp p).isClosed.isOpen_compl) fun p =>
      interior_eq_empty_iff_dense_compl.1
        (Manifold.interior_range_eq_empty_of_contMDiff hfin ((K p.1).contMDiff p.2))
  obtain ⟨p, hp⟩ := hd.nonempty
  refine ⟨p, fun i hi => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hi
  exact mem_iInter.1 hp (i, j) hj

/-- A link of the torus which misses the point `p` is carried by the translation `x ↦ p⁻¹ x` to a
link of the punctured torus. -/
theorem exists_link_puncturedTorus {n : ℕ}
    (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n) {p : Circle × Circle}
    (hp : p ∉ K.carrier) :
    ∃ K' : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus n,
      Subtype.val '' K'.carrier = (fun x => p⁻¹ * x) '' K.carrier := by
  have hmem : ∀ i t, p⁻¹ * K i t ∈ Surface.puncturedTorus := fun i t h => by
    rw [inv_mul_eq_one] at h
    exact hp (mem_iUnion.2 ⟨i, t, h.symm⟩)
  have hsm : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (fun x : Circle × Circle => p⁻¹ * x) := contMDiff_mul_left
  have hback : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (fun x : Surface.puncturedTorus => p * (x : Circle × Circle)) :=
    contMDiff_mul_left.comp contMDiff_subtype_val
  have hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞
      fun t => (⟨p⁻¹ * K i t, hmem i t⟩ : Surface.puncturedTorus) := fun i =>
    Manifold.contMDiff_opens_iff.2 (hsm.comp (K.contMDiff i))
  refine ⟨⟨fun i t => ⟨p⁻¹ * K i t, hmem i t⟩, hc, fun i t => Subtype.ext ?_, fun i t h0 => ?_,
    fun i j s t h => K.injective (mul_left_cancel (Subtype.ext_iff.1 h))⟩, ?_⟩
  · exact congrArg (p⁻¹ * ·) (K.periodic i t)
  · -- the velocity of the component is the image of that of the translated one
    have h1 : K i = (fun x : Surface.puncturedTorus => p * (x : Circle × Circle)) ∘
        fun t => (⟨p⁻¹ * K i t, hmem i t⟩ : Surface.puncturedTorus) :=
      funext fun t => (mul_inv_cancel_left p (K i t)).symm
    refine K.mfderiv_ne_zero i t ?_
    rw [h1, mfderiv_comp t (hback.mdifferentiableAt (by simp))
      ((hc i).mdifferentiableAt (by simp)), h0, ContinuousLinearMap.comp_zero]
  · simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
    rfl

end FurtherTheorems.TorusSkein
