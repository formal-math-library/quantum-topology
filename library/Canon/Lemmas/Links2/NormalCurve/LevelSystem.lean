/-
The parallels of the meridian on the triangulated once-punctured torus are normal.
-/
import Canon.Published2.NormalCurve.Basic
import Canon.Lemmas.Links2.NormalCurve.TorusCurves

/-!
# A normal system on the once-punctured torus

The once-punctured torus is cut into two faces by the meridian, the longitude and the diagonal.
Finitely many parallels of the meridian are a normal system of curves.
-/

open scoped Manifold ContDiff Topology
open Set Real Surface

attribute [local instance] finrank_real_complex_fact'

namespace Published2.NormalCurve

/-- A curve parallel to the meridian has no turn-back: it passes through each of the two faces
from one side to another. -/
theorem hasNoReturn_level (c : Ioo (0 : ℝ) 1) :
    HasNoReturn IdealTriangulation.puncturedTorus (level c) := by
  rintro f k a b η ⟨hab, hη, hf, -, ha, hb⟩
  have hco : ∀ i, ContinuousOn (fun t => (η t : Fin 3 → ℝ) i) (Icc a b) := fun i =>
    (continuous_apply i).comp_continuousOn (continuous_subtype_val.comp_continuousOn hη)
  have hval : ∀ t ∈ Icc a b, IdealTriangulation.torusMap f (toSimplex (η t)) =
      (Circle.exp (2 * π * t), Circle.exp (2 * π * c)) := fun t ht => by
    rw [← IdealTriangulation.puncturedTorus_faceMap_coe, hf t ht]
    rfl
  have hA := left_mem_Icc.2 hab.le
  have hB := right_mem_Icc.2 hab.le
  have hc0 := c.2.1
  have hc1 := c.2.2
  obtain ⟨a0, a1, a2, as, a3, a4, a5⟩ := idealTriangle_facts (η a)
  obtain ⟨b0, b1, b2, bs, b3, b4, b5⟩ := idealTriangle_facts (η b)
  fin_cases f
  · have h1 : ∀ t ∈ Icc a b, (η t : Fin 3 → ℝ) 2 = c := fun t ht => by
      obtain ⟨t0, t1, t2, ts, -⟩ := idealTriangle_facts (η t)
      have h := congrArg Prod.snd (hval t ht)
      change (IdealTriangulation.torusMap 0 _).2 = _ at h
      rw [IdealTriangulation.torusMap_zero] at h
      exact eq_of_exp_eq ⟨t2, by linarith⟩ c h
    have h2 := sub_eq_of_exp_eq hab.le ((hco 1).add (hco 2)) fun t ht => by
      have h := congrArg Prod.fst (hval t ht)
      change (IdealTriangulation.torusMap 0 _).1 = _ at h
      rw [IdealTriangulation.torusMap_zero] at h
      exact h
    have h3 := h1 a hA
    have h4 := h1 b hB
    simp only [Pi.add_apply] at h2
    fin_cases k
    · change (η a : Fin 3 → ℝ) 2 = 0 at ha
      linarith
    · change (η a : Fin 3 → ℝ) 0 = 0 at ha
      change (η b : Fin 3 → ℝ) 0 = 0 at hb
      linarith
    · change (η a : Fin 3 → ℝ) 1 = 0 at ha
      change (η b : Fin 3 → ℝ) 1 = 0 at hb
      linarith
  · have h1 : ∀ t ∈ Icc a b, (η t : Fin 3 → ℝ) 1 + (η t : Fin 3 → ℝ) 2 = c := fun t ht => by
      obtain ⟨t0, t1, t2, ts, -⟩ := idealTriangle_facts (η t)
      have h := congrArg Prod.snd (hval t ht)
      change (IdealTriangulation.torusMap 1 _).2 = _ at h
      rw [IdealTriangulation.torusMap_one] at h
      exact eq_of_exp_eq ⟨by linarith, by linarith⟩ c h
    have h2 := sub_eq_of_exp_eq hab.le (hco 1) fun t ht => by
      have h := congrArg Prod.fst (hval t ht)
      change (IdealTriangulation.torusMap 1 _).1 = _ at h
      rw [IdealTriangulation.torusMap_one] at h
      exact h
    have h3 := h1 a hA
    have h4 := h1 b hB
    fin_cases k
    · change (η a : Fin 3 → ℝ) 2 = 0 at ha
      change (η b : Fin 3 → ℝ) 2 = 0 at hb
      linarith
    · change (η a : Fin 3 → ℝ) 0 = 0 at ha
      linarith
    · change (η a : Fin 3 → ℝ) 1 = 0 at ha
      change (η b : Fin 3 → ℝ) 1 = 0 at hb
      linarith

/-- Finitely many curves parallel to the meridian at different heights are a normal system. -/
theorem isNormalSystem_level {ι : Type*} [Finite ι] {c : ι → Ioo (0 : ℝ) 1}
    (hc : Function.Injective c) :
    IsNormalSystem ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus fun i => level (c i) where
  finite := ‹_›
  contMDiff i := contMDiff_level (c i)
  periodic i := periodic_level (c i)
  velocity_ne_zero i := velocity_level_ne_zero (c i)
  isInteriorPoint _ _ := BoundarylessManifold.isInteriorPoint
  eq_of_apply_eq _ _ _ _ h := ⟨hc (eq_of_level_eq h).1, (eq_of_level_eq h).2⟩
  exists_mem_edgeSet i := ⟨0, 1, level_zero_mem (c i)⟩
  isTransverse _ := isTransverseAtB_angleCurve contDiff_id contDiff_const _ (fun t _ => by simp)
    fun t _ => by simp
  hasNoReturn i := hasNoReturn_level (c i)

end Published2.NormalCurve
