import Canon.Lemmas.QuantumTrace.Classical.FaceSide
import Canon.Lemmas.Surface.IdealRealization.Chart

/-!
# Glued triangles developed side by side are immersed

Let a surface be glued from ideal triangles, and let a continuous map send every triangle to an
ideal triangle of the hyperbolic plane, neighbouring triangles to the two sides of a geodesic.  Then
no edge has more than two sides, and the map is injective near every point.
-/

open Set Topology UpperHalfPlane Surface
open scoped MatrixGroups

namespace Published2.ShearedTriangles

open Teichmuller

variable {F E : Type*} {side : F → Fin 3 → E} {x : E → ℝ} {dev : IdealRealization side → ℍ}

/-- The standard ideal triangle has a point to the left of the imaginary axis. -/
theorem standardTriangle_ne_shearedTriangle (t : ℝ) : standardTriangle ≠ shearedTriangle t := by
  intro h
  let p : ℍ := ⟨⟨-1 / 2, 1⟩, one_pos⟩
  have hp : p ∈ standardTriangle := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [p, UpperHalfPlane.re, Complex.normSq_mk]
  obtain ⟨z, hz, hpz⟩ := h ▸ hp
  have him : p.im = t * z.im := by simpa using congrArg Complex.im hpz
  have hre : p.re = -(t * z.re) := by simpa using congrArg Complex.re hpz
  have ht : 0 < t := pos_of_mul_pos_left (him ▸ p.im_pos) z.im_pos.le
  have h1 : p.re = -1 / 2 := rfl
  nlinarith [hz.2.1]

/-- The number of an edge where two triangles meet is positive. -/
theorem pos_of_range_eq_shearedTriangle {c : idealTriangle → ℍ} {t : ℝ}
    (h : range c = shearedTriangle t) (y : idealTriangle) : 0 < t := by
  obtain ⟨z, -, hz⟩ := h ▸ mem_range_self y
  have him : (c y).im = t * z.im := by simpa using congrArg Complex.im hz
  exact pos_of_mul_pos_left (him ▸ (c y).im_pos) z.im_pos.le

section

variable
  (hf : ∀ p k, ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (IdealRealization.mk side p y)) k)
  (hr : ∀ p q k l, (p, k) ≠ (q, l) → side p k = side q l → ∀ g : SL(2, ℝ),
    IsStandardFace (fun y => g • dev (IdealRealization.mk side p y)) k →
      range (fun y => g • dev (IdealRealization.mk side q y)) = shearedTriangle (x (side p k)))

include hf hr

/-- No edge has three sides. -/
theorem sideLeTwo_of_range_eq : SideLeTwo side := by
  rintro ⟨p, k⟩ ⟨q, l⟩ ⟨r, m⟩ h h'
  by_contra! hne
  obtain ⟨h1, h2, h3⟩ := hne
  obtain ⟨g, hg⟩ := hf p k
  obtain ⟨g', hg'⟩ := hf q l
  have e1 := hr p q k l h1 h g hg
  have e2 := hr p r k m h3 (h.trans h') g hg
  have e3 := hr q r l m h2 h' g' hg'
  have key (s : F) : range (fun y => g' • dev (IdealRealization.mk side s y)) =
      (fun z => (g' * g⁻¹) • z) '' range (fun y => g • dev (IdealRealization.mk side s y)) := by
    rw [← range_comp]
    exact congrArg range (funext fun y => by simp [mul_smul])
  refine standardTriangle_ne_shearedTriangle (x (side q l)) (hg'.2.1.symm.trans ?_)
  rw [key, e1, ← e2, ← key, e3]

/-- Points of two triangles with a common edge that have the same image are glued. -/
theorem mk_eq_mk_of_dev_eq (hc : Continuous dev) {p q : F} {k l : Fin 3} (hpq : (p, k) ≠ (q, l))
    (hs : side p k = side q l) {y z : idealTriangle}
    (h : dev (IdealRealization.mk side p y) = dev (IdealRealization.mk side q z)) :
    IdealRealization.mk side p y = IdealRealization.mk side q z := by
  obtain ⟨g, hg⟩ := hf p k
  obtain ⟨g', hg'⟩ := hf q l
  have hD := hr p q k l hpq hs g hg
  have ht := pos_of_range_eq_shearedTriangle hD y
  have hc' : Continuous fun y => g • dev (IdealRealization.mk side p y) :=
    (continuous_const_smul g).comp (hc.comp (IdealRealization.continuous_mk side p))
  have hglue (u : idealTriangle) (hu : (u : Fin 3 → ℝ) (k + 2) = 0) :
      ∃ v, IdealRealization.mk side p u = IdealRealization.mk side q v := by
    obtain ⟨τ, -, rfl⟩ := exists_eq_sidePoint hu
    refine ⟨Teichmuller.sidePoint l (flipParam τ), IdealRealization.mk_eq_mk_of_glued
      ⟨k, l, hpq, hs, hu, Teichmuller.sidePoint_add_two l _, ?_, ?_⟩⟩
    · exact (sideAt_self l _).trans ((sub_sub_cancel _ _).trans (sideAt_add_one k _).symm)
    · exact (sideAt_add_one l _).trans (sideAt_self k _).symm
  have hside (u : idealTriangle) (hu : (u : Fin 3 → ℝ) (k + 2) = 0) :
      (g • dev (IdealRealization.mk side p u)).re = 0 := by
    obtain ⟨v, hv⟩ := hglue u hu
    exact re_eq_zero_of_mem_standardTriangle_of_mem_shearedTriangle ht (hg.2.1 ▸ mem_range_self u)
      (hD ▸ hv ▸ mem_range_self v)
  have hy := (hg.re_eq_zero_iff hc' hside y).1
    (re_eq_zero_of_mem_standardTriangle_of_mem_shearedTriangle ht (hg.2.1 ▸ mem_range_self y)
      (hD ▸ h ▸ mem_range_self z))
  obtain ⟨v, hv⟩ := hglue y hy
  rw [hv] at h ⊢
  rw [hg'.1 (congrArg (g' • ·) h)]

/-- The map is injective near every point. -/
theorem exists_injOn (hc : Continuous dev) (a : IdealRealization side) :
    ∃ U ∈ 𝓝 a, InjOn dev U := by
  have hs := sideLeTwo_of_range_eq hf hr
  have hinj (p : F) {y z : idealTriangle}
      (h : dev (IdealRealization.mk side p y) = dev (IdealRealization.mk side p z)) : y = z := by
    obtain ⟨g, hg⟩ := hf p 0
    exact hg.1 (congrArg (g • ·) h)
  obtain ⟨p, y, rfl⟩ := IdealRealization.exists_rep a
  by_cases hy : ∀ i, 0 < (y : Fin 3 → ℝ) i
  · refine ⟨_, (IdealRealization.isOpen_faceNhd hs p).mem_nhds ⟨y, rfl, hy⟩, ?_⟩
    rintro _ ⟨u, rfl, -⟩ _ ⟨v, rfl, -⟩ h
    rw [hinj p h]
  · push Not at hy
    obtain ⟨i, hi⟩ := hy
    have hi' : (y : Fin 3 → ℝ) (i + 1 + 2) = 0 := by
      rw [show i + 1 + 2 = i by fin_cases i <;> rfl]
      exact le_antisymm hi (y.2.1.1 i)
    refine ⟨_, (IdealRealization.isOpen_edgeNhd hs (side p (i + 1))).mem_nhds
      ⟨p, y, i + 1, rfl, nearSide_of_side y.2 hi', rfl⟩, ?_⟩
    rintro _ ⟨q, u, k, rfl, -, hk⟩ _ ⟨r, v, l, rfl, -, hl⟩ h
    by_cases hne : (q, k) = (r, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
      rw [hinj q h]
    · exact mk_eq_mk_of_dev_eq hf hr hc hne (hk.trans hl.symm) h

end

end Published2.ShearedTriangles
