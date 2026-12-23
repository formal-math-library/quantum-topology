/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Push
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Series.Roof

/-!
# The solid torus under an annulus

Four triangles of a region make an annulus, which may be folded along its upper circle.  The region
is pushed into itself under the annulus and leaves a solid torus in its collar.

## Main definitions

* `FurtherTheorems.GraphHQFT.wedgeProj`: the solid torus over an annulus.
* `FurtherTheorems.GraphHQFT.Region.IsDepth`: the depth of the push.
* `FurtherTheorems.GraphHQFT.Region.Model.under`: the solid torus.

## Main results

* `FurtherTheorems.GraphHQFT.Region.exists_isDepth`: there is a depth.
* `FurtherTheorems.GraphHQFT.Region.Model.under_mem_image_push_iff`: where the pushed region meets the
  solid torus.
* `FurtherTheorems.GraphHQFT.Region.Model.carrier_subset_under`: they cover the region.
-/

open Function Set DefectTQFT HQFT DefectTQFT.SurgeryHQFT Manifold
open scoped unitInterval

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The depth under an annulus. -/
def ringDip (u : ℝ) : ℝ :=
  (1 - |2 * u - 1|) / 2

theorem ringDip_nonneg {u : ℝ} (hu : u ∈ I) : 0 ≤ ringDip u := by
  have := abs_le.2 ⟨show -1 ≤ 2 * u - 1 by linarith [hu.1], show 2 * u - 1 ≤ 1 by linarith [hu.2]⟩
  unfold ringDip
  linarith

theorem ringDip_lt_one (u : ℝ) : ringDip u < 1 := by
  have := abs_nonneg (2 * u - 1)
  unfold ringDip
  linarith

theorem ringDip_eq_zero {u : ℝ} (hu : u = 0 ∨ u = 1) : ringDip u = 0 := by
  rcases hu with rfl | rfl <;> norm_num [ringDip]

theorem continuous_ringDip : Continuous ringDip := by
  unfold ringDip
  fun_prop

/-- The point of the annulus over a point of the solid torus. -/
def wedgeProj : C(wedge × Circle, Circle × I) where
  toFun v := (v.2, ⟨((v.1 : ℂ).re + 1) / 2, by
    have := abs_le.1 (sub_nonneg.1 (v.1.2.1.trans v.1.2.2))
    constructor <;> linarith [this.1, this.2]⟩)
  continuous_toFun := by
    refine continuous_snd.prodMk (Continuous.subtype_mk ?_ _)
    exact ((Complex.continuous_re.comp
      (continuous_subtype_val.comp continuous_fst)).add_const 1).div_const 2

theorem wedgeProj_floorMap (z : Circle × I) : wedgeProj (floorMap z) = z :=
  Prod.ext rfl (Subtype.ext (show (2 * (z.2 : ℝ) - 1 + 1) / 2 = z.2 by ring))

theorem wedgeProj_roofMap (z : Circle × I) : wedgeProj (roofMap z) = z :=
  wedgeProj_floorMap z

theorem eq_of_wedgeProj_eq {v v' : wedge × Circle} (h : wedgeProj v = wedgeProj v')
    (h' : (v.1 : ℂ).im = (v'.1 : ℂ).im) : v = v' := by
  have e : ((v.1 : ℂ).re + 1) / 2 = ((v'.1 : ℂ).re + 1) / 2 :=
    congrArg (fun z : Circle × I => (z.2 : ℝ)) h
  exact Prod.ext (Subtype.ext (Complex.ext (by linarith) h'))
    (congrArg (fun z : Circle × I => z.1) h)

theorem ringDip_wedgeProj (v : wedge × Circle) :
    ringDip (wedgeProj v).2 = (1 - |(v.1 : ℂ).re|) / 2 :=
  congrArg (fun r : ℝ => (1 - |r|) / 2)
    (show 2 * (((v.1 : ℂ).re + 1) / 2) - 1 = (v.1 : ℂ).re by ring)

/-- The points of the roof. -/
theorem exists_roofMap_eq_iff {v : wedge × Circle} :
    (∃ z, roofMap z = v) ↔ 1 - |(v.1 : ℂ).re| ≤ (v.1 : ℂ).im := by
  constructor
  · rintro ⟨z, rfl⟩
    exact le_rfl
  · intro hv
    refine ⟨wedgeProj v, eq_of_wedgeProj_eq (wedgeProj_roofMap _) ?_⟩
    have e : 1 - |2 * ((wedgeProj v).2 : ℝ) - 1| = 1 - |(v.1 : ℂ).re| := by
      have := ringDip_wedgeProj v
      unfold ringDip at this
      linarith
    exact e.trans (le_antisymm hv v.1.2.2)

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x}

variable (P) in
/-- **A depth under an annulus** of four triangles: it is zero on the other ones. -/
structure IsDepth (index : Fin 4 → P.Index) (β : C(Circle × I, P.rim)) (δ : C(P.rim, ℝ)) :
    Prop where
  band_ring : ∀ m q, β (ring m q) = P.rimFace (index m) q
  apply_band : ∀ z, δ (β z) = ringDip z.2
  apply_other : ∀ i ∉ range index, ∀ q, δ (P.rimFace i q) = 0

variable {index : Fin 4 → P.Index} {β : C(Circle × I, P.rim)} {δ : C(P.rim, ℝ)}

/-- **There is a depth** under an annulus, which may be folded along its circles. -/
theorem exists_isDepth (hP : P.IsRegular) (hβ : ∀ m q, β (ring m q) = P.rimFace (index m) q)
    (hfold : ∀ z z', β z = β z' → ringDip z.2 = ringDip z'.2)
    (hother : ∀ i ∉ range index, ∀ q z, P.rimFace i q = β z → (z.2 : ℝ) = 0 ∨ (z.2 : ℝ) = 1) :
    ∃ δ, P.IsDepth index β δ := by
  classical
  obtain ⟨n, e, -⟩ := hP.isClosedPattern
  have : Finite P.Index := .of_equiv _ e
  let d : P.rim → ℝ := extend β (fun z => ringDip z.2) 0
  have h₁ : ∀ z, d (β z) = ringDip z.2 := FactorsThrough.extend_apply (fun z z' => hfold z z') 0
  have h₂ : ∀ i ∉ range index, ∀ q, d (P.rimFace i q) = 0 := fun i hi q => by
    by_cases hz : ∃ z, β z = P.rimFace i q
    · obtain ⟨z, hz⟩ := hz
      rw [← hz, h₁]
      exact ringDip_eq_zero (hother i hi q z hz.symm)
    · exact extend_apply' _ _ _ hz
  have hd : ∀ i, Continuous fun q => d (P.rimFace i q) := fun i => by
    by_cases hi : i ∈ range index
    · obtain ⟨m, rfl⟩ := hi
      simp only [← hβ, h₁]
      exact continuous_ringDip.comp
        (continuous_subtype_val.comp (continuous_snd.comp (ring m).continuous))
    · simp only [h₂ i hi]
      exact continuous_const
  obtain ⟨δ, hδ⟩ := exists_map_of_faces (f := P.rimFace) (g := fun i => ⟨_, hd i⟩)
    (fun y => by
      obtain ⟨i, q, hq⟩ := mem_iUnion.1 y.2
      exact ⟨i, q, Subtype.ext hq⟩) fun i j q r hij => congrArg d hij
  refine ⟨δ, hβ, fun z => ?_, fun i hi q => (hδ i q).trans (h₂ i hi q)⟩
  obtain ⟨m, q, rfl⟩ := exists_ring_eq z
  rw [hβ, hδ]
  exact (congrArg d (hβ m q).symm).trans (h₁ _)

namespace IsDepth

variable (h : P.IsDepth index β δ)

include h

theorem mem_range_or_eq_zero (y : P.rim) : y ∈ range β ∨ δ y = 0 := by
  obtain ⟨i, q, hq⟩ := mem_iUnion.1 y.2
  obtain rfl : P.rimFace i q = y := Subtype.ext hq
  by_cases hi : i ∈ range index
  · obtain ⟨m, rfl⟩ := hi
    exact .inl ⟨_, h.band_ring m q⟩
  · exact .inr (h.apply_other i hi q)

theorem nonneg (y : P.rim) : 0 ≤ δ y := by
  rcases h.mem_range_or_eq_zero y with ⟨z, rfl⟩ | hy
  · exact (ringDip_nonneg z.2.2).trans_eq (h.apply_band z).symm
  · exact hy.ge

theorem lt_one (y : P.rim) : δ y < 1 := by
  rcases h.mem_range_or_eq_zero y with ⟨z, rfl⟩ | hy
  · exact (h.apply_band z).trans_lt (ringDip_lt_one _)
  · exact hy.trans_lt one_pos

theorem apply_vertex (i : P.Index) (l : Fin 3) : δ (P.rimFace i (stdSimplex.vertex l)) = 0 := by
  by_cases hi : i ∈ range index
  · obtain ⟨m, rfl⟩ := hi
    rw [← h.band_ring, h.apply_band]
    refine ringDip_eq_zero (u := ringHeight m (stdSimplex.vertex l)) ?_
    fin_cases m <;> fin_cases l <;> simp [ringHeight, ringWeight]
  · exact h.apply_other i hi _

end IsDepth

namespace Model

variable (D : P.Model)

/-- **The solid torus under an annulus**. -/
def under (β : C(Circle × I, P.rim)) : C(wedge × Circle, P.around.W) where
  toFun v := D.place (D.collar (halfLineMk ((v.1 : ℂ).im / 2), β (wedgeProj v)))
  continuous_toFun := D.place.continuous.comp (D.isOpenEmbedding_collar.continuous.comp
    ((continuous_halfLineMk.comp ((Complex.continuous_im.comp
      (continuous_subtype_val.comp continuous_fst)).div_const 2)).prodMk
        (β.comp wedgeProj).continuous))

theorem halfLineCoord_under (v : wedge × Circle) :
    halfLineCoord (halfLineMk ((v.1 : ℂ).im / 2)) = (v.1 : ℂ).im / 2 :=
  halfLineCoord_mk_of_nonneg (div_nonneg v.1.2.1 two_pos.le)

theorem under_mem (v : wedge × Circle) : D.under β v ∈ P.carrier :=
  D.range_place.le (mem_range_self _)

theorem under_mem_rim_iff {v : wedge × Circle} : D.under β v ∈ P.rim ↔ (v.1 : ℂ).im = 0 := by
  refine (D.place_collar_mem_iff _).trans ?_
  rw [halfLineCoord_under, div_eq_zero_iff, or_iff_left two_ne_zero]

theorem under_eq_iff {v v' : wedge × Circle} : D.under β v = D.under β v' ↔
    (v.1 : ℂ).im = (v'.1 : ℂ).im ∧ β (wedgeProj v) = β (wedgeProj v') := by
  refine (D.injective_place.eq_iff.trans (D.isOpenEmbedding_collar.injective.eq_iff.trans
    Prod.ext_iff)).trans (and_congr_left' ⟨fun e => ?_, fun e => by rw [e]⟩)
  have e := congrArg halfLineCoord e
  rw [halfLineCoord_under, halfLineCoord_under] at e
  linarith

theorem under_floorMap (z : Circle × I) : D.under β (floorMap z) = β z := by
  show D.place (D.collar (halfLineMk (0 / 2), β (wedgeProj (floorMap z)))) = _
  rw [wedgeProj_floorMap, zero_div, D.place_collar_zero]

variable (h : P.IsDepth index β δ)

include h

theorem under_roofMap (z : Circle × I) : D.under β (roofMap z) = D.push δ (β z) := by
  rw [D.push_rim, h.apply_band]
  show D.place (D.collar (halfLineMk _, β (wedgeProj (roofMap z)))) = _
  rw [wedgeProj_roofMap]
  rfl

/-- **The pushed region meets the solid torus** in its roof. -/
theorem under_mem_image_push_iff {v : wedge × Circle} :
    D.under β v ∈ D.push δ '' P.carrier ↔ ∃ z, roofMap z = v := by
  refine (D.mem_image_push_iff δ h.nonneg h.lt_one _).trans ?_
  rw [h.apply_band, halfLineCoord_under, ringDip_wedgeProj, exists_roofMap_eq_iff,
    div_le_div_iff_of_pos_right two_pos]

/-- **The pushed region and the solid torus** cover the region. -/
theorem carrier_subset_under : P.carrier ⊆ D.push δ '' P.carrier ∪ range (D.under β) := by
  intro w hw
  by_cases hw' : w ∈ D.push δ '' P.carrier
  · exact .inl hw'
  obtain ⟨⟨t, y⟩, hp, rfl⟩ := D.exists_collar_eq δ h.nonneg h.lt_one hw hw'
  rcases h.mem_range_or_eq_zero y with ⟨z, rfl⟩ | hy
  · have ht : halfLineCoord t < ringDip z.2 := hp.trans_eq (h.apply_band z)
    have ht' : 2 * halfLineCoord t ≤ 1 - |2 * (z.2 : ℝ) - 1| := by
      unfold ringDip at ht
      linarith
    refine .inr ⟨(⟨⟨2 * z.2 - 1, 2 * halfLineCoord t⟩,
      mul_nonneg two_pos.le (halfLineCoord_nonneg t), ht'⟩, z.1), ?_⟩
    show D.place (D.collar (halfLineMk (2 * halfLineCoord t / 2), β (wedgeProj (floorMap z)))) = _
    rw [wedgeProj_floorMap, mul_div_cancel_left₀ _ two_ne_zero, halfLineMk_coord]
  · exact absurd (hp.trans_eq hy) (halfLineCoord_nonneg t).not_gt

/-- An inner point of the solid torus is joined to the pushed region inside. -/
theorem exists_push_mem {v : wedge × Circle} {S : Set P.around.W} (hS : P.carrier \ P.rim ⊆ S)
    (hv : D.under β v ∉ P.rim) :
    ∃ p ∈ P.carrier, D.push δ p ∈ connectedComponentIn S (D.under β v) := by
  rw [under_mem_rim_iff] at hv
  let c (t : Icc (v.1 : ℂ).im (1 - |(v.1 : ℂ).re|)) : wedge × Circle :=
    (⟨⟨(v.1 : ℂ).re, t⟩, v.1.2.1.trans t.2.1, t.2.2⟩, v.2)
  have hc : Continuous c := (Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk continuous_subtype_val)) _).prodMk continuous_const
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := (v.1 : ℂ).im)
    (b := 1 - |(v.1 : ℂ).re|))
  have hsub : range (D.under β ∘ c) ⊆ S := by
    rintro - ⟨t, rfl⟩
    exact hS ⟨D.under_mem _, fun ht => ((v.1.2.1.lt_of_ne' hv).trans_le t.2.1).ne'
      (D.under_mem_rim_iff.1 ht)⟩
  obtain ⟨p, hp, e⟩ := (D.under_mem_image_push_iff h (v := c ⟨_, right_mem_Icc.2 v.1.2.2⟩)).2
    (exists_roofMap_eq_iff.2 le_rfl)
  refine ⟨p, hp, ?_⟩
  rw [e]
  exact (isPreconnected_range ((D.under β).continuous.comp hc)).subset_connectedComponentIn
    ⟨⟨_, left_mem_Icc.2 v.1.2.2⟩, rfl⟩ hsub (mem_range_self _)

end Model

end Region

end FurtherTheorems.GraphHQFT

end
