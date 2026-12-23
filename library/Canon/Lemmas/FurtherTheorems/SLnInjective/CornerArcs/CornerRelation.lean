/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.FaceChart
import Canon.Lemmas.FurtherTheory.TriangleFrame.Turn.Pictures
import Canon.Lemmas.FurtherTheorems.SLnInjective.CornerArcs.AroundPuncture
import Canon.Lemmas.FurtherTheorems.SLnInjective.CornerArcs.BandRise
import Canon.Lemmas.FurtherTheorems.SLnInjective.CornerArcs.TurnValue
import Canon.Lemmas.FurtherTheorems.SLnInjective.CornerArcs.UpwardArcs

/-!
# The relation of two corner arcs

The frame of a triangle has a relation between two legs at a cusp.  The model triangle is embedded
in a surface around a boundary puncture, one side on one boundary ray and the two others on the
other ray.  The relation is then one between two arcs around the puncture, in opposite directions.

## Main results

* `FurtherTheorems.SLnInjective.exists_cornerLegs`: the relation of two corner arcs.
-/

open scoped Manifold ContDiff Topology
open Set Function Surface Skein SLnTriangle RiseArcs WebPicture

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

open FurtherTheory.TriangleFrame

/-- The side of the model triangle that is alone on its boundary ray, the lower one if `b` is `true`
and the upper one otherwise. -/
def cornerSide (b : Bool) : Fin 3 :=
  bif b then 2 else 0

/-- The boundary point of the half-plane between this side and the two others. -/
def cornerPoint (b : Bool) : ℝ :=
  bif b then -1 else 0

/-- The sign of the boundary ray with the two other sides. -/
def cornerSign (b : Bool) : ℝ :=
  bif b then 1 else -1

section Position

variable {ι : ModelTriangle.{u} → EuclideanHalfSpace 2}
  (hι : IsBandModel ModelTriangle.orientation ι)
  (hside : ∀ x ∈ (𝓡∂ 2).boundary ModelTriangle.{u}, ∀ k,
    x ∈ ModelTriangle.triangulation.edgeSet k ↔ bandValue ((ι x).1 1) = sideBand k)
  {x y : ModelTriangle.{u}}

theorem mem_boundary_of_mem_edgeSet {i : Fin 3} (hx : x ∈ ModelTriangle.triangulation.edgeSet i) :
    x ∈ (𝓡∂ 2).boundary ModelTriangle.{u} :=
  (IdealTriangulation.mem_boundary_iff (T := ModelTriangle.triangulation)).2
    ⟨i, IdealTriangulation.isBoundaryEdge_unit _ i, hx⟩

include hι hside

/-- The positions of the three sides in the boundary of the half-plane. -/
theorem band_of_mem {i : Fin 3} (hx : x ∈ ModelTriangle.triangulation.edgeSet i) :
    (i = 0 → 0 < (ι x).1 1) ∧ (i = 1 → -1 < (ι x).1 1 ∧ (ι x).1 1 < 0) ∧
      (i = 2 → (ι x).1 1 < -1) := by
  have hb := mem_boundary_of_mem_edgeSet hx
  have h := (hside x hb i).1 hx
  have h0 := hι.ne_puncture x ((hι.boundary_iff x).1 hb)
  have hpi := Real.pi_pos
  unfold bandValue sideBand at h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> split_ifs at h with h3 h4 <;> simp at h
  all_goals first | linarith | skip
  · exact lt_of_le_of_ne (not_lt.1 h4) h0.1.symm
  · exact ⟨lt_of_le_of_ne (not_lt.1 h3) h0.2.symm, h4⟩

theorem cornerSign_mul_pos (b : Bool) {i : Fin 3} (hi : i ≠ 0)
    (hx : x ∈ ModelTriangle.triangulation.edgeSet (cornerSide b + i)) :
    0 < cornerSign b * ((ι x).1 1 - cornerPoint b) := by
  obtain ⟨h0, h1, h2⟩ := band_of_mem hι hside hx
  simp only [cornerSign, cornerPoint]
  fin_cases i <;> cases b
  · exact absurd rfl hi
  · exact absurd rfl hi
  · have := h1 rfl
    simp
    linarith
  · have := h0 rfl
    simp
    linarith
  · have := h2 rfl
    simp
    linarith
  · have := h1 rfl
    simp
    linarith

theorem cornerSign_mul_neg (b : Bool)
    (hx : x ∈ ModelTriangle.triangulation.edgeSet (cornerSide b)) :
    cornerSign b * ((ι x).1 1 - cornerPoint b) < 0 := by
  obtain ⟨h0, h1, h2⟩ := band_of_mem hι hside hx
  simp only [cornerSign, cornerPoint]
  cases b
  · have := h0 rfl
    simp
    linarith
  · have := h2 rfl
    simp
    linarith

theorem lt_of_mem (b : Bool)
    (hx : x ∈ ModelTriangle.triangulation.edgeSet (cornerSide b + 2))
    (hy : y ∈ ModelTriangle.triangulation.edgeSet (cornerSide b + 1)) : (ι x).1 1 < (ι y).1 1 := by
  obtain ⟨h0, h1, h2⟩ := band_of_mem hι hside hx
  obtain ⟨h0', h1', h2'⟩ := band_of_mem hι hside hy
  cases b
  · linarith [h2 rfl, h1' rfl]
  · linarith [h1 rfl, h0' rfl]

end Position

/-- The numbers by which the sides are raised. -/
def sideRise (b : Bool) (i : Fin 3) : ℝ :=
  if i = cornerSide b then 0 else if i = cornerSide b + 1 then -Real.pi else Real.pi

theorem sideRise_separated (b : Bool) (i j : Fin 3) (h : i ≠ j) :
    Real.pi ≤ |sideRise b i - sideRise b j| := by
  have hpi := Real.pi_pos
  have h2 : |Real.pi + Real.pi| = Real.pi + Real.pi := abs_of_pos (by linarith)
  have h3 : |-Real.pi - Real.pi| = Real.pi + Real.pi := by
    rw [← abs_neg]
    ring_nf
    rw [abs_of_pos (by linarith)]
  cases b <;> fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl h
    | simp [sideRise, cornerSide, abs_of_pos hpi, h2, h3]; try linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ}
  {ψ : EuclideanHalfSpace 2 → S}

/-- **The relation of two corner arcs.** -/
theorem exists_cornerLegs (hψ : IsOrientedCorner o ψ) (b : Bool) {R : Type*} [CommRing R] (v : Rˣ) :
    ∃ (c : Fin 2 → ℝ → S) (hc : IsArcs (𝓡∂ 2) c) (p : Fin 2 → ℝ → puncturedHalfPlane),
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ψ (shrink (p j t)) = c j t) ∧
      (0 < cornerSign b * (p 0 0).1.1 1 ∧ cornerSign b * (p 0 1).1.1 1 < 0) ∧
      (cornerSign b * (p 1 0).1.1 1 < 0 ∧ 0 < cornerSign b * (p 1 1).1.1 1) ∧
      ∀ s t : Fin n, (if t = s.rev then (((SLnSkein.wallConst v s)⁻¹ : Rˣ) : R) else 0) •
        (1 : StatedSLnSkein n o R v) = ∑ k : Fin n, (((SLnSkein.wallConst v k.rev)⁻¹ : Rˣ) : R) •
          (StatedSLnSkein.mk o R v (riseWeb (hc.comp fun _ : Fin 1 => 0) (isSeparated_neg (c 0))
              fun _ e => bif e then k.rev else s) *
            StatedSLnSkein.mk o R v (riseWeb (hc.comp fun _ : Fin 1 => 1) (isSeparated_neg (c 1))
              fun _ e => bif e then t else k)) := by
  obtain ⟨ι, hι, hside⟩ := exists_isBandModel.{0}
  have hsep : Function.Injective fun p : Unit × Fin 3 =>
      ModelTriangle.triangulation.{0}.side p.1 p.2 := fun p q h => Prod.ext rfl h
  obtain ⟨g, g', hg⟩ := exists_isFaceChart ModelTriangle.isSmooth_triangulation.{0} hsep ()
  set k := cornerSide b
  set q := cornerPoint b
  have hne : ∀ x, (ι x).1 0 = 0 → (ι x).1 1 ≠ q := fun x hx => by
    cases b
    exacts [(hι.ne_puncture x hx).1, (hι.ne_puncture x hx).2]
  let e : ModelTriangle.{0} → S := fun x => ψ (toCorner q (ι x))
  have hb : ∀ x, e x ∈ (𝓡∂ 2).boundary S ↔ x ∈ (𝓡∂ 2).boundary ModelTriangle.{0} := fun x =>
    (mem_boundary_comp_toCorner_iff hψ hne x).trans (hι.boundary_iff x).symm
  have hβ : ContDiff ℝ ∞ (bandPoly (sideRise b)) := by
    unfold bandPoly
    fun_prop
  have hR := isRise_of_isBandModel
    (isLocalDiffeomorph_comp_toCorner hψ hne hι.contMDiff hι.preserves hι.boundary_iff)
    (injective_comp_toCorner hψ hne hι.injective) hb hι hι.isBandHeight_bandAngle hβ
    (bandPoly_separated (sideRise_separated b))
  obtain ⟨L, hL⟩ := hR.exists_linearMap (n := n) (R := R) (v := v)
    (preserves_comp_toCorner hψ hne hι.contMDiff hι.preserves) fun χ hχ =>
      exists_eventually_eq_of_isBandModel hι hι.isBandHeight_bandAngle hβ hχ
  -- the numbers of the sides
  have hG : ∀ i, ∀ x ∈ ModelTriangle.triangulation.{0}.edgeSet i,
      bandPoly (sideRise b) (bandAngle (ι x)) = sideRise b i := fun i x hx => by
    have hxb := mem_boundary_of_mem_edgeSet hx
    rw [hι.isBandHeight_bandAngle.eq_bandValue x hxb, (hside x hxb i).1 hx, bandPoly_sideBand]
  have hG0 : sideRise b k = 0 := if_pos rfl
  have hG1 : sideRise b (k + 1) = -Real.pi := by
    cases b <;> rfl
  have hG2 : sideRise b (k + 2) = Real.pi := by
    cases b <;> rfl
  have hmem : ∀ {i j : Fin 3} {P : ℝ → EuclideanSpace ℝ (Fin 2)}, IsSideArc i j P →
      g (P 0) ∈ ModelTriangle.triangulation.{0}.edgeSet i ∧
        g (P 1) ∈ ModelTriangle.triangulation.{0}.edgeSet j := fun hP =>
    ⟨(hg.mem_edgeSet_iff (hP.mem ⟨le_rfl, zero_le_one⟩)).2 hP.tail,
      (hg.mem_edgeSet_iff (hP.mem ⟨zero_le_one, le_rfl⟩)).2 hP.head⟩
  -- the lift to the half-plane without the origin
  choose z hz using fun x : ModelTriangle.{0} =>
    exists_shrink_eq (toCorner_ne_zero (hne x)) (norm_toCorner_lt (q := q) (ι x))
  have hzs : ∀ x, (0 < cornerSign b * ((ι x).1 1 - q) → 0 < cornerSign b * (z x).1.1 1) ∧
      (cornerSign b * ((ι x).1 1 - q) < 0 → cornerSign b * (z x).1.1 1 < 0) := fun x => by
    obtain ⟨r, hr, h⟩ := exists_shrink_apply (z x)
    have h1 := h 1
    rw [hz x, toCorner_val_one] at h1
    have h2 := Real.arctan_strictMono.lt_iff_lt (a := (ι x).1 1) (b := q)
    have h3 := Real.arctan_strictMono.lt_iff_lt (a := q) (b := (ι x).1 1)
    have h4 : (z x).1.1 1 < 0 ↔ (ι x).1 1 < q := by
      rw [← h2, ← smul_neg_iff_of_pos_left hr, smul_eq_mul, ← h1]
      constructor <;> intro <;> linarith
    have h5 : 0 < (z x).1.1 1 ↔ q < (ι x).1 1 := by
      rw [← h3, ← mul_pos_iff_of_pos_left hr, ← h1]
      constructor <;> intro <;> linarith
    cases b <;> simp only [cornerSign, cond_true, cond_false, one_mul, neg_mul, neg_pos,
      neg_neg_iff_pos, sub_pos, sub_neg, h4, h5, imp_self, and_self]
  have hP := isLegs_legPath k
  have hcD := isArcs hg hP.isSideArc
  have hcS := hR.isArcs hcD
  have hP0 := hmem (hP.isSideArc 0)
  have hP1 := hmem (hP.isSideArc 1)
  refine ⟨_, hcS, fun j t => z (g (legPath k j t)), fun j t ht => congrArg ψ (hz _),
    ⟨(hzs _).1 (cornerSign_mul_pos hι hside b (i := 2) (by decide) hP0.1),
      (hzs _).2 (cornerSign_mul_neg hι hside b hP0.2)⟩,
    ⟨(hzs _).2 (cornerSign_mul_neg hι hside b hP1.1),
      (hzs _).1 (cornerSign_mul_pos hι hside b (i := 1) (by decide) hP1.2)⟩, fun s t => ?_⟩
  have h1 := congrArg L (mk_turnWeb hg v k s t)
  rw [map_sum] at h1
  simp only [map_smul, hL] at h1
  have hturn : StatedSLnSkein.mk o R v (hR.isPushMap.pushWeb (turnWeb hg k s t)) =
      (if t = s.rev then (((SLnSkein.wallConst v s)⁻¹ : Rˣ) : R) else 0) • 1 := by
    have hT := isSideArc_turnPath k
    have hTD := isArcs hg fun _ : Fin 1 => hT
    have hTS := hR.isArcs hTD
    have hTH := (isRise_of_isBandModel (isLocalDiffeomorph_of_preserves hι.contMDiff hι.preserves
      fun x hx => (mem_boundary_halfPlane _).2 ((hι.boundary_iff x).1 hx)) hι.injective
      (fun x => (mem_boundary_halfPlane _).trans (hι.boundary_iff x).symm) hι
      hι.isBandHeight_bandAngle hβ (bandPoly_separated (sideRise_separated b))).isArcs hTD
    have hT01 := hmem hT
    have hη : Real.arctan 0 + bandPoly (sideRise b) (bandAngle (ι (g (turnPath k 1)))) <
        Real.arctan 0 + bandPoly (sideRise b) (bandAngle (ι (g (turnPath k 0)))) := by
      rw [hG _ _ hT01.1, hG _ _ hT01.2, hG1, hG2]
      linarith [Real.pi_pos]
    have hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => fun r => e (g (turnPath k r)))
        (fun _ r => Real.arctan 0 + bandPoly (sideRise b) (bandAngle (ι (g (turnPath k r)))))
        fun _ _ => False :=
      isSeparated_single (contDiffOn_const.add (contMDiffOn_iff_contDiffOn.1
        (hR.contMDiff.comp_contMDiffOn (hTD.contMDiffOn 0)))) fun _ => hη.ne'
    rw [turnWeb, hR.pushWeb_riseWeb hTD hTS (fun _ _ _ => rfl) (isSeparated_turnPath hg k) hs]
    refine mk_riseWeb_of_turn hψ (ε := cornerSign b) (q := q) (by cases b <;> simp [cornerSign]) hTH
      (fun r hr h0 => ?_) (lt_of_mem hι hside b hT01.1 hT01.2) hTS (fun _ _ => rfl) hs hη _
    rcases (hTD.mem_boundary_iff 0 r hr).1 ((hι.boundary_iff _).2 h0) with rfl | rfl
    exacts [cornerSign_mul_pos hι hside b (i := 2) (by decide) hT01.1,
      cornerSign_mul_pos hι hside b (i := 1) (by decide) hT01.2]
  have hlegs : ∀ k', StatedSLnSkein.mk o R v (hR.isPushMap.pushWeb (legsWeb hg k s t k')) =
      StatedSLnSkein.mk o R v (riseWeb (hcS.comp fun _ : Fin 1 => 0) (isSeparated_neg _)
          fun _ e => bif e then k'.rev else s) *
        StatedSLnSkein.mk o R v (riseWeb (hcS.comp fun _ : Fin 1 => 1) (isSeparated_neg _)
          fun _ e => bif e then t else k') := fun k' => by
    have hpi := Real.pi_pos
    have ha := fun x : ℝ => Real.arctan_lt_pi_div_two x
    have ha' := fun x : ℝ => Real.neg_pi_div_two_lt_arctan x
    let η : Fin 2 → ℝ → ℝ := fun j r =>
      Real.arctan (legRise j r) + bandPoly (sideRise b) (bandAngle (ι (g (legPath k j r))))
    have h2 : η 0 1 < η 0 0 := by
      simp only [η, hG _ _ hP0.1, hG _ _ hP0.2]
      show _ + sideRise b k < _ + sideRise b (k + 2)
      rw [hG0, hG2]
      linarith [ha (legRise 0 1), ha' (legRise 0 0)]
    have h3 : η 1 0 < η 0 1 := by
      simp only [η, hG _ _ hP1.1, hG _ _ hP0.2]
      exact add_lt_add_left (Real.arctan_strictMono legRise_lt) _
    have h4 : η 1 1 < η 1 0 := by
      simp only [η, hG _ _ hP1.1, hG _ _ hP1.2]
      show _ + sideRise b (k + 1) < _ + sideRise b k
      rw [hG0, hG1]
      linarith [ha (legRise 1 1), ha' (legRise 1 0)]
    have hs := isSeparated_two (c := fun j r => e (g (legPath k j r))) (η := η)
      (fun j => (Real.contDiff_arctan.comp_contDiffOn (contDiffOn_legRise j)).add
        (contMDiffOn_iff_contDiffOn.1 (hR.contMDiff.comp_contMDiffOn (hcD.contMDiffOn j))))
      (fun t ht t' ht' he => hP.ne t ht t' ht' (hg.injOn ((hP.isSideArc 0).mem ht)
        ((hP.isSideArc 1).mem ht') (hR.injective he))) h2 h3 h4
    rw [legsWeb, hR.pushWeb_riseWeb hcD hcS (fun _ _ _ => rfl) _ hs, mk_riseWeb_two hcS hs h2 h3 h4]
    rfl
  rw [hturn] at h1
  simp only [hlegs] at h1
  exact h1

end FurtherTheorems.SLnInjective
