/-
A banded graph in the plane with one edge and two univalent vertices.
-/
import Canon.Lemmas.Skein.LadderGraph
import Canon.Skein.StripGraph
import Canon.Topology.DeformationRetract
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# One edge across the disc

The sheet `(s, t) ↦ (sin t, (2 s - 1) cos t)`, `0 ≤ s ≤ 1`, `|t| ≤ 1`, is a strip in the unit disc
whose ends are the arcs of the unit circle round the points `(0, ±1)`.  With its continuations as
discs it is a banded graph in the plane.

* `FurtherTheorems.GraphLikeBasis.BallArc.graph`: the graph.
* `FurtherTheorems.GraphLikeBasis.BallArc.isDeformationRetract_support`: the plane retracts onto it.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.BallArc

/-- The sheet `(s, t) ↦ (sin t, (2 s - 1) cos t)` in the plane. -/
def sheet (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin q.2, (2 * q.1 - 1) * Real.cos q.2]

/-- The sine is injective on `[-1, 1]`. -/
theorem injOn_sin : InjOn Real.sin (Icc (-1) 1) :=
  Real.injOn_sin.mono (Icc_subset_Icc (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three]))

/-- The sheet is smooth. -/
theorem contDiff_sheet : ContDiff ℝ ∞ sheet := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin.comp contDiff_snd
  · exact ((contDiff_const.mul contDiff_fst).sub contDiff_const).mul
      (Real.contDiff_cos.comp contDiff_snd)

/-- The sheet is injective over `[-1, 1]`. -/
theorem eq_of_sheet_eq {q q' : ℝ × ℝ} (hq : q.2 ∈ Icc (-1 : ℝ) 1) (hq' : q'.2 ∈ Icc (-1 : ℝ) 1)
    (h : sheet q = sheet q') : q = q' := by
  have h0 : Real.sin q.2 = Real.sin q'.2 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h2 := injOn_sin hq hq' h0
  have h1 : (2 * q.1 - 1) * Real.cos q.2 = (2 * q'.1 - 1) * Real.cos q'.2 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  rw [h2] at h1
  exact Prod.ext (by linarith [mul_right_cancel₀ (Real.cos_pos_of_le_one (abs_le.2 hq')).ne' h1]) h2

/-- The sheet is immersed over `[-1, 1]`. -/
theorem injective_fderiv_sheet {q : ℝ × ℝ} (hq : q.2 ∈ Icc (-1 : ℝ) 1) :
    Function.Injective (fderiv ℝ sheet q) := by
  have hs : HasFDerivAt (fun p : ℝ × ℝ => Real.sin p.2) _ q :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sin
  have hc : HasFDerivAt (fun p : ℝ × ℝ => (2 * p.1 - 1) * Real.cos p.2) _ q :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul 2 |>.sub_const 1).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).cos
  have hd := (contDiff_sheet.differentiable (by simp) q).hasFDerivAt
  have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp q hd).unique hs
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp q hd).unique hc
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e0 := DFunLike.congr_fun h0 v
  have e1 := DFunLike.congr_fun h1 v
  simp [hv] at e0 e1
  have hcos := (Real.cos_pos_of_le_one (abs_le.2 hq)).ne'
  have hv2 : v.2 = 0 := by simpa [hcos] using e0
  exact Prod.ext (by simpa [hcos, hv2] using e1) hv2

/-- The pieces of the sheet are closed discs. -/
theorem nonempty_homeomorph_image_sheet {a b : ℝ} (h : a < b) :
    Nonempty (sheet '' (Icc a b ×ˢ Icc (-1) 1) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨e⟩ := Skein.LadderGraph.box_homeomorph (b₀ := -1) (b₁ := 1) h (by norm_num)
  set K := Skein.LadderGraph.box a b (-1) 1
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => sheet (x 0, x 1)
  have : CompactSpace K := isCompact_iff_compactSpace.1 (Skein.LadderGraph.isCompact_box a b (-1) 1)
  have hi : InjOn f K := fun x hx y hy hxy => by
    have hp := eq_of_sheet_eq (q := (x 0, x 1)) (q' := (y 0, y 1)) hx.2 hy.2 hxy
    ext i
    fin_cases i
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp
  have hf : Continuous f := contDiff_sheet.continuous.comp
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1))
  let h₁ : K ≃ₜ f '' K := Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn _ _ hi)
    ((hf.comp continuous_subtype_val).subtype_mk _)
  have hK : f '' K = sheet '' (Icc a b ×ˢ Icc (-1) 1) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(y 0, y 1), hy, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨!₂[q.1, q.2], hq, rfl⟩
  exact ⟨(Homeomorph.setCongr hK.symm).trans (h₁.symm.trans e)⟩

/-- The parameters of the disc at the end of the sheet. -/
def discRange (v : Fin 2) : Set ℝ := if v = 0 then Icc (-1) 0 else Icc 1 2

/-- The graph with one edge, the sheet, between two univalent vertices. -/
def graph : Skein.StripGraph (EuclideanSpace ℝ (Fin 2)) 2 1 where
  ends _ b := if b then 1 else 0
  disc v := sheet '' (discRange v ×ˢ Icc (-1) 1)
  strip _ := sheet
  valence_le := by decide
  disc_homeomorph v := by
    fin_cases v
    · exact nonempty_homeomorph_image_sheet (by norm_num)
    · exact nonempty_homeomorph_image_sheet (by norm_num)
  disjoint_disc v w hvw := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
    obtain rfl := eq_of_sheet_eq hq'.2 hq.2 h
    have h1 := hq.1
    have h2 := hq'.1
    fin_cases v <;> fin_cases w <;> simp [discRange] at hvw h1 h2 <;>
      linarith [h1.1, h1.2, h2.1, h2.2]
  contMDiffOn_strip _ := contDiff_sheet.contMDiff.contMDiffOn
  mfderivWithin_strip_injective _ q hq := by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) q hq)
      (contDiff_sheet.differentiable (by simp) q)]
    exact injective_fderiv_sheet hq.2
  strip_injective _ _ q hq q' hq' h := ⟨Subsingleton.elim _ _, eq_of_sheet_eq hq.2 hq'.2 h⟩
  strip_inter_disc _ v := by
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, q', hq', h⟩
      obtain rfl := eq_of_sheet_eq hq'.2 hq.2 h
      have h1 := hq.1
      have h2 := hq'.1
      refine ⟨decide (v = 1), by fin_cases v <;> rfl, q'.2, hq.2, congrArg sheet (Prod.ext ?_ rfl)⟩
      fin_cases v <;> simp [discRange] at h1 h2 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rintro ⟨b, rfl, s, hs, rfl⟩
      refine ⟨⟨_, ⟨by cases b <;> simp, hs⟩, rfl⟩, _, ⟨?_, hs⟩, rfl⟩
      cases b <;> norm_num [discRange]

/-- The union of the strip and the discs is a longer sheet. -/
theorem support_graph : graph.support = sheet '' (Icc (-1) 2 ×ˢ Icc (-1) 1) := by
  ext x
  simp only [Skein.StripGraph.support, mem_union, mem_iUnion]
  constructor
  · rintro (⟨v, q, hq, rfl⟩ | ⟨-, q, hq, rfl⟩)
    · refine ⟨q, ⟨?_, hq.2⟩, rfl⟩
      have h1 := hq.1
      fin_cases v <;> simp [discRange] at h1 <;> constructor <;> linarith [h1.1, h1.2]
    · exact ⟨q, ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩, rfl⟩
  · rintro ⟨q, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    rcases le_total q.1 0 with h | h
    · exact Or.inl ⟨0, q, ⟨⟨h1, h⟩, h3⟩, rfl⟩
    rcases le_total q.1 1 with h' | h'
    · exact Or.inr ⟨0, q, ⟨⟨h, h'⟩, h3⟩, rfl⟩
    · exact Or.inl ⟨1, q, ⟨⟨h', h2⟩, h3⟩, rfl⟩

/-- The plane retracts onto the graph. -/
theorem isDeformationRetract_support : Topology.IsDeformationRetract graph.support := by
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  have h2 : (-1 : ℝ) ≤ 2 := by norm_num
  let τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => projIcc (-1) 1 h1 (Real.arcsin (x 0))
  have hτ : ∀ x, τ x ∈ Icc (-1 : ℝ) 1 := fun x => (projIcc (-1) 1 h1 _).2
  have hτc : Continuous τ := continuous_subtype_val.comp (continuous_projIcc.comp
    (Real.continuous_arcsin.comp (PiLp.continuous_apply 2 _ 0)))
  let σ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
    projIcc (-1) 2 h2 ((x 1 / Real.cos (τ x) + 1) / 2)
  have hσc : Continuous σ := continuous_subtype_val.comp (continuous_projIcc.comp
    ((((PiLp.continuous_apply 2 _ 1).div (Real.continuous_cos.comp hτc)
      fun x => (Real.cos_pos_of_le_one (abs_le.2 (hτ x))).ne').add continuous_const).div_const 2))
  let r : C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x => sheet (σ x, τ x), contDiff_sheet.continuous.comp (hσc.prodMk hτc)⟩
  have hr : ∀ x ∈ graph.support, r x = x := by
    rw [support_graph]
    rintro _ ⟨q, hq, rfl⟩
    have e1 : τ (sheet q) = q.2 := by
      show (projIcc (-1) 1 h1 (Real.arcsin (Real.sin q.2)) : ℝ) = q.2
      rw [Real.arcsin_sin (by linarith [Real.pi_gt_three, hq.2.1])
        (by linarith [Real.pi_gt_three, hq.2.2]), projIcc_of_mem h1 hq.2]
    have e2 : σ (sheet q) = q.1 := by
      show (projIcc (-1) 2 h2 (((2 * q.1 - 1) * Real.cos q.2 / Real.cos (τ (sheet q)) + 1) / 2) : ℝ)
        = q.1
      rw [e1, mul_div_cancel_right₀ _ (Real.cos_pos_of_le_one (abs_le.2 hq.2)).ne',
        show (2 * q.1 - 1 + 1) / 2 = q.1 by ring, projIcc_of_mem h2 hq.1]
    show sheet (σ (sheet q), τ (sheet q)) = sheet q
    rw [e1, e2]
  refine ⟨r, fun x => ?_, ⟨{ toFun := fun p => (1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • r p.2
                             continuous_toFun := by fun_prop
                             map_zero_left := fun x => by simp
                             map_one_left := fun x => by simp
                             prop' := fun t x hx => ?_ }⟩⟩
  · rw [support_graph]
    exact ⟨_, ⟨(projIcc (-1) 2 h2 _).2, hτ x⟩, rfl⟩
  · show (1 - (t : ℝ)) • x + (t : ℝ) • r x = x
    rw [hr x hx, ← add_smul, sub_add_cancel, one_smul]

/-- Both vertices are univalent. -/
theorem card_halfEdges (v : Fin 2) : (graph.halfEdges v).card = 1 := by
  simp only [Skein.StripGraph.halfEdges, graph]
  revert v
  decide

/-- The surface of the graph cut off at its points is the strip. -/
theorem pointSurface_graph : graph.pointSurface = sheet '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  ext x
  simp only [Skein.StripGraph.pointSurface, card_halfEdges, ne_eq, not_true_eq_false,
    iUnion_of_empty, iUnion_empty, empty_union, mem_iUnion]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- The centre line of the strip is a state of the graph coloured one. -/
theorem isTangleState_centre (D : Fin 1 → TemperleyLiebB.Diagram 1 1) :
    graph.IsTangleState (fun _ => 1) D (sheet '' (Icc 0 1 ×ˢ {0})) := by
  have : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide)
  obtain rfl : D = fun _ => TemperleyLiebB.Diagram.id 1 := Subsingleton.elim _ _
  have hc : Skein.cableCentre 1 0 = 0 := by norm_num [Skein.cableCentre]
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hsub : sheet '' (Icc (0 : ℝ) 1 ×ˢ {0}) ⊆ sheet '' (Icc 0 1 ×ˢ Icc (-1) 1) :=
    image_mono (prod_mono subset_rfl (singleton_subset_iff.2 h0))
  have hend : ∀ (b : Bool) (k : Fin 1), graph.endPoint (fun _ => 1) 0 b k =
      sheet (if b then 1 else 0, 0) := fun b k => by
    rw [Subsingleton.elim k 0]
    exact congrArg (fun x => sheet (_, x)) hc
  have hmem : ∀ b : Bool, sheet (if b then 1 else 0, 0) ∈ sheet '' (Icc (0 : ℝ) 1 ×ˢ {0}) :=
    fun b => ⟨(if b then 1 else 0, 0), ⟨by cases b <;> simp, rfl⟩, rfl⟩
  refine ⟨pointSurface_graph.symm ▸ hsub, fun e b => ?_, fun e x hx => ⟨Sum.inl 0, ?_⟩,
    fun v hv => absurd (card_halfEdges v) hv⟩
  · rw [Subsingleton.elim e 0]
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, t, ht, h⟩
      have h2 : q.2 = 0 := hq.2
      have h1 : (if b then 1 else 0 : ℝ) = q.1 := congrArg Prod.fst
        (eq_of_sheet_eq (q := (if b then 1 else 0, t)) ht (h2.symm ▸ h0) h)
      exact ⟨0, (hend b 0).trans (congrArg sheet (Prod.ext h1 h2.symm))⟩
    · rintro ⟨k, rfl⟩
      rw [hend]
      exact ⟨hmem b, 0, h0, rfl⟩
  · have he : sheet '' (Icc (0 : ℝ) 1 ×ˢ {0}) ∩ graph.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) =
        sheet '' (Icc (0 : ℝ) 1 ×ˢ {0}) := inter_eq_left.2 hsub
    rw [he] at hx ⊢
    rw [((isPreconnected_Icc.prod isPreconnected_singleton).image _
      contDiff_sheet.continuous.continuousOn).connectedComponentIn hx, Subsingleton.elim e 0]
    ext y
    simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff, Sum.exists,
      Skein.StripGraph.diagramPoint, Sum.elim_inl, Sum.elim_inr, Fin.exists_fin_one]
    constructor
    · rintro ⟨-, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨mem_of_eq_of_mem (hend false 0) (hmem false), Or.inl rfl⟩
      · exact ⟨mem_of_eq_of_mem (hend true 0) (hmem true), Or.inr rfl⟩

end FurtherTheorems.GraphLikeBasis.BallArc
