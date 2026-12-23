/-
A settled family read in the frame and in a gauge at the three ends of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Fields
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Turn
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Fredholm
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.CornerRate
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.Settled

/-!
# Settled families at the ends

Deep in an end a settled family is a tamed path read at an abscissa with a limit.  So read in the
frame, or in a gauge along the representative moved to the complex family, it has a limit there,
and in the gauge this limit is a tamed end with the angles of the corner.  Folded into each of the
three ends the gauged family is a tamed field, so it is uniformly totally real on the edges, and
with the potential it is a pair of coefficient fields.

## Main results

* `IsSettledTriangleFamily.exists_endLimit_frameStructure`: the limits in the frame.
* `IsSettledTriangleFamily.exists_isTamedField_folds`: the three tamed fields.
* `IsSettledTriangleFamily.exists_edge_bound_gauged`: the edges.
* `IsSettledTriangleFamily.isTriangleField`: the coefficient fields.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap endMap_apply)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep frameStructure
  IsOverTriangle)

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A function that near an end is one with a limit read at the opposite times has that limit at
this end. -/
theorem endLimit_of_flip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ × ℝ → E}
    {l : ℝ → E} {σ : ℤˣ} (h : EndLimit f l σ) {T₀ : ℝ}
    (hg : ∀ p ∈ strip, T₀ ≤ (((-σ : ℤˣ) : ℤ) : ℝ) * p.2 → g p = f (p.1, -p.2)) :
    EndLimit g l (-σ) := by
  refine EndLimit.congr (f := fun p => f (p.1, -p.2)) ?_ hg
  obtain ⟨hl, T, δ, C, hδ, hb, hd⟩ := h
  have e : (fun p : ℝ × ℝ => f (p.1, -p.2)) ∘ endMap (-σ) = f ∘ endMap σ := funext fun p => by
    simp [endMap_apply]
  refine ⟨hl, T, δ, C, hδ, e.symm ▸ hb, fun p hp => ?_⟩
  have h : f ((endMap (-σ) p).1, -(endMap (-σ) p).2) = f (endMap σ p) := congrFun e p
  rw [h]
  exact hd p hp

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **A path read at an abscissa.** Conjugated by a field with an invertible limit, the
coefficient of the family at a map tending to a point tends to the path at the limit of the
abscissa. -/
theorem endLimit_family_chart {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : ℝ × ℝ → ℝ × ℝ} {a : ℝ × ℝ → ℝ} {α : ℝ → ℝ}
    {σ : ℤˣ} {R : ℝ} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (ha : EndLimit a α σ)
    (he : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      a p ∈ Icc (0 : ℝ) 1 ∧ K (stripPoint (e p)) = J (a p))
    {z : X} (hm : EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map (e p)))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ)
    {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {H : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hN : EndLimit N H σ) (hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (H s)) :
    EndLimit (fun p => Ring.inverse (N p) * coefficients (fun _ => K (stripPoint (e p))) z
        (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map (e p))) * N p)
      (fun s => Ring.inverse (H s) * GLUB.flatPath (fun s => J (α s)) s z * H s) σ := by
  have hc := (endLimit_comp_within ha (fun p hp h => (he p hp h).1) hm
    (Φ := coefficients J z) (isOpen_extChartAt_target z)
    ((contDiffOn_coefficients hJ.2 z).mono fun b hb => hb) fun _ _ => mem_extChartAt_target z)
  refine ((((hN.inverse hu).mul hc).mul hN).congr (T₀ := R) fun p hp hT => ?_).congr_limit
    fun s _ => ?_
  · rw [(he p hp hT).2]
    rfl
  · simp only [coefficients_self J z (α s)]
    rfl

namespace IsSettledTriangleFamily

variable {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}

/-- At the three ends the family read in the frame has limits. -/
theorem exists_endLimit_frameStructure (hK : IsSettledTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) :
    (∀ σ : ℤˣ, ∃ a, EndLimit (frameStructure r K) a σ) ∧
      ∃ a, EndLimit (frameStructure r K ∘ cornerPoint) a (-1) := by
  have hfr := FarFloer.Signs.isFramedOn_triangle hr
  have key : ∀ {σ : ℤˣ} {z : X} {T T' : Set X}, SettlesTo K id T T' σ → r.HasEnd z σ →
      ∃ b, EndLimit (frameStructure r K) b σ := fun {σ z T T'} hs hz => by
    obtain ⟨J, a, α, R, hJ, ha, he⟩ := hs
    obtain ⟨l, l', R', hll, -, hR', hm, hl, -⟩ := exists_endLimits_of_hasEnd
      (isFramedOn_endRegion hfr σ) (hr.2.2.2.1.mono (endRegion_one_subset_triangleStrip σ)) hz
    refine ⟨_, (endLimit_family_chart (e := id) hJ.1 ha he hm hl fun s hs =>
      ⟨⟨l s, l' s, (hll s hs).1, (hll s hs).2⟩, rfl⟩).congr (T₀ := max R' 2) fun p hp hT => ?_⟩
    exact frameStructure_eq_chart hr (endRegion_one_subset_triangleStrip σ
      ⟨hp, show (1 : ℝ) < _ by linarith [le_max_right R' 2]⟩)
      (hR' p hp ((le_max_left _ _).trans hT))
  refine ⟨fun σ => ?_, ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [key hK.right hr.2.2.2.2.2.2.1, key hK.left hr.2.2.2.2.2.1]
  obtain ⟨J, a, α, R, hJ, ha, he⟩ := hK.corner
  have hB := (FarFloer.Signs.contDiffOn_cornerRep_potential hr
    (hK.contDiffOn_frameStructure hr)).mono fun q (hq : q ∈ endRegion (-1) 1) =>
      (⟨hq.1, lt_trans (zero_lt_one' ℝ) (show (1 : ℝ) < _ from hq.2)⟩ :
        q ∈ endRegion (-1) 0)
  obtain ⟨l, l', R', hll, -, hR', hm, hl, -⟩ := exists_endLimits_of_hasEnd
    (r := cornerRep r K) (FarFloer.Signs.isFramedOn_cornerRep hr) hB hr.2.2.2.2.2.2.2
  refine ⟨_, (endLimit_family_chart (r := r) (e := cornerPoint) hJ.1 ha he hm hl fun s hs =>
    ⟨⟨l s, l' s, (hll s hs).1, (hll s hs).2⟩, rfl⟩).congr (T₀ := max R' 2) fun q hq hT => ?_⟩
  have hq0 : q.2 < 0 := by
    simp at hT
    linarith
  exact frameStructure_eq_chart hr (cornerPoint_mem hq hq0).1
    (hR' q hq ((le_max_left _ _).trans hT))

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hK : IsSettledTriangleFamily Tα Tβ Tγ K)
  (hr : IsOverTriangle r K ψ) (hG : IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G)
include hK hr hG

/-- In the gauge the family is tamed at every point, the real vectors being isotropic on the
edges. -/
theorem exists_form_gauged {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    ∃ β, IsTamedBy β (triangleGaugedLead (frameStructure r K) G p) ∧
      (p.1 = 0 ∨ p.1 = 1 → IsIsotropicReal β) := by
  have hr₀ := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  obtain ⟨β, hβ, hiso⟩ := hK.exists_form (r.map p)
  set J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    GLUB.flatPath (fun _ => K (stripPoint p)) 0 (r.map p) with hJ
  set M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := r.frame p * G p
  have hf : r.frame p * r.coframe p = 1 := (hr.2.1 p hp).1
  have hMu : IsUnit M :=
    (show IsUnit (r.frame p) from ⟨⟨r.frame p, r.coframe p, hf, (hr.2.1 p hp).2⟩, rfl⟩).mul
      (hG.isUnit hp)
  have hlead : triangleGaugedLead (frameStructure r K) G p = Ring.inverse M * J * M := by
    have hinv : Ring.inverse M = Ring.inverse (G p) * r.coframe p := by
      refine (left_inv_eq_right_inv (Ring.inverse_mul_cancel _ hMu) ?_)
      rw [show M = r.frame p * G p from rfl, mul_assoc, ← mul_assoc (G p),
        Ring.mul_inverse_cancel _ (hG.isUnit hp), one_mul, hf]
    rw [hinv, triangleGaugedLead,
      show frameStructure r K p = r.coframe p * (J * r.frame p) from rfl]
    simp only [M, mul_assoc]
  refine ⟨β.bilinearComp M M, hlead ▸ (hβ p hp).conj hMu fun w => hG.map_smul_I p hp w,
    fun he => ?_⟩
  obtain ⟨T, hT, him⟩ : ∃ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)),
      r.frame p '' realVectors d = tangentVectors T (r.map p) := by
    obtain ⟨s, t⟩ := p
    rcases he with h | h <;> simp only at h <;> subst h
    · rcases lt_trichotomy t 0 with ht | ht | ht
      · exact ⟨Tβ, by simp, (hr.2.2.2.2.1 t).2.1 ht⟩
      · exact absurd (by rw [ht]; rfl) hp.2
      · exact ⟨Tγ, by simp, (hr.2.2.2.2.1 t).2.2 ht⟩
    · exact ⟨Tα, by simp, (hr.2.2.2.2.1 t).1⟩
  intro u w hu hw
  exact hiso T hT (map_mem_of_image_eq him) _
    (him ▸ mem_image_of_mem _ (hG.mem_realVectors hr₀ hp he hu).1) _
    (him ▸ mem_image_of_mem _ (hG.mem_realVectors hr₀ hp he hw).1)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The structure in the gauge is smooth. -/
theorem contDiffOn_gaugedLead :
    ContDiffOn ℝ ∞ (triangleGaugedLead (frameStructure r K) G) triangleStrip :=
  ((contDiffOn_inverse hG.contDiffOn fun _ hp => hG.isUnit hp).mul
    (hK.contDiffOn_frameStructure hr)).mul hG.contDiffOn

/-- **The limits in the gauge** are tamed ends with the angles of the corners. -/
theorem exists_endLimit_gaugedLead :
    ∃ la lb lc : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (EndLimit (triangleGaugedLead (frameStructure r K) G) la (-1) ∧
        IsTamedEnd (F.ab.angle x) la) ∧
      (EndLimit (triangleGaugedLead (frameStructure r K) G ∘ cornerPoint) lb (-1) ∧
        IsTamedEnd (F.bc.angle y) lb) ∧
      (EndLimit (triangleGaugedLead (frameStructure r K) G) lc 1 ∧
        IsTamedEnd (shiftEnd k (F.ac.angle v)) lc) := by
  have hr₀ := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  have hK₀ := isComplexFamily_scaledFamily_zero K
  have hA₀ := (hK.scaled (left_mem_Icc.2 zero_le_one)).contDiffOn_frameStructure hr₀
  have hfr := FarFloer.Signs.isFramedOn_triangle hr₀
  obtain ⟨hxI, hyI, hvI⟩ := mem_inter_of_isOverTriangle hr
  obtain ⟨hNa, hNb, hNc⟩ := hG.endLimit_frameInChart hr₀ hK₀
  obtain ⟨φl, hφl⟩ := exists_isOver_leftFold hr₀ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨φr, hφr⟩ := exists_isOver_rightFold hr₀ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨φc, hφc⟩ := exists_isOver_corner hr₀ hK₀
  have hu : ∀ {B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}, Function.Bijective B → ∀ (θ : Fin d → ℝ),
      ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (B.restrictScalars ℝ * FloerAnalysis.TR.endRotation θ s) :=
    fun {B} hB θ s _ => (ContinuousLinearMap.isUnit_iff_bijective.2
      (show Function.Bijective (B.restrictScalars ℝ) from hB)).mul (isUnit_endRotation θ s)
  -- deep in an end the gauged family is a conjugate of its coefficient in the chart
  have hchart : ∀ {p : ℝ × ℝ} {z : X}, p ∈ triangleStrip →
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
      triangleGaugedLead (frameStructure r K) G p =
        Ring.inverse ((scaledTriangleRep r K 0).frameInChart z p * G p) *
          coefficients (fun _ => K (stripPoint p)) z
            (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)) *
          ((scaledTriangleRep r K 0).frameInChart z p * G p) := fun {p z} hp hz => by
    rw [triangleGaugedLead, frameStructure_eq_chart hr hp hz,
      show (scaledTriangleRep r K 0).frameInChart z p = r.frameInChart z p from rfl,
      Ring.inverse_mul (Or.inl (frameInChart_inverse (hr.2.1 p hp) hz))]
    simp only [mul_assoc]
  have hstrip : ∀ {σ : ℤˣ} {z : X} {T T' : Set X} {B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
      {θ : Fin d → ℝ}, SettlesTo K id T T' σ → (scaledTriangleRep r K 0).HasEnd z σ →
      Function.Bijective B → EndLimit (fun p => (scaledTriangleRep r K 0).frameInChart z p * G p)
        (fun s => B.restrictScalars ℝ * FloerAnalysis.TR.endRotation θ s) σ →
      ∃ J, IsTamedPath T T' J ∧ EndLimit (triangleGaugedLead (frameStructure r K) G)
        (endLead J z (B.restrictScalars ℝ) θ) σ := fun {σ z T T' B θ} hs hz hB hN => by
    obtain ⟨J, a, α, R, hJ, ha, he⟩ := hs
    obtain ⟨l, l', R', -, -, hR', hm, -, -⟩ := exists_endLimits_of_hasEnd
      (isFramedOn_endRegion hfr σ) (hr₀.2.2.2.1.mono (endRegion_one_subset_triangleStrip σ)) hz
    refine ⟨_, isTamedPath_reparam hJ ha.contDiffOn_limit fun s hs =>
      endLimit_mem_Icc ha (fun p hp h => (he p hp h).1) hs,
      (endLimit_family_chart (r := r) (e := id) hJ.1 ha he hm hN (hu hB θ)).congr
        (T₀ := max R' 2) fun p hp hT => ?_⟩
    exact hchart (endRegion_one_subset_triangleStrip σ
      ⟨hp, show (1 : ℝ) < _ by linarith [le_max_right R' 2]⟩)
      (hR' p hp ((le_max_left _ _).trans hT))
  obtain ⟨Ja, hJa, hla⟩ := hstrip hK.left hr₀.2.2.2.2.2.1 (F.ab.bijective_β x hxI.2) hNa
  obtain ⟨Jc, hJc, hlc⟩ := hstrip hK.right hr₀.2.2.2.2.2.2.1 (F.ac.bijective_β v hvI.2) hNc
  obtain ⟨J, a, α, R, hJ, ha, he⟩ := hK.corner
  have hB := (FarFloer.Signs.contDiffOn_cornerRep_potential hr₀ hA₀).mono
    fun q (hq : q ∈ endRegion (-1) 1) =>
      (⟨hq.1, lt_trans (zero_lt_one' ℝ) (show (1 : ℝ) < _ from hq.2)⟩ :
        q ∈ endRegion (-1) 0)
  obtain ⟨l, l', R', -, -, hR', hm, -, -⟩ := exists_endLimits_of_hasEnd
    (FarFloer.Signs.isFramedOn_cornerRep hr₀) hB hr₀.2.2.2.2.2.2.2
  have hlb := (endLimit_family_chart (r := r) (e := cornerPoint) hJ.1 ha he hm hNb
    (hu (F.bc.bijective_β y hyI.2) (F.bc.angle y))).congr
      (g := triangleGaugedLead (frameStructure r K) G ∘ cornerPoint) (T₀ := max R' 2)
      fun q hq hT => by
        have hq0 : q.2 < 0 := by
          simp at hT
          linarith
        exact hchart (cornerPoint_mem hq hq0).1 (hR' q hq ((le_max_left _ _).trans hT))
  have hJb := isTamedPath_reparam hJ ha.contDiffOn_limit fun s hs =>
    endLimit_mem_Icc ha (fun p hp h => (he p hp h).1) hs
  refine ⟨_, _, _, ⟨hla, ?_⟩, ⟨hlb, ?_⟩, ⟨hlc, ?_⟩⟩
  · exact (hJa.isTamedField hφl (hG.isGauge_leftFold (by norm_num) (by norm_num))).tamed_left
  · exact (hJb.isTamedField hφc (hG.isGauge_cornerFold hr₀)).tamed_left
  · exact ((show IsTamedPath Tα Tγ Jc from hJc).isTamedField hφr
      (hG.isGauge_rightFold hr₀ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num))).tamed_left

/-- **The three folds.** Folded into each of the three ends the gauged family is a tamed field,
the limit of that end at both ends. -/
theorem exists_isTamedField_folds {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ la lb lc : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsTamedField (F.ab.angle x) (F.ab.angle x)
        (triangleGaugedLead (frameStructure r K) G ∘ leftFold δ) la la ∧
      IsTamedField (F.bc.angle y) (F.bc.angle y)
        (triangleGaugedLead (frameStructure r K) G ∘ cornerPoint ∘ cornerFold) lb lb ∧
      IsTamedField (shiftEnd k (F.ac.angle v)) (shiftEnd k (F.ac.angle v))
        (triangleGaugedLead (frameStructure r K) G ∘ rightFold δ) lc lc := by
  obtain ⟨la, lb, lc, ⟨ha, hta⟩, ⟨hb, htb⟩, ⟨hc, htc⟩⟩ := exists_endLimit_gaugedLead hK hr hG
  have hL := contDiffOn_gaugedLead hK hr hG
  have hcm : ∀ q ∈ strip, cornerPoint (cornerFold q) ∈ triangleStrip := fun q hq =>
    (cornerPoint_mem (cornerFold_mem hq).1 (cornerFold_mem hq).2).1
  have hedge : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 →
      (cornerPoint (cornerFold q)).1 = 0 ∨ (cornerPoint (cornerFold q)).1 = 1 := fun q hq he => by
    obtain ⟨h0, h1⟩ := cornerPoint_edge (cornerFold_mem hq).2
    rcases he with e | e <;>
      rw [show cornerFold q = (q.1, (cornerFold q).2) from rfl, e]
    exacts [Or.inl h0.1, Or.inl h1.1]
  have hal := endLimit_of_flip ha (g := triangleGaugedLead (frameStructure r K) G ∘ leftFold δ)
    (T₀ := 2) fun p _ hT => congrArg (triangleGaugedLead (frameStructure r K) G)
      ((leftFold_eq hδ hδ1 p).2 (by simpa using hT))
  have hbl := endLimit_of_flip hb
    (g := triangleGaugedLead (frameStructure r K) G ∘ cornerPoint ∘ cornerFold) (T₀ := 2)
    fun p _ hT => congrArg (triangleGaugedLead (frameStructure r K) G ∘ cornerPoint)
      (show cornerFold p = (p.1, -p.2) by
        simp [cornerFold, foldTime_of_ge one_pos (show 2 * 1 ≤ p.2 by simpa using hT)])
  have hcl := endLimit_of_flip hc (g := triangleGaugedLead (frameStructure r K) G ∘ rightFold δ)
    (T₀ := 2) fun p _ hT => congrArg (triangleGaugedLead (frameStructure r K) G)
      ((rightFold_eq hδ hδ1 p).2 (by simp at hT; linarith))
  rw [neg_neg] at hal hbl
  refine ⟨la, lb, lc,
    ⟨hL.comp (contDiff_leftFold δ).contDiffOn fun p hp => leftFold_mem hδ hp,
      ha.congr (T₀ := 1) fun p _ hT => congrArg (triangleGaugedLead (frameStructure r K) G)
        ((leftFold_eq hδ hδ1 p).1 (Or.inl (by simp at hT; linarith))),
      hal, fun p hp => hK.exists_form_gauged hr hG (leftFold_mem hδ hp), hta, hta⟩,
    ⟨hL.comp (contDiffOn_cornerPoint.comp
        (contDiff_fst.prodMk ((contDiff_foldTime 1).comp contDiff_snd)).contDiffOn
        fun q hq => (cornerFold_mem hq).2) hcm,
      hb.congr (T₀ := 2) fun p _ hT =>
        congrArg (triangleGaugedLead (frameStructure r K) G ∘ cornerPoint)
          (show cornerFold p = p by
            simp at hT
            simp [cornerFold, foldTime_of_le one_pos (show p.2 ≤ -(2 * 1) by linarith)]),
      hbl, fun p hp => (hK.exists_form_gauged hr hG (hcm p hp)).imp fun β h =>
        ⟨h.1, fun he => h.2 (hedge p hp he)⟩, htb, htb⟩,
    ⟨hL.comp (contDiff_rightFold δ).contDiffOn fun p hp => rightFold_mem hδ hp, hcl,
      hc.congr (T₀ := 1) fun p _ hT => congrArg (triangleGaugedLead (frameStructure r K) G)
        ((rightFold_eq hδ hδ1 p).1 (Or.inl (by simp at hT; linarith))),
      fun p hp => hK.exists_form_gauged hr hG (rightFold_mem hδ hp), htc, htc⟩⟩

/-- **The edges.** The gauged family is uniformly totally real on the edges. -/
theorem exists_edge_bound_gauged :
    ∃ c : ℝ, ∀ q ∈ triangleStrip, q.1 = 0 ∨ q.1 = 1 → ∀ w, ‖w‖ ≤ c *
      (‖TorusChart.coordIm d w‖ +
        ‖TorusChart.coordIm d (triangleGaugedLead (frameStructure r K) G q w)‖) := by
  obtain ⟨ε, hε, hε2, hearly⟩ := exists_cornerCoordinate_lt 2
  obtain ⟨la, lb, lc, ha, hb, hc⟩ := exists_isTamedField_folds hK hr hG
    (half_pos hε) (by linarith : ε / 2 ≤ 1 / 2)
  obtain ⟨ka, hka⟩ := ha.exists_edge_bound
  obtain ⟨kb, hkb⟩ := hb.exists_edge_bound
  obtain ⟨kc, hkc⟩ := hc.exists_edge_bound
  refine ⟨max ka (max kb kc), fun q hq he w => ?_⟩
  set L := triangleGaugedLead (frameStructure r K) G
  set N := ‖TorusChart.coordIm d w‖ + ‖TorusChart.coordIm d (L q w)‖
  have hN : 0 ≤ N := by positivity
  rcases lt_or_ge q.2 ε with ht | ht
  swap
  · have h := hkc q hq.1 he w
    simp only [Function.comp_apply, (rightFold_eq (half_pos hε) (by linarith) q).1
      (Or.inl (by linarith : 2 * (ε / 2) ≤ q.2))] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hN)
  by_cases hl : q.2 ≤ -ε ∨ q.1 = 1
  · have h := hka q hq.1 he w
    simp only [Function.comp_apply, (leftFold_eq (half_pos hε) (by linarith) q).1
      (hl.imp (fun h => by linarith) fun h => ⟨by linarith, by linarith⟩)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN)
  simp only [not_or, not_le] at hl
  have h0 : q.1 = 0 := he.resolve_right hl.2
  have hn : ‖q‖ < ε := by
    rw [Prod.norm_def, h0, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _), abs_lt]
    exact ⟨hl.1, ht⟩
  have ht0 : q.2 ≠ 0 := fun h => hq.2 (mem_singleton_iff.2 (Prod.ext h0 h))
  have hcm := cornerCoordinate_mem hq (by rw [h0]; norm_num : q.1 < 1 / 2)
  have hcp := cornerPoint_cornerCoordinate hq (by rw [h0]; norm_num : q.1 < 1 / 2)
  have hfold : cornerFold (FarFloer.ContactIndependence.cornerCoordinate q) =
      FarFloer.ContactIndependence.cornerCoordinate q := by
    simp [cornerFold, foldTime_of_le one_pos
      (show (FarFloer.ContactIndependence.cornerCoordinate q).2 ≤ -(2 * 1) by
        linarith [hearly q hq hn])]
  have h := hkb _ hcm.1 (by
    rw [show q = (0, q.2) from Prod.ext h0 rfl, cornerCoordinate_fst_edge ht0]
    split <;> simp) w
  simp only [Function.comp_apply, hfold, hcp] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hN)

omit hG in
/-- **The coefficient fields.** -/
theorem isTriangleField (hF : F.ExtendsLocally) :
    IsTriangleField (frameStructure r K) r.potential := by
  have hr₀ := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  have hK₀ := isComplexFamily_scaledFamily_zero K
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0) (Jbc := fun _ => K 0)
    (Jac := fun _ => K 0) hF hr₀ hK₀
  obtain ⟨hGs, l, hlu, hl⟩ := hG.exists_endLimit hr₀ hK₀
  obtain ⟨m₁, hu₁, hm₁⟩ := hGs (-1)
  obtain ⟨m₂, hu₂, hm₂⟩ := hGs 1
  obtain ⟨C, hC⟩ := exists_bound_triangle hG.contDiffOn.continuousOn hm₁ hm₂ hl
  obtain ⟨C', hC'⟩ := exists_bound_triangle
    (contDiffOn_inverse hG.contDiffOn fun _ hp => hG.isUnit hp).continuousOn
    (hm₁.inverse hu₁) (hm₂.inverse hu₂) (hl.inverse hlu)
  obtain ⟨c, hc⟩ := exists_edge_bound_gauged hK hr hG
  obtain ⟨hs, b, hb⟩ := hK.exists_endLimit_frameStructure hr
  have hA := hK.contDiffOn_frameStructure hr
  refine isTriangleField_of_endLimits hA hr.2.2.2.1
    (fun p hp w => DFunLike.congr_fun (hK.frameStructure_mul_self hr hp) w)
    ⟨|C| * (|c| * |C'|), fun q hq he w => ?_⟩ (fun σ => ?_) ?_
  · have hinv : ∀ u, G q (Ring.inverse (G q) u) = u := fun u =>
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit hq)) u
    have him : ∀ u, ‖TorusChart.coordIm d (Ring.inverse (G q) u)‖ ≤
        |C'| * ‖TorusChart.coordIm d u‖ := fun u =>
      (norm_coordIm_le_of_real (fun z hz => (hG.mem_realVectors hr₀ hq he hz).2) u).trans
        (mul_le_mul_of_nonneg_right ((hC' q hq).trans (le_abs_self C')) (norm_nonneg _))
    set u := Ring.inverse (G q) w
    have hLu : triangleGaugedLead (frameStructure r K) G q u =
        Ring.inverse (G q) (frameStructure r K q w) := by
      simp only [triangleGaugedLead, mul_apply_eq_comp, u, hinv]
    calc ‖w‖ = ‖G q u‖ := by rw [hinv]
      _ ≤ |C| * ‖u‖ := ((G q).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hC q hq).trans (le_abs_self C)) (norm_nonneg _))
      _ ≤ |C| * (|c| * (|C'| * ‖TorusChart.coordIm d w‖ +
          |C'| * ‖TorusChart.coordIm d (frameStructure r K q w)‖)) := by
        refine mul_le_mul_of_nonneg_left ((hc q hq he u).trans ?_) (abs_nonneg _)
        refine mul_le_mul (le_abs_self c) ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (abs_nonneg c)
        rw [hLu]
        exact add_le_add (him w) (him _)
      _ = _ := by ring
  · obtain ⟨a, ha⟩ := hs σ
    have hz : ∃ z, r.HasEnd z σ := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      exacts [⟨v, hr.2.2.2.2.2.2.1⟩, ⟨x, hr.2.2.2.2.2.1⟩]
    obtain ⟨z, hz⟩ := hz
    obtain ⟨b, hb⟩ := exists_endLimit_potential hz
      (hr.2.2.2.1.mono (endRegion_subset_triangleStrip σ))
    exact ⟨a, b, ha, hb⟩
  · obtain ⟨b', hb'⟩ := exists_endLimit_potential hr.2.2.2.2.2.2.2
      (FarFloer.Signs.contDiffOn_cornerRep_potential hr hA)
    exact ⟨b, b', hb, hb'⟩

end IsSettledTriangleFamily

end FloerTheory.RectangleSigns

end
