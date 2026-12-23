/-
The sign of a framed strip read in a rotation by whole turns across the strip.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Exists
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.RotationSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ScaledPaths
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedStrip

/-!
# Framed strips in a rotation by whole turns

Read in the rotation by whole turns across the strip the scalings of a framed strip stay scalings,
with terms that have the rotated ends, so by the sign along another path the sign of a rotated
border in orientations that the rotation relates by `η` is `η` times that of the border.

## Main results

* `FloerTheory.RectangleSigns.isFramedStrip_rotated`: the rotated terms.
* `FloerTheory.RectangleSigns.rectangleFramedSign_rotated`: **the sign of a rotated strip**.
-/

open Complex (equivRealProdCLM)
open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Punctured
open scoped Real Topology ENNReal ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {n : ℤ} {φ : Fin 4 → Fin d → ℝ}
  {K K' : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Fields equal inside the strip give one operator. -/
theorem rectangleFieldMap_congr_interior {hh : 1 / 5 ≤ h}
    {A A' B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hA' : IsPuncturedTerm fun x => A' x - Gauge.mulI d)
    (hB : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B x)
    (hB' : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B' x)
    (heA : ∀ x ∈ interior strip, A x = A' x) (heB : ∀ x ∈ interior strip, B x = B' x) :
    rectangleFieldMap hh A B = rectangleFieldMap hh A' B' := by
  refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
  filter_upwards [coeFn_rectangleFieldMap (hh := hh) hA hB ξ,
    coeFn_rectangleFieldMap (hh := hh) hA' hB' ξ,
    ae_mem_interior ({0, h} : Finset ℝ)] with x h₁ h₂ hx
  rw [h₁, h₂, heA x hx, heB x hx]

/-- A scaled family read at a puncture is the family at the parameter. -/
theorem cornerPullTerm_scaledFamily (c : ℝ) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (τ : ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    cornerPullTerm c (scaledFamily K τ) B = cornerPullTerm c (fun q => K (τ, q.2)) B :=
  funext fun w => by simp [cornerPullTerm, scaledFamily]

/-- The rotated terms have the rotated ends in the scalings of the rotated structures. -/
theorem tendsto_rotated_scaledTerm_ends (hh : 1 / 5 ≤ h)
    (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ))
    (heK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ puncturedStrip ({0, h} : Finset ℝ),
      K' (τ, x) = rotatedStructure n (fun y => K (τ, y)) x)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (j : Fin 4) :
    Tendsto (rectangleEndTerm h (fun y => K' (τ, y))
      (rotatedTerm n (scaledTerm ({0, h} : Finset ℝ) K B τ)) j)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j) (𝓝 (diagI (rotatedEnds n φ j))) := by
  obtain ⟨M, hM⟩ := exists_bound_family hK (isSpaced_pair hh)
  obtain ⟨R, -, hR⟩ := exists_rectangleEndLine (pos_of_fifth_le hh) 0
  have hmem : ∀ j, ∀ᶠ w in 𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j,
      rectangleEndLine h j w ∈ puncturedStrip ({0, h} : Finset ℝ) := fun j => by
    filter_upwards [prod_mem_prod (mem_principal_self _) (rectangleEndTimes_mem R j).2.1]
      with w hw
    exact rectangleStrip_eq h ▸ (hR j w hw).1
  have hlim := tendsto_rotatedTerm_ends (h := h) (φ := φ) n (L := fun y => K (τ, y))
    (B := scaledTerm ({0, h} : Finset ℝ) K B τ) (M := M)
    (fun i => (hmem i).mono fun w hw => hM τ hτ _ hw) (tendsto_scaledTerm_ends hh hK hτ) j
  refine hlim.congr' ?_
  filter_upwards [hmem j] with w hw
  have e := heK τ hτ (rectangleEndLine h j w) hw
  have hpull : ∀ c : ℝ, K' (τ, holoMap (cornerInv c) w) =
      rotatedStructure n (fun y => K (τ, y)) (holoMap (cornerInv c) w) →
      cornerPullTerm c (fun q => rotatedStructure n (fun y => K (τ, y)) q.2)
          (rotatedTerm n (scaledTerm ({0, h} : Finset ℝ) K B τ)) w =
        cornerPullTerm c (fun q => K' (τ, q.2))
          (rotatedTerm n (scaledTerm ({0, h} : Finset ℝ) K B τ)) w := fun c hc => by
    unfold cornerPullTerm
    dsimp only
    rw [hc]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rectangleEndTerm, rectangleEndLine,
      Matrix.cons_val] at e ⊢
  · exact hpull 0 e
  · exact hpull h e

/-- **The rotated terms make framed strips** with the scalings of the rotated structures. -/
theorem isFramedStrip_rotated (hh : 1 / 5 ≤ h)
    (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ))
    (hK' : IsFramedStrip ({0, h} : Finset ℝ) K' B' (rotatedEnds n φ 3) (rotatedEnds n φ 0)
      (cornerEnds h (rotatedEnds n φ)))
    (heK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ puncturedStrip ({0, h} : Finset ℝ),
      K' (τ, x) = rotatedStructure n (fun y => K (τ, y)) x)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsFramedStrip ({0, h} : Finset ℝ) (scaledFamily K' τ)
      (rotatedTerm n (scaledTerm ({0, h} : Finset ℝ) K B τ)) (rotatedEnds n φ 3)
      (rotatedEnds n φ 0) (cornerEnds h (rotatedEnds n φ)) := by
  have hh0 : 0 < h := pos_of_fifth_le hh
  have hC := isSpaced_pair hh
  have hS := isFramedStrip_scaled hK hC hτ
  have hS' := isFramedStrip_scaled hK' hC hτ
  have hcont : ContinuousOn (rotatedTerm n (scaledTerm ({0, h} : Finset ℝ) K B τ))
      (puncturedStrip ({0, h} : Finset ℝ)) :=
    (((contDiff_rotationField d (-n)).continuous.continuousOn.mul hS.continuousOn_term).mul
      (contDiff_rotationField d n).continuous.continuousOn).add continuousOn_const
  have hat : ∀ {l : Filter ℝ} {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : Fin d → ℝ},
      Tendsto A (𝓟 (Icc (0 : ℝ) 1) ×ˢ l) (𝓝 (diagI a)) → ∀ s ∈ Icc (0 : ℝ) 1,
        Tendsto A ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (diagI a)) := fun hA s _ =>
    hA.mono_left (prod_mono (show 𝓝[Icc (0 : ℝ) 1] s ≤ 𝓟 (Icc 0 1) from inf_le_right) le_rfl)
  have key := tendsto_rotated_scaledTerm_ends hh hK heK hτ
  obtain ⟨Jt, hJt⟩ := hS'.top
  obtain ⟨Jb, hJb⟩ := hS'.bot
  refine
    { sq := hS'.sq
      start := hS'.start
      tamed := hS'.tamed
      contDiffOn := hS'.contDiffOn
      continuousOn_term := hcont
      top := ⟨Jt, { hJt with tendsto_term := hat (key 3) }⟩
      bot := ⟨Jb, { hJb with tendsto_term := hat (key 0) }⟩
      corner := fun c => ?_ }
  obtain ⟨Jc, hJc⟩ := hS'.corner c
  refine ⟨Jc, { hJc with tendsto_term := ?_ }⟩
  rw [cornerPullTerm_scaledFamily]
  obtain ⟨c, hc⟩ := c
  rcases Finset.mem_insert.1 hc with rfl | hc'
  · rw [show cornerEnds h (rotatedEnds n φ) ⟨0, hc⟩ = rotatedEnds n φ 1 by simp [cornerEnds]]
    exact hat (key 1)
  · obtain rfl := Finset.mem_singleton.1 hc'
    rw [show cornerEnds c (rotatedEnds n φ) ⟨c, hc⟩ = rotatedEnds n φ 2 by
      simp [cornerEnds, hh0.ne']]
    exact hat (key 2)

/-- **The sign of a rotated strip.**  In orientations of the potentials that the rotation relates
by `η`, the rotated border of a rotated framed strip has `η` times the sign of the border. -/
theorem rectangleFramedSign_rotated {hh : 1 / 5 ≤ h} (hφ : IsGenericEnds φ)
    {sgn sgn₂ : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    (hs₂ : IsRectangleModelSign hh (rotatedEnds n φ) sgn₂)
    (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ))
    (hK' : IsFramedStrip ({0, h} : Finset ℝ) K' B' (rotatedEnds n φ 3) (rotatedEnds n φ 0)
      (cornerEnds h (rotatedEnds n φ)))
    (heK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ puncturedStrip ({0, h} : Finset ℝ),
      K' (τ, x) = rotatedStructure n (fun y => K (τ, y)) x)
    (heB : ∀ x ∈ interior strip, B' x = rotatedTerm n B x) {η : ℤ}
    (hη : ∀ S g, IsRectanglePotential h φ S → IsRectangleFraming g (rectangleModelMap hh S) →
      sgn₂ (rotatedTerm n S) (gaugeBorder hh (isInvertibleGauge_rotationField h d n) g) =
        η * sgn S g)
    {b : RectangleBorder d hh} (hb : IsRectangleFraming b (rectangleFramedMap hh K B 1)) :
    rectangleFramedSign hh sgn₂ K' B'
        (gaugeBorder hh (isInvertibleGauge_rotationField h d n) b) =
      η * rectangleFramedSign hh sgn K B b := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set W := isInvertibleGauge_rotationField h d n
  set C := fun τ => rotatedTerm n (scaledTerm ({0, h} : Finset ℝ) K B τ) with hCdef
  have hC := fun τ hτ => isFramedStrip_rotated hh hK hK' heK (τ := τ) hτ
  have hN : ∀ τ ∈ Icc (0 : ℝ) 1, rectangleFieldMap hh (fun x => K' (τ, x)) (C τ) =
      gaugeOperator hh W (rectangleFramedMap hh K B τ) := fun τ hτ => by
    obtain ⟨hA, hB⟩ := isPuncturedTerm_scaled hK hh hτ
    obtain ⟨hA₂, hB₂⟩ := isPuncturedTerm_rotated n hA hB
    obtain ⟨hA', -⟩ := isPuncturedTerm_scaled hK' hh hτ
    rw [rectangleFramedMap, gaugeOperator_rotation hh n hA hB]
    exact rectangleFieldMap_congr_interior hA' hA₂ hB₂ hB₂
      (fun x hx => heK τ hτ x (interior_strip_subset hx)) fun _ _ => rfl
  obtain ⟨g, σ, hg, hσ, e⟩ := exists_rectangleFramedSign_eq hφ hK sgn b
  have hS := isRectanglePotential_scaledTerm hK hh
  rw [rectangleFramedMap_zero hK] at hg
  have hC₁ : rectangleFieldMap hh (fun x => K' (1, x)) (C 1) = rectangleFramedMap hh K' B' 1 := by
    obtain ⟨hA', hB'⟩ := isPuncturedTerm_one hK' hh
    obtain ⟨hA₂, hB₂⟩ := isPuncturedTerm_one (hC 1 i1) hh
    rw [rectangleFramedMap_one hK' hh]
    refine rectangleFieldMap_congr_interior hA' hA' hB₂ hB' (fun _ _ => rfl) fun x hx => ?_
    rw [heB x hx, hCdef]
    simp only [rotatedTerm, scaledTerm_one hK (interior_strip_subset hx)]
  have hf : IsRectangleFraming (gaugeBorder hh W b) (rectangleFramedMap hh K' B' 1) := by
    rw [← hC₁, hN 1 i1]
    exact (isRectangleFraming_gaugeBorder hh W).2 hb
  have hg' : IsRectangleFraming (gaugeBorder hh W g) (rectangleModelMap hh (C 0)) := by
    rw [← gaugeOperator_rotation_model hh n hS]
    exact (isRectangleFraming_gaugeBorder hh W).2 hg
  have hc : ContinuousOn (fun τ => rectangleFieldMap hh (fun x => K' (τ, x)) (C τ)) (Icc 0 1) :=
    (continuousOn_const.clm_comp
      ((continuousOn_rectangleFramedMap hK hh).clm_comp continuousOn_const)).congr hN
  have ht : IsBanachTransport (fun τ => rectangleFieldMap hh (fun x => K' (τ, x)) (C τ))
      (gaugeBorder hh W g) (gaugeBorder hh W b) σ :=
    transportSign_congr (fun τ hτ u _ => (congrArg (fun T => T u) (hN τ hτ)).symm)
      ((gaugeBorderEquiv hh W).transportSign_push (fun _ _ _ _ => trivial) trivial
        (fun τ => gaugeOperator_intertwines hh W _) hσ)
  rw [rectangleFramedSign_eq_of_path hK' hC (isGenericEnds_rotatedEnds n hφ) hs₂ hC₁ hc hg' hf ht,
    e, hη _ g hS hg, mul_left_comm]

end FloerTheory.RectangleSigns

end
