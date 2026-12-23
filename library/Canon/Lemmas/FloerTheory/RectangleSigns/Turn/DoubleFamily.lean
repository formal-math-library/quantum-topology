/-
The moved double turn as a family in the height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoublePotential
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedFamily

/-!
# The moved double turn

Read between two stretches from the least height, the double turns of the heights at least a fifth
form a family of maps of one strip, continuous in the height, each its own inverse on the open
strip.  A potential of the least height, read at a height, turned twice and read back, changes
little with the height, scaled.

## Main definitions

* `FloerTheory.RectangleSigns.doublePoint`, `FloerTheory.RectangleSigns.doubleRate₀`: the moved double
  turn and its factor on terms of order zero.
* `FloerTheory.RectangleSigns.doubleMember`: the family of potentials.

## Main results

* `FloerTheory.RectangleSigns.continuousOn_doublePoint`: continuity up to the edges.
* `FloerTheory.RectangleSigns.eventually_doubleMember_close`: **the family changes little**.
-/

open scoped ComplexConjugate
open MeasureTheory Set Filter Topology FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation Complex
open FloerAnalysis.Gauge (mulI)
open HeegaardFloer (strip)
open scoped Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {φ : Fin 4 → Fin d → ℝ}

/-- The double turn read between the stretches from the least height. -/
def doublePoint (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  movePoint (unstretch p.1) (holoMap (doubleTurn p.1) (movePoint (stretch p.1) p.2))

/-- The factor of the moved double turn on terms of order zero. -/
def doubleRate₀ (p : ℝ × ℝ × ℝ) : ℂ :=
  (deriv (stretch p.1) p.2.2 *
      deriv (unstretch p.1) (holoMap (doubleTurn p.1) (movePoint (stretch p.1) p.2)).2 : ℝ) *
    conj (doubleDeriv p.1 (equivRealProdCLM.symm (movePoint (stretch p.1) p.2)))

/-- The potential `C` of the least height, read at the height `H`, turned twice and read back. -/
def doubleMember (H : ℝ) (C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  moveTerm (stretch H) (doublePotential H (moveTerm (unstretch H) C))

/-- Its values. -/
theorem doubleMember_apply (H : ℝ) (C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    doubleMember H C x = doubleRate₀ (H, x) • C (doublePoint (H, x)) := by
  ext v i
  simp [doubleMember, moveTerm, doublePotential_apply, doubleRate₀, doublePoint]
  ring

/-- The doubly turned point of the stretched point, and the derivative, up to the edges. -/
theorem continuousOn_doubleStretch :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => holoMap (doubleTurn p.1) (movePoint (stretch p.1) p.2))
        (Ici (1 / 5) ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ)) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ =>
          doubleDeriv p.1 (equivRealProdCLM.symm (movePoint (stretch p.1) p.2)))
        (Ici (1 / 5) ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ)) := by
  set S : Set (ℝ × ℝ × ℝ) := Ici (1 / 5) ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ)
  set y : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, movePoint (stretch p.1) p.2) with hydef
  have hy : ContinuousOn y S := by
    have := continuous_stretch.1
    simp only [hydef, movePoint]
    exact Continuous.continuousOn (by fun_prop)
  have hm : MapsTo y S {p | p.2 ∈ puncturedStrip ({0, p.1} : Finset ℝ)} := fun p hp =>
    (isHeightMove_stretch hp.1).mapsTo_puncturedStrip hp.2
  set z : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun p => (dualHeight p.1, holoMap (turnStrip p.1) (movePoint (stretch p.1) p.2)) with hzdef
  have hd : ContinuousOn (fun p : ℝ × ℝ × ℝ => dualHeight p.1) S :=
    ContinuousOn.comp (g := dualHeight) (f := fun p : ℝ × ℝ × ℝ => p.1)
      contDiffOn_dualHeight.continuousOn continuousOn_fst fun p hp => pos_of_fifth_le hp.1
  have ht := ContinuousOn.comp (g := fun p : ℝ × ℝ × ℝ => holoMap (turnStrip p.1) p.2) (f := y)
    continuousOn_turnStrip_family hy hm
  have hD := ContinuousOn.comp
    (g := fun p : ℝ × ℝ × ℝ => turnDeriv p.1 (equivRealProdCLM.symm p.2)) (f := y)
    continuousOn_turnDeriv_family hy hm
  simp only [Function.comp_def, hydef] at ht hD
  have hz : ContinuousOn z S := hd.prodMk ht
  have hzm : MapsTo z S {p | p.2 ∈ puncturedStrip ({0, p.1} : Finset ℝ)} := fun p hp =>
    mapsTo_turnStrip_puncturedStrip (pos_of_fifth_le hp.1) (hm hp)
  have ht' := ContinuousOn.comp (g := fun p : ℝ × ℝ × ℝ => holoMap (turnStrip p.1) p.2) (f := z)
    continuousOn_turnStrip_family hz hzm
  have hD' := ContinuousOn.comp
    (g := fun p : ℝ × ℝ × ℝ => turnDeriv p.1 (equivRealProdCLM.symm p.2)) (f := z)
    continuousOn_turnDeriv_family hz hzm
  simp only [Function.comp_def, hzdef] at ht' hD'
  refine ⟨ht'.congr fun p _ => holoMap_doubleTurn _ _, (hD'.mul hD).congr fun p _ => ?_⟩
  simp only [doubleDeriv, holoMap, ContinuousLinearEquiv.symm_apply_apply, Pi.mul_apply]

/-- The moved double turn and its factor are continuous up to the edges. -/
theorem continuousOn_doublePoint :
    (ContinuousOn doublePoint (Ici (1 / 5) ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ)) ∧
      MapsTo doublePoint (Ici (1 / 5) ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ))
        (puncturedStrip ({0, 1 / 5} : Finset ℝ))) ∧
    ContinuousOn doubleRate₀ (Ici (1 / 5) ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ)) := by
  set S : Set (ℝ × ℝ × ℝ) := Ici (1 / 5) ×ˢ puncturedStrip ({0, 1 / 5} : Finset ℝ)
  obtain ⟨hz, hT⟩ := continuousOn_doubleStretch
  set z : ℝ × ℝ × ℝ → ℝ × ℝ :=
    fun p => holoMap (doubleTurn p.1) (movePoint (stretch p.1) p.2) with hzdef
  set pair : ℝ × ℝ × ℝ → ℝ × ℝ := fun p => (p.1, (z p).2) with hpdef
  have hpair : ContinuousOn pair S :=
    continuousOn_fst.prodMk (Continuous.comp_continuousOn (g := Prod.snd) (f := z)
      continuous_snd hz)
  have hmem : MapsTo pair S (Ici (1 / 5) ×ˢ univ) := fun p hp => ⟨hp.1, trivial⟩
  have hu := ContinuousOn.comp (g := fun p : ℝ × ℝ => unstretch p.1 p.2) (f := pair)
    continuousOn_unstretch hpair hmem
  have hu' := ContinuousOn.comp (g := fun p : ℝ × ℝ => deriv (unstretch p.1) p.2) (f := pair)
    continuousOn_deriv_unstretch hpair hmem
  simp only [Function.comp_def, hpdef] at hu hu'
  have hz₁ : ContinuousOn (fun p => (z p).1) S :=
    Continuous.comp_continuousOn (g := Prod.fst) (f := z) continuous_fst hz
  refine ⟨⟨hz₁.prodMk hu, fun p hp => ?_⟩, ?_⟩
  · exact (isHeightMove_stretch_unstretch (K := p.1) hp.1).2.mapsTo_puncturedStrip
      (mapsTo_doubleTurn_puncturedStrip (pos_of_fifth_le hp.1)
        ((isHeightMove_stretch hp.1).mapsTo_puncturedStrip hp.2))
  · have hpt : Continuous fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ) := by fun_prop
    have h₁ : ContinuousOn (fun p : ℝ × ℝ × ℝ => deriv (stretch p.1) p.2.2) S :=
      (Continuous.comp (g := fun q : ℝ × ℝ => deriv (stretch q.1) q.2) continuous_stretch.2
        hpt).continuousOn
    have h₂ := Continuous.comp_continuousOn (g := Complex.ofReal) continuous_ofReal (h₁.mul hu')
    have h₃ := Continuous.comp_continuousOn (g := fun w : ℂ => conj w) continuous_conj hT
    simp only [Function.comp_def, Pi.mul_apply] at h₂ h₃
    exact h₂.mul h₃

/-- On the open strip the moved double turn is an involution. -/
theorem doublePoint_openStrip {H : ℝ} (hH : 1 / 5 ≤ H) {x : ℝ × ℝ} (hx : x ∈ openStrip) :
    doublePoint (H, x) ∈ openStrip ∧ doublePoint (H, doublePoint (H, x)) = x := by
  obtain ⟨hs, -⟩ := isHeightMove_stretch_unstretch hH
  have hy : movePoint (stretch H) x ∈ openStrip := ⟨hx.1, trivial⟩
  have hz : equivRealProdCLM.symm (movePoint (stretch H) x) ∈ complexStrip :=
    mem_interior_strip_iff.1 (interior_strip_eq_openStrip.symm ▸ hy)
  refine ⟨⟨(mapsTo_holoMap (mapsTo_doubleTurn (H := H)) hy).1, trivial⟩, ?_⟩
  simp only [doublePoint]
  have e : ∀ w, movePoint (stretch H) (movePoint (unstretch H) w) = w := fun w =>
    Prod.ext rfl (hs.apply_invFun _)
  rw [e]
  simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
    doubleTurn_doubleTurn (pos_of_fifth_le hH) hz, ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext rfl (hs.invFun_apply _)

/-- **The family changes little**, scaled. -/
theorem eventually_doubleMember_close {C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hC : IsRectanglePotential (1 / 5) φ C) {H₀ : ℝ} (hH₀ : H₀ ∈ Ici (1 / 5 : ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ H in 𝓝[Ici (1 / 5)] H₀, ∀ x ∈ interior strip,
      scale ({0, 1 / 5} : Finset ℝ) x * ‖doubleMember H C x - doubleMember H₀ C x‖ ≤ ε := by
  set l := 𝓝[Ici (1 / 5 : ℝ)] H₀
  have hkl : Tendsto (fun H : ℝ => H) l (𝓝 H₀) := tendsto_id'.2 nhdsWithin_le_nhds
  have hpos : 0 < H₀ := pos_of_fifth_le hH₀
  have hdl : Tendsto dualHeight l (𝓝 (dualHeight H₀)) :=
    (contDiffOn_dualHeight.continuousOn.continuousAt (Ioi_mem_nhds hpos)).mono_left
      nhdsWithin_le_nhds
  have hmem : ∀ᶠ H in l, 1 / 5 ≤ H := eventually_mem_nhdsWithin
  have h₁ : HasEndLimits (fun H => H) φ (fun H => moveTerm (unstretch H) C) l :=
    (hC.hasEndLimits (by norm_num) l).moved (g := unstretch)
      (c := fun H => -(H - 1 / 5)) (T := H₀ + 1)
      (hmem.mono fun H hH => (isHeightMove_stretch_unstretch hH).2)
      (hkl.sub_const _).neg
      ((hmem.and (hkl.eventually_le_const (lt_add_one H₀))).mono fun H hH t ht => by
        rw [unstretch_eq_sub hH.1 (hH.2.trans ht)]
        ring)
  have h₁' : HasEndLimits (fun H => dualHeight (dualHeight H)) φ
      (fun H => moveTerm (unstretch H) C) l := by
    refine { h₁ with second := h₁.second.congr' ?_ }
    filter_upwards [tendsto_fst.eventually hmem] with q hq
    rw [dualHeight_dualHeight (pos_of_fifth_le hq)]
  have h₂ : HasEndLimits dualHeight (turnedEnds φ)
      (fun H => turnedPotential (dualHeight H) (moveTerm (unstretch H) C)) l :=
    h₁'.turned (K := dualHeight) hdl (dualHeight_pos hpos)
  have h₃ : HasEndLimits (fun H => H) (turnedEnds (turnedEnds φ))
      (fun H => doublePotential H (moveTerm (unstretch H) C)) l := by
    simp only [doublePotential_eq_turned]
    exact h₂.turned (K := fun H => H) hkl hpos
  have h₄ : HasEndLimits (fun _ => (1 / 5 : ℝ)) (turnedEnds (turnedEnds φ))
      (fun H => doubleMember H C) l :=
    h₃.moved (h := fun _ => (1 / 5 : ℝ)) (g := stretch) (c := fun H => H - 1 / 5) (T := 1 / 10)
      (hmem.mono fun H hH => isHeightMove_stretch hH) (hkl.sub_const _)
      (Eventually.of_forall fun H t ht => by
        rw [stretch, Real.smoothTransition.one_of_one_le (by linarith)]
        ring)
  refine h₄.eventually_close le_rfl hH₀ ?_ hε
  obtain ⟨⟨hp, hm⟩, hr⟩ := continuousOn_doublePoint
  have hCc : ContinuousOn C (puncturedStrip ({0, 1 / 5} : Finset ℝ)) := hC.continuousOn_term
  refine (hr.smul (ContinuousOn.comp (g := C) hCc hp hm)).congr fun p _ => ?_
  exact doubleMember_apply p.1 C p.2

end FloerTheory.RectangleSigns

end
