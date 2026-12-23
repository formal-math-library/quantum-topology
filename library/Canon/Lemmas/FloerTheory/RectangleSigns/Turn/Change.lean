/-
The sections of a rectangle and those of the turned one.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Sections

/-!
# The turn between the Banach spaces

The inverse of the turn of a height is the composite of the turns of the dual height, the height
and the dual height, so the turn is an isomorphism from the sections of the dual height onto those
of the height.  A section turned has as values those at the turned points.

## Main definitions

* `FloerTheory.RectangleSigns.turnSections`: the isomorphism on the sections.

## Main results

* `FloerTheory.RectangleSigns.turnBack_eq_three`: the inverse of the turn is three turns.
* `FloerTheory.RectangleSigns.rep_of_changeJets`: the values of a changed section.
* `FloerTheory.RectangleSigns.rep_turnSections`: the values of a turned section.
-/

open Complex Set MeasureTheory Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured
open scoped Real ENNReal NNReal Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {k : ℝ}

/-- A height of at least a fifth is positive. -/
theorem pos_of_fifth_le (hh : 1 / 5 ≤ k) : 0 < k :=
  lt_of_lt_of_le (by norm_num) hh

/-- A point of the open strip is determined by its point of the half plane. -/
theorem eq_of_cornerExp_eq {z z' : ℂ} (hz : z ∈ complexStrip) (hz' : z' ∈ complexStrip)
    (h : cornerExp 0 z = cornerExp 0 z') : z = z' := by
  rw [← cornerInv_cornerMap (c := 0) hz, ← cornerInv_cornerMap (c := 0) hz', cornerMap, cornerMap,
    h]

/-- The turn on the half plane at the height zero. -/
theorem cornerExp_zero_turnStrip_eq_div {z : ℂ} (hz : z ∈ complexStrip) :
    cornerExp 0 (turnStrip k z) = 1 - (Real.exp (-(π * k)) : ℂ) / cornerExp 0 z := by
  rw [cornerExp_zero_turnStrip (sub_ne_zero.1 (cornerExp_sub_one_ne_zero hz)),
    cornerExp_eq_mul k, mul_inv, ← ofReal_inv, ← Real.exp_neg, div_eq_mul_inv]

/-- **The inverse of the turn is three turns.** -/
theorem turnBack_eq_three (hk : 0 < k) :
    EqOn (turnBack k) (turnStrip (dualHeight k) ∘ turnStrip k ∘ turnStrip (dualHeight k))
      complexStrip := by
  intro z hz
  have h₁ := mapsTo_turnStrip (k := dualHeight k) hz
  refine eq_of_cornerExp_eq (mapsTo_turnBack hz)
    (mapsTo_turnStrip (mapsTo_turnStrip h₁)) ?_
  have hb := cornerExp_zero_turnStrip_eq_div (k := k) (mapsTo_turnBack (k := k) hz)
  rw [turnStrip_turnBack hz] at hb
  simp only [Function.comp_apply]
  rw [cornerExp_zero_turnStrip_eq_div (mapsTo_turnStrip h₁), cornerExp_zero_turnStrip_eq_div h₁,
    cornerExp_zero_turnStrip_eq_div hz, exp_neg_dualHeight hk]
  have hw := cornerExp_sub_one_ne_zero (c := 0) hz
  have hb0 : cornerExp 0 (turnBack k z) ≠ 0 := Complex.exp_ne_zero _
  have h0 : cornerExp 0 z ≠ 0 := Complex.exp_ne_zero _
  have hu₁ : (1 : ℂ) - ((1 - Real.exp (-(π * k)) : ℝ) : ℂ) / cornerExp 0 z ≠ 0 := by
    have := cornerExp_zero_turnStrip_eq_div (k := dualHeight k) hz
    rw [exp_neg_dualHeight hk] at this
    rw [← this]
    exact Complex.exp_ne_zero _
  have hu₂ : (1 : ℂ) - (Real.exp (-(π * k)) : ℂ) /
      (1 - ((1 - Real.exp (-(π * k)) : ℝ) : ℂ) / cornerExp 0 z) ≠ 0 := by
    have h' := cornerExp_zero_turnStrip_eq_div (k := k) h₁
    rw [cornerExp_zero_turnStrip_eq_div hz, exp_neg_dualHeight hk] at h'
    rw [← h']
    exact Complex.exp_ne_zero _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, Real.exp (-(π * k)) = a := ⟨_, rfl⟩
  rw [ha] at hb hu₁ hu₂ ⊢
  push_cast at hu₁ hu₂ ⊢
  generalize cornerExp 0 (turnBack k z) = u at hb hb0 ⊢
  generalize cornerExp 0 z = w at hb hw h0 hu₁ hu₂ ⊢
  generalize (a : ℂ) = A at hb hu₁ hu₂ ⊢
  have hw' : (1 : ℂ) - w ≠ 0 := fun e => hw (by linear_combination -e)
  have hu : u = A / (1 - w) := by
    rw [eq_div_iff hw', hb]
    field_simp
    ring
  have hd : w - (1 - A) ≠ 0 := fun e => hu₁ (by field_simp; linear_combination e)
  have hv : 1 - A / (1 - (1 - A) / w) = (1 - A) * (w - 1) / (w - (1 - A)) := by
    rw [one_sub_div h0, div_div_eq_mul_div, one_sub_div hd]
    ring
  rw [hv] at hu₂
  have hA1 : (1 : ℂ) - A ≠ 0 := fun e => hu₂ (by rw [e, zero_mul, zero_div])
  rw [hu, hv, div_div_eq_mul_div, mul_div_mul_left _ _ hA1, one_sub_div hw, div_eq_div_iff hw' hw]
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {R : Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The turn between two heights that are dual keeps the sections. -/
theorem changeJets_turn_mem_of_dual (hk : 0 < k) {m : ℝ} (hm : m = dualHeight k)
    (hC : IsSpaced ({0, k} : Finset ℝ)) (hC' : IsSpaced ({0, m} : Finset ℝ))
    (h : IsWeightChange ({0, k} : Finset ℝ) {0, m} (turnStrip k) (turnDeriv k))
    {ξ : Lp (V × V × V) p (puncturedMeasure ({0, m} : Finset ℝ))}
    (hξ : ξ ∈ puncturedSpace R hC' p) : changeJets h ξ ∈ puncturedSpace R hC p := by
  subst hm
  exact changeJets_turn_mem hk hC hC' hξ

/-- **The inverse of the turn keeps the sections.** -/
theorem changeJets_turnBack_mem (hk : 0 < k) (hC : IsSpaced ({0, k} : Finset ℝ))
    (hC' : IsSpaced ({0, dualHeight k} : Finset ℝ))
    {ξ : Lp (V × V × V) p (puncturedMeasure ({0, k} : Finset ℝ))}
    (hξ : ξ ∈ puncturedSpace R hC p) :
    changeJets (isWeightChange_turnBack hk) ξ ∈ puncturedSpace R hC' p := by
  have hT := isWeightChange_turnStrip hk
  have hD : IsWeightChange ({0, dualHeight k} : Finset ℝ) {0, k} (turnStrip (dualHeight k))
      (turnDeriv (dualHeight k)) := by
    have h := isWeightChange_turnStrip (dualHeight_pos hk)
    rwa [dualHeight_dualHeight hk] at h
  have hS := isWeightChange_turnBack hk
  have hQ : IsWeightChange ({0, k} : Finset ℝ) {0, k}
      (turnStrip (dualHeight k) ∘ turnStrip k)
      fun z => turnDeriv (dualHeight k) (turnStrip k z) * turnDeriv k z :=
    hT.comp hD
  have hfull := changeJets_changeJets hD hQ hS (turnBack_eq_three hk) ξ
  rw [← hfull, ← changeJets_changeJets hT hD hQ (fun _ _ => rfl) ξ]
  exact changeJets_turn_mem_of_dual (dualHeight_pos hk) (dualHeight_dualHeight hk).symm hC' hC hD
    (changeJets_turn_mem hk hC hC'
      (changeJets_turn_mem_of_dual (dualHeight_pos hk) (dualHeight_dualHeight hk).symm hC' hC hD hξ))

variable {d : ℕ} {hh : 1 / 5 ≤ k} {hh' : 1 / 5 ≤ dualHeight k}

omit [CompleteSpace V] in
/-- The turn and its inverse undo each other on the jets. -/
theorem changeJets_turn_inverse (hk : 0 < k)
    (η : Lp (V × V × V) p (puncturedMeasure ({0, dualHeight k} : Finset ℝ)))
    (η' : Lp (V × V × V) p (puncturedMeasure ({0, k} : Finset ℝ))) :
    changeJets (isWeightChange_turnBack hk) (changeJets (isWeightChange_turnStrip hk) η) = η ∧
      changeJets (isWeightChange_turnStrip hk) (changeJets (isWeightChange_turnBack hk) η') = η' :=
  ⟨by
    rw [changeJets_changeJets (isWeightChange_turnBack hk) (isWeightChange_turnStrip hk)
      (isWeightChange_id ({0, dualHeight k} : Finset ℝ))
      (fun z hz => (turnStrip_turnBack hz).symm), changeJets_eq_self _ (fun _ _ => rfl)],
  by
    rw [changeJets_changeJets (isWeightChange_turnStrip hk) (isWeightChange_turnBack hk)
      (isWeightChange_id ({0, k} : Finset ℝ))
      (fun z hz => (turnBack_turnStrip hz).symm), changeJets_eq_self _ (fun _ _ => rfl)]⟩

/-- The turn as a map of sections. -/
def turnMapSections (hh : 1 / 5 ≤ k) (hh' : 1 / 5 ≤ dualHeight k) :
    RectangleW d hh' →L[ℝ] RectangleW d hh :=
  ((changeJets (isWeightChange_turnStrip (pos_of_fifth_le hh))).comp
    (puncturedSpace (CR.realSubspace d) (isSpaced_pair hh') 4).subtypeL).codRestrict _ fun ξ =>
      changeJets_turn_mem (pos_of_fifth_le hh) (isSpaced_pair hh) (isSpaced_pair hh') ξ.2

/-- The inverse turn as a map of sections. -/
def turnBackSections (hh : 1 / 5 ≤ k) (hh' : 1 / 5 ≤ dualHeight k) :
    RectangleW d hh →L[ℝ] RectangleW d hh' :=
  ((changeJets (isWeightChange_turnBack (pos_of_fifth_le hh))).comp
    (puncturedSpace (CR.realSubspace d) (isSpaced_pair hh) 4).subtypeL).codRestrict _ fun ξ =>
      changeJets_turnBack_mem (pos_of_fifth_le hh) (isSpaced_pair hh) (isSpaced_pair hh') ξ.2

/-- **The turn on the sections.** -/
def turnSections (hh : 1 / 5 ≤ k) (hh' : 1 / 5 ≤ dualHeight k) :
    RectangleW d hh' ≃L[ℝ] RectangleW d hh :=
  ContinuousLinearEquiv.equivOfInverse (turnMapSections hh hh') (turnBackSections hh hh')
    (fun ξ => Subtype.ext
      (changeJets_turn_inverse (pos_of_fifth_le hh) ξ.1 0).1)
    fun ξ => Subtype.ext
      (changeJets_turn_inverse (pos_of_fifth_le hh) 0 ξ.1).2

/-- Its jets. -/
theorem coe_turnSections (ξ : RectangleW d hh') :
    (turnSections hh hh' ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) =
      changeJets (isWeightChange_turnStrip (pos_of_fifth_le hh))
        (ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, dualHeight k} : Finset ℝ))) :=
  rfl

/-- **The values of a changed section** are those at the changed points. -/
theorem rep_of_changeJets {C C' : Finset ℝ} {hC : IsSpaced C} {hC' : IsSpaced C'} {T T' : ℂ → ℂ}
    (h : IsWeightChange C C' T T') (hTc : ContinuousOn (holoMap T) (puncturedStrip C))
    (hTm : MapsTo (holoMap T) (puncturedStrip C) (puncturedStrip C'))
    {ξ : PuncturedSections d hC' 4} {ζ : PuncturedSections d hC 4}
    (hζ : (ζ : Lp (TR.Jet d) 4 (puncturedMeasure C)) =
      changeJets h (ξ : Lp (TR.Jet d) 4 (puncturedMeasure C')))
    {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) : rep ζ x = rep ξ (holoMap T x) := by
  have hc : ContinuousOn (fun y => rep ξ (holoMap T y)) (puncturedStrip C) :=
    (continuousOn_rep ξ).comp hTc hTm
  have heq : EqOn (rep ζ) (fun y => rep ξ (holoMap T y)) (interior strip) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_interior
      ((continuousOn_rep _).mono interior_strip_subset) (hc.mono interior_strip_subset)
    refine ae_restrict_of_ae_restrict_of_subset interior_subset
      ((absolutelyContinuous_puncturedMeasure (C := C)).ae_le ?_)
    filter_upwards [rep_ae_eq ζ,
      coeFn_changeJets h (ξ : Lp (TR.Jet d) 4 (puncturedMeasure C')),
      h.ae_comp (rep_ae_eq ξ)] with y h₁ h₂ h₃
    rw [← h₁, ← h₃, hζ, h₂]
    simp
  have hcl : x ∈ closure (interior (strip : Set (ℝ × ℝ))) := by
    rw [strip, interior_prod_eq, interior_Icc, interior_univ, closure_prod_eq,
      closure_Ioo zero_ne_one, closure_univ]
    exact ⟨hx.1.1, trivial⟩
  have : (𝓝[interior strip] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact tendsto_nhds_unique
    (((continuousOn_rep ζ) x hx).mono interior_strip_subset)
    (((hc x hx).mono interior_strip_subset).tendsto.congr'
      (eventually_of_mem self_mem_nhdsWithin fun y hy => (heq hy).symm))

/-- **The values of a turned section** are those at the turned points. -/
theorem rep_turnSections (ξ : RectangleW d hh') {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip ({0, k} : Finset ℝ)) :
    rep (turnSections hh hh' ξ) x = rep ξ (holoMap (turnStrip k) x) :=
  rep_of_changeJets (isWeightChange_turnStrip (pos_of_fifth_le hh))
    (continuousOn_holoMap_turnStrip k) (mapsTo_turnStrip_puncturedStrip (pos_of_fifth_le hh))
    (coe_turnSections ξ) hx

end FloerTheory.RectangleSigns

end
