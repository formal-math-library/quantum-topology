/-
Potentials of rectangles changed at their infinite ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Splice
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceStrip
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting

/-!
# Potentials changed at an infinite end

Changing a rectangle potential by a continuous field that vanishes near the two punctures and has
limits at the infinite ends gives a potential of the new ends.  So there are potentials that stand
still late in one end, and a static potential of the strip moved out to that end glues to them.
Their operators differ by no more than the fields in the supremum norm.

## Main definitions

* `FloerTheory.RectangleSigns.endIndex`: the place of the end `σ` among the four ends.
* `FloerTheory.RectangleSigns.IsGluedEnds`: gluing a strip at that end changes the ends `φ` to `φ'`.
* `FloerTheory.RectangleSigns.endGlueField`: the glued field.

## Main results

* `FloerTheory.RectangleSigns.exists_static_rectanglePotential`: potentials standing still in one
  end.
* `FloerTheory.RectangleSigns.exists_isRectanglePotential_endGlueField`: the glued potentials.
* `FloerTheory.RectangleSigns.norm_rectangleModelMap_sub_le`: close potentials have close operators.
-/

open Set Filter Topology MeasureTheory
open SingularInstanton FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.Punctured
open HeegaardFloer (strip)
open FarFloer.Signs
open scoped ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {φ φ' : Fin 4 → Fin d → ℝ} {σ : ℤˣ}
  {B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The place of the end `σ` among the ends of a rectangle. -/
def endIndex (σ : ℤˣ) : Fin 4 :=
  if σ = 1 then 3 else 0

/-- Gluing a strip with the ends `e` and `e'` at the end `σ` turns the ends `φ` into `φ'`. -/
structure IsGluedEnds (σ : ℤˣ) (φ φ' : Fin 4 → Fin d → ℝ) (e e' : Fin d → ℝ) : Prop where
  off : ∀ k, k ≠ endIndex σ → φ' k = φ k
  inner : (if σ = 1 then e else e') = φ (endIndex σ)
  outer : (if σ = 1 then e' else e) = φ' (endIndex σ)

/-- Near a puncture the time is close to it. -/
theorem abs_cornerInv_sub_lt {c : ℝ} {w : ℝ × ℝ} (hw : w.2 ≤ -1) :
    |(holoMap (cornerInv c) w).2 - c| < 1 / 4 := by
  set z := Complex.equivRealProdCLM.symm w
  have him : z.im = w.2 := by simp [z, Complex.equivRealProdCLM_symm_apply]
  have hne : Complex.exp (-(Real.pi * Complex.I * z)) ≠ 1 := fun h => by
    have h' := congrArg norm h
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at h'
    simp [him] at h'
    nlinarith [Real.pi_pos]
  have hs : cornerSize c (cornerInv c z) = Real.exp (2 * π * z.im) := by
    rw [cornerSize, cornerExp_cornerInv hne, sub_sub_cancel_left, Complex.normSq_neg,
      Complex.normSq_eq_norm_sq, Complex.norm_exp, sq, ← Real.exp_add]
    congr 1
    simp
    ring
  have hlt : cornerSize c (cornerInv c z) < 1 / 4 := by
    rw [hs, him]
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show 2 * π * w.2 ≤ -(6 : ℕ) by
      push_cast
      nlinarith [Real.pi_gt_three])) ?_
    rw [Real.exp_neg, ← Real.exp_one_pow]
    refine lt_of_le_of_lt (inv_anti₀ (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by
        linarith [Real.add_one_le_exp (1 : ℝ)]) 6)) (by norm_num)
  simpa [holoMap, z, Complex.equivRealProdCLM_apply] using abs_sub_lt_of_cornerSize_lt hlt

/-- **Changing a potential away from the punctures** by a field with limits at both infinite ends
gives a potential of the new ends, as soon as one exists. -/
theorem IsRectanglePotential.add_field (hB : IsRectanglePotential h φ B)
    (hB' : IsRectanglePotential h φ' B') (hmid : φ' 1 = φ 1 ∧ φ' 2 = φ 2) (hh : 0 ≤ h)
    {D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hD : ContinuousOn D (puncturedStrip ({0, h} : Finset ℝ)))
    (h0 : ∀ x : ℝ × ℝ, |x.2| ≤ h + 1 → D x = 0)
    (htop : ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto D ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atTop) (𝓝 (diagI (φ' 3) - diagI (φ 3))))
    (hbot : ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto D ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 (diagI (φ' 0) - diagI (φ 0)))) :
    IsRectanglePotential h φ' fun x => B x + D x := by
  obtain ⟨J, hJ⟩ := hB.top
  obtain ⟨J', hJ'⟩ := hB'.top
  obtain ⟨K, hK⟩ := hB.bot
  obtain ⟨K', hK'⟩ := hB'.bot
  refine
    { sq := hB.sq
      start := hB.start
      tamed := hB.tamed
      contDiffOn := hB.contDiffOn
      continuousOn_term := hB.continuousOn_term.add hD
      top := ⟨J', { hJ' with tendsto_term := fun s hs => ?_ }⟩
      bot := ⟨K', { hK' with tendsto_term := fun s hs => ?_ }⟩
      corner := fun c => ?_ }
  · have := (hJ.tendsto_term s hs).add (htop s hs)
    rw [show CR.diagTerm (fun k _ => φ 3 k) (0, 0) + (diagI (φ' 3) - diagI (φ 3)) =
      CR.diagTerm (fun k _ => φ' 3 k) (0, 0) from add_sub_cancel _ _] at this
    exact this
  · have := (hK.tendsto_term s hs).add (hbot s hs)
    rw [show CR.diagTerm (fun k _ => φ 0 k) (0, 0) + (diagI (φ' 0) - diagI (φ 0)) =
      CR.diagTerm (fun k _ => φ' 0 k) (0, 0) from add_sub_cancel _ _] at this
    exact this
  · obtain ⟨L, hL⟩ := hB.corner c
    have hψ : cornerEnds h φ' c = cornerEnds h φ c := by
      simp only [cornerEnds, hmid.1, hmid.2]
    refine ⟨L, hψ ▸ { hL with tendsto_term := fun s hs => (hL.tendsto_term s hs).congr' ?_ }⟩
    filter_upwards [prod_mem_prod univ_mem (Iic_mem_atBot (-1 : ℝ))] with w hw
    have hc : (c : ℝ) = 0 ∨ (c : ℝ) = h :=
      (Finset.mem_insert.1 c.2).imp_right Finset.mem_singleton.1
    have hc' : |(c : ℝ)| ≤ h := by
      rcases hc with e | e <;> rw [e]
      · simpa using hh
      · rw [abs_of_nonneg hh]
    have h1 := abs_cornerInv_sub_lt (c := (c : ℝ)) hw.2
    have h2 := abs_sub_abs_le_abs_sub (holoMap (cornerInv (c : ℝ)) w).2 (c : ℝ)
    simp only [cornerPullTerm, h0 _ (show |(holoMap (cornerInv (c : ℝ)) w).2| ≤ h + 1 by linarith),
      add_zero]

/-- **Potentials that stand still in one end.** -/
theorem exists_static_rectanglePotential (hB : IsRectanglePotential h φ B) (hh : 0 ≤ h) (σ : ℤˣ) :
    ∃ B₀, IsRectanglePotential h φ B₀ ∧
      ∀ x : ℝ × ℝ, h + 3 ≤ ((σ : ℤ) : ℝ) * x.2 → B₀ x = diagI (φ (endIndex σ)) := by
  set χ : ℝ × ℝ → ℝ := fun x => Real.smoothTransition (((σ : ℤ) : ℝ) * x.2 - (h + 2))
  have hχ : Continuous χ := Real.smoothTransition.continuous.comp
    ((continuous_const.mul continuous_snd).sub continuous_const)
  have hz : ∀ x : ℝ × ℝ, ((σ : ℤ) : ℝ) * x.2 ≤ h + 2 →
      χ x • (diagI (φ (endIndex σ)) - B x) = 0 := fun x hx => by
    rw [show χ x = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
    exact ContinuousLinearMap.ext fun v => by simp
  refine ⟨fun x => B x + χ x • (diagI (φ (endIndex σ)) - B x),
    hB.add_field hB ⟨rfl, rfl⟩ hh (hχ.continuousOn.smul
      (continuousOn_const.sub hB.continuousOn_term)) (fun x hx => ?_) (fun s hs => ?_)
      (fun s hs => ?_), fun x hx => ?_⟩
  · have h1 : ((σ : ℤ) : ℝ) * x.2 ≤ |x.2| :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_coe_units, one_mul])
    exact hz x (by linarith)
  · rw [sub_self]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · obtain ⟨J, hJ⟩ := hB.top
      have := (tendsto_const_nhds (x := diagI (φ (endIndex 1)))).sub (hJ.tendsto_term s hs)
      rw [show CR.diagTerm (fun k _ => φ 3 k) (0, 0) = diagI (φ (endIndex 1)) by
        simp [endIndex, diagI], sub_self] at this
      refine this.congr' ?_
      filter_upwards [prod_mem_prod univ_mem (Ici_mem_atTop (h + 3))] with x hx
      have h2 : h + 3 ≤ x.2 := hx.2
      simp [χ, Real.smoothTransition.one_of_one_le (show 1 ≤ x.2 - (h + 2) by linarith)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [prod_mem_prod univ_mem (Ici_mem_atTop (0 : ℝ))] with x hx
      have h2 : 0 ≤ x.2 := hx.2
      exact (hz x (by simp; linarith)).symm
  · rw [sub_self]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [prod_mem_prod univ_mem (Iic_mem_atBot (0 : ℝ))] with x hx
      have h2 : x.2 ≤ 0 := hx.2
      exact (hz x (by simp; linarith)).symm
    · obtain ⟨J, hJ⟩ := hB.bot
      have := (tendsto_const_nhds (x := diagI (φ (endIndex (-1))))).sub (hJ.tendsto_term s hs)
      rw [show CR.diagTerm (fun k _ => φ 0 k) (0, 0) = diagI (φ (endIndex (-1))) by
        simp [endIndex, diagI], sub_self] at this
      refine this.congr' ?_
      filter_upwards [prod_mem_prod univ_mem (Iic_mem_atBot (-(h + 3)))] with x hx
      have h2 : x.2 ≤ -(h + 3) := hx.2
      simp [χ, Real.smoothTransition.one_of_one_le (show 1 ≤ -x.2 - (h + 2) by linarith)]
  · show B x + χ x • (diagI (φ (endIndex σ)) - B x) = _
    rw [show χ x = 1 from Real.smoothTransition.one_of_one_le (by linarith), one_smul,
      add_sub_cancel]

/-- `B` changed by the field `S` moved to the time `2 σ T`, less the constant `V`. -/
def endGlueField (σ : ℤˣ) (B S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (V : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) (x : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  B x + (S (moveTime (sideShift σ T) x) - V)

variable {e e' : Fin d → ℝ} {R : ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The side of a static strip towards the rectangle. -/
theorem IsGluedEnds.static_inner (he : IsGluedEnds σ φ φ' e e') (hS : IsStatic e e' R S)
    {x : ℝ × ℝ} (hx : ((σ : ℤ) : ℝ) * x.2 ≤ -R) : S x = diagI (φ (endIndex σ)) := by
  rw [← he.inner]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact (hS x.1 x.2).1 (by simpa using hx)
  · exact (hS x.1 x.2).2 (by simp at hx; linarith)

/-- The side of a static strip away from the rectangle. -/
theorem IsGluedEnds.static_outer (he : IsGluedEnds σ φ φ' e e') (hS : IsStatic e e' R S)
    {x : ℝ × ℝ} (hx : R ≤ ((σ : ℤ) : ℝ) * x.2) : S x = diagI (φ' (endIndex σ)) := by
  rw [← he.outer]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact (hS x.1 x.2).2 (by simpa using hx)
  · exact (hS x.1 x.2).1 (by simp at hx; linarith)

/-- Late gluings of a static strip are potentials of the new ends, as soon as one exists. -/
theorem exists_isRectanglePotential_endGlueField (hh : 0 ≤ h) (hB' : IsRectanglePotential h φ' B')
    (he : IsGluedEnds σ φ φ' e e') (hS : IsPotential e e' S) (hSs : IsStatic e e' R S) :
    ∃ L, ∀ T ≥ L, ∀ B, IsRectanglePotential h φ B →
      IsRectanglePotential h φ' (endGlueField σ B S (diagI (φ (endIndex σ))) T) := by
  refine ⟨(h + 1 + |R|) / 2, fun T hT B hB => ?_⟩
  have hmove : ∀ x : ℝ × ℝ, ((σ : ℤ) : ℝ) * (moveTime (sideShift σ T) x).2 =
      ((σ : ℤ) : ℝ) * x.2 - 2 * T := fun x => by simp [moveTime, mul_sub, mul_sideShift]
  have hm : φ' 1 = φ 1 ∧ φ' 2 = φ 2 := by
    constructor <;> refine he.off _ ?_ <;> rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp [endIndex]
  have hleave : ∀ k, k ≠ endIndex σ → diagI (φ' k) - diagI (φ k) = 0 := fun k hk => by
    rw [he.off k hk, sub_self]
  refine hB.add_field hB' hm hh ((hS.contDiffOn.continuousOn.comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
      fun x hx => ⟨hx.1.1, mem_univ _⟩).sub continuousOn_const) (fun x hx => ?_)
    (fun s _ => ?_) fun s _ => ?_
  · refine sub_eq_zero.2 (he.static_inner hSs ?_)
    have h1 : ((σ : ℤ) : ℝ) * x.2 ≤ |x.2| :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_coe_units, one_mul])
    rw [hmove]
    linarith [le_abs_self R]
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [prod_mem_prod univ_mem (Ici_mem_atTop (2 * T + R))] with x hx
      have h2 : 2 * T + R ≤ x.2 := hx.2
      have := he.static_outer hSs (x := moveTime (sideShift 1 T) x) (by rw [hmove]; simp; linarith)
      rw [this]
      simp [endIndex]
    · rw [hleave 3 (by simp [endIndex])]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [prod_mem_prod univ_mem (Ici_mem_atTop (R - 2 * T))] with x hx
      have h2 : R - 2 * T ≤ x.2 := hx.2
      exact (sub_eq_zero.2 (he.static_inner hSs (by rw [hmove]; simp; linarith))).symm
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [hleave 0 (by simp [endIndex])]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [prod_mem_prod univ_mem (Iic_mem_atBot (2 * T - R))] with x hx
      have h2 : x.2 ≤ 2 * T - R := hx.2
      exact (sub_eq_zero.2 (he.static_inner hSs (by rw [hmove]; simp; linarith))).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [prod_mem_prod univ_mem (Iic_mem_atBot (-(2 * T + R)))] with x hx
      have h2 : x.2 ≤ -(2 * T + R) := hx.2
      have := he.static_outer hSs (x := moveTime (sideShift (-1) T) x)
        (by rw [hmove]; simp; linarith)
      rw [this]
      simp [endIndex]

variable {hh : 1 / 5 ≤ h}

/-- A rectangle operator has the formula of a normal form. -/
theorem isLeadMap_rectangleModelMap (hB : IsRectanglePotential h φ B) :
    IsLeadMap (fun _ => Gauge.mulI d) B (rectangleModelMap hh B) := fun η => by
  rw [rectangleModelMap, dif_pos (hB.isPuncturedTerm hh)]
  filter_upwards [coeFn_puncturedOperator (hB.isPuncturedTerm hh) (isSpaced_pair hh) η] with x hx
  rw [hx]
  congr 1

/-- **Close potentials have close operators.** -/
theorem norm_rectangleModelMap_sub_le (hB : IsRectanglePotential h φ B)
    (hB' : IsRectanglePotential h φ' B') {ε : ℝ} (hε : 0 ≤ ε)
    (hd : ∀ x ∈ interior strip, ‖B x - B' x‖ ≤ ε) :
    ‖rectangleModelMap hh B - rectangleModelMap hh B'‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun η => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (η :
    Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (puncturedMeasure ({0, h} : Finset ℝ)))) ?_
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (rectangleModelMap hh B η) (rectangleModelMap hh B' η),
    isLeadMap_rectangleModelMap (hh := hh) hB η, isLeadMap_rectangleModelMap (hh := hh) hB' η,
    ae_mem_interior ({0, h} : Finset ℝ)] with x h₁ h₂ h₃ hx
  rw [h₁, Pi.sub_apply, h₂, h₃, add_sub_add_left_eq_sub, ← smul_sub, ← sub_apply, norm_smul,
    Real.norm_eq_abs, abs_of_pos (scale_spec _ x).1]
  refine (mul_le_of_le_one_left (norm_nonneg _) (scale_spec _ x).2.1).trans ?_
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hd x hx) (norm_fst_le _) (norm_nonneg _) hε)

end FloerTheory.RectangleSigns

end
