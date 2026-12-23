/-
A representative along the map of a disk with a sphere spliced in.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticRep
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SpliceFrame

/-!
# Representatives along spliced maps

Let a sphere be spliced into the map of `r` at a node, and let `N` be a frame along it that
continues the frame of `r`, up to a function with zeros in the disc.  A function of the strip with
the same zeros, which is one on the edges, corrects both frames to one frame along the spliced map,
with the real vectors tangent to the tori on the edges.  So the spliced map has a representative.

## Main definitions

* `HeegaardFloer.SphereSplicing.splicedMap`: the map with the sphere spliced in.

## Main results

* `HeegaardFloer.SphereSplicing.exists_function_zeros`: a function of the strip with given zeros.
* `HeegaardFloer.SphereSplicing.exists_isOver_splicedMap`: the representative.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open StripRep (distFrom)
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.SphereSplicing

/-! ### A function with given zeros -/

/-- The function with one zero is the coordinate times a function without zeros. -/
theorem exists_oneZero_eq : ∃ u : ℝ × ℝ → ℂ, ContDiff ℝ ∞ u ∧ (∀ x, u x ≠ 0) ∧
    ∀ x, oneZero x = Complex.equivRealProdCLM.symm x * u x := by
  set F : ℂ → ℂ := fun z => 1 - Complex.exp (-(Real.pi / 2 * Complex.I) * z)
  have hF : Differentiable ℂ F := by fun_prop
  have hG : Differentiable ℂ (dslope F 0) := fun z =>
    ((Complex.differentiableOn_dslope univ_mem).2 hF.differentiableOn).differentiableAt univ_mem
  have hFG : ∀ z, F z = z * dslope F 0 z := fun z => by
    have h := sub_smul_dslope F 0 z
    rw [show F 0 = 0 by simp [F], sub_zero, sub_zero] at h
    exact h.symm
  have hG0 : dslope F 0 0 ≠ 0 := by
    have h : HasDerivAt F (-(Complex.exp (-(Real.pi / 2 * Complex.I) * 0) *
        (-(Real.pi / 2 * Complex.I) * 1))) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_mul _).cexp.const_sub 1
    rw [dslope_same, h.deriv]
    simp [Real.pi_ne_zero]
  set e : ℝ × ℝ → ℂ := fun x => Complex.equivRealProdCLM.symm x
  have he : ContDiff ℝ ∞ e := Complex.equivRealProdCLM.symm.contDiff
  have he0 : ∀ x, e x = 0 ↔ x = 0 := fun x => Complex.equivRealProdCLM.symm.map_eq_zero_iff
  classical
  set u : ℝ × ℝ → ℂ := fun x => if x = 0 then dslope F 0 0 else oneZero x / e x
  have hu0 : u =ᶠ[𝓝 0] fun x => dslope F 0 (e x) := by
    filter_upwards [(continuous_fst.norm.continuousAt (x := (0 : ℝ × ℝ))).eventually
      (gt_mem_nhds (show ‖(0 : ℝ × ℝ).1‖ < 1 / 2 by simp)),
      (continuous_snd.norm.continuousAt (x := (0 : ℝ × ℝ))).eventually
      (gt_mem_nhds (show ‖(0 : ℝ × ℝ).2‖ < 1 / 2 by simp))] with x h1 h2
    by_cases hx : x = 0
    · simp only [u, if_pos hx, (he0 x).2 hx]
    · simp only [u, if_neg hx]
      rw [div_eq_iff (mt (he0 x).1 hx), oneZero_of_near h1.le h2.le,
        ← Complex.equivRealProdCLM_symm_apply]
      exact (hFG (e x)).trans (mul_comm _ _)
  refine ⟨u, contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    by_cases hx : x = 0
  · subst hx
    exact ((hG.contDiff.restrict_scalars ℝ).comp he).contDiffAt.congr_of_eventuallyEq hu0
  · refine (contDiff_oneZero.contDiffAt.mul ((contDiffAt_inv ℝ (mt (he0 x).1 hx)).comp x
      he.contDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp only [u, if_neg hy, div_eq_mul_inv]
    rfl
  · simpa only [u, if_pos hx] using hG0
  · simp only [u, if_neg hx]
    exact div_ne_zero (mt oneZero_eq_zero_iff.1 hx) (mt (he0 x).1 hx)
  · rw [oneZero_eq_zero_iff.2 hx, hx, map_zero, zero_mul]
  · simp only [u, if_neg hx]
    exact (mul_div_cancel₀ _ (mt (he0 x).1 hx)).symm

/-- **A function of the strip with given zeros**: it is one on the edges and for early times, and
does not depend on late times. -/
theorem exists_function_zeros {n : ℕ} {a : Fin n → ℂ} {c : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ k, unzoom c ε (a k) ∈ Ioo (0 : ℝ) 1 ×ˢ univ) :
    ∃ (h w : ℝ × ℝ → ℂ) (g : ℝ → ℂ) (T : ℝ), ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ g ∧
      (∀ q, w q ≠ 0) ∧ (∀ s, g s ≠ 0) ∧ (∀ q, h q = (∏ k, (zoom c ε q - a k)) * w q) ∧
      (∀ q, q.1 = 0 ∨ q.1 = 1 → h q = 1) ∧ (∀ q, q.2 ≤ -T → h q = 1) ∧
      ∀ q, T ≤ q.2 → h q = g q.1 := by
  obtain ⟨u, hu, hu0, hue⟩ := exists_oneZero_eq
  set p : Fin n → ℝ × ℝ := fun k => unzoom c ε (a k)
  obtain ⟨l, hl⟩ := Finite.exists_le fun k => max (p k).1⁻¹ (1 - (p k).1)⁻¹
  obtain ⟨T, hT⟩ := Finite.exists_le fun k => |(p k).2|
  set m : ℝ := max l 1
  have hm : 1 ≤ m := le_max_right _ _
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hedge : ∀ k, 1 ≤ m * (p k).1 ∧ 1 ≤ m * (1 - (p k).1) := fun k => by
    obtain ⟨h0, h1⟩ := (ha k).1
    have h2 := (max_le_iff.1 (hl k)).1.trans (le_max_left l 1)
    have h3 := (max_le_iff.1 (hl k)).2.trans (le_max_left l 1)
    exact ⟨(inv_le_iff_one_le_mul₀ h0).1 h2, (inv_le_iff_one_le_mul₀ (sub_pos.2 h1)).1 h3⟩
  have hz : ∀ k q, Complex.equivRealProdCLM.symm (m • (q - p k)) =
      m * ε * (zoom c ε q - a k) := fun k q => by
    have h1 : Complex.equivRealProdCLM.symm q =
        Complex.equivRealProdCLM.symm c + ε * zoom c ε q := by
      rw [zoom, mul_div_cancel₀ _ (by exact_mod_cast hε.ne')]
      exact (add_sub_cancel _ _).symm
    have h2 : Complex.equivRealProdCLM.symm (p k) = Complex.equivRealProdCLM.symm c + ε * a k := by
      rw [show p k = c + ε • Complex.equivRealProdCLM (a k) from rfl, map_add, map_smul,
        ContinuousLinearEquiv.symm_apply_apply, Complex.real_smul]
    rw [map_smul, map_sub, h1, h2, Complex.real_smul]
    ring
  refine ⟨fun q => ∏ k, oneZero (m • (q - p k)), fun q => ∏ k, (m * ε * u (m • (q - p k))),
    fun s => ∏ k, Complex.exp (-(2 * Real.pi * Complex.I) * phaseStep (m * (s - (p k).1))), T + 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_prod fun k _ =>
      contDiff_oneZero.comp ((contDiff_id.sub contDiff_const).const_smul m)
  · exact contDiff_prod fun k _ => contDiff_const.mul
      (hu.comp ((contDiff_id.sub contDiff_const).const_smul m))
  · exact contDiff_prod fun k _ => (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_phaseStep.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))).cexp
  · exact fun q => Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero (by
      exact_mod_cast (mul_pos hm0 hε).ne') (hu0 _)
  · exact fun s => Finset.prod_ne_zero_iff.2 fun k _ => Complex.exp_ne_zero _
  · refine fun q => (Finset.prod_congr rfl fun k _ => ?_).trans Finset.prod_mul_distrib
    rw [hue, hz]
    ring
  · refine fun q hq => Finset.prod_eq_one fun k _ => oneZero_eq_one (Or.inl ?_)
    show 1 ≤ |m * (q.1 - (p k).1)|
    rcases hq with hq | hq <;> rw [hq]
    · exact (hedge k).1.trans ((le_abs_self _).trans_eq (by rw [zero_sub, mul_neg, abs_neg]))
    · exact (hedge k).2.trans (le_abs_self _)
  · refine fun q hq => Finset.prod_eq_one fun k _ => oneZero_eq_one (Or.inr ?_)
    show m * (q.2 - (p k).2) ≤ -1
    have := neg_abs_le (p k).2
    nlinarith [hT k]
  · refine fun q hq => Finset.prod_congr rfl fun k _ => oneZero_of_ge ?_
    show 1 ≤ m * (q.2 - (p k).2)
    have := le_abs_self (p k).2
    nlinarith [hT k]

/-! ### The representative -/

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}
  {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} {c : ℝ × ℝ} {ρ R₁ : ℝ} {S : ℂ → X}

/-- The map of `r` with the sphere `S` spliced in. -/
def splicedMap (r : StripRep d X) (S : ℂ → X) (c : ℝ × ℝ) (ρ ε : ℝ) (q : ℝ × ℝ) : X :=
  open Classical in if distFrom c q < ρ then S (zoom c ε q) else r.map q

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Outside the small disc the spliced map is that of `r`. -/
theorem splicedMap_eq (hc : IsNode J r c ρ) (hx₀ : ∀ z, R₁ ≤ ‖z‖ → S z = r.map c) {ε : ℝ}
    (hε : 0 < ε) {q : ℝ × ℝ} (hq : R₁ * ε ≤ distFrom c q) : splicedMap r S c ρ ε q = r.map q := by
  rw [splicedMap]
  split_ifs with h
  · rw [hx₀ _ (by rwa [norm_zoom c q hε, le_div_iff₀ hε]), hc.map_eq q h.le]
  · rfl

/-- The spliced map is smooth. -/
theorem contMDiffOn_splicedMap (hr : r.IsOver φ) (hc : IsNode J r c ρ)
    (hS : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ S) (hx₀ : ∀ z, R₁ ≤ ‖z‖ → S z = r.map c) {ε : ℝ}
    (hε : 0 < ε) (hR : R₁ * ε < ρ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (splicedMap r S c ρ ε) strip := by
  intro q hq
  rcases lt_or_ge (distFrom c q) ρ with h | h
  · refine ((hS.comp (contMDiff_iff_contDiff.2 (contDiff_zoom c ε))) q).congr_of_eventuallyEq ?_
      |>.contMDiffWithinAt
    filter_upwards [(isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds h] with p hp
    exact if_pos hp
  · refine (contMDiffOn_map hr q hq).congr_of_eventuallyEq_of_mem ?_ hq
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (continuous_distFrom c)).mem_nhds (hR.trans_le h))] with p hp
    exact splicedMap_eq hc hx₀ hε (le_of_lt hp)

/-- **Representatives with a given spliced map.** -/
theorem exists_isOver_splicedMap [NeZero d] (hr : r.IsOver φ) (hc : IsNode J r c ρ)
    (hS : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ S) (hx₀ : ∀ z, R₁ ≤ ‖z‖ → S z = r.map c)
    {ε σ : ℝ} (hε : 0 < ε) (hσ : R₁ < σ) (hσε : σ * ε < ρ) {n : ℕ} {a : Fin n → ℂ}
    (ha : ∀ k, ‖a k‖ < σ) {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hN : ∀ q, distFrom c q < ρ → IsUnit (N q) ∧
      ∀ w, S (zoom c ε q) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source →
        ContDiffAt ℝ ∞ (fun q => chartDeriv w (S (zoom c ε q)) * N q) q)
    {s : ℤˣ} (hNP : ∀ q, σ * ε < distFrom c q → distFrom c q < ρ →
      N q * firstScale d ((∏ k, (zoom c ε q - a k)) ^ (s : ℤ)) = r.frame q) :
    ∃ (φ' : WhitneyClass Tα Tβ x y) (r' : StripRep d X),
      r'.IsOver φ' ∧ r'.map = splicedMap r S c ρ ε := by
  have hRε : R₁ * ε < ρ := (mul_lt_mul_of_pos_right hσ hε).trans hσε
  obtain ⟨h, w, g, T, hh, hw, hg, hw0, hg0, hhw, hedge, hbot, htop⟩ :=
    exists_function_zeros (a := a) (c := c) hε fun k => hc.interior _ (by
      rw [distFrom_unzoom c hε]
      nlinarith [ha k])
  -- the power
  set κ : ℂ → ℂ := fun z => z ^ (-(s : ℤ))
  have hκ : ∀ z ≠ 0, ContDiffAt ℝ ∞ κ z ∧ κ z ≠ 0 := fun z hz => by
    refine ⟨?_, zpow_ne_zero _ hz⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa [κ, zpow_neg_one] using contDiffAt_inv ℝ hz
    · rw [show κ = id from funext fun z => by simp [κ]]
      exact contDiffAt_id
  have hκ1 : κ 1 = 1 := one_zpow _
  -- the frame
  classical
  set Ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    if distFrom c q < ρ then N q * firstScale d (κ (w q)) else r.frame q * firstScale d (κ (h q))
  have hne : ∀ q, σ * ε < distFrom c q → ∏ k, (zoom c ε q - a k) ≠ 0 := fun q hq =>
    Finset.prod_ne_zero_iff.2 fun k _ h0 => by
      have := ha k
      rw [← sub_eq_zero.1 h0, norm_zoom c q hε, div_lt_iff₀ hε] at this
      exact this.not_gt hq
  have hΨout : ∀ q, σ * ε < distFrom c q →
      Ψ q = r.frame q * firstScale d (κ (h q)) := fun q hq => by
    simp only [Ψ]
    split_ifs with hlt
    · rw [← hNP q hq hlt, mul_assoc, firstScale_mul, hhw q]
      simp only [κ]
      rw [mul_zpow, ← mul_assoc, ← zpow_add₀ (hne q hq), add_neg_cancel, zpow_zero, one_mul]
    · rfl
  have hh0 : ∀ q, σ * ε < distFrom c q → h q ≠ 0 := fun q hq =>
    hhw q ▸ mul_ne_zero (hne q hq) (hw0 q)
  have hΨu : ∀ q ∈ strip, IsUnit (Ψ q) := fun q hq => by
    rcases lt_or_ge (distFrom c q) ρ with hlt | hge
    · simp only [Ψ, if_pos hlt]
      exact (hN q hlt).1.mul (isUnit_firstScale (hκ _ (hw0 q)).2)
    · rw [hΨout q (hσε.trans_le hge)]
      exact IsUnit.mul ⟨⟨r.frame q, r.coframe q, (hr.2.1 q hq).1, (hr.2.1 q hq).2⟩, rfl⟩
        (isUnit_firstScale (hκ _ (hh0 q (hσε.trans_le hge))).2)
  have hF : ∀ {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ}, ContDiff ℝ ∞ f → f q ≠ 0 →
      ContDiffAt ℝ ∞ (fun p => firstScale d (κ (f p))) q := fun {f q} hf hq =>
    (contDiff_firstScale contDiff_id).contDiffAt.comp q ((hκ _ hq).1.comp q hf.contDiffAt)
  have hv := contMDiffOn_splicedMap hr hc hS hx₀ hε hRε
  have hΨs : ∀ q ∈ strip, ∀ z, splicedMap r S c ρ ε q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
      ContDiffWithinAt ℝ ∞ (fun q => chartDeriv z (splicedMap r S c ρ ε q) * Ψ q) strip q := by
    intro q hq z hz
    rcases lt_or_ge (distFrom c q) ρ with hlt | hge
    · have hz' : S (zoom c ε q) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
        rwa [splicedMap, if_pos hlt] at hz
      refine ((((hN q hlt).2 z hz').clm_comp (hF hw (hw0 q))).congr_of_eventuallyEq
        ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds hlt] with p hp
      simp only [Ψ, splicedMap, if_pos (show distFrom c p < ρ from hp)]
      exact (mul_assoc _ _ _).symm
    · have hlt := hσε.trans_le hge
      have hm : ∀ p, σ * ε < distFrom c p → splicedMap r S c ρ ε p = r.map p := fun p hp =>
        splicedMap_eq hc hx₀ hε ((mul_lt_mul_of_pos_right hσ hε).trans hp).le
      rw [hm q hlt] at hz
      refine ((contDiffWithinAt_frameInChart hr hq hz).1.clm_comp
        (hF hh (hh0 q hlt)).contDiffWithinAt).congr_of_eventuallyEq_of_mem ?_ hq
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
        (continuous_distFrom c)).mem_nhds hlt)] with p hp
      rw [hm p hp, hΨout p hp, frameInChart_eq]
      exact (mul_assoc _ _ _).symm
  -- the late limit of the frame
  obtain ⟨R₀, l, hR₀, hl, hm, hf, -⟩ := exists_rep_end hr hr.2.2.2.2.2.2
  set l₁ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s => l s * firstScale d (κ (g s))
  have hl₁ : ContDiffOn ℝ ∞ l₁ (Icc 0 1) := hf.contDiffOn_limit.clm_comp fun s _ =>
    ((contDiff_firstScale contDiff_id).contDiffAt.comp s
      ((hκ _ (hg0 s)).1.comp s hg.contDiffAt)).contDiffWithinAt
  have hl₁u : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l₁ s) := fun s hs =>
    (hl s hs).mul (isUnit_firstScale (hκ _ (hg0 s)).2)
  set m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s =>
    Ring.inverse (l₁ s) * derivWithin l₁ (Icc 0 1) s
  have hms : ContDiffOn ℝ ∞ m (Icc 0 1) := by
    refine ContDiffOn.clm_comp (fun s hs => ?_)
      (hl₁.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
    exact contDiffWithinAt_inverse (hl₁ s hs) (hl₁u s hs)
  set B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    (1 - Real.smoothTransition q.2) • r.potential q + Real.smoothTransition q.2 • m q.1
  have hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.2 :=
    Real.smoothTransition.contDiff.comp contDiff_snd
  have hB : ContDiffOn ℝ ∞ B strip := ((contDiff_const.sub hθ).contDiffOn.smul hr.2.2.2.1).add
    (hθ.contDiffOn.smul (hms.comp contDiff_fst.contDiffOn fun q hq => hq.1))
  -- the disc
  obtain ⟨⟨u, hu, -, hru⟩, -, -, -, hedges, -, -⟩ := id hr
  have hxy : x ∈ Tα ∩ Tβ ∧ y ∈ Tα ∩ Tβ := by
    have h1 : -Complex.I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have h2 : Complex.I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    exact ⟨hu.1 ⟨_, h1⟩ rfl ▸ ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩,
      hu.2.1 ⟨_, h2⟩ rfl ▸ ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩⟩
  have hfar : ∀ p : ℝ × ℝ, |c.2| + ρ ≤ |p.2| → ρ ≤ distFrom c p := fun p hp =>
    (le_sub_iff_add_le'.2 hp).trans ((abs_sub_abs_le_abs_sub p.2 c.2).trans
      (Complex.abs_im_le_norm (Complex.equivRealProd.symm p - Complex.equivRealProd.symm c)))
  have hside : ∀ p : ℝ × ℝ, p.1 = 0 ∨ p.1 = 1 → ρ ≤ distFrom c p := fun p hp => by
    by_contra hlt
    have := (hc.interior p (not_le.1 hlt).le).1
    rcases hp with hp | hp <;> simp [hp] at this
  have hout : ∀ p, ρ ≤ distFrom c p → splicedMap r S c ρ ε p = r.map p := fun p hp =>
    if_neg (not_lt.2 hp)
  obtain ⟨u', hu', huv⟩ : ∃ u' : C(Metric.closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y u' ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u' p = splicedMap r S c ρ ε p := by
    simp only [diskExtension_stripPoint_eq] at hru
    refine GLUB.exists_whitneyDisk_of_strip hv.continuousOn (fun U hU => ?_) (fun U hU => ?_)
      (fun t => ?_) (fun t => ?_) hxy.1 hxy.2
    · obtain ⟨R, hR⟩ := exists_mem_of_hasEnd hr hr.2.2.2.2.2.1 hU
      refine mem_map.2 (mem_inf_principal.2 ?_)
      filter_upwards [tendsto_comap.eventually (eventually_le_atBot (-max R (|c.2| + ρ)))]
        with p hp hps
      obtain ⟨h1, h2⟩ := max_le_iff.1 (le_neg.1 hp)
      rw [mem_preimage, hout p (hfar p (h2.trans (neg_le_abs _)))]
      exact hR p hps (by simpa using h1)
    · obtain ⟨R, hR⟩ := exists_mem_of_hasEnd hr hr.2.2.2.2.2.2 hU
      refine mem_map.2 (mem_inf_principal.2 ?_)
      filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (max R (|c.2| + ρ)))]
        with p hp hps
      obtain ⟨h1, h2⟩ := max_le_iff.1 hp
      rw [mem_preimage, hout p (hfar p (h2.trans (le_abs_self _)))]
      exact hR p hps (by simpa using h1)
    · rw [hout _ (hside (0, t) (Or.inl rfl)), hru _ ⟨by simp, mem_univ _⟩]
      exact StripDisc.stripForm_mem_of_zero hu t
    · rw [hout _ (hside (1, t) (Or.inr rfl)), hru _ ⟨by simp, mem_univ _⟩]
      exact StripDisc.stripForm_mem_of_one hu t
  refine ⟨Quot.mk _ ⟨u', hu'⟩, (splicedMap r S c ρ ε, Ψ, fun q => Ring.inverse (Ψ q), B),
    ⟨⟨u', hu', rfl, fun p hp => ?_⟩, fun p hp => ⟨Ring.mul_inverse_cancel _ (hΨu p hp),
      Ring.inverse_mul_cancel _ (hΨu p hp)⟩, contMDiffOn_tangent_of_chart hv hΨs, hB, fun t => ?_,
      ?_, ?_⟩, rfl⟩
  · rw [diskExtension_stripPoint_eq, huv p hp]
    rfl
  · have key : ∀ q : ℝ × ℝ, q.1 = 0 ∨ q.1 = 1 → Ψ q = r.frame q := fun q hq => by
      rw [hΨout q (hσε.trans_le (hside q hq)), hedge q hq, hκ1, firstScale_one, mul_one]
    show Ψ (1, t) '' realVectors d = tangentVectors Tα (splicedMap r S c ρ ε (1, t)) ∧
      Ψ (0, t) '' realVectors d = tangentVectors Tβ (splicedMap r S c ρ ε (0, t))
    rw [key (1, t) (Or.inr rfl), key (0, t) (Or.inl rfl), hout _ (hside (1, t) (Or.inr rfl)),
      hout _ (hside (0, t) (Or.inl rfl))]
    exact hedges t
  · refine hasEnd_of_eq_late hr hr.2.2.2.2.2.1 (R := max (max 0 T) (|c.2| + ρ)) fun p hp hR => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      max_le_iff] at hR
    have hd := hfar p (hR.2.trans (neg_le_abs _))
    refine ⟨hout p hd, (hΨout p (hσε.trans_le hd)).trans ?_, ?_⟩
    · rw [hbot p (by linarith [hR.1.2]), hκ1, firstScale_one, mul_one]
    · show B p = r.potential p
      simp only [B, Real.smoothTransition.zero_of_nonpos (show p.2 ≤ 0 by linarith [hR.1.1]),
        sub_zero, one_smul]
      exact add_eq_left.2 (zero_smul ℝ (m p.1))
  · have hlate : ∀ p : ℝ × ℝ, max (max 1 T) (|c.2| + ρ) ≤ (((1 : ℤˣ) : ℤ) : ℝ) * p.2 →
        1 ≤ p.2 ∧ T ≤ p.2 ∧ ρ ≤ distFrom c p := fun p hp => by
      simp only [Units.val_one, Int.cast_one, one_mul, max_le_iff] at hp
      exact ⟨hp.1.1, hp.1.2, hfar p (hp.2.trans (le_abs_self _))⟩
    refine hasEnd_of_endLimits (R := max R₀ (max (max 1 T) (|c.2| + ρ))) (l := l₁)
      (fun p hp hR => ?_) hl₁u (hm.congr (T₀ := max (max 1 T) (|c.2| + ρ)) fun p hp hR => ?_)
      ((hf.mul (EndLimit.of_fst (l := fun s => firstScale d (κ (g s))) ?_ 1)).congr
        (T₀ := max (max 1 T) (|c.2| + ρ)) fun p hp hR => ?_)
      ((EndLimit.of_fst hms 1).congr (T₀ := max (max 1 T) (|c.2| + ρ)) fun p hp hR => ?_)
    · show splicedMap r S c ρ ε p ∈ _
      rw [hout p (hlate p ((le_max_right _ _).trans hR)).2.2]
      exact hR₀ p hp ((le_max_left _ _).trans hR)
    · exact congrArg _ (hout p (hlate p hR).2.2)
    · exact fun s _ => ((contDiff_firstScale contDiff_id).contDiffAt.comp s
        ((hκ _ (hg0 s)).1.comp s hg.contDiffAt)).contDiffWithinAt
    · obtain ⟨-, h2, h3⟩ := hlate p hR
      show chartDeriv y (splicedMap r S c ρ ε p) * Ψ p = _
      rw [hout p h3, hΨout p (hσε.trans_le h3), htop p h2, ← mul_assoc]
      rfl
    · show B p = m p.1
      simp only [B, Real.smoothTransition.one_of_one_le (hlate p hR).1, sub_self, one_smul]
      exact add_eq_right.2 (zero_smul ℝ (r.potential p))

end HeegaardFloer.SphereSplicing
