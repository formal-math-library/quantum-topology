/-
The hole along a fibre with folds makes all numbers zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.FlatPleat
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PleatDomain
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.FlatHole
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetLaws
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.MarkedTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.RimmedTorus

/-!
# The law for folds

In a collar of a surface let the quotient of two maps to the circle turn back.  The fibre of the
quotient over a torus with two marked points is a pleated surface.  It is moved until it is flat but
for a small handle, and a hole with a handle makes all numbers zero.

## Main result

* `FurtherProofs.PropertyP.hidesFolds`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The hole along a fibre in terms of the angle. -/
theorem fibreHole_exp (σ ψ : ℝ) : fibreHole σ (Complex.exp (ψ * Complex.I)) =
    -2 * Complex.exp (ψ / 2 * Complex.I) *
      ((σ * Real.cos (ψ / 2) : ℝ) + (Real.sin (ψ / 2) : ℝ) * Complex.I) := by
  have h1 : Complex.exp (ψ * Complex.I) = Complex.exp (ψ / 2 * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (ψ / 2 * Complex.I) =
      Real.cos (ψ / 2) + Real.sin (ψ / 2) * Complex.I := by
    rw [Complex.exp_mul_I]
    push_cast
    ring
  have h3 : (Real.cos (ψ / 2) ^ 2 + Real.sin (ψ / 2) ^ 2 : ℂ) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (ψ / 2)
  rw [fibreHole, h1, h2, Complex.ofReal_mul]
  linear_combination (σ - 1 : ℂ) * h3 + (1 - σ) * Real.sin (ψ / 2) ^ 2 * Complex.I_sq

namespace HoledCylinder

variable {n : Counting} {C : HoledCylinder} {J : S × ℝ → C} {p : ℂ → S} {ρ : ℝ} {g : S → ℂ}
  {B E : C → ℂ} {r : ℝ × C → ℂ}

/-- The surfaces are moved. -/
theorem IsInvisible.of_pleat (hJ : IsSheetPair ρ g J B E) (hρ : 2 * Real.pi ≤ ρ)
    (hp : IsMarkedTorus p)
    (hC : (C.region : Set (ℝ × C)) = window ×ˢ (collarChart J p '' pleatDomain))
    (hr : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ r C.region) (hr0 : ∀ p ∈ C.region, r p ≠ 0)
    {f f' : ℂ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f {q | q.1 ∈ markedPlane})
    (hf' : ContDiffOn ℝ ∞ f' {q | q.1 ∈ markedPlane}) {φ φ' : C → ℝ}
    (hφ : ∀ q ∈ pleatDomain, φ (collarChart J p q) = f q)
    (hφ' : ∀ q ∈ pleatDomain, φ' (collarChart J p q) = f' q)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q : ℂ × ℝ, q.1 ∈ markedPlane → (1 - u) * f q + u * f' q = 0 →
      fderiv ℝ (fun q => (1 - u) * f q + u * f' q) q ≠ 0)
    (hoff : ∀ q : ℂ × ℝ, q.1 ∈ markedPlane → 17 / 10 < saddleDist q.1 ∨
      1 - saddleLevel q.1 ^ 2 < 1 / 3000 ∨ 6 < |q.2| → f' q = f q ∨ 0 < f q * f' q)
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (levelHole r φ) C.region)
    (hF' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (levelHole r φ') C.region)
    {U : Set (ℝ × C)} (hU : U = C.region) (h : (C.withHole (levelHole r φ') hF').IsInvisible n U) :
    (C.withHole (levelHole r φ) hF).IsInvisible n U := by
  refine IsInvisible.of_realPath (t₀ := 1 / 2) (δ := 2 / 5) (r := r) (f := f) (f' := f')
    isOpen_pleatDomain
    (fun q hq => hp.isLocalDiffeomorphAt_collarChart hJ hq.1 (abs_lt.1 (hq.2.trans_le hρ))) hC
    (by norm_num) hr hr0 (hf.mono fun q hq => hq.1) (hf'.mono fun q hq => hq.1) isCompact_pleatCore
    pleatCore_subset (fun u hu q hq => hreg u hu q (pleatCore_subset hq).1) ?_ hF hF' ?_ hU h
  · intro q hq hqK
    refine hoff q hq.1 ?_
    by_contra! h1
    refine hqK ⟨(q.1 + ⟨(-⌊q.1.re⌋ : ℤ), (-⌊q.1.im⌋ : ℤ)⟩, q.2),
      ⟨⟨⟨?_, ?_⟩, abs_le.1 h1.2.2⟩, ?_, ?_⟩, hp.collarChart_add J hq.1 _ _ _⟩
    · show q.1.re + (-⌊q.1.re⌋ : ℤ) ∈ Icc (0 : ℝ) 1
      rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · show q.1.im + (-⌊q.1.im⌋ : ℤ) ∈ Icc (0 : ℝ) 1
      rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · exact (saddleDist_add _ _ _).trans_le h1.1
    · exact h1.2.1.trans_eq (by rw [saddleLevel_add])
  · intro s _ q hq
    exact ⟨congrArg (fun a : ℝ => r (s, collarChart J p q) * ((s - 1 / 2 : ℝ) + a * Complex.I))
      (hφ q hq), congrArg (fun a : ℝ => r (s, collarChart J p q) *
        ((s - 1 / 2 : ℝ) + a * Complex.I)) (hφ' q hq)⟩

/-- **The hole along a fibre with folds** makes all numbers zero. -/
theorem isInvisible_of_foldedPleat (hn : IsInvariant n) (hn4 : HasFourfold n)
    (hJ : IsSheetPair ρ g J B E) (hρ : 2 * Real.pi ≤ ρ) (hp : IsMarkedTorus p) {c : ℂ → ℝ}
    (hc : IsRimmed c) (hb : IsSquareTimes {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4} (fun ζ => ζ)
      fun ζ => C.right (saddleChart J p (ζ, 0)))
    (hC : (C.region : Set (ℝ × C)) = window ×ˢ (collarChart J p '' pleatDomain))
    (hr : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ r C.region) (hr0 : ∀ p ∈ C.region, r p ≠ 0)
    (hole : ∀ s ∈ window, ∀ q ∈ pleatDomain, C.hole (s, collarChart J p q) =
      r (s, collarChart J p q) *
        fibreHole (s - 1 / 2 : ℝ) (Complex.exp (foldedPleat c q * Complex.I))) :
    C.IsInvisible n C.region := by
  obtain ⟨φ₀, h0, h0s⟩ := hp.exists_descend_pleat hJ hρ hc.contDiffOn_foldedPleat
    fun hz => hc.foldedPleat_add hz
  obtain ⟨φ₁, h1, h1s⟩ := hp.exists_descend_pleat hJ hρ hc.contDiffOn_levelPleat
    fun hz => hc.levelPleat_add hz
  obtain ⟨φ₂, h2, h2s⟩ := hp.exists_descend_pleat hJ hρ hc.contDiffOn_lowPleat
    fun hz => hc.lowPleat_add hz
  obtain ⟨φ₃, h3, h3s⟩ := hp.exists_descend_pleat hJ hρ hc.contDiffOn_flatPleat
    fun hz => hc.flatPleat_add hz
  have hφ : ∀ {φ : C → ℝ}, (∀ q ∈ pleatDomain, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ φ (collarChart J p q)) →
      ∀ q ∈ C.region, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ φ q.2 := fun {φ} h q hq => by
    obtain ⟨-, y, hy, hyq⟩ := hC.subset hq
    exact hyq ▸ h y hy
  set r' : ℝ × C → ℂ := fun q => r q * (-2 * Complex.exp (φ₀ q.2 / 2 * Complex.I))
  have hr' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ r' C.region := by
    have h4 : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (fun q : ℝ × C => φ₀ q.2) C.region :=
      fun q hq => ((hφ h0s q hq).comp q contMDiffAt_snd).contMDiffWithinAt
    have h5 : ContDiff ℝ ∞ fun x : ℝ => -2 * Complex.exp (x / 2 * Complex.I) :=
      contDiff_const.mul (((Complex.ofRealCLM.contDiff.div_const 2).mul contDiff_const).cexp)
    exact contMDiffOn_complex_mul hr (h5.contMDiff.comp_contMDiffOn h4)
  have hr0' : ∀ q ∈ C.region, r' q ≠ 0 := fun q hq =>
    mul_ne_zero (hr0 q hq) (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
  have hF : ∀ {φ : C → ℝ}, (∀ q ∈ pleatDomain, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ φ (collarChart J p q)) →
      ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (levelHole r' φ) C.region := fun h =>
    contMDiffOn_levelHole hr' (hφ h)
  -- the last surface
  have h4 : (C.withHole (levelHole r' φ₃) (hF h3s)).IsInvisible n
      (C.withHole _ (hF h3s)).region := by
    have hR₀ : IsOpen (window ×ˢ (saddleChart J p '' handleBox)) := by
      refine isOpen_Ioo.prod (isOpen_iff_mem_nhds.2 ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact image_mem_nhds isOpen_handleBox
        (fun y hy => hp.isLocalDiffeomorphAt_saddleChart hJ hρ hy) hy
    have hR : (⟨_, hR₀⟩ : TopologicalSpace.Opens (ℝ × C)) ≤ C.region := by
      rintro ⟨s, _⟩ ⟨hs, y, hy, rfl⟩
      refine hC.symm.subset ⟨hs, (saddleBand (Complex.log y.1), 3 / 2 * y.2),
        ⟨saddleBand_mem (by rw [Complex.log_re]; exact hy.2.1), ?_⟩, rfl⟩
      exact abs_lt.2 (mem_Ioo_of_handleBox hy.2.2 le_rfl)
    refine IsInvisible.of_within (C := C.withHole _ (hF h3s)) (R := ⟨_, hR₀⟩) (hR := hR) ?_ hR
    refine isInvisible_of_flatPleat (C := (C.withHole _ (hF h3s)).within _ hR) hn hn4 hJ hρ hp hc hb
      rfl (hr'.mono hR) (fun q hq => hr0' q (hR hq)) fun s hs w hw t ht => ?_
    exact congrArg (fun a : ℝ => r' (s, bandChart J p (w, t)) * ((s - 1 / 2 : ℝ) + a * Complex.I))
      (h3 (saddleBand w, 3 / 2 * t) ⟨saddleBand_mem hw, abs_lt.2 (mem_Ioo_of_handleBox ht le_rfl)⟩)
  have h5 := IsInvisible.of_pleat hJ hρ hp hC hr' hr0' hc.contDiffOn_lowPleat
    hc.contDiffOn_flatPleat h2 h3 (fun u _ q hq => hc.fderiv_low_ne_zero hq)
    (fun q hq h => (hc.pleat_eq_or_mul_pos hq h).2.2) (hF h2s) (hF h3s) rfl h4
  have h6 := IsInvisible.of_pleat hJ hρ hp hC hr' hr0' hc.contDiffOn_levelPleat
    hc.contDiffOn_lowPleat h1 h2 (fun u hu q hq => hc.fderiv_level_ne_zero hu hq)
    (fun q hq h => (hc.pleat_eq_or_mul_pos hq h).2.1) (hF h1s) (hF h2s) rfl h5
  have h7 := IsInvisible.of_pleat hJ hρ hp hC hr' hr0' hc.contDiffOn_foldedPleat
    hc.contDiffOn_levelPleat h0 h1 (fun u hu q hq => hc.fderiv_folded_ne_zero hu hq)
    (fun q hq h => (hc.pleat_eq_or_mul_pos hq h).1) (hF h0s) (hF h1s) rfl h6
  -- the hole along the fibre
  have hole' : ∀ u : ℝ, ∀ s ∈ window, ∀ q ∈ pleatDomain,
      (1 - u) * levelHole r' φ₀ (s, collarChart J p q) + u * C.hole (s, collarChart J p q) =
        r' (s, collarChart J p q) *
          (((s - 1 / 2) * ((1 - u) + u * Real.cos (foldedPleat c q / 2)) : ℝ) +
            ((1 - u) * foldedPleat c q + u * Real.sin (foldedPleat c q / 2) : ℝ) * Complex.I) := by
    intro u s hs q hq
    rw [hole s hs q hq, fibreHole_exp, levelHole]
    simp only [r', h0 q hq]
    push_cast
    ring
  have hzero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ window, ∀ q ∈ pleatDomain,
      ((1 - u) * levelHole r' φ₀ (s, collarChart J p q) + u * C.hole (s, collarChart J p q) = 0 ↔
        s = 1 / 2 ∧ foldedPleat c q = 0) := by
    intro u hu s hs q hq
    have hmem : (s, collarChart J p q) ∈ C.region := hC.symm.subset ⟨hs, q, hq, rfl⟩
    obtain ⟨h8, h9⟩ := abs_lt.1 (hc.abs_foldedPleat_lt hq)
    rw [hole' u s hs q hq, mul_eq_zero, or_iff_right (hr0' _ hmem), Complex.ext_iff]
    generalize foldedPleat c q = ψ at h8 h9
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, mul_zero,
      mul_one, add_zero, zero_add]
    constructor
    · rintro ⟨h10, h11⟩
      obtain rfl : ψ = 0 := by
        rcases lt_trichotomy ψ 0 with h12 | h12 | h12
        · have h13 := Real.sin_neg_of_neg_of_neg_pi_lt (x := ψ / 2) (by linarith) (by linarith)
          rcases hu.1.eq_or_lt with rfl | h14
          · linarith
          · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (neg_pos.2 h12).le]
        · exact h12
        · have h13 := Real.sin_pos_of_pos_of_lt_pi (x := ψ / 2) (by linarith) (by linarith)
          rcases hu.1.eq_or_lt with rfl | h14
          · linarith
          · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) h12.le]
      rw [zero_div, Real.cos_zero] at h10
      exact ⟨by linarith, rfl⟩
    · rintro ⟨rfl, rfl⟩
      simp
  have key : ∀ {G₀ G₁ : ℝ × C → ℂ} {h₀ h₁} {U : Set (ℝ × C)}, G₀ = G₁ →
      (C.withHole G₀ h₀).IsInvisible n U → (C.withHole G₁ h₁).IsInvisible n U := by
    rintro G₀ _ h₀ h₁ U rfl
    exact id
  set F : ℝ × (ℝ × C) → ℂ := fun q => (1 - q.1) * levelHole r' φ₀ q.2 + q.1 * C.hole q.2
  have hF0 : levelHole r' φ₀ = fun q => F (0, q) := funext fun q => by simp [F]
  have hF1 : (fun q => F (1, q)) = C.hole := funext fun q => by simp [F]
  refine key (h₁ := C.contMDiffOn_hole) hF1 (IsInvisible.of_path (F := F) (K := ∅) ?_ (hF0 ▸ hF h0s)
    (hF1 ▸ C.contMDiffOn_hole) isCompact_empty C.region.isOpen (empty_subset _) subset_rfl
    (fun _ _ _ h => h.elim) ?_ (key hF0 h7))
  · have h8 : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × (ℝ × C) => (q.1 : ℂ)) (univ ×ˢ (C.region : Set (ℝ × C))) :=
      Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_fst
    exact (contMDiffOn_complex_mul (contMDiffOn_const.sub h8)
      ((hF h0s).comp contMDiffOn_snd fun q hq => hq.2)).add
        (contMDiffOn_complex_mul h8 (C.contMDiffOn_hole.comp contMDiffOn_snd fun q hq => hq.2))
  · intro q hq _ u hu v hv h8
    obtain ⟨hs, y, hy, hyq⟩ := hC.subset hq
    obtain ⟨s, x⟩ := q
    obtain rfl : collarChart J p y = x := hyq
    exact (hzero v hv s hs y hy).2 ((hzero u hu s hs y hy).1 h8)

end HoledCylinder

/-- **The law for folds.** -/
theorem hidesFolds {n : Counting} (hn : IsInvariant n) (hn4 : HasFourfold n) : HidesFolds n := by
  intro C S _ _ _ _ _ _ o ρ g J B E r hJ hρ hb hg hr hole
  have hbc : Continuous fun s => C.right (J (s, 0)) :=
    hb.contMDiff.continuous.comp (hJ.contMDiff.continuous.comp (by fun_prop))
  obtain ⟨p₀, r₀, h1, h2, h3, h4, h5⟩ := hg.exists_markedTorus o hbc fun s => hb.norm_eq_one _
  obtain ⟨p, c, hc, hp, hpp, hbp⟩ :=
    hg.exists_isRimmed hbc (fun s => hb.norm_eq_one _) h1 h2 h3 h4 h5
  have hp' : IsMarkedTorus p := ⟨fun hz => (hp _ hz).1, fun hz hz' => hpp _ hz _ hz'⟩
  have hρ' : ∀ {t : ℝ}, |t| < 2 * Real.pi → t ∈ Ioo (-ρ) ρ := fun ht => abs_lt.1 (ht.trans_le hρ)
  have hR₀ : IsOpen (window ×ˢ (collarChart J p '' pleatDomain)) := by
    refine isOpen_Ioo.prod (isOpen_iff_mem_nhds.2 ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact image_mem_nhds isOpen_pleatDomain
      (fun q hq => hp'.isLocalDiffeomorphAt_collarChart hJ hq.1 (hρ' hq.2)) hq
  have hR : window ×ˢ (collarChart J p '' pleatDomain) ⊆ collarPart J ρ := by
    rintro ⟨s, _⟩ ⟨hs, q, hq, rfl⟩
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, (p q.1, q.2), ⟨mem_univ _, hρ' hq.2⟩, rfl⟩
  have hR' : (⟨_, hR₀⟩ : TopologicalSpace.Opens (ℝ × C)) ≤ C.region := fun q hq =>
    (hole q (hR hq)).1
  refine HoledCylinder.IsInvisible.of_within (R := ⟨_, hR₀⟩) (hR := hR') ?_ hR
  refine HoledCylinder.isInvisible_of_foldedPleat (C := C.within _ hR') hn hn4 hJ hρ hp' hc ?_ rfl
    hr.contMDiffOn (fun q hq => (hole q (hR hq)).2.1) fun s hs q hq => ?_
  · have h6 : ∀ ζ : ℂ, saddleChart J p (ζ, 0) = J (p (saddleBand (Complex.log ζ)), 0) := fun ζ => by
      rw [saddleChart, bandChart, collarChart, mul_zero]
    simp only [← h6] at hbp
    exact hbp
  · have h6 := (hole (s, collarChart J p q) (hR ⟨hs, q, hq, rfl⟩)).2.2
    have h7 : -(conj (E (collarChart J p q)) * B (collarChart J p q)) =
        Complex.exp (foldedPleat c q * Complex.I) := by
      rw [collarChart, hJ.left_apply _ (hρ' hq.2), hJ.right_apply _ (hρ' hq.2), (hp _ hq.1).2,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_neg,
        ← Complex.exp_add, ← Complex.exp_add, foldedPleat]
      congr 1
      push_cast
      ring
    rw [← h7]
    exact h6

end FurtherProofs.PropertyP
