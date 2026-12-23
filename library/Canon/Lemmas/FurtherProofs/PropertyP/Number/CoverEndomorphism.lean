/-
The endomorphisms of an element of the cokernel on the covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoordEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoordSize
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Number.FormSigns

/-!
# Endomorphisms on the lines over the covering

An element of the cokernel on the covering of the cylinder, divided by a twisted holomorphic form,
gives endomorphisms on the lines over the ordinary points.  If the sum of the squares is one and the
limits are multiples of one imaginary unit, then these endomorphisms, with the connection, satisfy
the conditions under which eigenlines are counted.

## Main results

* `FurtherProofs.PropertyP.IsLineGauge.hasEnds`: limits after a gauge transformation.
* `FurtherProofs.PropertyP.IsCoverField.isCoverLineField`: the endomorphisms.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

theorem HasEnds.mono {W : Type*} [NormedAddCommGroup W] {f : ℂ → W} {a b : W} {C C' δ δ' : ℝ}
    (h : HasEnds C δ f a b) (hC : C ≤ C') (hδ : δ' ≤ δ) : HasEnds C' δ' f a b := fun z => by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  refine (h z).trans (mul_le_mul hC (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hC0.trans hC))
  exact neg_le_neg (mul_le_mul_of_nonneg_right hδ (abs_nonneg _))

variable {a : Fin 2 → ℤˣ}

/-- **Limits after a gauge transformation**: a function which tends to `e` on the left, and to `e'`
on the right after `rightGauge`. -/
theorem IsLineGauge.hasEnds {k : ℍ[ℝ]} {g : ℂ × curveRoots.Cover → ℍ[ℝ]}
    {U : Set curveRoots.Cover} (hg : IsLineGauge a k g U) {p : curveRoots.Cover} (hp : p ∈ U)
    {x : ℂ → ℍ[ℝ]} {e e' : ℍ[ℝ]} {C ε : ℝ} (hε : 0 < ε)
    (hl : ∀ z : ℂ, z.re ≤ 2 → ‖x z - e‖ ≤ C * Real.exp (-(ε * |z.re|)))
    (hr : ∀ z : ℂ, 2 ≤ z.re → ‖rightGauge a z.im p * x z - e' * rightGauge a z.im p‖ ≤
      C * Real.exp (-(ε * |z.re|))) :
    HasEnds ((‖e‖ + ‖e'‖ + C) * Real.exp (2 * ε)) ε (fun z => g (z, p) * x z * (g (z, p))⁻¹) e
      (k * e' * k⁻¹) := fun z => by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hl 0 (by simp))
  have hk : k ≠ 0 := norm_ne_zero_iff.1 (by rw [hg.norm_const]; exact one_ne_zero)
  have h0 : ∀ {r : ℝ}, r ≤ C * Real.exp (-(ε * |z.re|)) →
      r ≤ (‖e‖ + ‖e'‖ + C) * Real.exp (2 * ε) * Real.exp (-(ε * |z.re|)) := fun hr =>
    hr.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))))
      (Real.exp_pos _).le)
  dsimp only
  rcases lt_or_ge z.re 0 with hz | hz
  · rw [if_pos hz, hg.eq_one hp (by linarith), one_mul, inv_one, mul_one]
    exact h0 (hl z (by linarith))
  rw [if_neg hz.not_gt]
  rcases le_total 2 z.re with hz' | hz'
  · set γ := rightGauge a z.im p
    have hγ : ‖γ‖ = 1 := norm_rightGauge a _ p
    have hγ0 : γ ≠ 0 := norm_ne_zero_iff.1 (by rw [hγ]; exact one_ne_zero)
    have h1 : g (z, p) * x z * (g (z, p))⁻¹ - k * e' * k⁻¹ =
        k * (γ * x z - e' * γ) * (γ⁻¹ * k⁻¹) := by
      rw [hg.eq_mul hp hz', mul_inv_rev, mul_sub, sub_mul]
      congr 1
      · simp only [γ, mul_assoc]
      · simp only [mul_assoc, mul_inv_cancel_left₀ hγ0]
    rw [h1, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, hγ, hg.norm_const]
    simpa using h0 (hr z hz')
  · have h1 : ‖x z‖ ≤ ‖e‖ + C := by
      have h2 := (norm_le_norm_add_norm_sub' (x z) e).trans (add_le_add_right (hl z hz') _)
      exact h2.trans (add_le_add_right (mul_le_of_le_one_right hC
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))) _)
    have h2 : ‖g (z, p) * x z * (g (z, p))⁻¹ - k * e' * k⁻¹‖ ≤ ‖e‖ + ‖e'‖ + C := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, hg.norm_eq hp, hg.norm_const]
      simp only [one_mul, inv_one, mul_one]
      linarith
    refine h2.trans ?_
    rw [mul_assoc, ← Real.exp_add, abs_of_nonneg hz]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by nlinarith))

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {hn : IsStableFrame 𝓘(ℝ, ℂ) n u} {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]}
  {w : ℂ × curveRoots.Cover → FormSpace}

/-- **The endomorphisms of an element of the cokernel** satisfy the conditions on the lines over the
covering. -/
theorem IsCoverField.isCoverLineField (h : IsCoverField hn a A w)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) {K δ : ℝ}
    (hA : HasFlatEnds n u a K δ A) (hδ : 0 < δ) {l : Fin 3} {σ : ℤˣ} {κ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hal : quaternionSign a l = 1)
    (hE : ∀ p₀, curveRoots.proj p₀ ∈ ordinary 2 → ∃ C, ∀ᶠ p in 𝓝 p₀,
      (∀ z, ∑ j, (κ * sheetForm l p * coordCoeff u (fun k => w (z, p) k.succ) p j) ^ 2 = 1) ∧
      (∀ z : ℂ, z.re ≤ 2 → ‖formRe u κ l w (z, p) - partUnit l‖ ≤ C * Real.exp (-(ε * |z.re|)) ∧
        ‖formIm u κ l w (z, p)‖ ≤ C * Real.exp (-(ε * |z.re|))) ∧
      ∀ z : ℂ, 2 ≤ z.re → ‖rightGauge a z.im p * formRe u κ l w (z, p) -
          (σ : ℤ) • partUnit l * rightGauge a z.im p‖ ≤ C * Real.exp (-(ε * |z.re|)) ∧
        ‖formIm u κ l w (z, p)‖ ≤ C * Real.exp (-(ε * |z.re|))) :
    IsCoverLineField a l σ (A 0) (lineConnection n A) (formRe u κ l w) (formIm u κ l w) := by
  refine ⟨hal, fun {p} hp z => ⟨h.connection_add_I 0 z p, ?_, h.formRe_add_I hp hal z⟩,
    fun g {p} hp z => ⟨h.connection_smul 0 g z p, ?_, h.formRe_smul hp g z⟩,
    fun {p₀} hp₀ {k g U} hg hU => ?_, fun p₀ {k g U} hg hU => ?_,
    fun p₀ => h.exists_norm_formRe_le hu κ l p₀⟩
  · simp only [lineConnection, h.connection_add_I, RootData.proj_smul]
  · simp only [lineConnection, h.connection_smul, RootData.proj_smul, Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  · obtain ⟨C, hC⟩ := hE p₀ hp₀
    obtain ⟨C₁, h1⟩ := h.exists_hasEnds hA hδ hg hU
    obtain ⟨D, ψ, hD, hp₀D, hψ, hψ', hψp⟩ := exists_coverCoord_section hp₀
      (hC.and (h1.and (hg.isOpen.mem_nhds hU)))
    obtain ⟨C₂, h2⟩ := h.exists_hasEnds_coord hu hD hψ hA hδ hg
      (fun ξ hξ => ⟨(hψ' ξ hξ).1.2.2, (hψ' ξ hξ).2⟩) hp₀D
    obtain ⟨D', hD'h, hD', hp₀D'⟩ := mem_nhds_iff.1 (h2.and (hD.mem_nhds hp₀D))
    have hs : D' ⊆ D := fun ξ hξ => (hD'h hξ).2
    have hgψ : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => g (q.1, ψ q.2)) (univ ×ˢ D') := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact hg.contMDiffOn.comp ((contMDiffOn_prodMap_section hψ).mono (prod_mono_right hs))
        fun q hq => ⟨mem_univ _, (hψ' q.2 (hs hq.2)).1.2.2⟩
    have hF := (h.isFieldFamily hu hD' (hψ.mono hs) (fun ξ hξ => (hψ' ξ (hs hξ)).2)
      fun z ξ hξ => (hψ' ξ (hs hξ)).1.1.1 z).gauge hgψ
        (fun z ξ hξ => hg.norm_eq (hψ' ξ (hs hξ)).1.2.2 z)
        fun z ξ hξ => hg.add (hψ' ξ (hs hξ)).1.2.2 z
    set C' := max (max C₁ C₂) ((‖partUnit l‖ + ‖(σ : ℤ) • partUnit l‖ + C) * Real.exp (2 * ε))
    refine ⟨D', ψ, C', min δ ε, _, _, hp₀D', hψp, hF, lt_min hδ hε, fun {ξ} hξ f hf => ?_,
      fun {ξ} hξ => ?_, fun {ξ} hξ => ?_⟩
    · have hm : C₁ ≤ C' := (le_max_left C₁ C₂).trans (le_max_left _ _)
      have hm' : C₂ ≤ C' := (le_max_right C₁ C₂).trans (le_max_left _ _)
      obtain ⟨h3, h4⟩ := (hψ' ξ (hs hξ)).1.2.1
      obtain ⟨h5, h6⟩ := (hD'h hξ).1
      rcases hf with rfl | rfl | rfl | rfl
      · exact h3.mono hm (min_le_left _ _)
      · exact h4.mono hm (min_le_left _ _)
      · exact h5.mono hm' (min_le_left _ _)
      · exact h6.mono hm' (min_le_left _ _)
    · obtain ⟨-, h3, h4⟩ := (hψ' ξ (hs hξ)).1.1
      exact (hg.hasEnds (hψ' ξ (hs hξ)).1.2.2 hε (fun z hz => (h3 z hz).1)
        fun z hz => (h4 z hz).1).mono (le_max_right _ _) (min_le_right _ _)
    · obtain ⟨-, h3, h4⟩ := (hψ' ξ (hs hξ)).1.1
      have h5 := hg.hasEnds (e := 0) (e' := 0) (x := fun z => formIm u κ l w (z, ψ ξ)) (C := C)
        (hψ' ξ (hs hξ)).1.2.2 hε (fun z hz => by rw [sub_zero]; exact (h3 z hz).2) fun z hz => by
          rw [zero_mul, sub_zero, norm_mul, norm_rightGauge, one_mul]
          exact (h4 z hz).2
      rw [mul_zero, zero_mul, norm_zero, zero_add, zero_add] at h5
      refine h5.mono ((mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans (le_max_right _ _))
        (min_le_right _ _)
      exact le_add_of_nonneg_left (by positivity)
  · obtain ⟨C, hC⟩ := h.exists_hasEnds hA hδ hg hU
    exact ⟨C, δ, hδ, hC⟩

end FurtherProofs.PropertyP
