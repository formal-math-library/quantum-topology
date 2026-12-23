/-
The strips of a page, continued beyond their ends, in the double of the page.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CutHeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Strips of a page over the whole plane

The strips of a page are straight in the tubes near their ends, so they continue there into the
opposite page.  In the double of the page, on which the page is the part where a height is positive,
they become strips over the whole plane.

## Main results

* `FurtherProofs.ContactClass.exists_planeStrips`: the strips over the whole plane.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- A product strip in a tube is smooth. -/
theorem contMDiff_tubeStrip (T : Knot.Tube L) (j : Fin n) (t a b c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
      fun p : ℝ × ℝ => T j (t + c * p.2, ((a + b * p.1 : ℝ) : ℂ)) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => t + c * p.2 :=
    contDiff_const.add (contDiff_const.mul contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((a + b * p.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_fst))
  exact (T.contMDiff j).comp (h1.contMDiff.prodMk h2.contMDiff)

/-- A product strip in a tube is immersed. -/
theorem injective_mfderiv_tubeStrip (T : Knot.Tube L) (j : Fin n) (t a : ℝ) {b c : ℝ} (hb : b ≠ 0)
    (hc : c ≠ 0) (p : ℝ × ℝ) : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
      (fun p : ℝ × ℝ => T j (t + c * p.2, ((a + b * p.1 : ℝ) : ℂ))) p) := by
  have d1 : HasFDerivAt (fun p : ℝ × ℝ => t + c * p.2) (c • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd.const_mul c).const_add t
  have d2 : HasFDerivAt (fun p : ℝ × ℝ => ((a + b * p.1 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (b • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p ((hasFDerivAt_fst.const_mul b).const_add a)
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
      (fun p : ℝ × ℝ => T j (t + c * p.2, ((a + b * p.1 : ℝ) : ℂ))) p _ :=
    ((T.contMDiff j _).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (d1.hasMFDerivAt.prodMk d2.hasMFDerivAt)
  rw [hd.mfderiv]
  refine (T.mfderiv_injective j _).comp fun v w h => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (mul_left_cancel₀ hb (Complex.ofReal_injective h2)) (mul_left_cancel₀ hc h1)

/-- **The strips of a page over the whole plane.**  In a surface that contains the closed page, with
a height that is positive on the page and the distance in the tubes near the binding, the strips of
a strip system continue to strips over the whole plane. -/
theorem exists_planeStrips [IsManifold (𝓡 3) ∞ M] {κ : Type*} {δ : ℝ} {F : κ → ℝ × ℝ → M}
    (hF : IsStripSystem π T δ F) (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] {ι : X → M} {h : X → ℝ} (hι : ContMDiff (𝓡 2) (𝓡 3) ∞ ι)
    (hrange : range ι = {q | q ∈ (⋃ i, range (L i)) ∨ π q = 1 ∨ π q = -1})
    (hnn : ∀ y, 0 ≤ h y ↔ ι y ∈ (⋃ i, range (L i)) ∪ {q | π q = -1})
    (hz : ∀ y, h y = 0 ↔ ι y ∈ ⋃ i, range (L i))
    (hr : ∀ y i t (r : ℝ), |r| ≤ 1 / 2 → ι y = T i (t, (r : ℂ)) → h y = -r)
    (hlift : ∀ {g : ℝ × ℝ → X}, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (ι ∘ g) →
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g) :
    ∃ e : κ → ℝ × ℝ → X, IsPlaneStrips h e ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ι (e i (s, 0)) = F i (s, 0) := by
  choose j₁ t₁ c₁ k₁ hc₁ hk₁ hk₁' hF₁ using hF.exists_end_one
  choose j₀ t₀ c₀ k₀ hc₀ hk₀ hk₀' hF₀ using hF.exists_end_zero
  have hδ := hF.pos
  have hδ4 := hF.le_quarter
  let τ₀ : κ → ℝ × ℝ → M := fun i p =>
    T (j₀ i) (t₀ i + -c₀ i * p.2, ((0 + -k₀ i * p.1 : ℝ) : ℂ))
  let τ₁ : κ → ℝ × ℝ → M := fun i p =>
    T (j₁ i) (t₁ i + c₁ i * p.2, ((-k₁ i + k₁ i * p.1 : ℝ) : ℂ))
  let Φ : κ → ℝ × ℝ → M := fun i p => if p.1 ≤ 0 then τ₀ i p else if 1 ≤ p.1 then τ₁ i p else F i p
  have e₀ : ∀ i p, p.1 ≤ δ → p.2 ∈ Icc (-1 : ℝ) 1 → Φ i p = τ₀ i p := fun i p h1 h2 => by
    by_cases h : p.1 ≤ 0
    · exact if_pos h
    · have h' : ¬ 1 ≤ p.1 := by linarith
      simp only [Φ, if_neg h, if_neg h']
      rw [hF₀ i p.1 ⟨(not_le.1 h).le, h1⟩ p.2 h2]
      simp [τ₀, sub_eq_add_neg]
  have e₁ : ∀ i p, 1 - δ ≤ p.1 → p.2 ∈ Icc (-1 : ℝ) 1 → Φ i p = τ₁ i p := fun i p h1 h2 => by
    have h' : ¬ p.1 ≤ 0 := by linarith
    by_cases h : 1 ≤ p.1
    · simp only [Φ, if_neg h', if_pos h]
    · simp only [Φ, if_neg h', if_neg h]
      rw [hF₁ i p.1 ⟨h1, (not_le.1 h).le⟩ p.2 h2]
      simp only [τ₁]
      congr 3
      ring
  have eF : ∀ i p, p.1 ∈ Icc (0 : ℝ) 1 → p.2 ∈ Icc (-1 : ℝ) 1 → Φ i p = F i p := fun i p h1 h2 => by
    by_cases h0 : p.1 ≤ 0
    · rw [e₀ i p (h0.trans hδ.le) h2, hF₀ i p.1 ⟨h1.1, h0.trans hδ.le⟩ p.2 h2]
      simp [τ₀, sub_eq_add_neg]
    by_cases h1' : 1 ≤ p.1
    · rw [e₁ i p (by linarith) h2, hF₁ i p.1 ⟨by linarith, h1.2⟩ p.2 h2]
      simp only [τ₁]
      congr 3
      ring
    simp only [Φ, if_neg h0, if_neg h1']
  -- beyond the ends
  have hT : ∀ a t (r : ℝ), 0 < r → π (T a (t, (r : ℂ))) = 1 ∧
      T a (t, (r : ℂ)) ∉ (⋃ i, range (L i)) ∪ {q | π q = -1} := fun a t r hr => by
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have h1 : π (T a (t, (r : ℂ))) = 1 := by
      rw [hπ a t r hr', Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr']
    refine ⟨h1, ?_⟩
    rintro (hB | hB)
    · obtain ⟨i, t', ht'⟩ := mem_iUnion.1 hB
      rw [← T.core] at ht'
      exact hr' (T.injective ht').2.1.symm
    · rw [mem_ofPred_eq, h1] at hB
      norm_num [Complex.ext_iff] at hB
  have hout : ∀ i p, p.1 ∉ Icc (0 : ℝ) 1 → p.2 ∈ Icc (-1 : ℝ) 1 → ∃ (a : Fin n) (t r x : ℝ),
      0 < r ∧ Φ i p = T a (t, (r : ℂ)) ∧ T a (t, 0) = F i (x, p.2) ∧
        (x = 0 ∧ r = -k₀ i * p.1 ∨ x = 1 ∧ r = k₁ i * (p.1 - 1)) := fun i p h1 h2 => by
    rcases lt_or_ge p.1 0 with h0 | h0
    · refine ⟨j₀ i, t₀ i + -c₀ i * p.2, -k₀ i * p.1, 0, mul_pos_of_neg_of_neg
        (neg_neg_of_pos (hk₀ i)) h0, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
      · rw [e₀ i p (h0.le.trans hδ.le) h2]
        simp only [τ₀, zero_add]
      · rw [hF₀ i 0 ⟨le_rfl, hδ.le⟩ p.2 h2]
        simp [sub_eq_add_neg]
    · have h1' : 1 < p.1 := not_le.1 fun h => h1 ⟨h0, h⟩
      refine ⟨j₁ i, t₁ i + c₁ i * p.2, k₁ i * (p.1 - 1), 1, mul_pos (hk₁ i) (sub_pos.2 h1'), ?_, ?_,
        Or.inr ⟨rfl, rfl⟩⟩
      · rw [e₁ i p (by linarith) h2]
        simp only [τ₁]
        congr 3
        ring
      · rw [hF₁ i 1 ⟨by linarith, le_rfl⟩ p.2 h2]
        simp
  have hin : ∀ i p, p.1 ∈ Icc (0 : ℝ) 1 → p.2 ∈ Icc (-1 : ℝ) 1 →
      F i p ∈ (⋃ i, range (L i)) ∪ {q | π q = -1} := fun i p h1 h2 => by
    rcases h1.1.eq_or_lt with h0 | h0
    · refine Or.inl (mem_iUnion.2 ⟨j₀ i, t₀ i - c₀ i * p.2, ?_⟩)
      rw [← T.core, show p = (p.1, p.2) from rfl, hF₀ i p.1 ⟨h1.1, h0 ▸ hδ.le⟩ p.2 h2, ← h0]
      simp
    rcases h1.2.eq_or_lt with h0' | h0'
    · refine Or.inl (mem_iUnion.2 ⟨j₁ i, t₁ i + c₁ i * p.2, ?_⟩)
      rw [← T.core, show p = (p.1, p.2) from rfl, hF₁ i p.1 ⟨by linarith, h1.2⟩ p.2 h2, h0']
      simp
    · exact Or.inr (hF.mem_page i p ⟨⟨h0, h0'⟩, h2⟩).1
  have hinj : ∀ i j p q, p.2 ∈ Icc (-1 : ℝ) 1 → q.2 ∈ Icc (-1 : ℝ) 1 → Φ i p = Φ j q →
      i = j ∧ p = q := fun i j p q hp hq hpq => by
    by_cases h1 : p.1 ∈ Icc (0 : ℝ) 1 <;> by_cases h2 : q.1 ∈ Icc (0 : ℝ) 1
    · rw [eF i p h1 hp, eF j q h2 hq] at hpq
      exact hF.eq_of_apply_eq ⟨h1, hp⟩ ⟨h2, hq⟩ hpq
    · obtain ⟨a, t, r, x, hr, he, -⟩ := hout j q h2 hq
      have := hin i p h1 hp
      rw [← eF i p h1 hp, hpq, he] at this
      exact absurd this (hT a t r hr).2
    · obtain ⟨a, t, r, x, hr, he, -⟩ := hout i p h1 hp
      have := hin j q h2 hq
      rw [← eF j q h2 hq, ← hpq, he] at this
      exact absurd this (hT a t r hr).2
    · obtain ⟨a, t, r, x, hr, he, hx, hk⟩ := hout i p h1 hp
      obtain ⟨a', t', r', x', hr', he', hx', hk'⟩ := hout j q h2 hq
      obtain ⟨rfl, hrr, m, hm⟩ := T.injective (he.symm.trans (hpq.trans he'))
      have hper : Periodic (fun t => T a (t, 0)) (2 * Real.pi) := fun t => T.periodic a t 0
      have hxI : ∀ {i p r x}, (x = 0 ∧ r = -k₀ i * p ∨ x = 1 ∧ r = k₁ i * (p - 1)) →
          x ∈ Icc (0 : ℝ) 1 := fun h => by
        rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
      have hcore : T a (t, 0) = T a (t', 0) := by
        rw [show t = t' + m * (2 * Real.pi) by linarith]
        exact hper.int_mul m t'
      obtain ⟨rfl, hxx⟩ := hF.eq_of_apply_eq (p := (x, p.2)) (q := (x', q.2)) ⟨hxI hk, hp⟩
        ⟨hxI hk', hq⟩ (hx.symm.trans (hcore.trans hx'))
      obtain ⟨rfl, hpq2⟩ := Prod.mk.inj hxx
      rw [Complex.ofReal_inj] at hrr
      refine ⟨rfl, Prod.ext ?_ hpq2⟩
      rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ <;> rcases hk' with ⟨h01, hk'⟩ | ⟨h01, hk'⟩
      · exact mul_left_cancel₀ (neg_ne_zero.2 (hk₀ i).ne') (hk.symm.trans (hrr.trans hk'))
      · exact absurd h01 zero_ne_one
      · exact absurd h01 one_ne_zero
      · linarith [mul_left_cancel₀ (hk₁ i).ne' (hk.symm.trans (hrr.trans hk'))]
  -- derivatives
  have hΦd : ∀ i p, p.2 ∈ Ioo (-1 : ℝ) 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (Φ i) p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Φ i) p) := fun i p hp => by
    have hcongr : ∀ {G : ℝ × ℝ → M} {U : Set ℝ}, IsOpen U → p.1 ∈ U →
        (∀ q : ℝ × ℝ, q.1 ∈ U → q.2 ∈ Ioo (-1 : ℝ) 1 → Φ i q = G q) →
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ G p → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) G p) →
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (Φ i) p ∧
          Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Φ i) p) := fun {G U} hU hpU hG h1 h2 => by
      have he : Φ i =ᶠ[𝓝 p] G := by
        filter_upwards [(hU.prod isOpen_Ioo).mem_nhds ⟨hpU, hp⟩] with q hq using hG q hq.1 hq.2
      exact ⟨h1.congr_of_eventuallyEq he, by rw [he.mfderiv_eq]; exact h2⟩
    rcases lt_or_ge p.1 δ with h0 | h0
    · exact hcongr isOpen_Iio h0 (fun q h1 h2 => e₀ i q (le_of_lt h1) (Ioo_subset_Icc_self h2))
        (contMDiff_tubeStrip T _ _ _ _ _ p) (injective_mfderiv_tubeStrip T _ _ _
          (neg_ne_zero.2 (hk₀ i).ne') (neg_ne_zero.2 (hc₀ i).ne') p)
    rcases lt_or_ge (1 - δ) p.1 with h1 | h1
    · exact hcongr isOpen_Ioi h1 (fun q h1 h2 => e₁ i q (le_of_lt h1) (Ioo_subset_Icc_self h2))
        (contMDiff_tubeStrip T _ _ _ _ _ p)
        (injective_mfderiv_tubeStrip T _ _ _ (hk₁ i).ne' (hc₁ i).ne' p)
    · have hp1 : p.1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      exact hcongr isOpen_Ioo hp1
        (fun q h1 h2 => eF i q (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2))
        ((hF.contMDiffOn i).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hp1, hp⟩))
        (hF.mfderiv_injective i p ⟨hp1, hp⟩)
  -- the second coordinate over the whole line
  let α : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, 2 / Real.pi * Real.arctan p.2)
  have hα2 : ∀ p, (α p).2 ∈ Ioo (-1 : ℝ) 1 := fun p => by
    have h1 := Real.neg_pi_div_two_lt_arctan p.2
    have h2 := Real.arctan_lt_pi_div_two p.2
    simp only [α, div_mul_eq_mul_div]
    exact ⟨(lt_div_iff₀ Real.pi_pos).2 (by linarith), (div_lt_iff₀ Real.pi_pos).2 (by linarith)⟩
  have hαI := fun p => Ioo_subset_Icc_self (hα2 p)
  have hαs : ContDiff ℝ ∞ α :=
    contDiff_fst.prodMk (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))
  have hπ2 : 2 / Real.pi ≠ 0 := by positivity
  have hαi : ∀ p, Injective (fderiv ℝ α p) := fun p v w hvw => by
    have hd : HasFDerivAt α ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((2 / Real.pi * (1 / (1 + p.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      hasFDerivAt_fst.prodMk
        (((Real.hasDerivAt_arctan p.2).const_mul (2 / Real.pi)).comp_hasFDerivAt p hasFDerivAt_snd)
    rw [hd.fderiv] at hvw
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw
    exact Prod.ext h1 (mul_left_cancel₀ (mul_ne_zero hπ2 (by positivity)) h2)
  have hmem : ∀ i p, ∃ y, ι y = Φ i (α p) := fun i p => by
    rw [← mem_range, hrange]
    by_cases h1 : p.1 ∈ Icc (0 : ℝ) 1
    · rw [eF i (α p) h1 (hαI p)]
      exact (hin i (α p) h1 (hαI p)).imp id Or.inr
    · obtain ⟨a, t, r, x, hr, he, -⟩ := hout i (α p) h1 (hαI p)
      rw [he]
      exact Or.inr (Or.inl (hT a t r hr).1)
  choose e he using hmem
  have hΨ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (ι ∘ e i) := fun i p => by
    rw [show ι ∘ e i = Φ i ∘ α from funext (he i)]
    exact (hΦd i _ (hα2 p)).1.comp p hαs.contMDiff.contMDiffAt
  have hes := fun i => hlift (hΨ i)
  have hed : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) p) := fun i p => by
    have h1 : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (ι ∘ e i) p) := by
      rw [show ι ∘ e i = Φ i ∘ α from funext (he i),
        mfderiv_comp p ((hΦd i _ (hα2 p)).1.mdifferentiableAt (by simp))
          ((hαs.differentiable (by simp) p).mdifferentiableAt), mfderiv_eq_fderiv]
      exact (hΦd i _ (hα2 p)).2.comp (hαi p)
    rw [mfderiv_comp p ((hι _).mdifferentiableAt (by simp))
      ((hes i p).mdifferentiableAt (by simp))] at h1
    exact Injective.of_comp h1
  refine ⟨e, ⟨fun i p => ?_, fun {i j p q} h => ?_, fun i u s hs => ?_, fun i u s hs => ?_,
    fun i => ?_, fun i => ?_⟩, fun i s hs => ?_⟩
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hes i q) ⟨hed i p, ?_⟩
    let D : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) p).toLinearMap
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).1 (hed i p)
  · obtain ⟨rfl, h'⟩ := hinj i j _ _ (hαI p) (hαI q) (by rw [← he, ← he, h])
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    exact ⟨rfl, Prod.ext h1 (Real.arctan_injective (mul_left_cancel₀ hπ2 h2))⟩
  · have h1 := hF.mem_page i (α (s, u)) ⟨hs, hαI _⟩
    rw [← eF i _ (Ioo_subset_Icc_self hs) (hαI _), ← he] at h1
    exact lt_of_le_of_ne ((hnn _).2 (Or.inr h1.1)) fun h => h1.2 ((hz _).1 h.symm)
  · obtain ⟨a, t, r, x, hr, he', -⟩ := hout i (α (s, u)) hs (hαI _)
    refine not_le.1 fun h => (hT a t r hr).2 ?_
    rw [← he', ← he]
    exact (hnn _).1 h
  · refine ⟨k₀ i, hk₀ i, ?_⟩
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with s hs u
    rw [hr _ (j₀ i) _ _ ?_ ((he i (s, u)).trans (e₀ i _ hs.2.le (hαI _)))]
    · simp [α]
    · simp only [α, zero_add, neg_mul, abs_neg, abs_mul, abs_of_pos (hk₀ i)]
      nlinarith [abs_lt.2 hs, abs_nonneg s, hk₀' i, hk₀ i]
  · refine ⟨k₁ i, hk₁ i, ?_⟩
    filter_upwards [Ioo_mem_nhds (sub_lt_self 1 hδ) (lt_add_of_pos_right 1 hδ)] with s hs u
    rw [hr _ (j₁ i) _ _ ?_ ((he i (s, u)).trans (e₁ i _ hs.1.le (hαI _)))]
    · simp only [α]
      ring
    · have h1 : |s - 1| < δ := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [show -k₁ i + k₁ i * (α (s, u)).1 = k₁ i * (s - 1) by simp only [α]; ring, abs_mul,
        abs_of_pos (hk₁ i)]
      nlinarith [abs_nonneg (s - 1), hk₁' i, hk₁ i]
  · have h0 : α (s, 0) = (s, 0) := by simp [α]
    rw [he, h0]
    exact eF i (s, 0) hs ⟨by norm_num, by norm_num⟩

end FurtherProofs.ContactClass
