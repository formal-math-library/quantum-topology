/-
Membership in the sections of the punctured strip from local data.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedMultiplier
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedWeak

/-!
# Sections of the punctured strip from local data

A class of scaled jets lies in the sections of the punctured strip once its cut-offs inside the
open strip have the stored derivatives as weak derivatives and its values have a representative
that is continuous on the strip without the punctures and real on the edges.  This is the test
that changes of variable which are not holomorphic can be checked against.

## Main results

* `FloerTheory.RectangleSigns.hasWeakPartial_strip_of_local`: weak derivatives are local.
* `FloerTheory.RectangleSigns.mem_puncturedSpace_of_local`: membership.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured
open scoped Manifold Real ContDiff ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A compact part of the open strip carries a test cut-off that is one near it. -/
theorem exists_cut_one {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openStrip) :
    ∃ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam ∧ HasCompactSupport lam ∧ tsupport lam ⊆ openStrip ∧
      ∀ x ∈ K, lam =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨L, hL, hKL, hLs⟩ := exists_compact_between hK isOpen_openStrip hKs
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ × ℝ) hK.isClosed hKL
  have hsub : tsupport (χ : ℝ × ℝ → ℝ) ⊆ L :=
    closure_minimal (fun x hx => by_contra fun h => hx (hχ0 x h)) hL.isClosed
  exact ⟨χ, contMDiff_iff_contDiff.1 χ.contMDiff, hL.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans hLs, fun x hx => (eventually_nhdsSet_iff_forall.1 hχ1) x hx⟩

/-- Functions of class `L^p` that agree on every compact part of the open strip with a pair of a
map and a weak derivative are such a pair. -/
theorem hasWeakPartial_strip_of_local {f g : ℝ × ℝ → Fin d → ℂ} {v : ℝ × ℝ}
    (hf : MemLp f p (volume.restrict strip)) (hg : MemLp g p (volume.restrict strip))
    (h : ∀ K, IsCompact K → K ⊆ openStrip → ∃ f' g' : ℝ × ℝ → Fin d → ℂ,
      HasWeakPartial strip v f' g' ∧
        ∀ᵐ x ∂volume.restrict strip, x ∈ K → f' x = f x ∧ g' x = g x) :
    HasWeakPartial strip v f g := by
  refine hasWeakPartial_of_memLp hf hg fun w hw hc hs => ?_
  obtain ⟨f', g', h', he⟩ := h (tsupport w) hc (interior_strip_eq_openStrip ▸ hs)
  obtain ⟨-, -, e⟩ := h' w hw hc hs
  rw [integral_congr_ae (g := fun x => w x • g' x) (he.mono fun x hx => ?_),
    integral_congr_ae (f := fun x => fderiv ℝ w x v • f x)
      (g := fun x => fderiv ℝ w x v • f' x) (he.mono fun x hx => ?_)]
  · exact e
  · by_cases hm : x ∈ tsupport w
    · dsimp only
      rw [(hx hm).1]
    · simp [fderiv_of_notMem_tsupport ℝ hm]
  · by_cases hm : x ∈ tsupport w
    · dsimp only
      rw [(hx hm).2]
    · simp [image_eq_zero_of_notMem_tsupport hm]

variable {C : Finset ℝ} {hC : IsSpaced C}

/-- **Membership from local data.** -/
theorem mem_puncturedSpace_of_local (hC : IsSpaced C) {ζ : Lp (TR.Jet d) p (puncturedMeasure C)}
    (hweak : ∀ (v : ℝ × ℝ) (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam → HasCompactSupport lam →
      tsupport lam ⊆ openStrip → HasWeakPartial strip v (cutValue lam ζ) (cutDeriv C lam v ζ))
    {u : ℝ × ℝ → Fin d → ℂ} (hu : ContinuousOn u (puncturedStrip C))
    (he : (fun x => (ζ x).1) =ᵐ[puncturedMeasure C] u)
    (hreal : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → u x ∈ CR.realSubspace d) :
    ζ ∈ puncturedSpace (CR.realSubspace d) hC p := by
  set P₀ := ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  set P₁ := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  set P₂ := (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  have hm : ∀ (η : Lp (TR.Jet d) p (volume.restrict strip)) (L : TR.Jet d →L[ℝ] (Fin d → ℂ)),
      MemLp (fun x => L (η x)) p (volume.restrict strip) := fun η L => L.comp_memLp' (Lp.memLp η)
  have he' : ∀ᵐ x ∂volume.restrict strip, (ζ x).1 = u x :=
    (restrict_strip_absolutelyContinuous C).ae_le he
  -- the derivatives in the chart of the strip
  have hmain : ∀ v : ℝ × ℝ, HasWeakPartial strip v (fun x => P₀ (mainRestrict hC ζ x))
      fun x => (v.1 • P₁ + v.2 • P₂) (mainRestrict hC ζ x) := fun v => by
    refine hasWeakPartial_strip_of_local (hm _ P₀) (hm _ _) fun K hK hKs => ?_
    obtain ⟨lam, hl, hlc, hls, hl1⟩ := exists_cut_one hK hKs
    have hχ := contDiff_mainCut (P := inner) (contDiff_profile _ _) C
    have h' := GLUA.hasWeakPartial_apply_of_contDiffOn (e := d) (Fact.out : 1 ≤ p)
      (G := fun x => mainCut inner C x • ContinuousLinearMap.id ℝ (Fin d → ℂ))
      (hχ.smul contDiff_const).contDiffOn (memLp_cut hl hlc hls v ζ).1 (hweak v lam hl hlc hls)
    refine ⟨_, _, h', ?_⟩
    filter_upwards [coeFn_mainRestrict hC ζ] with x hx hxK
    have h1 := (hl1 x hxK).eq_of_nhds
    have h2 : fderiv ℝ lam x = 0 := by rw [(hl1 x hxK).fderiv_eq, fderiv_fun_const, Pi.zero_apply]
    have hLv : fderiv ℝ (mainCut inner C) x v = v.1 * fderiv ℝ (mainCut inner C) x (1, 0) +
        v.2 * fderiv ℝ (mainCut inner C) x (0, 1) := by
      conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by
        ext <;> simp, map_add, map_smul, map_smul]
      simp
    rw [hx, ((hχ.differentiable (by simp) x).hasFDerivAt.smul_const
      (ContinuousLinearMap.id ℝ (Fin d → ℂ))).fderiv]
    simp [P₀, P₁, P₂, mainRestrictField, cutValue, cutDeriv, h1, h2, hLv]
    module
  -- the derivatives at a puncture
  have hcorner : ∀ (c : C) (v : ℝ × ℝ), HasWeakPartial strip v
      (fun y => P₀ (cornerRestrict hC c ζ y))
      fun y => (v.1 • P₁ + v.2 • P₂) (cornerRestrict hC c ζ y) := fun c v => by
    refine hasWeakPartial_strip_of_local (hm _ P₀) (hm _ _) fun K hK hKs => ?_
    obtain ⟨κ, hκ, hκc, hκs, hκ1⟩ := exists_cut_one hK hKs
    have hT : DifferentiableOn ℂ (cornerInv (c : ℝ)) complexStrip := fun w hw =>
      (hasDerivAt_cornerInv hw).differentiableAt.differentiableWithinAt
    obtain ⟨lam, hl, hlc, hls, hl1⟩ := exists_cut_one
      (hκc.isCompact.image_of_continuousOn ((continuousOn_holoMap hT).mono hκs))
      ((mapsTo_holoMap mapsTo_cornerInv).mono_left hκs).image_subset
    have hψ := contDiff_endCut (P := inner) (contDiff_profile _ _)
    set R := cornerRestrict hC c ζ
    have hmul : ∀ {φ : ℝ × ℝ → ℝ}, Continuous φ → HasCompactSupport φ →
        ∀ {F : ℝ × ℝ → Fin d → ℂ}, MemLp F p (volume.restrict strip) →
          MemLp (fun x => φ x • F x) p (volume.restrict strip) := fun {φ} hφ hφc {F} hF => by
      obtain ⟨Bφ, hBφ⟩ := hφ.bounded_above_of_compact_support hφc
      exact hF.of_le_mul (c := Bφ) (hφ.aestronglyMeasurable.smul hF.1)
        (.of_forall fun x => (norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_right (hBφ x) (norm_nonneg _)))
    refine ⟨fun y => κ y • P₀ (R y),
      fun y => κ y • (v.1 • P₁ + v.2 • P₂) (R y) + fderiv ℝ κ y v • P₀ (R y),
      hasWeakPartial_transfer (memLp_cut hl hlc hls (1, 0) ζ).1 (memLp_cut hl hlc hls (1, 0) ζ).2
        (memLp_cut hl hlc hls (0, 1) ζ).2 (hweak (1, 0) lam hl hlc hls) (hweak (0, 1) lam hl hlc hls)
        hT (fun z hz => (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt)
        mapsTo_cornerInv mapsTo_cornerMap cornerMap_cornerInv cornerInv_cornerMap
        (H := fun y => κ y * endCut inner y) (hκ.mul hψ).contDiffOn
        (hmul hκ.continuous hκc (hm R P₀))
        ((hmul hκ.continuous hκc (hm R (v.1 • P₁ + v.2 • P₂))).add
          (hmul ((hκ.continuous_fderiv (by simp)).clm_apply continuous_const)
            (hκc.fderiv_apply (𝕜 := ℝ) v) (hm R P₀)))
        v ?_ ?_, ?_⟩
    · filter_upwards [coeFn_cornerRestrict hC c ζ] with y hy
      by_cases hym : y ∈ tsupport κ
      · have h1 := (hl1 _ (mem_image_of_mem _ hym)).eq_of_nhds
        simp [P₀, R, hy, cornerRestrictField, cutValue, h1, mul_smul]
      · simp [image_eq_zero_of_notMem_tsupport hym]
    · filter_upwards [coeFn_cornerRestrict hC c ζ] with y hy
      by_cases hym : y ∈ tsupport κ
      · have h1 := (hl1 _ (mem_image_of_mem _ hym)).eq_of_nhds
        have h2 : fderiv ℝ lam (holoMap (cornerInv (c : ℝ)) y) = 0 := by
          rw [(hl1 _ (mem_image_of_mem _ hym)).fderiv_eq, fderiv_fun_const, Pi.zero_apply]
        have hLv : fderiv ℝ (endCut inner) y v = v.1 * fderiv ℝ (endCut inner) y (1, 0) +
            v.2 * fderiv ℝ (endCut inner) y (0, 1) := by
          conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by
            ext <;> simp, map_add, map_smul, map_smul]
          simp
        rw [fderiv_fun_mul (hκ.differentiable (by simp) y) (hψ.differentiable (by simp) y)]
        simp [P₀, P₁, P₂, R, hy, cornerRestrictField, cutValue, cutDeriv, h1, h2, hLv,
          Complex.equivRealProdCLM_symm_apply, Complex.mul_re, Complex.mul_im]
        module
      · have h0 : (fun y => κ y * endCut inner y) =ᶠ[𝓝 y] fun _ => 0 :=
          (notMem_tsupport_iff_eventuallyEq.1 hym).mono fun z hz => by simp [hz]
        simp [image_eq_zero_of_notMem_tsupport hym, h0.fderiv_eq,
          fderiv_of_notMem_tsupport ℝ hym]
    · filter_upwards [] with y hy
      have h1 := (hκ1 y hy).eq_of_nhds
      have h2 : fderiv ℝ κ y = 0 := by rw [(hκ1 y hy).fderiv_eq, fderiv_fun_const, Pi.zero_apply]
      exact ⟨by simp [h1], by simp [h1, h2]⟩
  refine mem_puncturedSpace.2 ⟨⟨⟨?_, ?_⟩, ?_⟩, fun c => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have h := hmain (1, 0)
    simp [P₀, P₁, P₂] at h
    exact h
  · have h := hmain (0, 1)
    simp [P₀, P₁, P₂] at h
    exact h
  · -- the values in the chart of the strip
    set χ : ℝ × ℝ → ℝ := mainCut inner C
    have hχ : ContDiff ℝ ∞ χ := contDiff_mainCut (P := inner) (contDiff_profile _ _) C
    have hvanish : ∀ x : ℝ × ℝ,
        (¬∀ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0) → χ =ᶠ[𝓝 x] fun _ => 0 :=
      fun x hx => by
        push Not at hx
        obtain ⟨c, hc, h0⟩ := hx
        exact mainCut_eventually_eq_zero hC (a := 1 / 32) (b := 1 / 16) (by norm_num)
          (by norm_num) hc (show cornerSize c _ < 1 / 32 by rw [h0]; norm_num)
    refine ⟨fun x => χ x • u x, fun x hx => ?_, ?_, fun t => ?_⟩
    · by_cases hxs : ∀ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0
      · have ho : IsOpen {y : ℝ × ℝ | ∀ c ∈ C,
            cornerSize c (Complex.equivRealProdCLM.symm y) ≠ 0} := by
          simp only [ofPred_forall]
          exact isOpen_biInter_finset fun c _ =>
            isOpen_ne_fun (contDiff_cornerSize c).continuous continuous_const
        exact hχ.continuous.continuousWithinAt.smul
          ((hu x ⟨hx, hxs⟩).mono_of_mem_nhdsWithin
            (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ho.mem_nhds hxs))))
      · refine (continuousWithinAt_const (b := (0 : Fin d → ℂ))).congr_of_eventuallyEq
          (((hvanish x hxs).filter_mono nhdsWithin_le_nhds).mono fun y hy => ?_) ?_
        · show χ y • u y = 0
          rw [show χ y = 0 from hy, zero_smul]
        · show χ x • u x = 0
          rw [show χ x = 0 from (hvanish x hxs).eq_of_nhds, zero_smul]
    · filter_upwards [coeFn_mainRestrict hC ζ, he'] with x hx hx'
      refine (congrArg Prod.fst hx).trans ?_
      rw [← hx']
      simp [mainRestrictField, χ]
    · have hedge : ∀ x : ℝ × ℝ, x ∈ strip → x.1 = 0 ∨ x.1 = 1 →
          χ x • u x ∈ CR.realSubspace d := fun x hx hx' => by
        by_cases hxs : ∀ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0
        · exact (CR.realSubspace d).smul_mem _ (hreal x ⟨hx, hxs⟩ hx')
        · rw [show χ x = 0 from (hvanish x hxs).eq_of_nhds, zero_smul]
          exact zero_mem _
      exact ⟨hedge (0, t) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩ (Or.inl rfl),
        hedge (1, t) ⟨⟨zero_le_one, le_rfl⟩, trivial⟩ (Or.inr rfl)⟩
  · have h := hcorner c (1, 0)
    simp [P₀, P₁, P₂] at h
    exact h
  · have h := hcorner c (0, 1)
    simp [P₀, P₁, P₂] at h
    exact h
  -- the values at a puncture
  set ψ : ℝ × ℝ → ℝ := endCut inner
  have hψ : ContDiff ℝ ∞ ψ := contDiff_endCut (P := inner) (contDiff_profile _ _)
  set τ := holoMap (cornerInv (c : ℝ))
  have hre : ∀ {y : ℝ × ℝ}, y ∈ strip → (Complex.equivRealProdCLM.symm y).re ∈ Icc (0 : ℝ) 1 :=
    fun {y} hy => by simpa [Complex.equivRealProdCLM_symm_apply, strip] using hy.1
  have hzero : ∀ {y : ℝ × ℝ}, ¬Real.exp (2 * π * y.2) < 1 / 12 → ψ =ᶠ[𝓝 y] fun _ => 0 :=
    fun {y} hy => endCut_eventually_eq_zero (a := 1 / 32) (b := 1 / 16) (by norm_num)
      (lt_of_lt_of_le (by norm_num) (not_lt.1 hy))
  refine ⟨fun y => ψ y • u (τ y), fun y hy => ?_, ?_, fun t => ?_⟩
  · by_cases ht : Real.exp (2 * π * y.2) < 1 / 12
    · have hnhds : {z : ℝ × ℝ | Real.exp (2 * π * z.2) < 1 / 12} ∈ 𝓝 y :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds ht
      have hcomp : ContinuousOn (fun z => u (τ z))
          (strip ∩ {z | Real.exp (2 * π * z.2) < 1 / 12}) :=
        hu.comp (Complex.equivRealProdCLM.continuous.comp_continuousOn
          (continuousOn_cornerInv.comp Complex.equivRealProdCLM.symm.continuous.continuousOn
            fun z hz => ⟨hre hz.1, (holoMap_cornerInv_mem hC c.2 hz.1 hz.2).1⟩))
          fun z hz => (holoMap_cornerInv_mem hC c.2 hz.1 hz.2).2
      exact hψ.continuous.continuousWithinAt.smul ((hcomp y ⟨hy, ht⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hnhds)))
    · refine (continuousWithinAt_const (b := (0 : Fin d → ℂ))).congr_of_eventuallyEq
        (((hzero ht).filter_mono nhdsWithin_le_nhds).mono fun z hz => ?_) ?_
      · show ψ z • u (τ z) = 0
        rw [show ψ z = 0 from hz, zero_smul]
      · show ψ y • u (τ y) = 0
        rw [show ψ y = 0 from (hzero ht).eq_of_nhds, zero_smul]
  · have hpull := (exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC c).choose_spec.congr_ae
      (η' := fun x => (u x, (ζ x).2)) (he.mono fun x hx => Prod.ext hx rfl)
    filter_upwards [coeFn_cornerRestrict hC c ζ, hpull, ae_restrict_mem_interior] with y hy h₃ hs
    refine (congrArg Prod.fst hy).trans ?_
    by_cases hA : y ∈ endRegion
    · simp only [substitutionFun, indicator_of_mem hA] at h₃
      rw [h₃]
      simp [cornerRestrictField, ψ, τ]
    · rw [cornerRestrictField_eq_zero fun h => hA ⟨hs, h⟩,
        show ψ y = 0 from (hzero fun h => hA ⟨hs, h⟩).eq_of_nhds]
      simp
  · have hedge : ∀ y : ℝ × ℝ, y ∈ strip → y.1 = 0 ∨ y.1 = 1 →
        ψ y • u (τ y) ∈ CR.realSubspace d := fun y hy hy' => by
      by_cases ht : Real.exp (2 * π * y.2) < 1 / 12
      · refine (CR.realSubspace d).smul_mem _ (hreal _ (holoMap_cornerInv_mem hC c.2 hy ht).2 ?_)
        simpa [τ, holoMap, Complex.equivRealProdCLM_apply] using
          (re_cornerInv (c := (c : ℝ)) (hre hy)).2
            (by simpa [Complex.equivRealProdCLM_symm_apply] using hy')
      · rw [show ψ y = 0 from (hzero ht).eq_of_nhds, zero_smul]
        exact zero_mem _
    exact ⟨hedge (0, t) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩ (Or.inl rfl),
      hedge (1, t) ⟨⟨zero_le_one, le_rfl⟩, trivial⟩ (Or.inr rfl)⟩

end FloerTheory.RectangleSigns
