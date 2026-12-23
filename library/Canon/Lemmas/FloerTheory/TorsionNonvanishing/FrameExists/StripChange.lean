/-
Diffeomorphisms of a surface given by changes of the coordinates of a band.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandShift
import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Changes supported in a band

A diffeomorphism of the plane which commutes with the period of a band and moves no point outside
a smaller strip gives a diffeomorphism of the surface.  Two kinds are used: slides along the core,
which keep the height, and pushes across it, which keep the angle.  Both are isotopic to the
identity.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_stripDiffeomorph`: the diffeomorphism of the surface.
* `FloerTheory.TorsionNonvanishing.exists_slideIsotopy`: a slide along the core.
* `FloerTheory.TorsionNonvanishing.exists_pushIsotopy`: a push across the core.
* `FloerTheory.TorsionNonvanishing.exists_isotopy_parallel`: the parallels of the core.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis.Isotopy (IsBand)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {G : ℝ × ℝ → S} {δ : ℝ}

open scoped Classical in
/-- **A change of band coordinates as a diffeomorphism of the surface.** -/
theorem exists_stripDiffeomorph (hG : IsBand G) (hδ : δ < 1) {A : ℝ × ℝ → ℝ × ℝ}
    (hA : ContDiff ℝ ∞ A) (hAp : ∀ s t, A (s + 2 * π, t) = A (s, t) + (2 * π, 0))
    (hAb : Bijective A) (hAd : ∀ p, Bijective (fderiv ℝ A p))
    (hid : ∀ p : ℝ × ℝ, δ ≤ |p.2| → A p = p) :
    ∃ f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, (∀ p : ℝ × ℝ, |p.2| < 1 → f (G p) = G (A p)) ∧
      ∀ x, (∀ p, A p ≠ p → G p ≠ x) → f x = x := by
  have hper : ∀ (k : ℤ) p, A (p + ((k : ℝ) * (2 * π), 0)) = A p + ((k : ℝ) * (2 * π), 0) :=
    fun k p => by
      have h : Periodic (fun s => A (s, p.2) - (s, 0)) (2 * π) := fun s => by
        show A (s + 2 * π, p.2) - (s + 2 * π, (0 : ℝ)) = A (s, p.2) - (s, 0)
        rw [hAp]
        ext <;> simp
      have h' : A (p.1 + k * (2 * π), p.2) - (p.1 + k * (2 * π), (0 : ℝ)) = A p - (p.1, 0) :=
        h.int_mul k p.1
      rw [show p + ((k : ℝ) * (2 * π), (0 : ℝ)) = (p.1 + k * (2 * π), p.2) by ext <;> simp,
        eq_add_of_sub_eq h']
      ext <;> simp; ring
  have hstrip : ∀ p : ℝ × ℝ, |p.2| < 1 ↔ |(A p).2| < 1 := fun p => by
    refine ⟨fun hp => not_le.1 fun h => ?_, fun hp => not_le.1 fun h => ?_⟩
    · rw [hAb.1 (hid (A p) (hδ.le.trans h))] at h
      exact absurd hp h.not_gt
    · rw [hid p (hδ.le.trans h)] at hp
      exact absurd hp h.not_gt
  set f : S → S := fun x =>
    if h : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G p = x then G (A h.choose) else x with hf
  have hfG : ∀ p : ℝ × ℝ, |p.2| < 1 → f (G p) = G (A p) := fun p hp => by
    have h : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G q = G p := ⟨p, hp, rfl⟩
    simp only [hf, dif_pos h]
    obtain ⟨h2, k, hk⟩ := hG.injective _ p h.choose_spec.1 hp h.choose_spec.2
    rw [show h.choose = p + ((k : ℝ) * (2 * π), 0) from Prod.ext (by simp; linarith) (by simp [h2]),
      hper]
    simpa [Prod.add_def] using hG.periodic_int k (A p).1 (A p).2
  have hout : ∀ x, (∀ p, A p ≠ p → G p ≠ x) → f x = x := fun x hx => by
    by_cases h : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G p = x
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hfG p hp, not_not.1 fun hne => hx p hne rfl]
    · exact dif_neg h
  have houtside : ∀ x, x ∉ G '' (univ ×ˢ Icc (-δ) δ) → f x = x := fun x hx =>
    hout x fun p hp h => hx ⟨p, ⟨mem_univ _, abs_le.1 (not_lt.1 fun hlt => hp (hid p hlt.le))⟩, h⟩
  -- smooth, with bijective differential
  have hlocal : ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f x ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) := fun x => by
    by_cases hx : x ∈ G '' (univ ×ˢ Icc (-δ) δ)
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
      have hp1 : |p.2| < 1 := (abs_le.2 hp).trans_lt hδ
      have hd := hG.isLocalDiffeomorphAt p hp1
      have hval : hd.localInverse (G p) = p := hd.localInverse_eqOn_left hd.localInverse_mem_target
      have hin : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (G ∘ A ∘ hd.localInverse) (G p) := by
        refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S ?_
          (hG.isLocalDiffeomorphAt (A (hd.localInverse (G p)))
            (by rw [hval]; exact (hstrip p).1 hp1))
        refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) hd.localInverse_isLocalDiffeomorphAt ?_
        exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hA.contMDiff y)
          (by rw [mfderiv_eq_fderiv]; exact hAd _)
      have hev : f =ᶠ[𝓝 (G p)] G ∘ A ∘ hd.localInverse := by
        have hsrc := hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source
        have hstr : ∀ᶠ y in 𝓝 (G p), |(hd.localInverse y).2| < 1 :=
          ((hd.localInverse_contMDiffOn.continuousOn.continuousAt hsrc).snd.abs).eventually_lt
            continuousAt_const (by simp only [hval]; exact hp1)
        filter_upwards [hsrc, hstr] with y hy hy'
        simp only [comp_apply]
        rw [← hfG _ hy']
        exact congrArg f (hd.localInverse_right_inv hy).symm
      refine ⟨hin.contMDiffAt.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq]
      exact hin.bijective_mfderiv (by simp)
    · have hev : f =ᶠ[𝓝 x] id := by
        filter_upwards [hG.isClosed_image_middle.isOpen_compl.mem_nhds hx] with y hy
        exact houtside y hy
      refine ⟨contMDiffAt_id.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq, mfderiv_id]
      exact bijective_id
  -- bijective
  have hbij : Bijective f := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · by_cases hx : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G p = x <;>
        by_cases hy : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G p = y
      · obtain ⟨p, hp, rfl⟩ := hx
        obtain ⟨q, hq, rfl⟩ := hy
        rw [hfG p hp, hfG q hq] at h
        obtain ⟨h2, k, hk⟩ := hG.injective _ _ ((hstrip p).1 hp) ((hstrip q).1 hq) h
        have : A p = A (q + ((k : ℝ) * (2 * π), 0)) := by
          rw [hper]
          exact Prod.ext (by simp; linarith) (by simp [h2])
        rw [hAb.1 this]
        simpa [Prod.add_def] using hG.periodic_int k q.1 q.2
      · obtain ⟨p, hp, rfl⟩ := hx
        rw [hfG p hp, show f y = y from dif_neg hy] at h
        exact absurd ⟨A p, (hstrip p).1 hp, h⟩ hy
      · obtain ⟨q, hq, rfl⟩ := hy
        rw [hfG q hq, show f x = x from dif_neg hx] at h
        exact absurd ⟨A q, (hstrip q).1 hq, h.symm⟩ hx
      · rwa [show f x = x from dif_neg hx, show f y = y from dif_neg hy] at h
    · by_cases hy : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G p = y
      · obtain ⟨q, hq, rfl⟩ := hy
        obtain ⟨p, rfl⟩ := hAb.2 q
        exact ⟨G p, hfG p ((hstrip p).2 hq)⟩
      · exact ⟨y, dif_neg hy⟩
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp)
    (fun x => (hlocal x).1) hbij fun x => (hlocal x).2
  exact ⟨φ, fun p hp => hφ.symm ▸ hfG p hp, fun x hx => hφ.symm ▸ hout x hx⟩

/-- Smooth families of changes of band coordinates that start at the identity are isotopies. -/
theorem isSmoothlyIsotopicRefl_of_strip (hG : IsBand G) (hδ : δ < 1) {A : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hA : ContDiff ℝ ∞ A) (h0 : ∀ p, A (0, p) = p) {f : ℝ → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
    (hf : ∀ u (p : ℝ × ℝ), |p.2| < 1 → f u (G p) = G (A (u, p)))
    (hid : ∀ u x, x ∉ G '' (univ ×ˢ Icc (-δ) δ) → f u x = x) :
    Manifold.IsSmoothlyIsotopicRefl (f 1) := by
  refine .of_family (Ψ := f) (fun ⟨u, x⟩ => ?_) (fun x => ?_) fun _ => rfl
  · by_cases hx : x ∈ G '' (univ ×ˢ Icc (-δ) δ)
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
      have hp1 : |p.2| < 1 := (abs_le.2 hp).trans_lt hδ
      have hd := hG.isLocalDiffeomorphAt p hp1
      have hval : hd.localInverse (G p) = p := hd.localInverse_eqOn_left hd.localInverse_mem_target
      have hsrc := hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source
      have hinv : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (fun q : ℝ × S => (q.1, hd.localInverse q.2)) (u, G p) :=
        contMDiffAt_fst.prodMk_space
          ((hd.localInverse_contMDiffOn.contMDiffAt hsrc).comp (u, G p) contMDiffAt_snd)
      refine ((hG.contMDiff.comp hA.contMDiff).contMDiffAt.comp (u, G p)
        hinv).congr_of_eventuallyEq ?_
      have hstr : ∀ᶠ y in 𝓝 (G p), |(hd.localInverse y).2| < 1 :=
        ((hd.localInverse_contMDiffOn.continuousOn.continuousAt hsrc).snd.abs).eventually_lt
          continuousAt_const (by simp only [hval]; exact hp1)
      filter_upwards [(continuous_snd.tendsto (u, G p)).eventually
        (Filter.Eventually.and hsrc hstr)] with q ⟨hq, hq'⟩
      rw [comp_apply, comp_apply, ← hf q.1 _ hq']
      exact congrArg (f q.1) (hd.localInverse_right_inv hq).symm
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hG.isClosed_image_middle.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (u, x).2 ∈ (G '' (univ ×ˢ Icc (-δ) δ))ᶜ from hx)] with q hq
      exact hid q.1 q.2 hq
  · by_cases hx : x ∈ G '' (univ ×ˢ Icc (-δ) δ)
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
      rw [hf 0 p ((abs_le.2 hp).trans_lt hδ), h0]
    · exact hid 0 x hx

/-- **A slide along the core.**  A function of the height between none and one times a periodic
displacement of the angle moves the angle and keeps the height. -/
theorem exists_slideDiffeomorph (hG : IsBand G) (hδ : δ < 1) {χ g : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ t, δ ≤ |t| → χ t = 0)
    (hg : ContDiff ℝ ∞ g) (hgp : Periodic g (2 * π)) (hg' : ∀ s, -1 < deriv g s) :
    ∃ f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ p : ℝ × ℝ, |p.2| < 1 → f (G p) = G (p.1 + χ p.2 * g p.1, p.2)) ∧
      ∀ x, (∀ p : ℝ × ℝ, |p.2| < δ → G p ≠ x) → f x = x := by
  set φ : ℝ → ℝ → ℝ := fun t s => s + χ t * g s with hφ
  have hd : ∀ t s, HasDerivAt (φ t) (1 + χ t * deriv g s) s := fun t s =>
    (hasDerivAt_id s).add (((hg.differentiable (by simp)) s).hasDerivAt.const_mul (χ t))
  have hpos : ∀ t s, 0 < 1 + χ t * deriv g s := fun t s => by
    obtain ⟨h0, h1⟩ := hχ01 t
    rcases h0.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [mul_lt_mul_of_pos_left (hg' s) h]
  have hmono : ∀ t, StrictMono (φ t) := fun t =>
    strictMono_of_hasDerivAt_pos (hd t) (hpos t)
  obtain ⟨C, hC⟩ : ∃ C, ∀ t s, |χ t * g s| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π)) hg.continuous.continuousOn
    refine ⟨C, fun t s => ?_⟩
    obtain ⟨y, hy, e⟩ := hgp.exists_mem_Ico₀ Real.two_pi_pos s
    rw [e, abs_mul, abs_of_nonneg (hχ01 t).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 t).2).trans (hC y (Ico_subset_Icc_self hy))
  have hbij : Bijective fun p : ℝ × ℝ => (φ p.2 p.1, p.2) := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext ((hmono p.2).injective (h.1.trans (by rw [h.2]))) h.2
    · have hc : Continuous (φ q.2) := continuous_id.add (continuous_const.mul hg.continuous)
      have h1 := abs_le.1 (hC q.2 (q.1 - C))
      have h2 := abs_le.1 (hC q.2 (q.1 + C))
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc (a := q.1 - C) (b := q.1 + C)
        (by linarith) hc.continuousOn (show q.1 ∈ Icc (φ q.2 (q.1 - C)) (φ q.2 (q.1 + C)) from
          ⟨by simp only [hφ]; linarith, by simp only [hφ]; linarith⟩)
      exact ⟨(s, q.2), Prod.ext hs rfl⟩
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => (φ p.2 p.1, p.2) := by
    simp only [hφ]
    fun_prop
  have hAd : ∀ p, Bijective (fderiv ℝ (fun p : ℝ × ℝ => (φ p.2 p.1, p.2)) p) := fun p => by
    have h := (hA.differentiable (by simp) p).hasFDerivAt
    set L := fderiv ℝ (fun p : ℝ × ℝ => (φ p.2 p.1, p.2)) p
    have h10 : L (1, 0) = (1 + χ p.2 * deriv g p.1, 0) :=
      (h.comp_hasDerivAt_of_eq p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
        rfl).unique
        ((hd p.2 p.1).prodMk (hasDerivAt_const p.1 p.2))
    have h01 : (L (0, 1)).2 = 1 :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (φ p.2 p.1, p.2))).comp_hasDerivAt_of_eq p.2
        (h.comp_hasDerivAt_of_eq p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl)
        rfl).unique (hasDerivAt_id p.2)
    have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ hab => by
      have e : L (a, b) = a • L (1, 0) + b • L (0, 1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
      rw [e, h10] at hab
      have hb : b = 0 := by simpa [h01] using congrArg Prod.snd hab
      subst hb
      simpa [(hpos p.2 p.1).ne'] using congrArg Prod.fst hab
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩
  obtain ⟨f, hf, hfix⟩ := exists_stripDiffeomorph hG hδ hA
    (fun s t => by simp only [hφ, hgp s]; ext <;> simp; ring) hbij hAd
    (fun p hp => by simp [hφ, hχ0 _ hp])
  exact ⟨f, hf, fun x hx => hfix x fun p hp => hx p (not_le.1 fun h => hp (by simp [hφ, hχ0 _ h]))⟩

/-- Slides along the core are isotopic to the identity. -/
theorem exists_slideIsotopy (hG : IsBand G) (hδ : δ < 1) {χ g : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ t, δ ≤ |t| → χ t = 0)
    (hg : ContDiff ℝ ∞ g) (hgp : Periodic g (2 * π)) (hg' : ∀ s, -1 < deriv g s) :
    ∃ f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, Manifold.IsSmoothlyIsotopicRefl f ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → f (G p) = G (p.1 + χ p.2 * g p.1, p.2)) ∧
      ∀ x, (∀ p : ℝ × ℝ, |p.2| < δ → G p ≠ x) → f x = x := by
  choose f hf hfix using fun u => exists_slideDiffeomorph hG hδ
    (χ := fun t => Real.smoothTransition u * χ t) (contDiff_const.mul hχ)
    (fun t => ⟨mul_nonneg (Real.smoothTransition.nonneg u) (hχ01 t).1,
      mul_le_one₀ (Real.smoothTransition.le_one u) (hχ01 t).1 (hχ01 t).2⟩)
    (fun t ht => by rw [hχ0 t ht, mul_zero]) hg hgp hg'
  refine ⟨f 1, isSmoothlyIsotopicRefl_of_strip hG hδ
    (A := fun q => (q.2.1 + Real.smoothTransition q.1 * χ q.2.2 * g q.2.1, q.2.2)) ?_
    (fun p => by simp [Real.smoothTransition.zero]) hf fun u x hx => hfix u x fun p hp e =>
      hx ⟨p, ⟨mem_univ _, abs_le.1 hp.le⟩, e⟩, fun p hp => ?_, hfix 1⟩
  · have := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop
  · rw [hf 1 p hp, Real.smoothTransition.one, one_mul]

/-- **A push across the core.**  A periodic weight between none and one times the displacement of
an increasing function moves the height and keeps the angle. -/
theorem exists_pushDiffeomorph (hG : IsBand G) (hδ : δ < 1) {β τ : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ s, β s ∈ Icc (0 : ℝ) 1) (hβp : Periodic β (2 * π))
    (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ t, 0 < deriv τ t) (hτid : ∀ t, δ ≤ |t| → τ t = t) :
    ∃ f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ p : ℝ × ℝ, |p.2| < 1 → f (G p) = G (p.1, p.2 + β p.1 * (τ p.2 - p.2))) ∧
      ∀ x, (∀ p : ℝ × ℝ, β p.1 ≠ 0 → τ p.2 ≠ p.2 → G p ≠ x) → f x = x := by
  set ψ : ℝ → ℝ → ℝ := fun s t => t + β s * (τ t - t) with hψ
  have hd : ∀ s t, HasDerivAt (ψ s) (1 + β s * (deriv τ t - 1)) t := fun s t =>
    (hasDerivAt_id t).add
      ((((hτ.differentiable (by simp)) t).hasDerivAt.sub (hasDerivAt_id t)).const_mul (β s))
  have hpos : ∀ s t, 0 < 1 + β s * (deriv τ t - 1) := fun s t => by
    obtain ⟨h0, h1⟩ := hβ01 s
    rcases h0.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [mul_pos h (hτ' t)]
  have hmono : ∀ s, StrictMono (ψ s) := fun s => strictMono_of_hasDerivAt_pos (hd s) (hpos s)
  have hid : ∀ s t, δ ≤ |t| → ψ s t = t := fun s t ht => by simp [hψ, hτid t ht]
  have hbij : Bijective fun p : ℝ × ℝ => (p.1, ψ p.1 p.2) := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 ((hmono p.1).injective (h.2.trans (by rw [h.1])))
    · set M := max |q.2| |δ| with hM
      have hMδ : δ ≤ M := (le_abs_self δ).trans (le_max_right _ _)
      have hMq := abs_le.1 (le_max_left |q.2| |δ| : |q.2| ≤ M)
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
      have hc : Continuous (ψ q.1) := by simp only [hψ]; fun_prop
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := -M) (b := M) (by linarith)
        hc.continuousOn (show q.2 ∈ Icc (ψ q.1 (-M)) (ψ q.1 M) from by
          rw [hid _ _ (by rwa [abs_neg, abs_of_nonneg hM0]), hid _ _ (by rwa [abs_of_nonneg hM0])]
          exact hMq)
      exact ⟨(q.1, t), Prod.ext rfl ht⟩
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, ψ p.1 p.2) := by
    simp only [hψ]
    fun_prop
  have hAd : ∀ p, Bijective (fderiv ℝ (fun p : ℝ × ℝ => (p.1, ψ p.1 p.2)) p) := fun p => by
    have h := (hA.differentiable (by simp) p).hasFDerivAt
    set L := fderiv ℝ (fun p : ℝ × ℝ => (p.1, ψ p.1 p.2)) p
    have h01 : L (0, 1) = (0, 1 + β p.1 * (deriv τ p.2 - 1)) :=
      (h.comp_hasDerivAt_of_eq p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
        rfl).unique
        ((hasDerivAt_const p.2 p.1).prodMk (hd p.1 p.2))
    have h10 : (L (1, 0)).1 = 1 :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (p.1, ψ p.1 p.2))).comp_hasDerivAt_of_eq p.1
        (h.comp_hasDerivAt_of_eq p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl)
        rfl).unique (hasDerivAt_id p.1)
    have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ hab => by
      have e : L (a, b) = a • L (1, 0) + b • L (0, 1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
      rw [e, h01] at hab
      have ha : a = 0 := by simpa [h10] using congrArg Prod.fst hab
      subst ha
      simpa [(hpos p.1 p.2).ne'] using congrArg Prod.snd hab
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩
  obtain ⟨f, hf, hfix⟩ := exists_stripDiffeomorph hG hδ hA
    (fun s t => by simp only [hψ, hβp s]; ext <;> simp) hbij hAd
    (fun p hp => by simp [hψ, hτid _ hp])
  refine ⟨f, hf, fun x hx => hfix x fun p hp => hx p (fun h => hp ?_) fun h => hp ?_⟩ <;>
    simp [hψ, h]

/-- Pushes across the core are isotopic to the identity. -/
theorem exists_pushIsotopy (hG : IsBand G) (hδ : δ < 1) {β τ : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ s, β s ∈ Icc (0 : ℝ) 1) (hβp : Periodic β (2 * π))
    (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ t, 0 < deriv τ t) (hτid : ∀ t, δ ≤ |t| → τ t = t) :
    ∃ f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, Manifold.IsSmoothlyIsotopicRefl f ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → f (G p) = G (p.1, p.2 + β p.1 * (τ p.2 - p.2))) ∧
      ∀ x, (∀ p : ℝ × ℝ, β p.1 ≠ 0 → τ p.2 ≠ p.2 → G p ≠ x) → f x = x := by
  choose f hf hfix using fun u => exists_pushDiffeomorph hG hδ
    (β := fun s => Real.smoothTransition u * β s) (contDiff_const.mul hβ)
    (fun s => ⟨mul_nonneg (Real.smoothTransition.nonneg u) (hβ01 s).1,
      mul_le_one₀ (Real.smoothTransition.le_one u) (hβ01 s).1 (hβ01 s).2⟩)
    (fun s => congrArg _ (hβp s)) hτ hτ' hτid
  refine ⟨f 1, isSmoothlyIsotopicRefl_of_strip hG hδ
    (A := fun q => (q.2.1, q.2.2 + Real.smoothTransition q.1 * β q.2.1 * (τ q.2.2 - q.2.2))) ?_
    (fun p => by simp [Real.smoothTransition.zero]) hf fun u x hx => hfix u x fun p _ hp e =>
      hx ⟨p, ⟨mem_univ _, abs_le.1 (not_lt.1 fun h => hp (hτid p.2 h.le))⟩, e⟩, fun p hp => ?_,
    fun x hx => hfix 1 x fun p hp => hx p fun h => hp (by rw [h, mul_zero])⟩
  · have := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop
  · rw [hf 1 p hp, Real.smoothTransition.one, one_mul]

/-- **Parallels of the core** of a band are isotopic to it. -/
theorem exists_isotopy_parallel (hG : IsBand G) {t : ℝ} (ht : |t| < 1) :
    ∃ f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, Manifold.IsSmoothlyIsotopicRefl f ∧
      ∀ s, f (G (s, 0)) = G (s, t) := by
  have hid : ∀ s : ℝ, 0 < deriv (id : ℝ → ℝ) s := fun s => by simp
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  have hta := le_abs_self t
  have hta' := neg_abs_le t
  obtain ⟨f, hf, hf', hfl, hfr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (contDiff_id (𝕜 := ℝ)) (g := fun s => s + t) (by fun_prop) hid (fun s => by simp)
    (a := -((1 + |t|) / 2)) (b := 0) (by linarith [abs_nonneg t]) (by simp only [id]; linarith)
  obtain ⟨τ, hτ, hτ', hτl, hτr⟩ := RibbonGraphB.exists_smooth_increasing_glue hf
    (contDiff_id (𝕜 := ℝ)) hf' hid (a := 0) (b := (1 + |t|) / 2) (by linarith [abs_nonneg t])
    (by rw [hfr 0 le_rfl, id]; linarith)
  obtain ⟨φ, hφ, h, -⟩ := exists_pushIsotopy hG (δ := (1 + |t|) / 2) (by linarith)
    (β := fun _ => 1) contDiff_const (fun _ => by simp) (fun _ => rfl) hτ hτ' fun s hs => by
      rcases le_abs.1 hs with h | h
      · exact hτr s h
      · rw [hτl s (by linarith [abs_nonneg t]), hfl s (by linarith), id]
  refine ⟨φ, hφ, fun s => ?_⟩
  rw [h (s, 0) (by simp), hτl 0 le_rfl, hfr 0 le_rfl]
  simp

end FloerTheory.TorsionNonvanishing

end
