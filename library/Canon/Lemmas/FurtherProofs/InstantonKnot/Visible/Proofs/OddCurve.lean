/-
A closed curve in a level of a collar on which a crossing map is odd.
-/
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LocalCurves
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Degree
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Odd curves in the levels of a collar

A crossing map `g` of a surface has one closed curve over `-1`, on which a second map `b` has degree
one.  A regular level of `b` that crosses this curve transversely does so an odd number of times,
hence `g` has odd degree on this level, which is a union of circles in each level of a collar.

## Main results

* `FurtherProofs.InstantonKnot.odd_ncard_crossings`: crossings of a closed curve with a level.
* `FurtherProofs.InstantonKnot.exists_level`: a regular level that crosses a curve transversely.
* `FurtherProofs.InstantonKnot.exists_odd_curve`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- A simple closed curve on which one map is constant crosses a level of another map as often as
the degree of the latter, modulo two, if the two maps are coordinates next to the crossings. -/
theorem odd_ncard_crossings {S : Type*} [TopologicalSpace S] {f h : S → ℂ} {c : ℝ → S} {ζ η : ℂ}
    (hc : Continuous c) (hp : Periodic c 1) (hi : InjOn c (Ico 0 1)) (hf : ∀ t, f (c t) = ζ)
    (hη : ‖η‖ = 1)
    (hloc : ∀ p, f p = ζ → h p = η → ∃ V ∈ 𝓝 p, InjOn (fun s => (f s, h s)) V) {m : ℤ}
    (hm : HasDegree h c m) :
    (range c ∩ {p | h p = η}).Finite ∧ (Odd (range c ∩ {p | h p = η}).ncard ↔ Odd m) := by
  obtain ⟨θ, hθ, hθ1, hh⟩ := hm
  obtain ⟨a, ha⟩ : ∃ a : ℝ, η = exp (2 * Real.pi * a * I) := by
    have h1 := norm_mul_exp_arg_mul_I η
    rw [hη, ofReal_one, one_mul] at h1
    refine ⟨arg η / (2 * Real.pi), h1.symm.trans (congrArg exp ?_)⟩
    push_cast
    field_simp
  have hcross : ∀ t, h (c t) = η ↔ ∃ m : ℤ, θ t = a + m := fun t => by
    rw [hh, ha]
    exact CircleLattice.turn_eq_turn_iff.trans (exists_congr fun m => sub_eq_iff_eq_add')
  have hfr : ∀ t, c (Int.fract t) = c t := fun t => by
    have := hp.sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at this
  have hci : ∀ s t, c s = c t → ∃ k : ℤ, s - t = k := fun s t h => by
    rw [← hfr s, ← hfr t] at h
    exact Int.fract_eq_fract.1 (hi ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ h)
  have hset : range c ∩ {p | h p = η} = c '' {t ∈ Ico (0 : ℝ) 1 | ∃ m : ℤ, θ t = a + m} := by
    ext p
    constructor
    · rintro ⟨⟨t, rfl⟩, ht⟩
      exact ⟨Int.fract t, ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
        (hcross _).1 ((congrArg h (hfr t)).trans ht)⟩, hfr t⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mem_range_self t, (hcross t).2 ht.2⟩
  rw [hset, (hi.mono fun t ht => ht.1).ncard_image]
  refine (odd_ncard_iff hθ hθ1 fun t k ht => ?_).imp_left fun h => h.image c
  obtain ⟨V, hV, hVi⟩ := hloc (c t) (hf t) ((hcross t).2 ⟨k, ht⟩)
  obtain ⟨ε, hε, hεV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hc.continuousAt hV)
  have hδ : 0 < min ε (1 / 3) := lt_min hε (by norm_num)
  refine ⟨Icc (t - min ε (1 / 3)) (t + min ε (1 / 3)), Icc_mem_nhds (by linarith) (by linarith),
    hθ.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith) fun u hu v hv huv => ?_⟩
  have hmem : ∀ u ∈ Icc (t - min ε (1 / 3)) (t + min ε (1 / 3)), c u ∈ V := fun u hu =>
    hεV (Real.closedBall_eq_Icc ▸ ⟨by linarith [hu.1, min_le_left ε (1 / 3)],
      by linarith [hu.2, min_le_left ε (1 / 3)]⟩)
  obtain ⟨j, hj⟩ := hci u v (hVi (hmem u hu) (hmem v hv) (by simp only [hf, hh, huv]))
  have h1 := min_le_right ε (1 / 3)
  have h2 : |(j : ℝ)| < 1 := by
    rw [← hj, abs_lt]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have h3 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [h3, Int.cast_zero] at hj
  linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

section Collar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E : N → ℂ}
  {J : S × ℝ → N} {ρ : ℝ}

/-- A regular level of a function on the surface of a collar is a curve in each level of the collar.
-/
theorem isLocalCurve_image (hJ : IsCollar E J ρ) {k : S → ℝ} {β : Set S}
    (hk : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ k) (hβ : ∀ s ∈ β, ∀ᶠ x in 𝓝 s, x ∈ β ↔ k x = 0)
    (hk' : ∀ s ∈ β, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) k s ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-ρ) ρ) :
    IsLocalCurve ((fun s => J (s, t₀)) '' β) := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨Ψ, hΨ, hJΨ⟩ := hJ.isLocalDiffeomorphAt s t₀ ht₀
  have hx : Ψ.symm (J (s, t₀)) = (s, t₀) := (congrArg Ψ.symm (hJΨ hΨ)).trans (Ψ.left_inv hΨ)
  have hxt : J (s, t₀) ∈ Ψ.target := hJΨ hΨ ▸ Ψ.map_source hΨ
  have hs' : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ.symm (J (s, t₀)) :=
    Ψ.symm.contMDiffOn.contMDiffAt (Ψ.open_target.mem_nhds hxt)
  let h : S × ℝ → ℝ × ℝ := fun p => (k p.1, p.2 - t₀)
  have hh : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ h :=
    (hk.comp contMDiff_fst).prodMk_space (contMDiff_snd.sub contMDiff_const)
  refine ⟨fun y => h (Ψ.symm y), (hh _).comp _ hs', ?_, ?_⟩
  · have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => h (Ψ.symm y)) (J (s, t₀)) :=
      ((hh _).comp _ hs').mdifferentiableAt (by simp)
    have h2 := (h1.hasMFDerivAt.comp (s, t₀)
      (hJ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq (f₁ := h) (by
        filter_upwards [Ψ.open_source.mem_nhds hΨ] with p hp
        exact congrArg h ((Ψ.left_inv hp).symm.trans (congrArg Ψ.symm (hJΨ hp).symm)))
    let dk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) k s
    have h3 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : S × ℝ => k p.1) (s, t₀)
        (dk.comp (.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) :=
      (hk.mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, t₀) (hasMFDerivAt_fst (s, t₀))
    have h4 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : S × ℝ => p.2 - t₀) (s, t₀)
        (.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :=
      ((hasFDerivAt_id t₀).sub_const t₀).hasMFDerivAt.comp (s, t₀) (hasMFDerivAt_snd (s, t₀))
    have h5 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) h (s, t₀)
        ((dk.comp (.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).prod
          (.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) :=
      ⟨h3.1.prodMk h4.1, h3.2.prodMk h4.2⟩
    obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero (show dk ≠ 0 from hk' s hs)
    rintro ⟨α, β⟩
    have h6 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h5) ((α / dk v) • v, β)
    refine ⟨_, h6.trans (Prod.ext ?_ rfl)⟩
    exact (map_smul dk _ v).trans (div_mul_cancel₀ _ hv)
  · have h1 : ∀ᶠ p in 𝓝 (s, t₀), (p.1 ∈ β ↔ k p.1 = 0) ∧ p.2 ∈ Ioo (-ρ) ρ :=
      (continuousAt_fst.eventually (hβ s hs)).and
        ((continuousAt_snd (p := (s, t₀))).eventually_mem (isOpen_Ioo.mem_nhds ht₀))
    rw [← hx] at h1
    filter_upwards [hs'.continuousAt.eventually h1, Ψ.open_target.mem_nhds hxt] with y hy hyt
    have h3 : J (Ψ.symm y) = y := (hJΨ (Ψ.map_target hyt)).trans (Ψ.right_inv hyt)
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h4 := hJ.injOn (show (u, t₀) ∈ univ ×ˢ Ioo (-ρ) ρ from ⟨mem_univ _, ht₀⟩)
        ⟨mem_univ _, hy.2⟩ h3.symm
      rw [← h4] at hy ⊢
      exact Prod.ext (hy.1.1 hu) (sub_self _)
    · intro h4
      obtain ⟨h5, h6⟩ := Prod.mk.inj h4
      refine ⟨(Ψ.symm y).1, hy.1.2 h5, Eq.trans ?_ h3⟩
      simp only [← sub_eq_zero.1 h6]

end Collar

variable [IsManifold (𝓡 2) ∞ S] [CompactSpace S] {g b : S → ℂ} {F : Set S}

/-- **A level that crosses a curve transversely.** -/
theorem exists_level (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ s, ‖g s‖ = 1)
    (hg' : ∀ s, g s ≠ 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g s ≠ 0) (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b)
    (hF : F.Finite) :
    ∃ a ∈ Ioo (-1 : ℝ) 1, (∀ s ∈ F, (b s).im ≠ a) ∧
      (∀ s, (b s).im = a → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun s => (b s).im) s ≠ 0) ∧
      ∀ s, g s = -1 → (b s).im = a → ∃ V ∈ 𝓝 s, InjOn (fun s => (g s, b s)) V := by
  let f : S → ℝ := fun s => (g s).re - (g s).im + 1
  have hbi : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun s => (b s).im := imCLM.contDiff.contMDiff.comp hb
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f :=
    ((reCLM.contDiff.sub imCLM.contDiff).add contDiff_const).contMDiff.comp hg
  let df : ∀ _ : S, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun s => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f s
  have hf' : ∀ s, f s = 0 → ∃ v, df s v ≠ 0 := fun s hs => by
    have hgd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g s := hg.mdifferentiableAt (by simp)
    let dg : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g s
    have hdf : ∀ v, df s v = (dg v).re - (dg v).im := fun v => by
      have h1 := ((((reCLM - imCLM).hasFDerivAt (x := g s)).add_const 1).hasMFDerivAt.comp s
        hgd.hasMFDerivAt).mfderiv
      exact DFunLike.congr_fun h1 v
    have h1 : (g s).re * (g s).re + (g s).im * (g s).im = 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq, hg1, one_pow]
    have hs' : (g s).re - (g s).im + 1 = 0 := hs
    obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero (show dg ≠ 0 from hg' s fun h => by
      rw [h] at hs'
      norm_num at hs')
    refine ⟨v, fun h => hv ?_⟩
    have h2 : (conj (g s) * dg v).re = 0 := re_conj_mul_eq_zero hg1 hgd.hasMFDerivAt v
    have h3 : (g s).re * (dg v).re + (g s).im * (dg v).im = 0 := by simpa using h2
    rw [hdf] at h
    have h4 : ((g s).re + (g s).im) * (dg v).im = 0 := by linear_combination h3 - (g s).re * h
    have h5 : (g s).re + (g s).im ≠ 0 := fun h => by nlinarith
    have h6 := (mul_eq_zero.1 h4).resolve_left h5
    exact Complex.ext (by rw [zero_re]; linarith) h6
  have hZ : Manifold.IsRegularZeroSet (𝓡 2) 1 fun _ : Fin 1 => f :=
    { contMDiff := fun _ => hf
      isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint
      finrank_eq := by simp
      surjective := fun s hs w => by
        obtain ⟨v, hv⟩ := hf' s (hs 0)
        refine ⟨(w 0 / df s v) • v, fun l => ?_⟩
        rw [Subsingleton.elim l 0]
        exact (map_smul (df s) _ v).trans (div_mul_cancel₀ _ hv) }
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  have : CompactSpace (Manifold.zeroSet fun _ : Fin 1 => f) :=
    isCompact_iff_compactSpace.1 hZ.isClosed.isCompact
  have hι := hZ.contMDiff_val
  have h1 := Manifold.volume_image_setOf_mfderiv_eq_zero
    (fun _ => BoundarylessManifold.isInteriorPoint) hbi
  have h2 := Manifold.volume_image_setOf_mfderiv_eq_zero
    (fun _ => BoundarylessManifold.isInteriorPoint) (hbi.comp hι)
  have h3 := MeasureTheory.measure_union_null (MeasureTheory.measure_union_null h1 h2)
    ((hF.image fun s => (b s).im).measure_zero MeasureTheory.volume)
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ Ioo (-1 : ℝ) 1, a ∉ _ := by
    by_contra! h
    have h4 := MeasureTheory.measure_mono_null h h3
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h4
    norm_num at h4
  refine ⟨a, ha, fun s hs h => ha' (.inr ⟨s, hs, h⟩), fun s hs h => ha' (.inl (.inl ⟨s, h, hs⟩)),
    fun s hgs hbs => ?_⟩
  let z : Manifold.zeroSet fun _ : Fin 1 => f := ⟨s, fun _ => by
    show (g s).re - (g s).im + 1 = 0
    rw [hgs]
    norm_num⟩
  let dk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun s => (b s).im) s
  let dι : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 1) (𝓡 2) Subtype.val z
  have hd : HasMFDerivAt (𝓡 1) (𝓡 2) Subtype.val z dι :=
    (hι.mdifferentiableAt (by simp)).hasMFDerivAt
  have hfd : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) f s (df s) := (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have hkd : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun s => (b s).im) s dk :=
    (hbi.mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero (show dk.comp dι ≠ 0 from fun h =>
    ha' (.inl (.inr ⟨z, (hkd.comp z hd).mfderiv.trans h, hbs⟩)))
  replace hu : dk (dι u) ≠ 0 := hu
  have hfu : df s (dι u) = 0 := by
    have h4 := (hfd.comp z hd).mfderiv
    rw [show f ∘ Subtype.val = fun _ : Manifold.zeroSet fun _ : Fin 1 => f => (0 : ℝ) from
      funext fun z => z.2 0, mfderiv_const] at h4
    exact (DFunLike.congr_fun h4 u).symm
  obtain ⟨v, hv⟩ := hf' s (z.2 0)
  have hG : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (fun s => (f s, (b s).im)) s ((df s).prod dk) :=
    ⟨hfd.1.prodMk hkd.1, hfd.2.prodMk hkd.2⟩
  have hsurj : Surjective ((df s).prod dk) := fun ⟨α, β⟩ => by
    refine ⟨(α / df s v) • v + ((β - α / df s v * dk v) / dk (dι u)) • dι u, Prod.ext ?_ ?_⟩
    · show df s _ = α
      rw [map_add, map_smul, map_smul, hfu, smul_zero, add_zero, smul_eq_mul, div_mul_cancel₀ _ hv]
    · show dk _ = β
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hu,
        add_sub_cancel]
  have hbij : Bijective ((df s).prod dk) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ((df s).prod dk).toLinearMap)
      (by simp)).2 hsurj, hsurj⟩
  obtain ⟨Φ, hΦ, hΦe⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y =>
      (hf.prodMk_space hbi) y) (hG.mfderiv ▸ hbij)
  refine ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun x hx y hy hxy => Φ.injOn hx hy ?_⟩
  obtain ⟨h4, h5⟩ := Prod.mk.inj hxy
  exact (hΦe hx).symm.trans (Eq.trans (by simp only [f, h4, h5]) (hΦe hy))

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {E : N → ℂ} {J : S × ℝ → N} {ρ : ℝ}

/-- **An odd curve in a level of a collar.**  In each level of a collar there is a union of circles,
off finitely many given points, on which a crossing map of the surface has odd degree. -/
theorem exists_odd_curve (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi) 
    (hg : IsCrossing g b) (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1)
    (hF : F.Finite) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-ρ) ρ) :
    ∃ (n : ℕ) (c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) (β : Set S) (m : Fin n → ℤ), Disjoint β F ∧
      IsCircles ((fun s => J (s, t₀)) '' β) c ∧ Odd (∑ k, m k) ∧ ∀ k, ∃ s : ℝ → S, Continuous s ∧
        (∀ t, c k (Circle.exp (2 * Real.pi * t)) = J (s t, t₀)) ∧ HasDegree g s (m k) := by
  obtain ⟨a, ha, hFa, hreg, hloc⟩ :=
    exists_level hg.contMDiff hg.norm_eq_one hg.mfderiv_ne_zero hb hF
  have ha' : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  let ζ : ℂ := ⟨√(1 - a ^ 2), a⟩
  have hζ : ‖ζ‖ = 1 := by
    rw [Complex.norm_def, normSq_mk, Real.mul_self_sqrt ha'.le, ← pow_two, sub_add_cancel,
      Real.sqrt_one]
  let β : Set S := {s | b s = ζ}
  have hJt : Continuous fun s => J (s, t₀) :=
    hJ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hw : IsCompact ((fun s => J (s, t₀)) '' β) :=
    (isClosed_eq hb.continuous continuous_const).isCompact.image hJt
  have hlc : IsLocalCurve ((fun s => J (s, t₀)) '' β) := by
    refine isLocalCurve_image hJ (k := fun s => (b s).im - a)
      ((imCLM.contDiff.sub contDiff_const).contMDiff.comp hb) (fun s hs => ?_)
      (fun s hs h => ?_) ht₀
    · have h1 : 0 < (b s).re := by
        rw [show b s = ζ from hs]
        exact Real.sqrt_pos.2 ha'
      filter_upwards [(continuous_re.comp hb.continuous).continuousAt.eventually_const_lt h1]
        with x (hx : 0 < (b x).re)
      refine ⟨fun h => sub_eq_zero.2 (congrArg im h), fun h => Complex.ext ?_ (sub_eq_zero.1 h)⟩
      have h2 : (b x).re * (b x).re + (b x).im * (b x).im = 1 := by
        rw [← normSq_apply, normSq_eq_norm_sq, hb1, one_pow]
      rw [sub_eq_zero.1 h] at h2
      show _ = √(1 - a ^ 2)
      rw [show 1 - a ^ 2 = (b x).re ^ 2 by linarith, Real.sqrt_sq hx.le]
    · refine hreg s (congrArg im (show b s = ζ from hs)) (Eq.trans ?_ h)
      have h1 := ((hasFDerivAt_id (b s).im).sub_const a).hasMFDerivAt.comp s
        ((imCLM.contDiff.contMDiff.comp hb).mdifferentiableAt (by simp) :
          MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun s => (b s).im) s).hasMFDerivAt
      exact h1.mfderiv.symm
  obtain ⟨n, c, hc⟩ := exists_isCircles_iff.2 ⟨hw, hlc⟩
  have : Nonempty S := hg.isConnected.nonempty.to_type
  obtain ⟨r, hrJ, hr⟩ := hJ.exists_projection hρ.le
  let s : Fin n → ℝ → S := fun k t => r (c k (Circle.exp (2 * Real.pi * t)))
  have hs : ∀ k t, s k t ∈ β ∧ c k (Circle.exp (2 * Real.pi * t)) = J (s k t, t₀) := by
    intro k t
    have h1 : c k (Circle.exp (2 * Real.pi * t)) ∈ (fun s => J (s, t₀)) '' β :=
      hc.eq_iUnion ▸ mem_iUnion.2 ⟨k, mem_range_self _⟩
    obtain ⟨p, hp, e⟩ := h1
    have h2 : s k t = p := (congrArg r e.symm).trans (hrJ p t₀ ht₀)
    exact ⟨h2 ▸ hp, h2 ▸ e.symm⟩
  have hcont : ∀ k, Continuous (s k) := fun k => continuous_iff_continuousAt.2 fun t => by
    refine (hr _ ?_).2.continuousAt.comp (x := t) (f := fun t => c k (Circle.exp (2 * Real.pi * t)))
      ((c k).contMDiff.continuous.comp
        (Circle.exp.continuous.comp (continuous_const.mul continuous_id))).continuousAt
    rw [(hs k t).2, hJ.arg_apply hρ.le _ ht₀]
    exact abs_lt.2 ht₀
  have hper : ∀ k, Periodic (s k) 1 := fun k t => by
    simp only [s, mul_add, mul_one, Circle.exp_add_two_pi]
  have hinj : ∀ k, InjOn (s k) (Ico 0 1) := fun k t ht u hu h => by
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 ((hc.isEmbedding k).injective
      ((hs k t).2.trans (h ▸ (hs k u).2.symm)))
    have h1 : t - u = j := by
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      linarith
    have h2 : |(j : ℝ)| < 1 := by
      rw [← h1, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h2 : |j| < 1), Int.cast_zero] at h1
    linarith
  choose m hm using fun k => exists_hasDegree (f := g) (hg.contMDiff.continuous.comp (hcont k))
    (fun t => hg.norm_eq_one _) (hper k)
  have hodd := fun k => odd_ncard_crossings (hcont k) (hper k) (hinj k) (fun t => (hs k t).1)
    (η := -1) (by simp) (fun p hp hp' => by
      obtain ⟨V, hV, hVi⟩ := hloc p hp' (by rw [hp])
      exact ⟨V, hV, fun x hx y hy hxy => hVi hx hy (Prod.swap_injective hxy)⟩) (hm k)
  obtain ⟨γ, hγ, hγi, hγr, hγd⟩ := hg.exists_curve
  have hodd' := odd_ncard_crossings hγ.continuous hγ.periodic hγi hγ.mem hζ
    (fun p hp hp' => hloc p hp (by rw [hp'])) hγd
  refine ⟨n, c, β, m, disjoint_left.2 fun s hs hsF => hFa s hsF (by rw [show b s = ζ from hs]), hc,
    ?_, fun k => ⟨s k, hcont k, fun t => (hs k t).2, hm k⟩⟩
  have hset : range γ ∩ {p | b p = ζ} = ⋃ k, range (s k) ∩ {p | g p = -1} := by
    ext p
    rw [hγr, ← iUnion_inter, inter_comm]
    refine and_congr_left fun _ => ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨k, z, hz⟩ := mem_iUnion.1 (hc.eq_iUnion.subset ⟨p, hp, rfl⟩)
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      refine mem_iUnion.2 ⟨k, t / (2 * Real.pi), ?_⟩
      simp only [s, mul_div_cancel₀ t Real.two_pi_pos.ne', hz, hrJ p t₀ ht₀]
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
      exact (hs k t).1
  have hdisj : Pairwise (Disjoint on fun k => range (s k) ∩ {p | g p = -1}) := fun k l hkl =>
    disjoint_left.2 fun p ⟨⟨t, ht⟩, _⟩ ⟨⟨u, hu⟩, _⟩ =>
      disjoint_left.1 (hc.pairwise_disjoint hkl) ⟨_, (hs k t).2⟩ ⟨_, ht ▸ hu ▸ (hs l u).2⟩
  have h1 := hodd'.2.2 odd_one
  rw [hset, ncard_iUnion_of_finite (fun k => (hodd k).1) hdisj, finsum_eq_sum_of_fintype] at h1
  have h2 : Even (∑ k, (m k - (range (s k) ∩ {p | g p = -1}).ncard)) := Finset.even_sum _ fun k _ =>
    Int.even_sub'.2 (by rw [Int.odd_coe_nat, (hodd k).2])
  rw [Finset.sum_sub_distrib, Int.even_sub'] at h2
  exact h2.2 (by exact_mod_cast h1)

end FurtherProofs.InstantonKnot
