/-
Extension of an isotopy of the germ of a manifold along a compact set.
-/
import Canon.Lemmas.Manifold.FamilyFollow
import Canon.Lemmas.Manifold.GrayStability.Flow
import Mathlib.Topology.Separation.Hausdorff

/-!
# Isotopy extension along a compact set of a closed manifold

Let `F s`, `0 ≤ s ≤ 1`, be a smooth family of maps defined near a compact set `A` of a closed
manifold, `F 0` the identity, such that `F s` is injective on `A`, has bijective differentials
there and maps `A` into an open set `O`.  Then an isotopy of the manifold that is fixed off `O`
follows `F` near `A`.

The family is run through a smooth step, so that it is defined for all times.  Its velocity is a
field near the track of `A` in the product with the line, by the inverse function theorem; cut
off near the track it is integrated to the isotopy.

## Main results

* `Manifold.eqOn_of_velocity`: a curve is determined by its velocity.
* `Manifold.exists_isotopy_extending_germ`: the extension.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Two curves with the same velocity, given by a smooth field that depends on the time, agree if
they have one point in common. -/
theorem eqOn_of_velocity {V : ℝ → M → E}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).tangent) ∞
      fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {c c' : ℝ → M}
    (hc : ∀ s ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V s (c s))))
    (hc' : ∀ s ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c' s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V s (c' s)))) (h : c t₀ = c' t₀) :
    EqOn c c' (Ioo a b) := by
  let W : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) p := fun p => ((1 : ℝ), V p.1 p.2)
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent ∞
      (fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × M))) := by
    have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).tangent) ∞
        fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    exact (contMDiff_equivTangentBundleProd_symm.comp ((h0.comp contMDiff_fst).prodMk hV) :)
  have key : ∀ {d : ℝ → M}, (∀ s ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) d s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V s (d s)))) →
      IsMIntegralCurveOn (fun s => (s, d s)) W (Ioo a b) := fun hd s hs => by
    refine (((hasMFDerivAt_id s).prodMk (hd s hs)).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)).hasMFDerivWithinAt
    exact Prod.ext (mul_one (1 : ℝ)).symm rfl
  intro s hs
  have := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀ (hW.of_le (by simp))
    (key hc) (key hc') (Prod.ext rfl h) hs
  exact congrArg Prod.snd this

/-- **Isotopy extension for germs along a compact set.**  Let `F s`, for `s` in the unit interval,
be a smooth family of maps near the compact set `A` which starts at the identity, is injective on
`A` with bijective differentials there, and maps `A` into the open set `O`.  Then an isotopy of
the closed manifold that is fixed off `O` runs, near `A`, through the maps `F s`. -/
theorem exists_isotopy_extending_germ [CompactSpace M] {F : ℝ × M → M} {A O : Set M}
    (hA : IsCompact A) (hO : IsOpen O)
    (hF : ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ A), ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F p)
    (hF0 : ∀ᶠ x in 𝓝ˢ A, F (0, x) = x)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (s, x)) A)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A,
      Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => F (s, y)) x))
    (hAO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, F (s, x) ∈ O) :
    ∃ (ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (τ : ℝ → ℝ),
      IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧ (∀ t, ∀ x ∉ O, ψ t x = x) ∧
      τ 0 = 0 ∧ τ 1 = 1 ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ x in 𝓝ˢ A, ∀ t, ψ t x = F (τ t, x) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · refine ⟨fun _ => Diffeomorph.refl _ M ∞, Real.smoothTransition, ⟨contMDiff_snd, rfl, ∅,
      isCompact_empty, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, Real.smoothTransition.zero,
      Real.smoothTransition.one, fun t => ⟨Real.smoothTransition.nonneg t,
      Real.smoothTransition.le_one t⟩, by simp⟩
  have : Nonempty (ℝ × M) := ⟨(0, x₀)⟩
  set I := 𝓘(ℝ, E)
  set J := 𝓘(ℝ, ℝ).prod I
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  -- the family, run through the step, as a map of the product with the time
  let R : ℝ × M → ℝ × M := fun p => (σ p.1, p.2)
  have hR : ContMDiff J J ∞ R := (hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  let Φ : ℝ → M → M := fun t x => F (σ t, x)
  let Ψ : ℝ × M → ℝ × M := fun p => (p.1, uncurry Φ p)
  let C : Set (ℝ × M) := Icc (-1 : ℝ) 2 ×ˢ A
  have hC : IsCompact C := isCompact_Icc.prod hA
  have hΦ : ∀ᶠ p in 𝓝ˢ C, ContMDiffAt J I ∞ (uncurry Φ) p := by
    have hRC : MapsTo R C (Icc (0 : ℝ) 1 ×ˢ A) := fun p hp => ⟨hσI p.1, hp.2⟩
    filter_upwards [(hR.continuous.tendsto_nhdsSet hRC).eventually hF] with p hp
    exact hp.comp p (hR p)
  have hΨ : ∀ᶠ p in 𝓝ˢ C, ContMDiffAt J J ∞ Ψ p := hΦ.mono fun p hp => contMDiffAt_fst.prodMk hp
  have hloc : ∀ p ∈ C, IsLocalDiffeomorphAt J J ∞ Ψ p := fun p hp =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (nhds_le_nhdsSet hp hΨ) (bijective_mfderiv_prodMk_fst_uncurry
        ((hΦ.self_of_nhdsSet p hp).mdifferentiableAt (by simp)) (hd _ (hσI p.1) p.2 hp.2)).1
  have hCinj : InjOn Ψ C := by
    rintro ⟨t, x⟩ hx ⟨s, y⟩ hy he
    obtain rfl : t = s := (congrArg Prod.fst he :)
    exact Prod.ext rfl (hinj _ (hσI t) hx.2 hy.2 (congrArg Prod.snd he :))
  -- an open set of the product on which the map is injective and a local diffeomorphism
  obtain ⟨S, hS, hSinj⟩ := hCinj.exists_mem_nhdsSet hC
    (fun p hp => (hloc p hp).contMDiffAt.continuousAt) fun p hp => by
      obtain ⟨Θ, hpΘ, he⟩ := hloc p hp
      exact ⟨Θ.source, Θ.open_source.mem_nhds hpΘ, fun a ha b hb h =>
        Θ.toOpenPartialHomeomorph.injOn ha hb ((he ha).symm.trans (h.trans (he hb)))⟩
  have hlocN : ∀ᶠ p in 𝓝ˢ C, IsLocalDiffeomorphAt J J ∞ Ψ p :=
    eventually_nhdsSet_iff_forall.2 fun p hp => by
      obtain ⟨Θ, hpΘ, he⟩ := hloc p hp
      exact mem_of_superset (Θ.open_source.mem_nhds hpΘ) fun q hq => ⟨Θ, hq, he⟩
  obtain ⟨D, hD, hCD, hDS⟩ := mem_nhdsSet_iff_exists.1 (inter_mem hS hlocN)
  have hDinj : InjOn Ψ D := hSinj.mono fun p hp => (hDS hp).1
  have hDloc : ∀ p ∈ D, IsLocalDiffeomorphAt J J ∞ Ψ p := fun p hp => (hDS hp).2
  have hΨD : ContMDiffOn J J ∞ Ψ D := fun p hp => (hDloc p hp).contMDiffAt.contMDiffWithinAt
  -- the velocity
  set Ω : Set (ℝ × M) := Ψ '' D
  have hΩ : IsOpen Ω := isOpen_image_of_forall_isLocalDiffeomorphAt hD hDloc
  let inv : ℝ × M → ℝ × M := invFunOn Ψ D
  have hinv : ContMDiffOn J J ∞ inv Ω := by
    rintro _ ⟨q, hq, rfl⟩
    exact (isLocalDiffeomorphAt_invFunOn hD hDinj hq (hDloc q hq)).contMDiffAt.contMDiffWithinAt
  let Z : (p : ℝ × M) → TangentSpace J p := fun p =>
    (mfderiv J J Ψ (inv p) ((1 : ℝ), (0 : E)) : ℝ × E)
  have hZ : ContMDiffOn J J.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle J (ℝ × M))) Ω := by
    have h1 := hΨD.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hD.uniqueMDiffOn
    have h2 : ContMDiffOn J J.tangent ∞ (fun p => tangentMapWithin J J Ψ D
        (⟨inv p, ((1 : ℝ), (0 : E))⟩ : TangentBundle J (ℝ × M))) Ω :=
      h1.comp ((contMDiff_timeField (I := I)).comp_contMDiffOn hinv) fun p hp => invFunOn_mem hp
    refine h2.congr fun p hp => ?_
    have e1 : Ψ (inv p) = p := invFunOn_eq hp
    rw [tangentMapWithin, mfderivWithin_of_isOpen hD (invFunOn_mem hp)]
    exact congrArg (fun y : ℝ × M => (⟨y, Z p⟩ : TangentBundle J (ℝ × M))) e1.symm
  have hcurve : ∀ q ∈ D, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s q.2) q.1
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (Ψ q) : ℝ × E).2) := fun q hq => by
    have h := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) (Ψ q)).comp q.1
      (((hDloc q hq).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp q.1
        ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) q.1).prodMk
          (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) q.2 q.1)))
    refine h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    show (mfderiv J J Ψ q ((1 : ℝ), (0 : E)) : ℝ × E).2 =
      (1 : ℝ) • (mfderiv J J Ψ (inv (Ψ q)) ((1 : ℝ), (0 : E)) : ℝ × E).2
    rw [show inv (Ψ q) = q from hDinj.leftInvOn_invFunOn hq, one_smul]
  -- the cut-off
  have hG : IsCompact (Ψ '' C) := hC.image_of_continuousOn fun p hp =>
    (hloc p hp).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨B, hB, hGB, hBΩ⟩ := exists_compact_between hG (hΩ.inter (isOpen_univ.prod hO)) (by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨mem_image_of_mem Ψ (hCD hq), mem_univ _, hAO _ (hσI q.1) q.2 hq.2⟩)
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J (n := (⊤ : ℕ∞))
    hG.isClosed hGB
  let W : (p : ℝ × M) → TangentSpace J p := fun p => ρ p • Z p
  have hW : ContMDiff J J.tangent ∞ (fun p => (⟨p, W p⟩ : TangentBundle J (ℝ × M))) := by
    intro p
    by_cases hp : p ∈ Ω
    · exact ((ρ.contMDiff.contMDiffOn (s := Ω)).smul_section hZ).contMDiffAt (hΩ.mem_nhds hp)
    · refine ((Bundle.contMDiff_zeroSection ℝ (TangentSpace J)) p).congr_of_eventuallyEq ?_
      filter_upwards [hB.isClosed.isOpen_compl.mem_nhds fun h => hp (hBΩ h).1] with y hy
      refine congrArg (fun v => (⟨y, v⟩ : TangentBundle J (ℝ × M))) ?_
      show ρ y • Z y = 0
      rw [hρ0 y hy, zero_smul]
  let z : ℝ × M → E := fun p => (Z p : ℝ × E).2
  let V : ℝ → M → E := fun t y => ρ (t, y) • z (t, y)
  have hV : ContMDiff J I.tangent ∞ fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle I M) := by
    refine ((contMDiff_snd.contMDiff_tangentMap (m := ∞) le_rfl).comp hW).congr fun p => ?_
    exact congrArg (fun v => (⟨p.2, v⟩ : TangentBundle I M))
      (congrArg (fun L : ℝ × E →L[ℝ] E => L (W p)) mfderiv_snd).symm
  have hVO : ∀ t, ∀ y ∉ O, V t y = 0 := fun t y hy => by
    show ρ (t, y) • z (t, y) = 0
    rw [hρ0 _ fun h => hy (hBΩ h).2.2, zero_smul]
  have hVt : ∀ t, t ∉ Icc (0 : ℝ) 1 → ∀ y, V t y = 0 := by
    intro t ht y
    show ρ (t, y) • z (t, y) = 0
    by_cases hp : (t, y) ∈ Ω
    · obtain ⟨q, hq, he⟩ := hp
      have hqt : q.1 = t := congrArg Prod.fst he
      have hconst : (fun s => Φ s q.2) =ᶠ[𝓝 q.1] fun _ => Φ t q.2 := by
        rw [hqt]
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht | ht
        · filter_upwards [Iio_mem_nhds ht] with s hs
          show F (σ s, q.2) = F (σ t, q.2)
          rw [show σ s = 0 from Real.smoothTransition.zero_of_nonpos (le_of_lt hs),
            show σ t = 0 from Real.smoothTransition.zero_of_nonpos ht.le]
        · filter_upwards [Ioi_mem_nhds ht] with s hs
          show F (σ s, q.2) = F (σ t, q.2)
          rw [show σ s = 1 from Real.smoothTransition.one_of_one_le (le_of_lt hs),
            show σ t = 1 from Real.smoothTransition.one_of_one_le ht.le]
      have h1 := hasMFDerivAt_unique (hcurve q hq)
        ((hasMFDerivAt_const (Φ t q.2) q.1).congr_of_eventuallyEq hconst)
      have h2 : z (Ψ q) = 0 :=
        (one_smul ℝ (z (Ψ q))).symm.trans (congrArg (fun L : ℝ →L[ℝ] E => L 1) h1)
      rw [← he, h2, smul_zero]
    · rw [hρ0 _ fun h => hp (hBΩ h).1, zero_smul]
  obtain ⟨φ, -, hφ0, hvel, ψ, hψ, hψe⟩ := GrayTrick.exists_flow hV hVt
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  refine ⟨ψ, σ ∘ σ, hψ, fun t y hy => ?_, by simp [hσ0], by simp [hσ1], fun t => hσI _, ?_⟩
  · rw [hψe]
    refine eqOn_of_velocity hV (a := -2) (b := 3) (t₀ := 0) (by norm_num)
      (fun s hs => hvel s hs y) (c' := fun _ => y) (fun s _ => ?_) (hφ0 y)
      ⟨by linarith [(hσI t).1], by linarith [(hσI t).2]⟩
    refine (hasMFDerivAt_const y s).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    show (0 : E) = (1 : ℝ) • V s y
    rw [hVO s y hy, smul_zero]
  have hnear : ∀ᶠ q in 𝓝ˢ C, q ∈ D ∧ ρ (Ψ q) = 1 := eventually_nhdsSet_iff_forall.2 fun q hq =>
    (hD.eventually_mem (hCD hq)).and ((hloc q hq).contMDiffAt.continuousAt.eventually
      (nhds_le_nhdsSet (mem_image_of_mem Ψ hq) hρ1))
  rw [show C = Icc (-1 : ℝ) 2 ×ˢ A from rfl, isCompact_Icc.nhdsSet_prod_eq hA] at hnear
  obtain ⟨S₁, hS₁, S₂, hS₂, hS₁₂⟩ := mem_prod_iff.1 hnear
  filter_upwards [hS₂, hF0] with x hx hx0 t
  rw [hψe]
  refine eqOn_of_velocity hV (a := -1) (b := 2) (t₀ := 0) (by norm_num)
    (fun s hs => hvel s ⟨by linarith [hs.1], by linarith [hs.2]⟩ x) (c' := fun s => Φ s x)
    (fun s hs => ?_) ((hφ0 x).trans ?_) ⟨by linarith [(hσI t).1], by linarith [(hσI t).2]⟩
  · obtain ⟨h1, h2⟩ := hS₁₂ (mk_mem_prod (subset_of_mem_nhdsSet hS₁ (Ioo_subset_Icc_self hs)) hx)
    refine (hcurve (s, x) h1).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    show (1 : ℝ) • z (Ψ (s, x)) = (1 : ℝ) • ρ (Ψ (s, x)) • z (Ψ (s, x))
    rw [h2, one_smul, one_smul]
  · show x = F (σ 0, x)
    rw [hσ0, hx0]

end Manifold
