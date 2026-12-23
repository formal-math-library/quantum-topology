/-
Regular solutions with insertions persist.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ConditionDeriv
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.GenericInsertions
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SameFamily
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Regular solutions with insertions persist

Let a perturbation and insertions depend on finitely many parameters.  Near a regular solution with
insertions there is exactly one for each parameter near the given one, up to gauge transformations,
and the linearised problems there are close to that at the given solution.

## Main result

* `FurtherProofs.PropertyP.SolutionSpace.exists_tendsto_insertion`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Zeros of two functions** near zero, where the second has further unknowns, are a function of
the parameter if the operator with conditions which is given by their derivatives is invertible. -/
theorem exists_tendsto_zeros {Λ X Y Z Z' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [CompleteSpace Λ] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    [CompleteSpace Z'] {F : Λ × X → Z} {V : (Λ × X) × Y → Z'} (hF : ContDiffAt ℝ 1 F 0)
    (hV : ContDiffAt ℝ 1 V 0) (hF0 : F 0 = 0) (hV0 : V 0 = 0) {L : Λ × X →L[ℝ] Z}
    {D : (Λ × X) × Y →L[ℝ] Z'} (hL : HasFDerivAt F L 0) (hD : HasFDerivAt V D 0)
    (h : (border (L ∘L .inr ℝ Λ X) (D ∘L .inl ℝ (Λ × X) Y ∘L .inr ℝ Λ X)
      (D ∘L .inr ℝ (Λ × X) Y)).IsInvertible) :
    ∃ u : Λ → X × Y, Tendsto u (𝓝 0) (𝓝 0) ∧
      (∀ᶠ s in 𝓝 0, F (s, (u s).1) = 0 ∧ V ((s, (u s).1), (u s).2) = 0) ∧
      ∀ᶠ v in 𝓝 (0 : (Λ × X) × Y), F v.1 = 0 → V v = 0 → (v.1.2, v.2) = u v.1.1 := by
  set a := (ContinuousLinearEquiv.prodAssoc ℝ Λ X Y).symm
  have hF' : ContDiffAt ℝ 1 (fun v : (Λ × X) × Y => F v.1) 0 :=
    ContDiffAt.comp (0 : (Λ × X) × Y) (f := Prod.fst) hF contDiffAt_fst
  have hΨ : ContDiffAt ℝ 1 (fun v => (F (a v).1, V (a v))) 0 := by
    rw [← map_zero a] at hF' hV
    exact (hF'.prodMk hV).comp 0 a.contDiff.contDiffAt
  have hL' : HasFDerivAt (fun v : (Λ × X) × Y => F v.1) (L ∘L .fst ℝ _ _) 0 :=
    HasFDerivAt.comp (0 : (Λ × X) × Y) (f := Prod.fst) hL hasFDerivAt_fst
  have h1 : fderiv ℝ (fun v => (F (a v).1, V (a v))) 0 =
      ((L ∘L .fst ℝ _ _).prod D) ∘L (a : Λ × X × Y →L[ℝ] (Λ × X) × Y) := by
    rw [← map_zero a] at hL' hD
    exact ((hL'.prodMk hD).comp 0 a.hasFDerivAt).fderiv
  have h2 : border (L ∘L .inr ℝ Λ X) (D ∘L .inl ℝ (Λ × X) Y ∘L .inr ℝ Λ X)
      (D ∘L .inr ℝ (Λ × X) Y) =
        fderiv ℝ (fun v => (F (a v).1, V (a v))) 0 ∘L .inr ℝ Λ (X × Y) := by
    rw [h1]
    refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
    have h3 := map_add D ((0, v.1), 0) (0, v.2)
    rw [Prod.mk_add_mk, add_zero, zero_add] at h3
    exact h3.symm
  rw [h2] at h
  have h4 := hΨ.contDiffAt_implicitFunction one_ne_zero h |>.continuousAt
  have h5 := hΨ.implicitFunction_apply_self one_ne_zero h
  have h6 := hΨ.eventually_apply_implicitFunction one_ne_zero h
  have h7 := hΨ.eventually_apply_eq_iff_implicitFunction one_ne_zero h
  refine ⟨hΨ.implicitFunction one_ne_zero h, ?_, ?_, ?_⟩
  · rwa [ContinuousAt, h5] at h4
  · filter_upwards [h6] with s hs
    rw [map_zero, hV0] at hs
    exact ⟨(congrArg Prod.fst hs).trans hF0, congrArg Prod.snd hs⟩
  · have h8 : Tendsto a.symm (𝓝 0) (𝓝 0) := a.symm.continuous.tendsto' _ _ (map_zero _)
    filter_upwards [h8.eventually h7] with v hv h9 h10
    refine (hv.1 ?_).symm
    rw [a.apply_symm_apply, map_zero, h9, h10, hV0]
    exact congrArg (·, (0 : Z')) hF0.symm

namespace SolutionSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {κ Λ : Type*}
  [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  {hP : IsPerturbationPath P Q c}
  {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N} {A₀ : Fin 4 → M → ℍ[ℝ]}
  {hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K} {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)] {hC₁ : IsEmbedded he q C₁}
  {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}
  {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] {C : Insertions e G ι κ' Φ} {F : ι → κ' → Set M}
  {W : Λ → ι → κ' → M → ℝ} {φ : Λ → ι → M → Φ}

variable {m : ℤ} (h : IsFredholmFamily hP hN hA₀ ht.out hC₁ hd m) (hc : ∀ m, ContDiff ℝ 2 (c m))
  (hC : C.IsFamily 2 F W φ) (hCP : ∀ i t, Disjoint (C.region i) (P t).support)
  {z : SolutionSpace he P A₀} {x : ι → M} (hx : ∀ i, x i ∈ C.region i)
  {D₀ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {l₀ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  (hl₀ : IsInsertionLinearization (P z.time) (C.vary (W z.time) (φ z.time)) z.form x D₀ l₀)
  (hinv : (border D₀ l₀ ((C.vary (W z.time) (φ z.time)).derivPoints q z.form x)).IsInvertible)
include h hc hC hCP hx hl₀ hinv

/-- Near a regular solution with insertions there is one for each parameter. -/
private theorem exists_translates (h0 : (C.vary (W z.time) (φ z.time)).value q z.form x = 0) :
    ∃ (v : Λ → Λ × TwistedJets (twistForm q) imaginaryForms he) (ξ : Λ → ι → ℍ[ℝ])
      (y : Λ → SolutionSpace he P A₀), Tendsto v (𝓝 z.time) (𝓝 0) ∧ Tendsto ξ (𝓝 z.time) (𝓝 0) ∧
      (∀ᶠ t in 𝓝 z.time, z.equation hP hN hA₀ ht.out hC₁ hd (v t) = 0 ∧ z.IsTranslate (v t) (y t) ∧
        (y t).time = t ∧ (C.vary (W t) (φ t)).value q (y t).form
          (fun i => frameShift e (x i) (ξ t i)) = 0) ∧
      Tendsto (fun t => (C.vary (W t) (φ t)).derivPoints q (y t).form
        fun i => frameShift e (x i) (ξ t i)) (𝓝 z.time)
          (𝓝 ((C.vary (W z.time) (φ z.time)).derivPoints q z.form x)) ∧
      ∀ᶠ w : (Λ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) in 𝓝 0,
        z.equation hP hN hA₀ ht.out hC₁ hd w.1 = 0 → ∀ y', z.IsTranslate w.1 y' →
          (C.vary (W y'.time) (φ y'.time)).value q y'.form
            (fun i => frameShift e (x i) (w.2 i)) = 0 → w = (v y'.time, ξ y'.time) := by
  have := FiniteDimensional.complexToReal Φ
  have := FiniteDimensional.complete ℝ Φ
  have := FiniteDimensional.complete ℝ Λ
  set L := z.linearisation hP hN hA₀ ht.out hC₁ hd
  obtain rfl : D₀ = L ∘L .inr ℝ Λ _ :=
    hl₀.isLinearization.eq hd (isLinearization_linearisation hP hN hA₀ hC₁ hd ht.out z)
  have hker := (isFredholm_of_comp_inr (h.isFredholm z)).1.finite_ker
  obtain ⟨r, hr, hreg⟩ := h.exists_isSmoothJet z
  have hs : ∀ᶠ u in 𝓝 0, z.equation hP hN hA₀ ht.out hC₁ hd u = 0 → ∃ y, z.IsTranslate u y := by
    filter_upwards [Metric.ball_mem_nhds _ hr] with u hu h0
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hu
    obtain ⟨w, hw, hb⟩ := hreg _ _ hu.1 hu.2 h0
    obtain ⟨y', h1, h2⟩ := z.exists_of_equation_eq_zero hP hN hA₀ ht.out hC₁ hd hw hb h0
    exact ⟨y', h1, by rw [h2, add_sub_cancel_left]; exact hw⟩
  -- the equation and the conditions in local coordinates
  obtain ⟨V, D, hV, hVD, hVy, hD⟩ := z.exists_valueMap hP hN hA₀ hC₁ hd two_ne_zero
    (contDiff_two_pathMap _ _ hC₁ hd hP _ _ hc).contDiffAt
    (Surjective.of_comp (isInvertible_border_iff.1 hinv).1) hs hC (fun i => .of_forall (hCP i)) hx
  have hD0 : ∀ ξ, D (0, ξ) = (C.vary (W z.time) (φ z.time)).derivPoints q z.form x ξ := fun ξ => by
    obtain ⟨w, hw⟩ := z.exists_hasValueOn hP hN hA₀ hC₁ hd (v := 0) hC.isOpen_region
      (fun i => .of_forall (hCP i)) (map_zero _)
    have h1 := hD 0 w ξ (map_zero _) hw
    have h2 := hD 0 w 0 (map_zero _) hw
    rw [Prod.mk_zero_zero, map_zero, map_zero, add_zero] at h2
    rw [h1, ← h2, zero_add]
  have hD0' : D ∘L .inr ℝ _ _ = (C.vary (W z.time) (φ z.time)).derivPoints q z.form x :=
    ContinuousLinearMap.ext hD0
  have hV0 : V 0 = 0 := by
    have h1 := hVy.self_of_nhds (z.equation_zero hP hN hA₀ hC₁ hd) z z.isTranslate_zero
    simp only [Prod.snd_zero, Pi.zero_apply, frameShift_zero] at h1
    exact h1.trans h0
  obtain ⟨u, hu, hu0, huu⟩ := exists_tendsto_zeros
    (contDiff_pathMap hP ht.out _ hC₁ hd _ _).contDiffAt (hV.of_le (by simp))
    (z.equation_zero hP hN hA₀ hC₁ hd) hV0 (z.hasFDerivAt_equation hP hN hA₀ hC₁ hd) hVD (by
      rw [hD0']
      refine isInvertible_border_congr hinv fun J hJ => ?_
      obtain ⟨w, hw⟩ := z.exists_hasValueOn hP hN hA₀ hC₁ hd hC.isOpen_region
        (fun i => .of_forall (hCP i)) hJ
      refine (hD (0, J) w 0 hJ hw).trans ((Insertions.familyDeriv_zero ..).trans ?_)
      rw [map_zero, add_zero, hl₀.eq_derivForm hJ hw])
  -- the solutions
  have : Nonempty (SolutionSpace he P A₀) := ⟨z⟩
  choose! Y hY using fun v (h : ∃ y, z.IsTranslate v y) => h
  set v : Λ → Λ × TwistedJets (twistForm q) imaginaryForms he := fun t =>
    (t - z.time, (u (t - z.time)).1)
  have htime : Tendsto (fun t => t - z.time) (𝓝 z.time) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (sub_self _)
  have hv : Tendsto v (𝓝 z.time) (𝓝 0) := htime.prodMk_nhds (hu.comp htime).fst_nhds
  have hξ : Tendsto (fun t => (u (t - z.time)).2) (𝓝 z.time) (𝓝 0) := (hu.comp htime).snd_nhds
  have hvu : Tendsto (fun t => (v t, (u (t - z.time)).2)) (𝓝 z.time) (𝓝 0) := hv.prodMk_nhds hξ
  have hy : ∀ᶠ t in 𝓝 z.time, z.equation hP hN hA₀ ht.out hC₁ hd (v t) = 0 ∧
      z.IsTranslate (v t) (Y (v t)) ∧ (Y (v t)).time = t ∧ V (v t, (u (t - z.time)).2) = 0 := by
    filter_upwards [htime.eventually hu0, hv.eventually hs] with t h1 h2
    have h3 := hY _ (h2 h1.1)
    exact ⟨h1.1, h3, h3.time_eq.trans (add_sub_cancel _ _), h1.2⟩
  refine ⟨v, fun t => (u (t - z.time)).2, fun t => Y (v t), hv, hξ, ?_, ?_, ?_⟩
  · filter_upwards [hy, hvu.eventually hVy] with t ⟨h1, h2, h3, h4⟩ h5
    have h6 := (h5 h1 _ h2).symm.trans h4
    rw [h3] at h6
    exact ⟨h1, h2, h3, h6⟩
  · have h1 := Insertions.tendsto_derivPoints_of_contDiffAt (q := q) (x := x) he
      (hV.of_le (by simp)) (C := fun t => C.vary (W t) (φ t)) (A := fun t => (Y (v t)).form) hvu ?_
      (fun t i => ((hC.isWeightFamily i).contMDiff_transportSum
        (Y (v t)).isSolution.isConnection _).mdifferentiable two_ne_zero)
      fun t i => ((hC.contMDiff_place i).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
        two_ne_zero
    · rwa [hVD.fderiv, hD0'] at h1
    · filter_upwards [hy, hvu.eventually hVy.eventually_nhds] with t h1 h2
      have h3 : Continuous fun ξ : ι → ℍ[ℝ] => (v t, ξ) := by fun_prop
      filter_upwards [h3.continuousAt.eventually h2] with ξ h5
      rw [h5 h1.1 _ h1.2.1, h1.2.2.1]
  · filter_upwards [huu, hVy] with w h1 h2 h3 y' h4 h5
    have h6 := h1 h3 ((h2 h3 y' h4).trans h5)
    have h7 : y'.time - z.time = w.1.1 := by rw [h4.time_eq, add_sub_cancel_left]
    simp only [v, h7, ← h6]

/-- The linearised conditions at solutions near a regular one. -/
private theorem exists_tendsto_conditions
    {v : Λ → Λ × TwistedJets (twistForm q) imaginaryForms he} {y : Λ → SolutionSpace he P A₀}
    {p : Λ → ι → M} (hv : Tendsto v (𝓝 z.time) (𝓝 0)) (hp : Tendsto p (𝓝 z.time) (𝓝 x))
    (hy : ∀ᶠ t in 𝓝 z.time, z.equation hP hN hA₀ ht.out hC₁ hd (v t) = 0 ∧
      z.IsTranslate (v t) (y t) ∧ (y t).time = t) :
    ∃ (D : Λ → TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
      (l : Λ → TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ),
      Tendsto D (𝓝 z.time) (𝓝 D₀) ∧ Tendsto l (𝓝 z.time) (𝓝 l₀) ∧ ∀ᶠ t in 𝓝 z.time,
        IsInsertionLinearization (P t) (C.vary (W t) (φ t)) (y t).form (p t) (D t) (l t) := by
  have := FiniteDimensional.complexToReal Φ
  have := FiniteDimensional.complete ℝ Φ
  have := FiniteDimensional.complete ℝ Λ
  set L := z.linearisation hP hN hA₀ ht.out hC₁ hd
  obtain rfl : D₀ = L ∘L .inr ℝ Λ _ :=
    hl₀.isLinearization.eq hd (isLinearization_linearisation hP hN hA₀ hC₁ hd ht.out z)
  have hsurj₀ := (isInvertible_border_iff.1 hinv).1
  have hsurj : Surjective L := Surjective.of_comp hsurj₀
  have hker₀ := (h.isFredholm z).finite_ker
  have hlin := z.tendsto_linearisation hP hN hA₀ hC₁ hd hv (hy.mono fun t h => h.2.1)
  have hlin' : Tendsto (fun t => (y t).linearisation hP hN hA₀ ht.out hC₁ hd ∘L
      .inr ℝ Λ (TwistedJets (twistForm q) imaginaryForms he)) (𝓝 z.time)
        (𝓝 (L ∘L .inr ℝ Λ _)) :=
    ((continuous_id.clm_comp continuous_const).tendsto _).comp hlin
  choose! l hl using fun t (ht' : Surjective ((y t).linearisation hP hN hA₀ ht.out hC₁ hd) ∧
    ∀ i, p t i ∈ C.region i) => h.exists_eq_familyDeriv hc ht'.1 hC (fun i => .of_forall (hCP i))
      ht'.2
  have hl' : ∀ᶠ t in 𝓝 z.time, (y t).IsConditionDeriv hP hN hA₀ hC₁ hd C W φ (p t)
      (l t ∘L .inl ℝ _ _) := by
    filter_upwards [hlin.eventually (eventually_surjective_of_isFredholm hsurj (h.isFredholm z)),
      eventually_all.2 fun i => (tendsto_pi_nhds.1 hp i).eventually
        ((hC.isOpen_region i).mem_nhds (hx i))] with t h1 h2 v w hv hw
      using hl t ⟨h1, h2⟩ v w 0 hv hw
  obtain ⟨D, hD⟩ := h.exists_eq_familyDeriv hc hsurj hC (fun i => .of_forall (hCP i)) hx
  have hlz : z.IsConditionDeriv hP hN hA₀ hC₁ hd C W φ x (D ∘L .inl ℝ _ _) := fun v w hv hw =>
    hD v w 0 hv hw
  have hDl : ∀ J, L (0, J) = 0 → D ((0, J), 0) = l₀ J := fun J hJ => by
    obtain ⟨w, hw⟩ := z.exists_hasValueOn hP hN hA₀ hC₁ hd hC.isOpen_region
      (fun i => .of_forall (hCP i)) hJ
    refine (hD (0, J) w 0 hJ hw).trans ((Insertions.familyDeriv_zero ..).trans ?_)
    rw [map_zero, add_zero, hl₀.eq_derivForm hJ hw]
  obtain ⟨l', hl'', hlim⟩ := exists_tendsto_extension
    (l := fun t => l t ∘L .inl ℝ _ _ ∘L .inr ℝ Λ _) (l₀ := l₀) hlin' hsurj₀
    fun J J₀ hJ hJ0 => by
      have h1 : L (0, J₀) = 0 := tendsto_nhds_unique
        ((isBoundedBilinearMap_apply.continuous.tendsto (_, J₀)).comp (hlin'.prodMk_nhds hJ))
        (tendsto_const_nhds.congr' (hJ0.mono fun t h => h.symm))
      rw [← hDl J₀ h1]
      exact hlz.tendsto hP hN hA₀ hC₁ hd _ hC two_ne_zero hCP hx hv
        (hy.mono fun t h => ⟨h.1, h.2.1⟩) hp hl' (v := fun t => (0, J t))
        (tendsto_const_nhds.prodMk_nhds hJ) hJ0
  refine ⟨_, l', hlin', hlim, ?_⟩
  filter_upwards [hy, hl', hl''] with t h1 h2 h3
  have h4 := isLinearization_linearisation hP hN hA₀ hC₁ hd ht.out (y t)
  rw [h1.2.2] at h4
  refine ⟨h4, fun {J w} hJ hw => (h3 J hJ).trans ((h2 (0, J) w hJ hw).trans
    ((Insertions.familyDeriv_zero ..).trans ?_))⟩
  rw [map_zero, add_zero, h1.2.2]

/-- **Regular solutions with insertions persist.**  Near the given parameters there are solutions
`y t` with insertions at the points `p t`, which are the only ones near the given one, and the
linearised problems converge. -/
theorem exists_tendsto_insertion {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {τ : M → ℝ}
    (hτ : IsExhaustion e τ) (h0 : (C.vary (W z.time) (φ z.time)).value q z.form x = 0) :
    ∃ (y : Λ → SolutionSpace he P A₀) (p : Λ → ι → M)
      (D : Λ → TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
      (l : Λ → TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ),
      Tendsto y (𝓝 z.time) (𝓝 z) ∧ Tendsto p (𝓝 z.time) (𝓝 x) ∧
      (∀ᶠ t in 𝓝 z.time, (y t).time = t ∧
        (C.vary (W t) (φ t)).value q (y t).form (p t) = 0 ∧
        IsInsertionLinearization (P t) (C.vary (W t) (φ t)) (y t).form (p t) (D t) (l t)) ∧
      Tendsto (fun t => border (D t) (l t) ((C.vary (W t) (φ t)).derivPoints q (y t).form (p t)))
        (𝓝 z.time) (𝓝 (border D₀ l₀ ((C.vary (W z.time) (φ z.time)).derivPoints q z.form x))) ∧
      ∀ᶠ w : SolutionSpace he P A₀ × (ι → M) in 𝓝 (z, x),
        (C.vary (W w.1.time) (φ w.1.time)).value q w.1.form w.2 = 0 →
          IsGaugeEquivalent e q w.1.form (y w.1.time).form ∧ w.2 = p w.1.time := by
  obtain ⟨v, ξ, y, hv, hξ, hy, hm, huniq⟩ := exists_translates h hc hC hCP hx hl₀ hinv h0
  have hp : Tendsto (fun t i => frameShift e (x i) (ξ t i)) (𝓝 z.time) (𝓝 x) :=
    tendsto_pi_nhds.2 fun i => by
      have h1 : ContinuousAt (frameShift e (x i)) 0 :=
        eventually_contMDiffAt_frameShift.self_of_nhds.continuousAt
      have h2 := h1.tendsto.comp (tendsto_pi_nhds.1 hξ i)
      rwa [frameShift_zero] at h2
  obtain ⟨D, l, hD, hl, hDl⟩ := exists_tendsto_conditions h hc hC hCP hx hl₀ hinv hv hp
    (hy.mono fun t h => ⟨h.1, h.2.1, h.2.2.1⟩)
  refine ⟨y, _, D, l, ?_, hp, ?_, (continuous_border.tendsto _).comp
    (hD.prodMk_nhds (hl.prodMk_nhds hm)), ?_⟩
  · refine tendsto_iff_edist_tendsto_0.2 ?_
    have h1 : ContinuousAt (fun w => ((1 + ‖formValue q he‖₊ + C₁ : ℝ≥0) : ℝ≥0∞) * edist w 0)
        (0 : Λ × TwistedJets (twistForm q) imaginaryForms he) :=
      (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousAt.comp
        (continuous_id.edist continuous_const).continuousAt
    have h2 := h1.tendsto.comp hv
    rw [edist_self, mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (.of_forall fun _ => zero_le) (hy.mono fun t h => h.2.1.edist_le hC₁ z.isTranslate_zero)
  · filter_upwards [hy, hDl] with t h1 h2 using ⟨h1.2.2.1, h1.2.2.2, h2⟩
  · obtain ⟨C₀, hgap⟩ := h.exists_hasGap z
    obtain ⟨r, hr, hreg⟩ := h.exists_isSmoothJet z
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 huniq
    have htime : Tendsto (fun w : SolutionSpace he P A₀ × (ι → M) => w.1.time) (𝓝 (z, x))
        (𝓝 z.time) := (continuous_time.comp continuous_fst).tendsto (z, x)
    have h1 : ∀ᶠ w : SolutionSpace he P A₀ × (ι → M) in 𝓝 (z, x), ‖w.1.time - z.time‖ < ε :=
      ((tendsto_iff_norm_sub_tendsto_zero.1 htime).eventually_lt_const hε)
    have hc : ∀ i, Continuous fun w : SolutionSpace he P A₀ × (ι → M) => w.2 i := fun i =>
      (continuous_apply i).comp continuous_snd
    have h2 := (continuous_fst.tendsto (z, x)).eventually (z.eventually_exists_isTranslate hP hN hA₀
      hC₁ hd hχ hτ hgap hr hreg (Metric.ball_mem_nhds 0 hε))
    have h3 : ∀ᶠ w : SolutionSpace he P A₀ × (ι → M) in 𝓝 (z, x), ∀ i, ∃ η ∈ Metric.ball 0 ε,
        frameShift e (x i) η = w.2 i := eventually_all.2 fun i =>
      ((hc i).tendsto (z, x)).eventually
        (eventually_exists_frameShift_eq he (x i) (Metric.ball_mem_nhds 0 hε))
    filter_upwards [h1, h2, h3, htime.eventually hy] with w h1 ⟨g, J, hJ, h4, h5⟩ h3 h8 h6
    choose η hη hηw using h3
    have h7 := hball ((w.1.time - z.time, J), η) (by
      rw [mem_ball_zero_iff] at hJ ⊢
      exact max_lt (max_lt h1 hJ) ((pi_norm_lt_iff hε).2 fun i => mem_ball_zero_iff.1 (hη i)))
      h4 (g • w.1) h5 (by
        simp only [hηw]
        exact hC.value_gaugeTransform_eq_zero ht.out he w.1.isSolution.isConnection (g⁻¹).2.1 h6)
    obtain ⟨h9, h10⟩ := Prod.mk.inj h7
    rw [h9] at h5
    refine ⟨(exists_smul_eq_iff.1 ⟨g, h5.eq h8.2.1⟩).2, funext fun i => ?_⟩
    rw [← hηw i, h10]
    rfl

end SolutionSpace

end FurtherProofs.PropertyP
