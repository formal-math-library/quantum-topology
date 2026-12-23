/-
Crossings of orbits with the levels of a function in a shell.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Rate
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Crossings in a shell

Let a function of class `C¹` increase along a flow on an open set, smooth at the points of a
compact set inside it which is left backwards only where the function is not above `ρ`. Backwards
every orbit from the compact set comes down to the value `ρ` inside it, and meets each value on
the way once, at a time which is smooth in the starting point and in the value.

## Main results

* `HandleCalculus.strictAntiOn_backwards`;
* `HandleCalculus.exists_backwardTime`, `HandleCalculus.exists_crossingTime`,
  `HandleCalculus.exists_crossingFamily`;
* `HandleCalculus.eq_of_crossing`, `HandleCalculus.time_eq_of_crossing`,
  `HandleCalculus.injective_mfderiv_crossing`.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {F : M → ℝ}
  {O S : Set M} {ρ : ℝ}

/-- An orbit runs continuously. -/
theorem continuous_backwards (hφ : IsFlowOf φ X) (x : M) : Continuous fun s => φ (-s) x :=
  hφ.contMDiff.continuous.comp (continuous_neg.prodMk continuous_const)

/-- The derivative of a function along an orbit run backwards. -/
theorem hasDerivAt_backwards (hφ : IsFlowOf φ X) (hO : IsOpen O)
    (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 F O) {x : M} {s : ℝ} (hs : φ (-s) x ∈ O) :
    HasDerivAt (fun r => F (φ (-r) x))
      (-differential (𝓡 n) 𝓘(ℝ, ℝ) F (φ (-s) x) (X (φ (-s) x))) s := by
  have h := hasDerivAt_comp_flow hφ x (-s)
    (((hF _ hs).contMDiffAt (hO.mem_nhds hs)).mdifferentiableAt one_ne_zero)
  have h' := h.scomp s (hasDerivAt_neg s)
  simpa [comp_def] using h'

/-- Backwards the function decreases as long as the orbit stays in the open set. -/
theorem strictAntiOn_backwards (hφ : IsFlowOf φ X) (hO : IsOpen O)
    (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 F O)
    (hrate : ∀ x ∈ O, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x (X x)) {x : M} {I : Set ℝ}
    (hI : Convex ℝ I) (hmem : ∀ s ∈ I, φ (-s) x ∈ O) :
    StrictAntiOn (fun s => F (φ (-s) x)) I := by
  refine strictAntiOn_of_hasDerivWithinAt_neg hI (fun s hs =>
    (hasDerivAt_backwards hφ hO hF (hmem s hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hasDerivAt_backwards hφ hO hF (hmem s (interior_subset hs))).hasDerivWithinAt)
    fun s hs => neg_neg_of_pos (hrate _ (hmem s (interior_subset hs)))

variable [T2Space M]

/-- Backwards an orbit from the compact set comes down to the value `ρ` without leaving it. -/
theorem exists_backwardTime
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X) (hO : IsOpen O) (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 F O)
    (hrate : ∀ x ∈ O, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x (X x)) (hS : IsCompact S)
    (hSO : S ⊆ O) (hinv : ∀ x ∈ S, ρ < F x → ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (-s) x ∈ S) {x : M}
    (hx : x ∈ S) (hρ : ρ ≤ F x) :
    ∃ T, 0 ≤ T ∧ (∀ s ∈ Icc 0 T, φ (-s) x ∈ S) ∧ F (φ (-T) x) = ρ := by
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn ⟨x, hx⟩
    ((continuousOn_rate hX hO hF).mono hSO)
  set m := differential (𝓡 n) 𝓘(ℝ, ℝ) F x₀ (X x₀)
  have hm : 0 < m := hrate _ (hSO hx₀)
  by_contra hno
  push Not at hno
  set B := (F x - ρ) / m + 1
  have hB : 0 ≤ B := add_nonneg (div_nonneg (sub_nonneg.2 hρ) hm.le) zero_le_one
  set A := (fun s => φ (-s) x) ⁻¹' (S ∩ F ⁻¹' Ici ρ)
  have hcl : IsClosed (A ∩ Icc 0 B) :=
    ((((hF.mono hSO).continuousOn).preimage_isClosed_of_isClosed hS.isClosed isClosed_Ici).preimage
      (continuous_backwards hφ x)).inter isClosed_Icc
  have hall : Icc 0 B ⊆ A := by
    refine hcl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      (show φ (-0) x ∈ S ∩ F ⁻¹' Ici ρ by rw [neg_zero, hφ.map_zero]; exact ⟨hx, hρ⟩)
      fun s hs hsub => ?_
    have hsA := hsub (right_mem_Icc.2 hs.1)
    have hgt : ρ < F (φ (-s) x) :=
      (show ρ ≤ F (φ (-s) x) from hsA.2).lt_of_ne
        fun e => hno s hs.1 (fun r hr => (hsub hr).1) e.symm
    have h1 : ∀ᶠ r in 𝓝[>] s, φ (-r) x ∈ S := by
      have ht : Tendsto (fun r => r - s) (𝓝[>] s) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
          (by simpa using (continuous_sub_right s).tendsto s),
          eventually_nhdsWithin_of_forall fun r (hr : s < r) => sub_pos.2 hr⟩
      refine (ht.eventually (hinv _ hsA.1 hgt)).mono fun r hr => ?_
      rwa [← hφ.map_add, show -(r - s) + -s = -r by ring] at hr
    have h2 : ∀ᶠ r in 𝓝 s, ρ ≤ F (φ (-r) x) :=
      (hasDerivAt_backwards hφ hO hF (hSO hsA.1)).continuousAt.eventually (eventually_ge_nhds hgt)
    filter_upwards [h1, h2.filter_mono nhdsWithin_le_nhds] with r hr hr' using ⟨hr, hr'⟩
  have hmvt := (convex_Icc 0 B).image_sub_le_mul_sub_of_deriv_le (C := -m)
    (f := fun s => F (φ (-s) x))
    (fun s hs => (hasDerivAt_backwards hφ hO hF (hSO (hall hs).1)).continuousAt.continuousWithinAt)
    (fun s hs => (hasDerivAt_backwards hφ hO hF
      (hSO (hall (interior_subset hs)).1)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(hasDerivAt_backwards hφ hO hF (hSO (hall (interior_subset hs)).1)).deriv]
      exact neg_le_neg (hmin (hall (interior_subset hs)).1))
    0 (left_mem_Icc.2 hB) B (right_mem_Icc.2 hB) hB
  have hρB : ρ ≤ F (φ (-B) x) := (hall (right_mem_Icc.2 hB)).2
  simp only [neg_zero, hφ.map_zero, sub_zero] at hmvt
  have hB' : m * B = F x - ρ + m := by
    simp only [B]
    field_simp
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Backwards from smoothly moving points of the compact set the smoothly moving values between
`ρ` and the starting values are taken at smoothly moving times, inside the compact set. -/
theorem exists_crossingTime
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X) (hO : IsOpen O) (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 F O)
    (hrate : ∀ x ∈ O, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x (X x)) (hS : IsCompact S)
    (hSO : S ⊆ O) (hF' : ∀ x ∈ S, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ F x)
    (hinv : ∀ x ∈ S, ρ < F x → ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (-s) x ∈ S) {Q : E → M}
    (hQ : ContMDiff 𝓘(ℝ, E) (𝓡 n) ∞ Q) (hQS : ∀ z, Q z ∈ S) {R : E → ℝ} (hR : ContDiff ℝ ∞ R)
    (hρR : ∀ z, ρ ≤ R z) (hRQ : ∀ z, R z ≤ F (Q z)) :
    ∃ τ : E → ℝ, ContDiff ℝ ∞ τ ∧ ∀ z, 0 ≤ τ z ∧ (∀ s ∈ Icc 0 (τ z), φ (-s) (Q z) ∈ S) ∧
      F (φ (-τ z) (Q z)) = R z := by
  have hex : ∀ z, ∃ t, 0 ≤ t ∧ (∀ s ∈ Icc 0 t, φ (-s) (Q z) ∈ S) ∧
      F (φ (-t) (Q z)) = R z := fun z => by
    obtain ⟨T, hT, hTS, hTF⟩ :=
      exists_backwardTime hX hφ hO hF hrate hS hSO hinv (hQS z) ((hρR z).trans (hRQ z))
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hT
      (fun s hs => (hasDerivAt_backwards hφ hO hF
        (hSO (hTS s hs))).continuousAt.continuousWithinAt)
      (show R z ∈ Icc (F (φ (-T) (Q z))) (F (φ (-0) (Q z))) by
        rw [hTF, neg_zero, hφ.map_zero]; exact ⟨hρR z, hRQ z⟩)
    exact ⟨t, ht.1, fun s hs => hTS s ⟨hs.1, hs.2.trans ht.2⟩, he⟩
  choose τ h0 hseg heq using hex
  refine ⟨τ, contDiff_iff_contDiffAt.2 fun z₀ => ?_, fun z => ⟨h0 z, hseg z, heq z⟩⟩
  set t₀ := τ z₀
  have hx₀ : φ (-t₀) (Q z₀) ∈ O := hSO (hseg z₀ _ (right_mem_Icc.2 (h0 z₀)))
  set G : E × ℝ → ℝ := fun q => F (φ (-q.2) (Q q.1)) - R q.1
  have hflow : ContMDiff 𝓘(ℝ, E × ℝ) (𝓡 n) ∞ fun q : E × ℝ => φ (-q.2) (Q q.1) :=
    hφ.contMDiff.comp ((contDiff_snd.neg).contMDiff.prodMk (hQ.comp contDiff_fst.contMDiff))
  have hG : ContDiffAt ℝ ∞ G (z₀, t₀) :=
    ((hF' _ (hseg z₀ _ (right_mem_Icc.2 (h0 z₀)))).comp (z₀, t₀) hflow.contMDiffAt).contDiffAt.sub
      (hR.comp contDiff_fst).contDiffAt
  have hd : HasDerivAt (fun t => G (z₀, t))
      (-differential (𝓡 n) 𝓘(ℝ, ℝ) F (φ (-t₀) (Q z₀)) (X (φ (-t₀) (Q z₀)))) t₀ :=
    (hasDerivAt_backwards hφ hO hF hx₀).sub_const (R z₀)
  have hfd := ((hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀
    ((hasDerivAt_const t₀ z₀).prodMk (hasDerivAt_id t₀))).unique hd
  have hinvert : (fderiv ℝ G (z₀, t₀) ∘L .inr ℝ E ℝ).IsInvertible := by
    set L := fderiv ℝ G (z₀, t₀) ∘L .inr ℝ E ℝ
    have hne : L 1 ≠ 0 := by simpa [L, hfd] using (hrate _ hx₀).ne'
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), by ext; simp⟩
  set σ := hG.implicitFunction (by simp) hinvert
  have hσ : ∀ᶠ z in 𝓝 z₀, F (φ (-σ z) (Q z)) = R z := by
    filter_upwards [hG.eventually_apply_implicitFunction (by simp) hinvert] with z hz
    have e : G (z₀, t₀) = 0 := sub_eq_zero.2 (heq z₀)
    exact sub_eq_zero.1 (hz.trans e)
  have hσc : ContDiffAt ℝ ∞ σ z₀ := hG.contDiffAt_implicitFunction (by simp) hinvert
  refine hσc.congr_of_eventuallyEq ?_
  -- the whole segment stays in the open set nearby
  have hopen : IsOpen ((fun q : ℝ × E => φ (-q.1) (Q q.2)) ⁻¹' O) :=
    hO.preimage (hφ.contMDiff.continuous.comp
      ((continuous_fst.neg).prodMk (hQ.continuous.comp continuous_snd)))
  have hnhds : ∀ᶠ s in 𝓝 t₀, φ (-s) (Q z₀) ∈ O :=
    (continuous_backwards hφ (Q z₀)).continuousAt.eventually_mem (hO.mem_nhds hx₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
  have h0' : ∀ᶠ s in 𝓝 (0 : ℝ), φ (-s) (Q z₀) ∈ O := by
    refine (continuous_backwards hφ (Q z₀)).continuousAt.eventually_mem (hO.mem_nhds ?_)
    rw [neg_zero, hφ.map_zero]
    exact hSO (hQS z₀)
  obtain ⟨δ', hδ', hball'⟩ := Metric.eventually_nhds_iff.1 h0'
  set η := min δ δ' / 2
  have hη : 0 < η := half_pos (lt_min hδ hδ')
  have hηδ : η < δ := (half_lt_self (lt_min hδ hδ')).trans_le (min_le_left δ δ')
  have hηδ' : η < δ' := (half_lt_self (lt_min hδ hδ')).trans_le (min_le_right δ δ')
  have hK : ∀ s ∈ Icc (-η) (t₀ + η), φ (-s) (Q z₀) ∈ O := fun s hs => by
    by_cases hlo : s < 0
    · exact hball' (by rw [Real.dist_eq, sub_zero, abs_of_neg hlo]
                       linarith [hs.1, hηδ'])
    by_cases hhi : t₀ < s
    · exact hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hhi)]
                      linarith [hs.2, hηδ])
    exact hSO (hseg z₀ s ⟨not_lt.1 hlo, not_lt.1 hhi⟩)
  have htube : ∀ᶠ z in 𝓝 z₀, ∀ s ∈ Icc (-η) (t₀ + η), φ (-s) (Q z) ∈ O :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (continuous_swap.tendsto (z₀, s)).eventually (hopen.eventually_mem (hK s hs))
  have hσt : ∀ᶠ z in 𝓝 z₀, σ z ∈ Icc (-η) (t₀ + η) :=
    hσc.continuousAt.eventually_mem (Icc_mem_nhds
      (by rw [show σ z₀ = t₀ from hG.implicitFunction_apply_self (by simp) hinvert]
          linarith [h0 z₀])
      (by rw [show σ z₀ = t₀ from hG.implicitFunction_apply_self (by simp) hinvert]
          linarith))
  filter_upwards [hσ, htube, hσt] with z hz hzO hzt
  have hanti := strictAntiOn_backwards hφ hO hF hrate
    (convex_Icc (-η) (max (t₀ + η) (τ z))) (x := Q z) fun s hs => by
    by_cases hle : s ≤ t₀ + η
    · exact hzO s ⟨hs.1, hle⟩
    · exact hSO (hseg z s ⟨by linarith [h0 z₀],
        (le_max_iff.1 hs.2).resolve_left hle⟩)
  exact hanti.injOn ⟨by linarith [h0 z], le_max_right _ _⟩
    ⟨hzt.1, hzt.2.trans (le_max_left _ _)⟩ ((heq z).trans hz.symm)

omit [T2Space M] in
/-- Points with one value whose orbits, run backwards within the compact set, meet are equal, and
so are the times to the meeting. -/
theorem eq_of_crossing (hφ : IsFlowOf φ X) (hO : IsOpen O)
    (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 F O)
    (hrate : ∀ x ∈ O, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x (X x)) (hSO : S ⊆ O) {x y : M}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hxa : ∀ s ∈ Icc 0 a, φ (-s) x ∈ S)
    (hyb : ∀ s ∈ Icc 0 b, φ (-s) y ∈ S) (he : φ (-a) x = φ (-b) y) (hxy : F x = F y) :
    a = b ∧ x = y := by
  wlog hab : a ≤ b generalizing x y a b
  · obtain ⟨h1, h2⟩ := this hb ha hyb hxa he.symm hxy.symm (le_of_not_ge hab)
    exact ⟨h1.symm, h2.symm⟩
  have hx : φ (-(b - a)) y = x := by
    rw [show -(b - a) = a + -b by ring, hφ.map_add, ← he, ← hφ.map_add, add_neg_cancel,
      hφ.map_zero]
  have hanti := strictAntiOn_backwards hφ hO hF hrate (convex_Icc 0 b) (x := y)
    fun s hs => hSO (hyb s hs)
  have h0 : b - a = 0 := hanti.injOn ⟨sub_nonneg.2 hab, by linarith⟩ (left_mem_Icc.2 hb)
    (by simp only [hx, neg_zero, hφ.map_zero, hxy])
  exact ⟨by linarith, by rw [← hx, h0, neg_zero, hφ.map_zero]⟩

omit [T2Space M] in
/-- Two times at which an orbit, run backwards within the compact set, has one value are equal. -/
theorem time_eq_of_crossing (hφ : IsFlowOf φ X) (hO : IsOpen O)
    (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 F O)
    (hrate : ∀ x ∈ O, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x (X x)) (hSO : S ⊆ O) {x : M}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hxa : ∀ s ∈ Icc 0 a, φ (-s) x ∈ S)
    (hxb : ∀ s ∈ Icc 0 b, φ (-s) x ∈ S) (he : F (φ (-a) x) = F (φ (-b) x)) : a = b := by
  have hanti := strictAntiOn_backwards hφ hO hF hrate (convex_Icc 0 (max a b)) (x := x)
    fun s hs => by
      rcases le_max_iff.1 hs.2 with h | h
      exacts [hSO (hxa s ⟨hs.1, h⟩), hSO (hxb s ⟨hs.1, h⟩)]
  exact hanti.injOn ⟨ha, le_max_left _ _⟩ ⟨hb, le_max_right _ _⟩ he

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Smoothly timed crossings of the orbits of an immersed family with one value are immersed. -/
theorem injective_mfderiv_crossing (hφ : IsFlowOf φ X) {Q : E → M} {z₀ : E}
    (hQ : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) Q z₀)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) (𝓡 n) Q z₀))
    (hF : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) F (Q z₀)) {v₀ : ℝ} (hv₀ : ∀ᶠ z in 𝓝 z₀, F (Q z) = v₀)
    (hrate : differential (𝓡 n) 𝓘(ℝ, ℝ) F (Q z₀) (X (Q z₀)) ≠ 0) {τ : E → ℝ}
    (hτ : DifferentiableAt ℝ τ z₀) :
    Injective (mfderiv 𝓘(ℝ, E) (𝓡 n) (fun z => φ (-τ z) (Q z)) z₀) := by
  set Φ : ℝ × M → M := fun p => φ p.1 p.2
  have hΦ : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) Φ p :=
    hφ.contMDiff.mdifferentiable (by simp)
  set P : E → M := fun z => φ (-τ z) (Q z)
  have hnτ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z => -τ z) z₀ := hτ.neg.mdifferentiableAt
  have hP : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) P z₀ :=
    (hΦ _).comp (f := fun z => (-τ z, Q z)) z₀ (hnτ.prodMk hQ)
  have hQe : Q = Φ ∘ fun z => (τ z, P z) := funext fun z => by
    show Q z = φ (τ z) (φ (-τ z) (Q z))
    rw [← hφ.map_add, add_neg_cancel, hφ.map_zero]
  refine (injective_iff_map_eq_zero _).2 fun (v : E) hv => hinj ?_
  rw [map_zero]
  set p₀ : ℝ × M := (τ z₀, P z₀)
  have hp₀ : Φ p₀ = Q z₀ := (congrFun hQe z₀).symm
  have hcomp : mfderiv 𝓘(ℝ, E) (𝓡 n) Q z₀ v = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) Φ p₀
      (fderiv ℝ τ z₀ v, 0) := by
    conv_lhs => rw [hQe]
    rw [mfderiv_comp z₀ (hΦ _) (hτ.mdifferentiableAt.prodMk hP),
      mfderiv_prodMk hτ.mdifferentiableAt hP, mfderiv_eq_fderiv]
    show mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) Φ p₀
      ((fderiv ℝ τ z₀ v, mfderiv 𝓘(ℝ, E) (𝓡 n) P z₀ v) : ℝ × EuclideanSpace ℝ (Fin n)) = _
    rw [hv]
    rfl
  set L : ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) Φ p₀
  have hflow : L (1, 0) = X (Q z₀) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun s => φ s (P z₀)) (τ z₀)
        (L.comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) :=
      (hΦ p₀).hasMFDerivAt.comp (f := fun s : ℝ => (s, P z₀)) (τ z₀)
        ((hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _))
    have h2 := hφ.isIntegralCurve (P z₀) (τ z₀)
    have h := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
    exact h.trans ((one_smul ℝ (X (φ (τ z₀) (P z₀)))).trans (congrArg X hp₀))
  have hdir : mfderiv 𝓘(ℝ, E) (𝓡 n) Q z₀ v = fderiv ℝ τ z₀ v • X (Q z₀) := by
    rw [hcomp, ← hflow, ← map_smul]
    exact congrArg L (by simp)
  set c : ℝ := fderiv ℝ τ z₀ v
  set G : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := differential (𝓡 n) 𝓘(ℝ, ℝ) F (Q z₀)
  have hzero : G (c • X (Q z₀)) = 0 := by
    rw [← hdir]
    have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (F ∘ Q) z₀ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun _ => v₀) z₀ :=
      Filter.EventuallyEq.mfderiv_eq hv₀
    rw [mfderiv_comp z₀ hF hQ, mfderiv_const] at h1
    exact DFunLike.congr_fun h1 v
  rw [map_smul, smul_eq_mul, mul_eq_zero] at hzero
  rw [hdir, show c = 0 from hzero.resolve_right hrate]
  exact zero_smul ℝ _

/-- From families of points of one value of the compact set, the families of their crossings with
values depending on the first parameter: together they separate the points, and they are immersed
where the families are. -/
theorem exists_crossingFamily
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X) (hO : IsOpen O) (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 F O)
    (hrate : ∀ x ∈ O, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x (X x)) (hS : IsCompact S)
    (hSO : S ⊆ O) (hF' : ∀ x ∈ S, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ F x)
    (hinv : ∀ x ∈ S, ρ < F x → ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (-s) x ∈ S) {ι : Type*}
    {Q : ι → ℝ × E → M} {v₀ : ℝ} (hQ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × E) (𝓡 n) ∞ (Q i))
    (hQS : ∀ i z, Q i z ∈ S) (hQv : ∀ i z, F (Q i z) = v₀)
    {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) (hρR : ∀ u, ρ ≤ R u) (hRv : ∀ u, R u ≤ v₀) :
    ∃ P : ι → ℝ × E → M, (∀ i, ContMDiff 𝓘(ℝ, ℝ × E) (𝓡 n) ∞ (P i)) ∧
      (∀ i z, P i z ∈ S ∧ F (P i z) = R z.1 ∧ (R z.1 = v₀ → P i z = Q i z) ∧
        ∃ t, φ t (P i z) = Q i z) ∧
      (∀ i i' u p p', P i (u, p) = P i' (u, p') ↔ Q i (u, p) = Q i' (u, p')) ∧
      ∀ i u p, Injective (mfderiv 𝓘(ℝ, E) (𝓡 n) (fun p => Q i (u, p)) p) →
        Injective (mfderiv 𝓘(ℝ, E) (𝓡 n) (fun p => P i (u, p)) p) := by
  choose τ hτ hτz using fun i => exists_crossingTime hX hφ hO hF hrate hS hSO hF' hinv (hQ i)
    (hQS i) (hR.comp contDiff_fst) (fun z => hρR z.1) (fun z => (hRv z.1).trans_eq (hQv i z).symm)
  refine ⟨fun i z => φ (-τ i z) (Q i z),
    fun i => hφ.contMDiff.comp ((hτ i).neg.contMDiff.prodMk (hQ i)), fun i z => ?_,
    fun i i' u p p' => ⟨fun e => ?_, fun e => ?_⟩, fun i u p hinj => ?_⟩
  · obtain ⟨h0, hseg, hval⟩ := hτz i z
    refine ⟨hseg _ (right_mem_Icc.2 h0), hval, fun hv => ?_, τ i z, hφ.apply_neg _ _⟩
    have e : τ i z = 0 := time_eq_of_crossing hφ hO hF hrate hSO h0 le_rfl hseg
      (fun s hs => hseg s ⟨hs.1, hs.2.trans h0⟩)
      (hval.trans (by simp only [comp_apply, hv, neg_zero, hφ.map_zero, hQv i z]))
    simp [e, hφ.map_zero]
  · exact (eq_of_crossing hφ hO hF hrate hSO (hτz i (u, p)).1 (hτz i' (u, p')).1
      (hτz i (u, p)).2.1 (hτz i' (u, p')).2.1 e ((hQv _ _).trans (hQv _ _).symm)).2
  · have h1 := hτz i' (u, p')
    rw [← e] at h1
    have et : τ i (u, p) = τ i' (u, p') := time_eq_of_crossing hφ hO hF hrate hSO
      (hτz i (u, p)).1 h1.1 (hτz i (u, p)).2.1 h1.2.1 ((hτz i (u, p)).2.2.trans h1.2.2.symm)
    show φ (-τ i (u, p)) (Q i (u, p)) = φ (-τ i' (u, p')) (Q i' (u, p'))
    rw [et, e]
  · exact injective_mfderiv_crossing hφ (Q := fun p => Q i (u, p))
      (((hQ i).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable (by simp) p)
      hinj ((hF' _ (hQS _ _)).mdifferentiableAt (by simp))
      (Eventually.of_forall fun q => hQv i (u, q)) (hrate _ (hSO (hQS _ _))).ne'
      (((hτ i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p)

end HandleCalculus

end
