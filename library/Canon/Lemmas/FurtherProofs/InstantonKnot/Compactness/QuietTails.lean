/-
Limits of approximate solutions of the perturbed equation which lose nothing on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Limits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Concentration
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Fill
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.RestrictLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ShrinkingNeighbourhoods

/-!
# Families with quiet tails

A family of approximate solutions of the perturbed equation of anti-self-duality is considered along
an ultrafilter.  Far out on the ends its members are close to the models.  Then they converge to a
solution modulo gauge transformations, after they are changed near the finitely many points at which
their energy concentrates.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.HasQuietTails P τ 𝓑 l A`: the family `A` loses nothing
  on the ends.
* `FurtherProofs.InstantonKnot.Perturbation.IsQuietLimit P τ ε l A S B`: the set `S` and the
  limit `B`.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.HasQuietEnds.exists_isQuietLimit`: such families have
  a limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M (3 + 1)} {F : QuaternionBundle T} {τ : M → ℝ} {P : Perturbation F}
  {𝓠 : Set (Perturbation F)} {𝓑 : Set (M → FormSpace)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- Gauge transformations of the transform of a connection. -/
theorem QuaternionBundle.gaugeTransform_inv_mul {A A' : M → FormSpace} {u w : M → ℍ[ℝ]} {x : M}
    (hu : F.IsSmoothAt u x) (h0 : u x ≠ 0) (hw : F.IsSmoothAt w x)
    (h : A' x = F.gaugeTransform u A x) :
    F.gaugeTransform ((fun y => (u y)⁻¹) * w) A' x = F.gaugeTransform w A x := by
  have hc {v : M → ℍ[ℝ]} {C D : M → FormSpace} (h : C x = D x) :
      F.gaugeTransform v C x = F.gaugeTransform v D x := by
    simp only [QuaternionBundle.gaugeTransform, h]
  have hi : F.IsSmoothAt (fun y => (u y)⁻¹) x := QuaternionBundle.isSmoothAt_inv hu h0
  have h1 : (u * fun y => (u y)⁻¹) =ᶠ[𝓝 x] 1 := by
    filter_upwards [hu.continuousAt_norm.eventually_ne (norm_ne_zero_iff.2 h0)] with y hy
    exact mul_inv_cancel₀ (norm_ne_zero_iff.1 hy)
  rw [QuaternionBundle.gaugeTransform_mul_apply hi.isDiffAt hw.isDiffAt (inv_ne_zero h0)]
  refine hc ((hc h).trans ?_)
  rw [← QuaternionBundle.gaugeTransform_mul_apply hu.isDiffAt hi.isDiffAt h0,
    QuaternionBundle.gaugeTransform_congr h1, QuaternionBundle.gaugeTransform_one]

/-- Transforms of connections which are close to the models are close to them. -/
theorem QuaternionBundle.IsQuiet.of_gaugeTransform {A A' : M → FormSpace} {U : Set M} {δ : ℝ≥0}
    (h : F.IsQuiet 𝓑 A U δ) (hU : MeasurableSet U) {u : M → ℍ[ℝ]}
    (hu : ∀ x ∈ U, (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ A' x = F.gaugeTransform u A x) :
    F.IsQuiet 𝓑 A' U δ := by
  obtain ⟨B, hB, w, h1, h2⟩ := h
  have h0 : ∀ x ∈ U, u x ≠ 0 := fun x hx => norm_ne_zero_iff.1 ((hu x hx).1.2.trans_ne one_ne_zero)
  have h3 : ∀ x ∈ U, F.gaugeTransform ((fun y => (u y)⁻¹) * w) A' x = F.gaugeTransform w A x :=
    fun x hx => QuaternionBundle.gaugeTransform_inv_mul (hu x hx).1.1 (h0 x hx) (h1 x hx).1
      (hu x hx).2
  refine ⟨B, hB, (fun y => (u y)⁻¹) * w, fun x hx => ⟨?_, ?_, ?_⟩, fun p hp => ?_⟩
  · exact QuaternionBundle.isSmoothAt_mul (QuaternionBundle.isSmoothAt_inv (hu x hx).1.1 (h0 x hx))
      (h1 x hx).1
  · rw [Pi.mul_apply, norm_mul, norm_inv, (hu x hx).1.2, (h1 x hx).2.1, inv_one, one_mul]
  · rw [h3 x hx]
    exact (h1 x hx).2.2
  · refine (eLpNorm_congr_ae ((ae_restrict_mem hU).mono fun x hx => ?_)).trans_le (h2 p hp)
    simp only [h3 x hx]

/-- **Far out a changed connection solves the same equation.** -/
theorem Perturbation.HasQuietEnds.exists_forall_isCut [BoundarylessManifold I M]
    (hQ : P.HasQuietEnds 𝓠 τ 𝓑) (hτ : Continuous τ) (R : ℝ) : ∃ R', R ≤ R' ∧ ∀ Q ∈ 𝓠,
      ∀ (A A' : M → FormSpace) (Z : Set M) (η : ℝ≥0∞), F.IsConnection A →
      F.IsCut (F.endDensity τ) P.equation A A' Z η → (∀ x ∈ Z, τ x ≤ R) → ∀ x, R' < τ x →
        Q.equation A x = 0 → Q.equation A' x = 0 := by
  obtain ⟨R', hR'⟩ := hQ.exists_toFun_eq R
  refine ⟨max R R', le_max_left _ _, fun Q hQ' A A' Z η hA h hZ x hx h0 => ?_⟩
  obtain ⟨u, hu⟩ := h.exists_gauge
  have huR : ∀ x, R < τ x → _ := fun x hx => hu x fun hxZ => (hZ x hxZ).not_gt hx
  have h1 := hR' Q hQ' A A' u hA h.isConnection huR x ((le_max_right _ _).trans_lt hx)
  have hxU : R < τ x := (le_max_left _ _).trans_lt hx
  have h2 (i : Fin 3) : F.selfDualCurvature A' i x = (u x)⁻¹ * F.selfDualCurvature A i x * u x := by
    rw [← QuaternionBundle.selfDualCurvature_gaugeTransform (hA.1.isDiffAt x) (huR x hxU).1.1
      (norm_ne_zero_iff.1 ((huR x hxU).1.2.trans_ne one_ne_zero))]
    simp only [QuaternionBundle.selfDualCurvature, QuaternionBundle.curvature_congr
      (eventually_of_mem ((isOpen_lt continuous_const hτ).mem_nhds hxU) fun y hy => (huR y hy).2)]
  ext i : 1
  have h3 (i : Fin 4) : Q.equation A' x i = (u x)⁻¹ * Q.equation A x i * u x := by
    refine (congrArg (_ + ·) (h1 i)).trans ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [equation, selfDualForm]
    · simp [equation, selfDualForm, h2, mul_add, add_mul]
  rw [h3, h0]
  simp

/-- The family `A` loses nothing on the ends: far out its members are close to the models, and they
solve the equation up to errors which tend to zero. -/
structure Perturbation.HasQuietTails (P : Perturbation F) (τ : M → ℝ) (𝓑 : Set (M → FormSpace))
    {ι : Type*} (l : Filter ι) (A : ι → M → FormSpace) : Prop where
  exists_isQuiet (δ : ℝ≥0) : 0 < δ → ∃ t, ∀ᶠ n in l, F.IsQuiet 𝓑 (A n) {x | t < τ x} δ
  exists_eq : ∀ᶠ n in l, ∃ R, ∀ x, R < τ x → P.equation (A n) x = 0
  exists_tendsto : ∃ t, ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun n =>
    eLpNorm (P.equation (A n)) p (T.volume.restrict {x | t < τ x})) l (𝓝 0)

/-- The connections `A n` converge to the solution `B` modulo gauge transformations, after they are
changed near the points of `S`, at which their energy concentrates. -/
structure Perturbation.IsQuietLimit (P : Perturbation F) (τ : M → ℝ) (ε : ℝ) {ι : Type*}
    (l : Filter ι) (A : ι → M → FormSpace) (S : Set M) (B : M → FormSpace) : Prop extends
    F.IsConcentration τ ε l A S where
  isSolution : F.IsSolution P.toFun B
  exists_norm_le : ∃ K : ℝ, ∀ x, ‖B x‖ ≤ K
  exists_hasGap : ∃ C, F.HasGap B C
  exists_isCutNear : ∀ δ : ℝ≥0∞, 0 < δ → ∀ W ∈ 𝓝ˢ S, ∃ K Z, IsCompact K ∧ S ⊆ interior Z ∧
    Z ⊆ W ∧ ∀ᶠ n in l, ∃ A', P.IsCutNear τ (A n) A' B Z K δ

/-- Solutions with little energy far out lose nothing on the ends. -/
theorem Perturbation.HasQuietEnds.exists_hasQuietTails (hQ : P.HasQuietEnds 𝓠 τ 𝓑)
    (hτ : Continuous τ) :
    ∃ ε₁ : ℝ≥0, 0 < ε₁ ∧ ∀ {ι : Type*} {l : Filter ι} {A : ι → M → FormSpace},
      (∀ n, F.IsConnection (A n)) →
      (∃ t, ∀ᶠ n in l, ∃ Q ∈ 𝓠, ∀ x, t < τ x → Q.equation (A n) x = 0) →
      (∃ t, ∀ᶠ n in l, ∫⁻ y in {x | t < τ x}, F.endDensity τ (A n) y ∂T.volume ≤ ε₁) →
        P.HasQuietTails τ 𝓑 l A := by
  obtain ⟨ε₁, hε₁, hQ₁⟩ := hQ.exists_isQuiet
  refine ⟨ε₁, hε₁, fun {ι l A} hA ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ => ?_⟩
  have hquiet : ∀ δ : ℝ≥0, 0 < δ → ∃ t, t₁ ≤ t ∧ ∀ s ≥ t, ∀ᶠ n in l,
      F.IsQuiet 𝓑 (A n) {x | s < τ x} δ := fun δ hδ => by
    obtain ⟨r, hr⟩ := hQ₁ δ hδ
    refine ⟨max t₁ (max r (max t₁ t₂ + r)), le_max_left _ _, fun s hs => ?_⟩
    have h1 : max t₁ t₂ ≤ s - r := by
      linarith [(le_max_right _ _).trans ((le_max_right t₁ _).trans hs)]
    filter_upwards [ht₁, ht₂] with n ⟨Q, hQ', hn⟩ hn'
    exact hr Q hQ' (A n) s (hA n) ((le_max_left _ _).trans ((le_max_right _ _).trans hs))
      (fun x hx => hn x (((le_max_left _ _).trans h1).trans_lt hx)) ((lintegral_mono_set fun x hx =>
        ((le_max_right _ _).trans h1).trans_lt hx).trans hn')
  -- they solve the equation for the perturbation of the limit
  obtain ⟨t, ht⟩ : ∃ t, ∀ᶠ n in l, ∀ x, t < τ x → P.equation (A n) x = 0 := by
    obtain ⟨δ, hδ, r, hr⟩ := hQ.exists_toFun_eq_of_isQuiet
    obtain ⟨t, ht, htn⟩ := hquiet δ hδ
    refine ⟨max r t + |r|, ?_⟩
    filter_upwards [ht₁, htn _ (le_max_right r t)] with n ⟨Q, hQ', hn⟩ hn' x hx
    have h1 := hr Q hQ' (A n) _ (hA n) (le_max_left _ _) hn' x (by linarith [le_abs_self r])
    have h2 := hn x (by linarith [le_max_right r t, abs_nonneg r])
    rw [equation, Pi.add_apply, h1] at h2
    exact h2
  refine ⟨fun δ hδ => (hquiet δ hδ).imp fun t ht => ht.2 t le_rfl, ht.mono fun n hn => ⟨t, hn⟩,
    t, fun p _ => tendsto_nhds_of_eventually_eq (ht.mono fun n hn => ?_)⟩
  exact (eLpNorm_congr_ae ((ae_restrict_mem (isOpen_lt continuous_const hτ).measurableSet).mono
    hn)).trans eLpNorm_zero

/-- Without bubbles the connections themselves converge. -/
theorem Perturbation.IsQuietLimit.exists_isClose {ε : ℝ} {ι : Type*} {l : Filter ι}
    {A : ι → M → FormSpace} {B : M → FormSpace} (h : P.IsQuietLimit τ ε l A ∅ B) {δ : ℝ≥0∞}
    (hδ : 0 < δ) : ∃ K, IsCompact K ∧ ∀ᶠ n in l,
      ∃ g ∈ F.gaugeGroup, T.IsClose K (F.gaugeTransform g (A n)) B δ := by
  obtain ⟨K, Z, hK, -, hZ, hn⟩ := h.exists_isCutNear δ hδ ∅ (by simp)
  obtain rfl := subset_empty_iff.1 hZ
  refine ⟨K, hK, hn.mono fun n ⟨A', hA'⟩ => ?_⟩
  obtain ⟨u, hu⟩ := hA'.exists_gauge
  have hu' : u ∈ F.gaugeGroup := ⟨MetricBundle.isSmooth_iff.2 fun x => (hu x id).1.1, fun x =>
    (hu x id).1.2⟩
  obtain ⟨g, hg, h⟩ := hA'.exists_isClose
  exact ⟨u * g, mul_mem hu' hg, by rwa [QuaternionBundle.gaugeTransform_mul hu' hg,
    ← funext fun x => (hu x id).2]⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {Φ : κ → T.End J}

/-- **Families which lose nothing on the ends** have a limit. -/
theorem Perturbation.HasQuietEnds.exists_isQuietLimit (hQ : P.HasQuietEnds 𝓠 τ 𝓑)
    (hΦ : IsEndSystem τ Φ) (hE₄ : finrank ℝ E = 4) {N : ℝ}
    (hN : F.imaginaryForms.IsCurvatureBound N) {ε₀ : ℝ} {ι : Type*} {l : Ultrafilter ι}
    {A : ι → M → FormSpace} (h : P.IsApproximateSolution 𝓠 τ ε₀ l A)
    (hq : P.HasQuietTails τ 𝓑 l A) {S : Set M} (hS : F.IsConcentration τ ε₀ l A S)
    (hx : ∀ x ∈ S, F.HasOuterExtension x) : ∃ B, P.IsQuietLimit τ ε₀ l A S B := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hτc : Continuous τ := hΦ.contMDiff.continuous
  have hD := F.isEnergyPart_endDensity τ
  have hA := h.isConnection
  have hE := hS.exists_lintegral_le
  obtain ⟨C, hC⟩ := h.exists_energy_le
  obtain ⟨Λ, hΛ⟩ := h.exists_forall
  obtain ⟨b, hb⟩ := (hS.finite.image τ).bddAbove
  obtain ⟨R', hbR', hR'⟩ := hQ.exists_forall_isCut hτc (b + 1)
  obtain ⟨δ₁, hδ₁, r₁, hr₁⟩ := hQ.exists_toFun_eq_of_isQuiet
  obtain ⟨Q, hQ'⟩ : 𝓠.Nonempty := by
    obtain ⟨t₁, ht₁⟩ := h.exists_eq
    obtain ⟨n, Q, hQ', -⟩ := (ht₁ 0).exists
    exact ⟨Q, hQ'⟩
  -- the times after which the connections are close to the models
  set η : ℕ → ℝ≥0 := fun m => (1 / 2) ^ m
  have hη0 : ∀ m, 0 < η m := fun m => by positivity
  have hη : Tendsto η atTop (𝓝 0) := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by rw [← NNReal.coe_lt_coe]; norm_num)
  choose t ht using fun m => hq.exists_isQuiet (η m) (hη0 m)
  obtain ⟨t₁, ht₁⟩ := hq.exists_isQuiet δ₁ hδ₁
  have hk : ∀ δ : ℝ≥0, ∃ k, ∀ m, η m ≤ δ → k ≤ m ∧ η k ≤ δ := fun δ => by
    classical
    by_cases h : ∃ m, η m ≤ δ
    · exact ⟨Nat.find h, fun m hm => ⟨Nat.find_min' h hm, Nat.find_spec h⟩⟩
    · exact ⟨0, fun m hm => absurd ⟨m, hm⟩ h⟩
  choose k hk using hk
  -- the sets on which the connections are changed
  obtain ⟨W, hWS, hWV, hWx⟩ := PropertyP.exists_seq_nhdsSet hS.finite
  choose Z hSZ hZW hZ using fun m => QuaternionBundle.exists_isCut_of_finite (l := l) (η := η m)
    (W := W m ∩ {x | τ x < b + 1}) P hD hA hS.finite hx (fun x _ => hS.exists_lintegral_sdiff_le x)
    (fun x hx => (hΛ x (hE x hx)).imp fun V h => ⟨h.1, h.2.1⟩) (ENNReal.coe_pos.2 (hη0 m))
    (inter_mem (hWS m) ((isOpen_lt hτc continuous_const).mem_nhdsSet.2 fun x hx =>
      (hb (mem_image_of_mem τ hx)).trans_lt (lt_add_one b)))
  have hcut : ∀ m, ∀ᶠ n in l, ∃ A', F.IsCut (F.endDensity τ) P.equation (A n) A' (Z m) ↑(η m) ∧
      (∀ δ, η m ≤ δ → F.IsQuiet 𝓑 A' {x | max (b + 1) (t (k δ)) < τ x} δ) ∧
      ∃ R, ∀ x, R < τ x → P.equation A' x = 0 := by
    intro m
    filter_upwards [hZ m, (eventually_all_finite (finite_Iic m)).2 fun j _ => ht j, hq.exists_eq,
      ht₁] with n ⟨A', hA'⟩ hn ⟨R, hR⟩ hn₁
    have hZt : ∀ x ∈ Z m, τ x ≤ b + 1 := fun x hx => (hZW m hx).2.le
    obtain ⟨u, hu⟩ := hA'.exists_gauge
    have hquiet : ∀ {δ : ℝ≥0} {s : ℝ}, F.IsQuiet 𝓑 (A n) {x | s < τ x} δ → ∀ s', b + 1 ≤ s' →
        s ≤ s' → F.IsQuiet 𝓑 A' {x | s' < τ x} δ := fun h s' hs hs' =>
      (h.mono (fun x hx => hs'.trans_lt hx) le_rfl).of_gaugeTransform
        (isOpen_lt continuous_const hτc).measurableSet fun x hx => hu x fun hxZ =>
          ((hZt x hxZ).trans hs).not_gt hx
    refine ⟨A', hA', fun δ hδ => ?_, max (max R R') (max (b + 1) (max r₁ t₁) + |r₁|),
      fun x hx => ?_⟩
    · exact (hquiet (hn _ (hk δ m hδ).1) _ (le_max_left _ _) (le_max_right _ _)).mono subset_rfl
        (hk δ m hδ).2
    · obtain ⟨⟨h1, h2⟩, h3⟩ := (max_lt_iff.1 hx).imp max_lt_iff.1 id
      set s := max (b + 1) (max r₁ t₁)
      have hs : r₁ ≤ s := (le_max_left _ _).trans (le_max_right _ _)
      have hs' : t₁ ≤ s := (le_max_right _ _).trans (le_max_right _ _)
      have hsx : s + r₁ < τ x := (add_le_add_right (le_abs_self r₁) s).trans_lt h3
      have h4 := hr₁ Q hQ' (A n) s (hA n) hs (hn₁.mono (fun y hy => hs'.trans_lt hy) le_rfl) x hsx
      have h5 := hr₁ Q hQ' A' s hA'.isConnection hs (hquiet hn₁ s (le_max_left _ _) hs') x hsx
      have h6 := hR' Q hQ' (A n) A' (Z m) _ (hA n) hA' hZt x h2 (by
        rw [Perturbation.equation, Pi.add_apply, h4]
        exact hR x h1)
      rw [Perturbation.equation, Pi.add_apply, h5] at h6
      exact h6
  -- the error of the equation off these sets
  obtain ⟨t₂, ht₂⟩ := hq.exists_tendsto
  have herr : ∀ m, ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun n =>
      eLpNorm (P.equation (A n)) p (T.volume.restrict (interior (Z m))ᶜ)) l (𝓝 0) := by
    intro m p hp
    have hp1 := PropertyP.one_le_and_ne_top hp
    have h1 := PropertyP.tendsto_eLpNorm_restrict hp1.1 hp1.2
      ((hΦ.isCompact_le t₂).inter_right isOpen_interior.isClosed_compl) fun x hx =>
        (hΛ x (hE x fun hxS => hx.2 (hSZ m hxS))).imp fun V h => ⟨h.1, h.2.2 p hp⟩
    have h2 := h1.add (ht₂ p hp)
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => (eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx => ?_) le_rfl)).trans
        (PropertyP.eLpNorm_restrict_union_le hp1.1 hp1.2 _ _ _)
    exact (le_or_gt (τ x) t₂).imp (fun h => ⟨h, hx⟩) id
  obtain ⟨B, hB, hBb, hBg, hBc⟩ := hQ.exists_isCutNear hΦ hE₄ hN hA hC hS.finite (fun x hx ε hε =>
      (hE x hx ε hε).imp fun V h => ⟨h.1, h.2.mono fun n hn =>
        (lintegral_mono fun y => hD.le (A n) y).trans hn⟩)
    (fun x hx => (hΛ x (hE x hx)).imp fun V h => ⟨h.1, h.2.1⟩) herr hSZ
    (fun x hx => (hWx x hx).imp fun V h => ⟨h.1, h.2.mono fun m hm =>
      hm.mono_right ((hZW m).trans inter_subset_left)⟩) hη hcut
  refine ⟨B, hS, hB, hBb, hBg, fun ε hε V hV => ?_⟩
  obtain ⟨K, hK, hKm⟩ := hBc ε hε
  obtain ⟨m, hm, hm1⟩ := (hKm.and_eventually (hWV V hV)).exists
  exact ⟨K, Z m, hK, hSZ m, (hZW m).trans (inter_subset_left.trans hm1), hm.mono fun n hn =>
    hn.imp fun A' h => h.1⟩

end FurtherProofs.InstantonKnot
