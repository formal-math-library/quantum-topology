/-
The data which commute with automorphisms are ample.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.ContinuationClass
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Series
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Slices

/-!
# Regular data which commute with automorphisms

Let automorphisms of the bundle over a four-dimensional orbifold with ends be free symmetries of the
slices far out.  Solutions with regular limits have slices which no automorphism keeps, up to gauge
transformations.  So perturbations which commute with the automorphisms make the equations regular.

## Main results

* `FurtherProofs.Orbifold.Family.isUniversallyRegular_of_isFreeSymmetry`: variable perturbations
  which commute with automorphisms of the slices.
* `FurtherProofs.Orbifold.Family.IsIn.exists_isRegularTo_of_isSymmetry`: regular families.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetry.isAmple`: **the kept data are ample.**
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {R : ℝ}

omit [SigmaCompactSpace M] [Finite κ] in
/-- **A solution** is one for the metric of its parameter. -/
private theorem Family.exists_isSolution_stretch {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Family F Λ} {l : Λ}
    {A : M → FormSpace} {c : Λ → (M → FormSpace) → Φ} (hz : (P.problem c).IsSolution (l, A))
    (hR : 0 ≤ R)
    (h1 : ∀ x, R < W.time x → (P.metric l).toFun x = 1) {x : ∀ k, (N k).CriticalClass}
    (hx : A ∈ W.withLimits x) : ∃ Q : (M → FormSpace) → M → FormSpace,
      (F.stretch (P.metric l)).IsSolution Q ((P.metric l).components A) ∧
      (P.metric l).components A ∈ (W.stretch hR h1).withLimits x ∧ ∀ k t, 0 < ε k * t →
        ((W.stretch hR h1).toEnd k).slice ((P.metric l).components A) t =
          (W.toEnd k).slice A (t + ε k * R) ∧ ∀ y,
        Q ((P.metric l).components A) (((W.stretch hR h1).endAt k).map (t, y)) =
          P.term l A ((W.endAt k).map (t + ε k * R, y)) := by
  set e := (P.problem c).transferRebase P.isCompact_core fun _ => P.metric_eq_one l
  have hz' : ((P.rebase l).problem fun l' B => c l' ((P.metric l).inv.components B)).IsSolution
      (l, (P.metric l).components A) :=
    (P.problem c).transferRebase_field P.isCompact_core (fun _ => P.metric_eq_one l) A ▸
      (e.isomorphism.isSolution_iff l A).2 hz
  obtain ⟨Q, -, hQ, -, -⟩ := (P.rebase l).exists_perturbation l
  refine ⟨Q.toFun, isSolution_of_metric_eq_one (P.rebase_metric_self l) hQ hz',
    (W.mem_withLimits_stretch hR h1 hz.isField.1 x).2 hx, fun k t ht =>
      ⟨W.slice_stretch hR _ _ ht, fun y => ?_⟩⟩
  rw [hQ]
  exact congrArg (fun B => P.term l B _) ((P.metric l).components_inv A)

/-- **Perturbations which commute with automorphisms of the slices** make equations with unique
continuation from some ends regular, if these automorphisms are free symmetries on these ends. -/
theorem Family.isUniversallyRegular_of_isFreeSymmetry {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {O : Set Λ} (hR0 : 0 ≤ R)
    {κ₀ : Set κ} (hP : ∀ l ∈ O, (P.metric l, P.term l) ∈ W.continuationData R κ₀)
    (hc : ∀ x ∈ P.core, W.time x ≤ R)
    (hs : ∀ k, (W.toEnd k).IsSliceTermAfter P.fixedTerm.toFun R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) {Γ : κ → Type*}
    {u : ∀ k, Γ k → (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : ∀ k, Γ k → (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {hu : ∀ k g, (N k).bundle.IsTurn (N k).bundle (u k g) (c k g)}
    (hf : ∀ k ∈ κ₀, ∀ g, (N k).IsFreeSymmetry (hu k g)) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : PerturbationSpace F X} {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)}
    (hD : D.IsDetecting W 𝓣 R) (hk𝓣 : ∀ k, ∀ S ∈ 𝓣 k, ∀ g, (hu k g).Keeps S.toFun)
    (hd : ∀ k ∈ κ₀, ∀ a, (N k).bundle.IsConnection a →
      (∀ ψ, (N k).bundle.IsTest ψ → (N k).bundle.covForm a ψ = 0 → ψ = 0) →
        (∀ g, (N k).bundle.IsGaugeEquivalent ((hu k g).carry a) a → (hu k g).IsInner) →
          SliceTerm.DetectsAt (𝓣 k) a) : P.IsUniversallyRegular D W O := by
  refine isUniversallyRegular_of_detectsAt hP ⟨R, hs⟩ (fun _ _ => hasSliceTerms hR0 hc hs) hM hN
    hD ?_
  rintro β hβ ⟨⟨l, w⟩, A⟩ hz hl ⟨x, hx⟩ k hk t ht
  have hD𝓣 (S : SliceTerm (N k).bundle) (hS : S ∈ insert (N k).term (𝓣 k)) (g) :
      (hu k g).Keeps S.toFun := by
    rcases hS with rfl | hS
    exacts [(hf k hk g).keeps, hk𝓣 k S hS g]
  have hz' := (isSolution_withTerms_iff hβ).2 hz
  have h2 (x : M) (hx : R < W.time x) : (P.metric l).toFun x = 1 :=
    P.metric_eq_one l fun h => (hc x h).not_gt hx
  obtain ⟨Q', hQ', hx', hs'⟩ := exists_isSolution_stretch (W := W) hz' hR0 h2 hx
  obtain ⟨S, C, hS⟩ := exists_eq_tsum_withTerms (l := l) (w := w) hβ hR0 hc hD (hs k)
  have ht' (s : ℝ) : ε k * (s + ε k * R) = ε k * s + R := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  have h3 : 0 < ε k * (t - ε k * R) := by
    have := ht' (t - ε k * R)
    rw [sub_add_cancel] at this
    linarith
  have h4 := (hs' k _ h3).1
  rw [sub_add_cancel] at h4
  have ha : (N k).bundle.IsConnection ((W.toEnd k).slice A t) :=
    (W.toEnd k).isConnection_slice hz'.isField.1 (hR0.trans_lt ht)
  have h5 (s : ℝ) (h0 : 0 < ε k * s) : R < ε k * (s + ε k * R) := by
    rw [ht']
    linarith
  refine hd k hk _ ha (fun ψ hψ h0 => ?_) fun g hg => ?_
  · refine QuaternionBundle.Ends.eq_zero_of_covForm_slice hQ' hx' (hN k) le_rfl (C := C)
      (fun s h0 => ?_) h3 hψ (h4 ▸ h0)
    obtain ⟨c, -, h6, h7, h8⟩ := hS _ (h5 s h0)
    refine ⟨_, ?_, fun y => ((hs' k s h0).2 y).trans (h8 A hz'.isField.1 y)⟩
    rw [(hs' k s h0).1]
    exact fun ψ hψ => (QuaternionBundle.hasSymmetries_tsum S h6 ((W.toEnd k).isConnection_slice
      hz'.isField.1 (hR0.trans_lt (h5 s h0))) ψ hψ).trans
        (mul_le_mul' (ENNReal.coe_le_coe.2 h7) le_rfl)
  · obtain ⟨B, hB⟩ := Quotient.exists_rep (x k)
    refine (hf k hk g).isInner B.2
      (QuaternionBundle.Ends.isGaugeEquivalent_carry_of_slice hQ' hx' le_rfl (C := C) (hu k g)
        (fun s h0 => ?_) h3 (by rwa [h4]) hB)
    obtain ⟨c, h9, h6, h7, h8⟩ := hS _ (h5 s h0)
    refine ⟨_, (hu k g).keeps_tsum S fun m => (h9 m).imp id fun h => hD𝓣 _ h g,
      fun a ha v hv => SliceTerm.tsum_toFun_gaugeTransform S ha hv, fun a b ha hb =>
        (SliceTerm.eLpNorm_tsum_toFun_sub_le S h6 ha hb).trans
          (mul_le_mul' (ENNReal.coe_le_coe.2 h7) le_rfl),
      fun y => ((hs' k s h0).2 y).trans ((h8 A hz'.isField.1 y).trans ?_)⟩
    rw [(hs' k s h0).1]

variable {Γ : Type*} {U : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : Γ → M → FormSpace}
  {h : ∀ g, F.IsTurn F (U g) (b g)} {u : Γ → ∀ k, (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : Γ → ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {hu : ∀ g k, (N k).bundle.IsTurn (N k).bundle (u g k) (c g k)} {Q : Perturbation F}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

omit [SigmaCompactSpace M] [Finite κ] [T2Space M] in
/-- The perturbations in a detecting space commute with the automorphisms if the slice terms do. -/
theorem QuaternionBundle.Ends.IsSymmetry.keeps_perturbation_of_isDetecting
    (hW : W.IsSymmetry U hu R) (h : ∀ g, F.IsTurn F (U g) (b g)) {R' : ℝ} (hR : R ≤ R') {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {D : PerturbationSpace F X}
    {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} (hD : D.IsDetecting W 𝓣 R')
    (hk𝓣 : ∀ k, ∀ S ∈ 𝓣 k, ∀ g, (hu g k).Keeps S.toFun) (w : X) (g : Γ) :
    (h g).Keeps (D.perturbation w).toFun :=
  hW.keeps_perturbation h hR (fun _ hx => hD.lt_time hx) (fun k => by
    obtain ⟨S, φ, -, -, -, h6, h7⟩ := hD.exists_isWeightedTerm k
    exact ⟨S, φ, fun i => (h6 i).imp id fun h g => hk𝓣 k _ h g, h7⟩) w g

/-- **Regular families of kept data**, near a given family and with the same metrics. -/
theorem Family.IsIn.exists_isRegularTo_of_isSymmetry {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
    (hP : P.IsIn W Q (𝒟 ∩ QuaternionBundle.keptData h)) (hW : W.IsSymmetry U hu R)
    (h𝒟 : W.IsContinuationClass 𝒟 R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧
      (∀ S ∈ 𝓣, ∀ g, (hu g k).Keeps S.toFun) ∧ ∀ a, (N k).bundle.IsConnection a →
        (∀ ψ, (N k).bundle.IsTest ψ → (N k).bundle.covForm a ψ = 0 → ψ = 0) →
        (∀ g, (N k).bundle.IsGaugeEquivalent ((hu g k).carry a) a → (hu g k).IsInner) →
          SliceTerm.DetectsAt 𝓣 a)
    {O V : Set Λ} (hO : IsOpen O) (hOc : IsCompact (closure O)) (hV : IsOpen V)
    (hOV : frontier O ⊆ V) {k : ℤ} (hk : k ≤ 1) (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} k) :
    ∃ P' : Family F Λ, P'.IsIn W Q (𝒟 ∩ QuaternionBundle.keptData h) ∧
      (∀ l, P'.metric l = P.metric l) ∧ (∃ K ⊆ O, IsCompact K ∧ ∀ l ∉ K, P'.AgreesAt l P l) ∧
        ∀ x, (P'.problem fun _ _ => ()).IsRegularTo
          {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure O} k := by
  obtain ⟨R₁, hR₁⟩ := (P.isCompact_core.image W.isEndSystem.contMDiff.continuous).bddAbove
  obtain ⟨R₂, hR₂⟩ := hP.isAdapted
  obtain ⟨R', hR, hRR₁, hRR₂⟩ : ∃ R', R ≤ R' ∧ R₁ ≤ R' ∧ R₂ ≤ R' :=
    ⟨max R (max R₁ R₂), by simp, by simp, by simp⟩
  choose 𝓣 h𝓣 hk𝓣 hd using h𝓣
  obtain ⟨D, hD⟩ := W.exists_isDetecting h𝓣 R'
  have h1 : P.IsUniversallyRegular D W O :=
    isUniversallyRegular_of_isFreeSymmetry (hW.nonneg.trans hR)
      (fun l _ => QuaternionBundle.Ends.continuationData_mono hR (h𝒟.subset (hP.mem l).1))
        (fun x hx => (hR₁ ⟨x, hx, rfl⟩).trans hRR₁)
          (fun k A hA t y ht => hR₂ k A hA t y (hRR₂.trans_lt ht)) hM hN
            (fun k _ g => hW.isFreeSymmetry g k) hD hk𝓣 fun k _ => hd k
  obtain ⟨S, hS, hS', h0, ⟨K, hKO, hK, hKS⟩, h2⟩ := hP.toIsOver.exists_isRegularTo hD.isLocalOver hM
    hN hO hOc hV hOV h1 hk hr
  refine ⟨S.comp (f := fun l => (l, ((0 : ℕ) + 1 : ℝ)⁻¹)) (by fun_prop), ⟨hS.comp _, fun l => ?_⟩,
    fun l => (hS' _).1, ⟨K, hKO, hK, fun l hl => hKS l hl _⟩, h2 0⟩
  obtain ⟨h3, a, w, h4⟩ := hS' (l, ((0 : ℕ) + 1 : ℝ)⁻¹)
  show (S.metric _, S.term _) ∈ _
  rw [h3, show S.term _ = fun A => P.term l A + (a • D.perturbation w).toFun A from funext h4]
  refine ⟨h𝒟.add_mem (hP.mem l).1
    (fun x hx => hR.trans (hD.lt_time hx).le)
      (((QuaternionBundle.Ends.isLate_of_isDetecting hD w).const_smul a).mono fun x hx =>
        hx.trans_le hR), fun g A hA x => ?_⟩
  have h5 := hW.keeps_perturbation_of_isDetecting h hR hD hk𝓣 w g A hA x
  refine (congrArg₂ (· + ·) ((hP.mem l).2 g A hA x) (congrArg (a • ·) h5)).trans ?_
  rw [← map_smul, ← map_add]
  rfl

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Kept data are joined by paths of kept data. -/
theorem Perturbation.IsPathClosed.inter_keptData (hQ : Q.IsPathClosed 𝒟)
    (hQ' : ∀ g, (h g).Keeps Q.toFun) : Q.IsPathClosed (𝒟 ∩ QuaternionBundle.keptData h) where
  switch_mem {G τ τ' c} hτ hc h1 := ⟨hQ.switch_mem hτ.1 hc h1, fun g A hA x => by
    have h2 : τ ((h g).carry A) x = formMap 1 ((U g x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (τ A x) :=
      hτ.2 g A hA x
    show τ' _ x = formMap 1 _ (τ' A x)
    rw [h1, h1, h2, hQ' g A hA x, ← map_sub, ← map_smul, ← map_add]⟩
  shrink_mem hτ hc h1 := ⟨hQ.shrink_mem hτ.1 hc h1, hQ'⟩

/-- **The kept data are ample**: two of them are joined by regular paths of kept data. -/
theorem QuaternionBundle.Ends.IsSymmetry.isAmple (hW : W.IsSymmetry U hu R)
    (h𝒟 : W.IsContinuationClass 𝒟 R) (hQ : Q.IsPathClosed 𝒟) (hQ' : ∀ g, (h g).Keeps Q.toFun)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧
      (∀ S ∈ 𝓣, ∀ g, (hu g k).Keeps S.toFun) ∧ ∀ a, (N k).bundle.IsConnection a →
        (∀ ψ, (N k).bundle.IsTest ψ → (N k).bundle.covForm a ψ = 0 → ψ = 0) →
        (∀ g, (N k).bundle.IsGaugeEquivalent ((hu g k).carry a) a → (hu g k).IsInner) →
          SliceTerm.DetectsAt 𝓣 a) : W.IsAmple Q (𝒟 ∩ QuaternionBundle.keptData h) where
  isPathClosed := hQ.inter_keptData hQ'
  exists_isRegularTo hP _ _ hO hOc hV hOV _ hk hr := by
    obtain ⟨P', h1, -, h2, h3⟩ :=
      hP.exists_isRegularTo_of_isSymmetry hW h𝒟 hM hN h𝓣 hO hOc hV hOV hk hr
    exact ⟨P', h1, h2, h3⟩

end FurtherProofs.Orbifold
