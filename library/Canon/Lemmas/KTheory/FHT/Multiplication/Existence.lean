/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Multiplication.Covariant

/-!
# Multiplicative twistings of a compact simply connected group

A twisting of a compact, metrisable, simply connected group acting on itself by conjugation, with
separable fibres of infinite dimension, becomes multiplicative after tensoring the fibres with
the square integrable functions of sequences in `G × [0,1]`.  The monodromies stay the same.

## Main results

* `KTheory.nonempty_multiplication_of_covariant`: multiplicative structures from sections.
* `KTheory.exists_multiplication`: multiplicative twistings with given monodromies.
-/

open Set MeasureTheory
open scoped Topology unitInterval

noncomputable section

namespace KTheory

/-- **A covariant section makes a changed twisting multiplicative.** -/
theorem nonempty_multiplication_of_covariant {G K E P ι κ : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G (Conjugation G) K P)
    (D : FibreChange G K E) {T' : E →ₗ[ℂ] E →ₗ[ℂ] E}
    (hT' : ∀ v v' w w', inner ℂ (T' v w) (T' v' w') = inner ℂ v v' * inner ℂ w w')
    (hd' : (Submodule.span ℂ (range fun q : E × E => T' q.1 q.2)).topologicalClosure = ⊤)
    {θ' : unitary (E →L[ℂ] E) × unitary (E →L[ℂ] E) →* unitary (E →L[ℂ] E)}
    (hθT' : ∀ u v x y, (θ' (u, v)).1 (T' x y) = T' (u.1 x) (v.1 y))
    (hθp' : ∀ a b u v, θ' (phase a * u, phase b * v) = phase (a + b) * θ' (u, v))
    (hθs' : ∀ {Y : Type} [TopologicalSpace Y] (u v : Y → unitary (E →L[ℂ] E)) (s : Set Y),
      IsStrongOn u s → IsStrongOn v s → IsStrongOn (fun y => θ' (u y, v y)) s)
    {θ : unitary (K →L[ℂ] K) × unitary (K →L[ℂ] K) →* unitary (K →L[ℂ] K)}
    (hθi : ∀ r s, θ' (D.inner r, D.inner s) = D.inner (θ (r, s)))
    (hθo : ∀ g, θ' (D.outer g, D.outer g) = D.outer g)
    {U : ι → Set (Conjugation G)} {sc : ι → Conjugation G → P}
    (hsc : ∀ i, ContinuousOn (sc i) (U i)) (hscp : ∀ i, ∀ x ∈ U i, τ.proj (sc i x) = x)
    {A : κ → Set (Conjugation G × Conjugation G)} (hA : ∀ a, IsOpen (A a))
    (hAcov : ∀ z, ∃ a, z ∈ A a) {π : κ → ι × ι × ι}
    (hmem : ∀ a, ∀ z ∈ A a, z.1 ∈ U (π a).1 ∧ z.2 ∈ U (π a).2.1 ∧
      Conjugation.mulMap.1 z ∈ U (π a).2.2)
    {Ω : κ → Conjugation G × Conjugation G → unitary (E →L[ℂ] E)}
    (hΩs : ∀ a, IsStrongOn (Ω a) (A a))
    (hΩc : ∀ a b g z, z ∈ A a → g • z ∈ A b → ∀ r s t : unitary (K →L[ℂ] K),
      τ.act (sc (π b).1 (g • z.1)) r = g • sc (π a).1 z.1 →
      τ.act (sc (π b).2.1 (g • z.2)) s = g • sc (π a).2.1 z.2 →
      τ.act (sc (π b).2.2 (g • Conjugation.mulMap.1 z)) t =
        g • sc (π a).2.2 (Conjugation.mulMap.1 z) →
      ∃ e, Ω b (g • z) * D.outer g =
        D.outer g * (D.inner (phase e * t) * Ω a z * D.inner (star (θ (r, s))))) :
    Nonempty (MultiplicationIso (D.twisting τ)) := by
  classical
  obtain ⟨L, R, hL, hR⟩ := exists_tensorOperators hT' hd'
  let τ' := D.twisting τ
  let bse : ι → Conjugation G → D.Frames τ := fun i x => D.base τ (sc i x)
  have hbse : ∀ i, ContinuousOn (bse i) (U i) := fun i =>
    (continuous_quotient_mk'.comp (continuous_id.prodMk
      (continuous_const (y := (Frame.one : Frame E))))).comp_continuousOn
        (hsc i)
  have hbsp : ∀ i, ∀ x ∈ U i, τ'.proj (bse i x) = x := fun i x hx => hscp i x hx
  have hmove : ∀ i j (g : G) x, x ∈ U i → g • x ∈ U j → ∀ α α',
      τ'.act (bse j (g • x)) α' = g • τ'.act (bse i x) α →
      ∃ (r : unitary (K →L[ℂ] K)) (e : UnitAddCircle), τ.act (sc j (g • x)) r = g • sc i x ∧
        α' = phase e * (D.inner r * D.outer g * α) := by
    intro i j g x hi hj α α' h
    obtain ⟨r, hr⟩ := τ.exists_act_eq (sc j (g • x)) (g • sc i x)
      (by rw [hscp j _ hj, τ.proj_smul, hscp i x hi])
    refine ⟨r, ?_⟩
    obtain ⟨e, he⟩ := τ'.exists_phase_of_act_eq (h.trans (show g • τ'.act (bse i x) α =
        τ'.act (bse j (g • x)) (D.inner r * D.outer g * α) by
      rw [τ'.smul_act, FibreChange.smul_base, ← hr, FibreChange.base_act, τ'.act_mul, τ'.act_mul,
        mul_assoc]))
    exact ⟨e, hr, he⟩
  have hkey : ∀ a b (g : G) z, z ∈ A a → g • z ∈ A b → ∀ α β α' β',
      τ'.act (bse (π b).1 (g • z.1)) α' = g • τ'.act (bse (π a).1 z.1) α →
      τ'.act (bse (π b).2.1 (g • z.2)) β' = g • τ'.act (bse (π a).2.1 z.2) β →
      g • τ'.act (bse (π a).2.2 (Conjugation.mulMap.1 z)) (Ω a z * θ' (α, β)) =
        τ'.act (bse (π b).2.2 (g • Conjugation.mulMap.1 z)) (Ω b (g • z) * θ' (α', β')) := by
    intro a b g z ha hb α β α' β' h₁ h₂
    obtain ⟨r, e₁, hr, rfl⟩ := hmove _ _ g z.1 (hmem a z ha).1 (hmem b _ hb).1 α α' h₁
    obtain ⟨s, e₂, hs, rfl⟩ := hmove _ _ g z.2 (hmem a z ha).2.1 (hmem b _ hb).2.1 β β' h₂
    have hk : g • Conjugation.mulMap.1 z ∈ U (π b).2.2 := by
      rw [← Conjugation.mulMap.2 g z]
      exact (hmem b _ hb).2.2
    obtain ⟨t, ht⟩ := τ.exists_act_eq (sc (π b).2.2 (g • Conjugation.mulMap.1 z))
      (g • sc (π a).2.2 (Conjugation.mulMap.1 z))
      (by rw [hscp _ _ hk, τ.proj_smul, hscp _ _ (hmem a z ha).2.2])
    obtain ⟨e, hΩ⟩ := hΩc a b g z ha hb r s t hr hs ht
    rw [τ'.smul_act, FibreChange.smul_base, ← ht, FibreChange.base_act, τ'.act_mul, τ'.act_mul,
      hθp', ← Prod.mk_mul_mk, map_mul, ← Prod.mk_mul_mk, map_mul, hθi, hθo, D.commute,
      mul_phase_mul, τ'.act_phase_mul]
    have h : Ω b (g • z) * (D.outer g * D.inner (θ (r, s)) * θ' (α, β)) =
        phase e * (D.inner t * (D.outer g * (Ω a z * θ' (α, β)))) := by
      rw [← mul_assoc, ← mul_assoc, hΩ, map_mul, D.map_phase]
      simp only [mul_assoc]
      rw [← mul_assoc (D.inner (star (θ (r, s)))), ← map_mul, Unitary.star_mul_self, map_one,
        one_mul, mul_phase_mul, ← mul_assoc (D.outer g), ← D.commute, mul_assoc]
    rw [h, τ'.act_phase_mul]
  have hlift : ∀ p q : D.Frames τ, ∃ (a : κ)
      (α β : unitary (E →L[ℂ] E)),
      (τ'.proj p, τ'.proj q) ∈ A a ∧ τ'.act (bse (π a).1 (τ'.proj p)) α = p ∧
        τ'.act (bse (π a).2.1 (τ'.proj q)) β = q := by
    intro p q
    obtain ⟨a, ha⟩ := hAcov (τ'.proj p, τ'.proj q)
    obtain ⟨α, hα⟩ := τ'.exists_act_eq (bse (π a).1 (τ'.proj p)) p (hbsp _ _ (hmem a _ ha).1)
    obtain ⟨β, hβ⟩ := τ'.exists_act_eq (bse (π a).2.1 (τ'.proj q)) q (hbsp _ _ (hmem a _ ha).2.1)
    exact ⟨a, α, β, ha, hα, hβ⟩
  choose ca cα cβ hca hcα hcβ using hlift
  let frame : D.Frames τ → D.Frames τ → D.Frames τ := fun p q =>
    τ'.act (bse (π (ca p q)).2.2 (Conjugation.mulMap.1 (τ'.proj p, τ'.proj q)))
      (Ω (ca p q) (τ'.proj p, τ'.proj q) * θ' (cα p q, cβ p q))
  have hframe : ∀ p q a α β, (τ'.proj p, τ'.proj q) ∈ A a →
      τ'.act (bse (π a).1 (τ'.proj p)) α = p → τ'.act (bse (π a).2.1 (τ'.proj q)) β = q →
      frame p q = τ'.act (bse (π a).2.2 (Conjugation.mulMap.1 (τ'.proj p, τ'.proj q)))
        (Ω a (τ'.proj p, τ'.proj q) * θ' (α, β)) := by
    intro p q a α β ha hα hβ
    have h := hkey (ca p q) a 1 (τ'.proj p, τ'.proj q) (hca p q) (by rwa [one_smul]) (cα p q)
      (cβ p q) α β (by rw [one_smul, one_smul, hα, hcα]) (by rw [one_smul, one_smul, hβ, hcβ])
    simpa only [one_smul] using h
  have hright : ∀ p q (u : unitary (E →L[ℂ] E))
      (v : unitary (E →L[ℂ] E)),
      frame (τ'.act p u) (τ'.act q v) = τ'.act (frame p q) (θ' (u, v)) := fun p q u v => by
    rw [hframe (τ'.act p u) (τ'.act q v) (ca p q) (cα p q * u) (cβ p q * v)
      (by rw [τ'.proj_act, τ'.proj_act]; exact hca p q)
      (by rw [τ'.proj_act, ← τ'.act_mul, hcα]) (by rw [τ'.proj_act, ← τ'.act_mul, hcβ]),
      τ'.proj_act, τ'.proj_act, τ'.act_mul, mul_assoc, ← map_mul, Prod.mk_mul_mk]
  refine ⟨{
    tensor := T'
    inner_tensor := hT'
    dense_tensor := hd'
    left := L
    left_tensor := hL
    right := R
    right_tensor := hR
    frame := frame
    continuous_frame := ?_
    proj_frame := fun p q => (τ'.proj_act _ _).trans (hbsp _ _ (hmem _ _ (hca p q)).2.2)
    frame_smul := fun g p q => ?_
    frame_act_left := fun p q u => ⟨θ' (u, 1), ?_, ?_⟩
    frame_act_right := fun p q v => ⟨θ' (1, v), ?_, ?_⟩ }⟩
  · refine continuous_iff_continuousAt.2 fun pq₀ => ?_
    obtain ⟨a, ha⟩ := hAcov (τ'.proj pq₀.1, τ'.proj pq₀.2)
    let z : D.Frames τ × D.Frames τ → Conjugation G × Conjugation G :=
      fun pq => (τ'.proj pq.1, τ'.proj pq.2)
    have hz : Continuous z :=
      (τ'.continuous_proj.comp continuous_fst).prodMk (τ'.continuous_proj.comp continuous_snd)
    have hW : IsOpen (z ⁻¹' A a) := (hA a).preimage hz
    obtain ⟨O₁, hO₁, hp₁, hO₁s, α, hα, hα'⟩ := τ'.exists_act_lift_near (f := Prod.fst)
      (g := fun pq => bse (π a).1 (z pq).1) hW continuous_fst.continuousOn
      ((hbse _).comp hz.fst.continuousOn fun pq hpq => (hmem a _ hpq).1)
      (fun pq hpq => (hbsp _ _ (hmem a _ hpq).1).symm) (y₀ := pq₀) ha
    obtain ⟨O₂, hO₂, hp₂, -, β, hβ, hβ'⟩ := τ'.exists_act_lift_near (f := Prod.snd)
      (g := fun pq => bse (π a).2.1 (z pq).2) hW continuous_snd.continuousOn
      ((hbse _).comp hz.snd.continuousOn fun pq hpq => (hmem a _ hpq).2.1)
      (fun pq hpq => (hbsp _ _ (hmem a _ hpq).2.1).symm) (y₀ := pq₀) ha
    refine (ContinuousOn.congr (f := fun pq => τ'.act (bse (π a).2.2 (Conjugation.mulMap.1 (z pq)))
      (Ω a (z pq) * θ' (α pq, β pq))) (τ'.continuousOn_act_of_strong
        (((hΩs a).comp hz.continuousOn fun pq hpq => hO₁s hpq.1).mul
          (hθs' α β _ (hα.mono inter_subset_left) (hβ.mono inter_subset_right)))
        ((hbse _).comp (Conjugation.mulMap.1.continuous.comp hz).continuousOn
          fun pq hpq => (hmem a _ (hO₁s hpq.1)).2.2)) fun pq hpq => ?_).continuousAt
      ((hO₁.inter hO₂).mem_nhds ⟨hp₁, hp₂⟩)
    exact hframe pq.1 pq.2 a (α pq) (β pq) (hO₁s hpq.1) (hα' pq hpq.1) (hβ' pq hpq.2)
  · have hp : τ'.proj (g • p) = g • τ'.proj p := τ'.proj_smul g p
    have hq : τ'.proj (g • q) = g • τ'.proj q := τ'.proj_smul g q
    have hz : (τ'.proj (g • p), τ'.proj (g • q)) = g • (τ'.proj p, τ'.proj q) := by
      rw [hp, hq]
      rfl
    have h := hkey (ca p q) (ca (g • p) (g • q)) g (τ'.proj p, τ'.proj q) (hca p q)
      (by rw [← hz]; exact hca _ _) (cα p q) (cβ p q) (cα (g • p) (g • q)) (cβ (g • p) (g • q))
      (by rw [← hp, hcα, hcα]) (by rw [← hq, hcβ, hcβ])
    rw [← Conjugation.mulMap.2, ← hz] at h
    exact h.symm
  · exact ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd')
      (forall_mem_range.2 fun q => by rw [hθT', hL]; rfl)
  · have h := hright p q u 1
    rwa [τ'.act_one] at h
  · exact ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd')
      (forall_mem_range.2 fun q => by rw [hθT', hR]; rfl)
  · have h := hright p q 1 v
    rwa [τ'.act_one] at h

/-- **Every twisting has a multiplicative stabilisation with the same monodromies.** -/
theorem exists_multiplication {G K P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [SimplyConnectedSpace G]
    [LocallyPathConnectedSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K] [SecondCountableTopology K] (hK : ¬ FiniteDimensional ℂ K) [TopologicalSpace P]
    [MulAction G P] (τ : CompactOperatorBundle G (Conjugation G) K P) :
    ∃ (K' : Type) (_ : NormedAddCommGroup K') (_ : InnerProductSpace ℂ K') (_ : CompleteSpace K')
      (_ : Nontrivial K') (P' : Type) (_ : TopologicalSpace P') (_ : MulAction G P')
      (τ' : CompactOperatorBundle G (Conjugation G) K' P'),
      (∀ (ι : Type) [Fintype ι] (a : (ι → ℝ) → G) (γ : ℝ → Conjugation G) (ℓ : ι → ℝ),
        Continuous a → (∀ y y', a (y + y') = a y * a y') →
        (∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1) → τ.HasLoopMonodromy a γ ℓ →
          τ'.HasLoopMonodromy a γ ℓ) ∧
      Nonempty (MultiplicationIso τ') := by
  classical
  borelize G
  let ν : Measure G := Measure.haarMeasure ⊤
  have hν : IsProbabilityMeasure ν :=
    ⟨by simpa [ν] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  obtain ⟨T, hT, hd⟩ := exists_tensor_self hK
  obtain ⟨θ, hθT, hθp, hθs⟩ := exists_tensorUnitary hT hd
  obtain ⟨T', hT', hd', hTR, hTi⟩ := exists_sequenceTensor ν hT hd
  obtain ⟨θ', hθT', hθp', hθs'⟩ := exists_tensorUnitary hT' hd'
  obtain ⟨ι, κ, U, sc, A, π, V, hV, hU, hsc, hscp, hA, hAcov, hmem, hVs, hVc⟩ :=
    exists_covariant_section τ ν θ hθp hθs
  have hnt : Nontrivial (Lp K 2 (sequenceMeasure ν)) := by
    obtain ⟨e, he⟩ := exists_ne (0 : K)
    refine nontrivial_of_ne (indicatorConstLp 2 MeasurableSet.univ
      (measure_ne_top (sequenceMeasure ν) univ) e) 0 fun h => he ?_
    have h₁ := (indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top (sequenceMeasure ν) univ) (c := e)).symm.trans
      ((Lp.ext_iff.1 h).trans (Lp.coeFn_zero K 2 (sequenceMeasure ν)))
    obtain ⟨w, hw⟩ := h₁.exists
    simpa using hw
  let D := sequenceChange K ν
  refine ⟨_, inferInstance, inferInstance, inferInstance, hnt, _, inferInstance, inferInstance,
    D.twisting τ, fun ι' _ a γ ℓ ha hadd hint h => D.hasLoopMonodromy τ ha hadd hint h, ?_⟩
  have hext : ∀ {u v : unitary (Lp K 2 (sequenceMeasure ν) →L[ℂ] Lp K 2 (sequenceMeasure ν))},
      (∀ x y, u.1 (T' x y) = v.1 (T' x y)) → u = v := fun h =>
    Subtype.ext (ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd')
      (forall_mem_range.2 fun q => h q.1 q.2))
  have hθi : ∀ r s, θ' (D.inner r, D.inner s) = D.inner (θ (r, s)) := fun r s => hext fun x y => by
    rw [hθT', hTi r s (θ (r, s)) (hθT r s)]
  have hθo : ∀ g, θ' (D.outer g, D.outer g) = D.outer g := fun g => hext fun x y => by
    rw [hθT', hTR g x y]
  exact nonempty_multiplication_of_covariant τ D hT' hd' hθT' hθp' hθs' hθi hθo hsc hscp hA hAcov
    hmem (Ω := fun a z => multiplier (hV a z)) hVs fun a b g z ha hb r s t hr hs ht =>
      (hVc a b g z ha hb r s t hr hs ht).imp fun e he =>
        multiplier_eq_of_translate ν (hV a z) (hV b (g • z)) g he

end KTheory
