/-
Transversals of closed subgroups in a finite-dimensional normed algebra.
-/
import Canon.Lemmas.Lie.MatrixGroup.ExpChart

/-!
# Transversals of closed subgroups

For closed groups `S ≤ G` in a finite-dimensional real normed algebra there is a compact subset of
`G` which meets each coset of `S` at most once and which, multiplied by `S`, is a neighbourhood of
`1` in `G`: the exponentials of the short vectors of a complement of the Lie algebra of `S` in that
of `G`.

## Main results

* `Gauge.exists_isCompact_transversal`: the transversal.
-/

open Filter Topology NormedSpace

namespace Gauge

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G S : Submonoid 𝔸}

/-- **A closed subgroup has a compact local transversal.** -/
theorem exists_isCompact_transversal (hGc : IsClosed (G : Set 𝔸))
    (hGinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1) (hSc : IsClosed (S : Set 𝔸))
    (hSinv : ∀ g ∈ S, ∃ h ∈ S, g * h = 1) (hSG : S ≤ G) :
    ∃ K : Set 𝔸, IsCompact K ∧ K ⊆ G ∧
      (∀ᶠ g in 𝓝 (1 : 𝔸), g ∈ G → ∃ m ∈ K, ∃ c ∈ S, m * c = g) ∧
      ∀ m ∈ K, ∀ m' ∈ K, ∀ c ∈ S, m * c = m' → m = m' := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have hproper : ProperSpace 𝔸 := FiniteDimensional.proper ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨𝔤, h𝔤⟩ := exists_submodule_lieAlgebra hGc
  obtain ⟨𝔨, h𝔨⟩ := exists_submodule_lieAlgebra hSc
  have hle : 𝔨 ≤ 𝔤 := fun X hX => (h𝔤 X).2 fun t => hSG ((h𝔨 X).1 hX t)
  obtain ⟨W, hW⟩ := 𝔤.exists_isCompl
  obtain ⟨V, hV⟩ := 𝔨.exists_isCompl
  set P : 𝔸 →L[ℝ] 𝔸 :=
    LinearMap.toContinuousLinearMap (𝔤.subtype ∘ₗ 𝔤.projectionOnto W hW) with hP
  set Q : 𝔸 →L[ℝ] 𝔸 :=
    LinearMap.toContinuousLinearMap (𝔨.subtype ∘ₗ 𝔨.projectionOnto V hV) with hQ
  have hPm : ∀ a, P a ∈ 𝔤 := fun a => (𝔤.projectionOnto W hW a).2
  have hQm : ∀ a, Q a ∈ 𝔨 := fun a => (𝔨.projectionOnto V hV a).2
  have hPi : ∀ a ∈ 𝔤, P a = a := fun a ha => by
    simp [hP, Submodule.projectionOnto_apply_left hW ⟨a, ha⟩]
  have hQi : ∀ a ∈ 𝔨, Q a = a := fun a ha => by
    simp [hQ, Submodule.projectionOnto_apply_left hV ⟨a, ha⟩]
  set Φ : 𝔸 → 𝔸 := fun a => exp (P a - Q (P a)) * exp (Q (P a)) * exp (a - P a) with hΦ
  have hexp : ∀ q : 𝔸 →L[ℝ] 𝔸, HasStrictFDerivAt (fun a => exp (q a)) q 0 := fun q => by
    have h := (show HasStrictFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (q 0) by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).comp 0 q.hasStrictFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hd : HasStrictFDerivAt Φ
      ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) 0 := by
    refine ((((hexp (P - Q.comp P)).mul' (hexp (Q.comp P))).mul'
      (hexp (1 - P)))).congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    simp [map_zero]
  set e := hd.toOpenPartialHomeomorph Φ with he
  have hsrc : (0 : 𝔸) ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have hΦ0 : Φ 0 = 1 := by simp [hΦ]
  have htgt : (1 : 𝔸) ∈ e.target := hΦ0 ▸ e.map_source hsrc
  have hsymm : Tendsto e.symm (𝓝 1) (𝓝 0) := by
    have h := e.continuousAt_symm htgt
    have h0 := e.left_inv hsrc
    rw [show e 0 = Φ 0 from rfl, hΦ0] at h0
    rwa [ContinuousAt, h0] at h
  obtain ⟨log, hlogm, hlog1, -, hlog, hlogd⟩ := exists_log hSc hSinv 𝔨 h𝔨
  have hlc : Tendsto log (𝓝 1) (𝓝 0) := hlog1 ▸ hlogd.self_of_nhds.continuousAt
  have hprod : Tendsto (fun p : 𝔸 × 𝔸 => exp (-p.1) * exp p.2) (𝓝 0) (𝓝 1) :=
    ((exp_continuous.comp continuous_fst.neg).mul (exp_continuous.comp continuous_snd)).tendsto' _ _
      (by simp)
  have hsum : Tendsto (fun p : 𝔸 × 𝔸 => p.1 + log (exp (-p.1) * exp p.2)) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_fst.tendsto (0 : 𝔸 × 𝔸)).add (hlc.comp hprod)
  have hev : ∀ᶠ p : 𝔸 × 𝔸 in 𝓝 0,
      p.2 ∈ e.source ∧ p.1 + log (exp (-p.1) * exp p.2) ∈ e.source ∧
        (exp (-p.1) * exp p.2 ∈ S →
          exp (log (exp (-p.1) * exp p.2)) = exp (-p.1) * exp p.2) :=
    ((continuous_snd.tendsto' _ _ rfl).eventually (e.open_source.mem_nhds hsrc)).and
      ((hsum.eventually (e.open_source.mem_nhds hsrc)).and (hprod.eventually hlog))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  let M : Set 𝔸 := Metric.closedBall 0 r ∩ ((𝔤 : Set 𝔸) ∩ {X | Q X = 0})
  have hM : IsCompact M :=
    (isCompact_closedBall 0 r).inter_right
      (𝔤.closed_of_finiteDimensional.inter (isClosed_eq Q.continuous continuous_const))
  refine ⟨exp '' M, hM.image exp_continuous, ?_, ?_, ?_⟩
  · rintro _ ⟨X, ⟨-, hX, -⟩, rfl⟩
    simpa using (h𝔤 X).1 hX 1
  · have hWzero : ∀ X ∈ W, X ∈ lieAlgebra G → X = 0 := fun X hX hXg =>
      (Submodule.disjoint_def.1 hW.disjoint) X ((h𝔤 X).2 hXg) hX
    have hu : Tendsto (fun g => e.symm g - P (e.symm g)) (𝓝 1) (𝓝 0) := by
      simpa using hsymm.sub ((P.continuous.tendsto 0).comp hsymm)
    have hX : Tendsto (fun g => P (e.symm g) - Q (P (e.symm g))) (𝓝 1) (𝓝 0) :=
      ((P.continuous.sub (Q.continuous.comp P.continuous)).tendsto' 0 0 (by simp)).comp hsymm
    filter_upwards [e.open_target.mem_nhds htgt,
      hu.eventually (eventually_eq_zero_of_exp_mem hGc hGinv W hWzero),
      hX.eventually (Metric.closedBall_mem_nhds 0 hr)] with g hg h0 hXr hgG
    set a := e.symm g with ha
    have hga : exp (P a - Q (P a)) * exp (Q (P a)) * exp (a - P a) = g := e.right_inv hg
    have hXg : P a - Q (P a) ∈ 𝔤 := 𝔤.sub_mem (hPm a) (hle (hQm _))
    have hmemW : a - P a ∈ W := by
      rw [← Submodule.projectionOnto_apply_eq_zero_iff hW]
      refine Subtype.ext ?_
      show ((𝔤.projectionOnto W hW (a - P a) : 𝔤) : 𝔸) = 0
      exact (map_sub P a (P a)).trans (sub_eq_zero.2 (hPi _ (hPm a)).symm)
    have hneg : ∀ {Y}, Y ∈ 𝔤 → exp (-Y) ∈ G := fun {Y} hY => by
      simpa using (h𝔤 Y).1 hY (-1)
    have hzero : a - P a = 0 := h0 hmemW <| by
      have h := mul_mem (hneg (hle (hQm (P a)))) (mul_mem (hneg hXg) hgG)
      rwa [← hga, mul_assoc (exp (P a - Q (P a))), ← mul_assoc (exp (-(P a - Q (P a)))),
        exp_neg_mul_exp, one_mul, ← mul_assoc, exp_neg_mul_exp, one_mul] at h
    refine ⟨_, ⟨_, ⟨hXr, hXg, ?_⟩, rfl⟩, exp (Q (P a)), ?_, ?_⟩
    · show Q (P a - Q (P a)) = 0
      rw [map_sub, hQi _ (hQm _), sub_self]
    · simpa using (h𝔨 _).1 (hQm (P a)) 1
    · rwa [hzero, exp_zero, mul_one] at hga
  · rintro _ ⟨X, ⟨hXr, hX, hQX⟩, rfl⟩ _ ⟨X', ⟨hXr', hX', hQX'⟩, rfl⟩ c hc hcX
    have hc' : exp (-X) * exp X' = c := by
      rw [← hcX, ← mul_assoc, exp_neg_mul_exp, one_mul]
    obtain ⟨hX's, hsum', hlog'⟩ := hball (show (X, X') ∈ Metric.closedBall (0 : 𝔸 × 𝔸) r by
      rw [← Prod.mk_zero_zero, ← closedBall_prod_same]
      exact ⟨hXr, hXr'⟩)
    simp only [hc'] at hsum' hlog'
    have h1 : Φ (X + log c) = Φ X' := by
      have hP1 : P (X + log c) = X + log c := hPi _ (𝔤.add_mem hX (hle (hlogm c)))
      have hP2 : P X' = X' := hPi _ hX'
      have hQ1 : Q (X + log c) = log c := by
        rw [map_add, show Q X = 0 from hQX, zero_add, hQi _ (hlogm c)]
      simp only [hΦ, hP1, hP2, hQ1, show Q X' = 0 from hQX', add_sub_cancel_right, sub_zero,
        sub_self, exp_zero, mul_one, hlog' hc, hcX]
    have h2 : X + log c = X' := e.injOn hsum' hX's h1
    have h3 := congrArg Q h2
    rw [map_add, show Q X = 0 from hQX, show Q X' = 0 from hQX', zero_add, hQi _ (hlogm c)] at h3
    rw [h3, add_zero] at h2
    rw [h2]

end Gauge
