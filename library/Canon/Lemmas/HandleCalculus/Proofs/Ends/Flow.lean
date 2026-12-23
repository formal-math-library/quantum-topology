/-
Flows of standard fields on a manifold with standard ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.FamilyFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Standard fields are complete

Up to a given time the orbits of a standard field from a compact set stay in a compact set: once
such an orbit has left the support of the difference to the standard field it follows the
standard orbit of the last point there.  So on bounded times the flow is that of a cut-off of the
field with compact support, and the field is complete.

## Main results

* `HandleCalculus.exists_isFlowOf_of_agree`: a flow from complete fields agreeing on bounded
  times;
* `HandleCalculus.Ends.exists_cutoff`: one cut-off for the orbits of a compact set up to a time;
* `HandleCalculus.Ends.IsStdField.exists_isFlowOf`: a standard smooth field has a flow;
* `HandleCalculus.Ends.contMDiff_familyFlow`: the flows of a family are jointly smooth.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {E : Ends n M}
  {X : M → EuclideanSpace ℝ (Fin n)}

omit [SigmaCompactSpace M] in
/-- Inside an open set where `Y` is `X`, an orbit of `Y` from `x` stays up to the time `T` if the
set contains the standard orbits up to that time of `x` and of the points where `X` is not
standard. -/
private theorem mem_of_le {Y : M → EuclideanSpace ℝ (Fin n)} {ψ φ₀ : ℝ → M → M}
    {X₀ : M → EuclideanSpace ℝ (Fin n)}
    (hX₀ : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X₀ x⟩ : TangentBundle (𝓡 n) M))
    (hψ : IsFlowOf ψ Y) (hφ₀ : IsFlowOf φ₀ X₀) {A K : Set M} (hA : IsOpen A) (hK : IsClosed K)
    (hYA : ∀ y ∈ A, y ∉ K → Y y = X₀ y) {x : M} {T : ℝ}
    (hC : ∀ z, z = x ∨ z ∈ K → ∀ u ∈ Icc 0 T, φ₀ u z ∈ A) :
    ∀ t ∈ Icc 0 T, ψ t x ∈ A := by
  by_contra! h
  set c : ℝ → M := fun t => ψ t x
  have hc : Continuous c := hψ.continuous.comp (continuous_id.prodMk continuous_const)
  set B : Set ℝ := Icc 0 T ∩ c ⁻¹' Aᶜ
  have hBc : IsCompact B := isCompact_Icc.inter_right (hA.isClosed_compl.preimage hc)
  obtain ⟨s, ⟨hs, hsA⟩, hmin⟩ := hBc.exists_isLeast h
  -- the last visit of the set where the field is not standard
  set R : Set ℝ := insert 0 (Icc 0 s ∩ c ⁻¹' K)
  have hRc : IsCompact R := (isCompact_Icc.inter_right (hK.preimage hc)).insert 0
  obtain ⟨τ, hτR, hmax⟩ := hRc.exists_isGreatest (insert_nonempty _ _)
  have hτ0 : 0 ≤ τ := hmax (mem_insert _ _)
  have hτs : τ ≤ s := by
    rcases hτR with rfl | h'
    exacts [hs.1, h'.1.2]
  have hz : c τ = x ∨ c τ ∈ K := by
    rcases hτR with rfl | h'
    exacts [.inl (hψ.map_zero x), .inr h'.2]
  have hend : ψ s x = φ₀ (s - τ) (c τ) := by
    rcases hτs.eq_or_lt with rfl | hlt
    · rw [sub_self, hφ₀.map_zero]
    -- strictly between the two the field is standard
    have hb : (0 : ℝ) ∈ Ioo (-((s - τ) / 2)) ((s - τ) / 2) := ⟨by linarith, by linarith⟩
    have heq := hψ.eqOn_of_forall_eq hφ₀ hX₀ (x := c ((s + τ) / 2)) hb fun t ht => ?_
    swap
    · have e : ψ t (c ((s + τ) / 2)) = c (t + (s + τ) / 2) := (hψ.map_add _ _ _).symm
      have h1 : t + (s + τ) / 2 ∈ Ioo τ s := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [e]
      refine (hYA _ ?_ fun hk => ?_).symm
      · by_contra hn
        exact (hmin ⟨⟨by linarith [h1.1], by linarith [h1.2, hs.2]⟩, hn⟩).not_gt h1.2
      · exact (hmax (.inr ⟨⟨by linarith [h1.1], h1.2.le⟩, hk⟩)).not_gt h1.1
    have hcl := heq.closure (hφ₀.continuous.comp (continuous_id.prodMk continuous_const))
      (hψ.continuous.comp (continuous_id.prodMk continuous_const))
    rw [closure_Ioo (by linarith)] at hcl
    have h0 := hcl (left_mem_Icc.2 (by linarith))
    have h1 := hcl (right_mem_Icc.2 (by linarith))
    simp only [c, ← hψ.map_add] at h0 h1
    rw [show -((s - τ) / 2) + (s + τ) / 2 = τ by ring] at h0
    rw [show (s - τ) / 2 + (s + τ) / 2 = s by ring] at h1
    show ψ s x = φ₀ (s - τ) (ψ τ x)
    rw [← h1, ← h0, ← hφ₀.map_add]
    ring_nf
  refine hsA ?_
  show ψ s x ∈ A
  rw [hend]
  exact hC _ hz _ ⟨by linarith, by linarith [hs.2]⟩

variable (E) in
/-- One cut-off serves, up to a given time and from a compact set, all fields standard off one
compact set: their cut-offs have orbits there only where the cut-off is one. -/
theorem exists_cutoff {K S : Set M} (hK : IsCompact K) (hS : IsCompact S) (T : ℝ) :
    ∃ χ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯, HasCompactSupport χ ∧
      ∀ X : M → EuclideanSpace ℝ (Fin n), (∀ x ∉ K, X x = E.field x) →
        ∀ ψ, IsFlowOf ψ (fun x => χ x • X x) → ∀ x ∈ S, ∀ t, |t| ≤ T → χ (ψ t x) = 1 := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  set C : Set M := (fun q : ℝ × M => E.flow q.1 q.2) '' (Icc (-|T|) |T| ×ˢ (K ∪ S)) ∪ K
  have hC : IsCompact C := ((isCompact_Icc.prod (hK.union hS)).image E.isFlow.continuous).union hK
  obtain ⟨D, hD, hCD⟩ := exists_compact_superset hC
  obtain ⟨G, hG, hDG⟩ := exists_compact_superset hD
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 n) (n := (⊤ : ℕ∞))
    isOpen_interior.isClosed_compl hD.isClosed
    (disjoint_left.2 fun y hy hy' => hy (hDG hy'))
  refine ⟨χ, HasCompactSupport.intro hG fun x hx => hχ0 fun h => hx (interior_subset h),
    fun X hKX ψ hψ x hx t ht => hχ1 (interior_subset ?_)⟩
  have hout : ∀ y ∈ interior D, y ∉ K → χ y • X y = E.field y := fun y hy hyK => by
    rw [hχ1 (interior_subset hy), hKX y hyK, Pi.one_apply, one_smul]
  have horb : ∀ z u, z ∈ K ∪ S → |u| ≤ |T| → E.flow u z ∈ interior D := fun z u hz hu =>
    hCD (.inl ⟨(u, z), ⟨abs_le.1 hu, hz⟩, rfl⟩)
  have htT : |t| ≤ |T| := ht.trans (le_abs_self T)
  have hz : ∀ z, z = x ∨ z ∈ K → z ∈ K ∪ S := fun z hz =>
    hz.elim (fun e => .inr (e ▸ hx)) .inl
  rcases le_total 0 t with h | h
  · exact mem_of_le E.contMDiff_field hψ E.isFlow isOpen_interior hK.isClosed hout (T := |T|)
      (fun z hzx u hu => horb z u (hz z hzx) (by rw [abs_of_nonneg hu.1]; exact hu.2)) t
      ⟨h, (le_abs_self t).trans htT⟩
  · have h' := mem_of_le E.contMDiff_field.neg_section hψ.reverse E.isFlow.reverse isOpen_interior
      hK.isClosed (fun y hy hyK => congrArg Neg.neg (hout y hy hyK)) (T := |T|) (x := x)
      (fun z hzx u hu => horb z (-u) (hz z hzx) (by rw [abs_neg, abs_of_nonneg hu.1]; exact hu.2))
      (-t) ⟨neg_nonneg.2 h, (neg_le_abs t).trans htT⟩
    simpa using h'

/-- A standard field agrees, along the orbits from a compact set up to a given time, with a
complete field, whose flow is smooth. -/
theorem exists_flow_agree
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hXs : E.IsStdField X) {S : Set M} (hS : IsCompact S) (T : ℝ) :
    ∃ Y ψ, IsFlowOf ψ Y ∧ ∀ x ∈ S, ∀ t, |t| ≤ T → Y (ψ t x) = X (ψ t x) := by
  obtain ⟨K, hK, hKX⟩ := mem_cocompact.1 hXs
  obtain ⟨χ, hχ, hψχ⟩ := exists_cutoff E hK hS T
  have hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, χ x • X x⟩ : TangentBundle (𝓡 n) M) := χ.contMDiff.smul_section hX
  have hY0 : ∀ x ∉ tsupport χ, χ x • X x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  obtain ⟨ψ, h0, hadd, hcurve, -⟩ := exists_flow_of_eq_zero hY hχ hY0
  have hψ : IsFlowOf ψ (fun x => χ x • X x) :=
    ⟨contMDiff_flow_of_eq_zero hY h0 hcurve hχ hY0, h0, hadd, hcurve⟩
  exact ⟨_, ψ, hψ, fun x hx t ht => by
    rw [hψχ X (fun y hy => hKX hy) ψ hψ x hx t ht, one_smul]⟩

omit [SigmaCompactSpace M] in
/-- A smooth field which, along the orbits from each compact set up to each time, agrees with a
complete field has a flow. -/
theorem _root_.HandleCalculus.exists_isFlowOf_of_agree
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (h : ∀ S : Set M, IsCompact S → ∀ T : ℝ, ∃ Y ψ, IsFlowOf ψ Y ∧
      ∀ x ∈ S, ∀ t, |t| ≤ T → Y (ψ t x) = X (ψ t x)) :
    ∃ φ, IsFlowOf φ X := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  choose Y ψ hψ hYX using fun (x : M) (k : ℕ) =>
    h {x} isCompact_singleton k
  -- the cut-off flows are integral curves of the field on bounded times
  have hcurve : ∀ x k, IsMIntegralCurveOn (I := 𝓡 n) (fun t => ψ x k t x) (fun y => X y)
      (Ioo (-(k : ℝ)) k) := fun x k t ht => by
    refine ((hψ x k).isIntegralCurve x t).hasMFDerivWithinAt.congr_mfderiv ?_
    exact congrArg (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ))
      (hYX x k x rfl t (abs_le.2 ⟨ht.1.le, ht.2.le⟩))
  let N : ℝ → ℕ := fun t => ⌊|t|⌋₊ + 1
  have hN : ∀ t, t ∈ Ioo (-(N t : ℝ)) (N t) := fun t => by
    have h := Nat.lt_floor_add_one |t|
    have h1 : |t| < N t := by simpa [N] using h
    exact abs_lt.1 h1
  have hagree : ∀ x (k l : ℕ), k ≤ l → ∀ t ∈ Ioo (-(k : ℝ)) k, ψ x k t x = ψ x l t x :=
    fun x k l hkl t ht =>
      isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 n)
        (t₀ := 0) ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩ (hX.of_le (by simp))
        (hcurve x k) ((hcurve x l).mono (Ioo_subset_Ioo (by simpa using hkl) (by simpa using hkl)))
        (by simp [(hψ x k).map_zero, (hψ x l).map_zero]) ht
  set φ : ℝ → M → M := fun t x => ψ x (N t) t x
  have hφk : ∀ x (k : ℕ), ∀ t ∈ Ioo (-(k : ℝ)) k, φ t x = ψ x k t x := fun x k t ht => by
    rcases le_total (N t) k with hle | hle
    exacts [hagree x _ _ hle t (hN t), (hagree x _ _ hle t ht).symm]
  have hφ : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => φ t x) fun y => X y := fun x t => by
    have hev : (fun u => φ u x) =ᶠ[𝓝 t] fun u => ψ x (N t) u x := by
      filter_upwards [isOpen_Ioo.mem_nhds (hN t)] with u hu using hφk x _ u hu
    show HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun u => φ u x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ t x)))
    exact (((hcurve x (N t)) t (hN t)).hasMFDerivAt
      (isOpen_Ioo.mem_nhds (hN t))).congr_of_eventuallyEq hev
  have h0 : ∀ x, φ 0 x = x := fun x => (hψ x _).map_zero x
  refine ⟨φ, fun ⟨t₀, x₀⟩ => ?_, h0, integralFlow_add hX h0 hφ, hφ⟩
  -- near a point and a time the flow is that of one cut-off
  obtain ⟨V, hV, hxV⟩ := exists_compact_mem_nhds x₀
  obtain ⟨Y', ψ', hψ', hY'⟩ := h V hV (|t₀| + 1)
  refine hψ'.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds (show -(|t₀| + 1) < t₀ by linarith [neg_abs_le t₀])
    (show t₀ < |t₀| + 1 by linarith [le_abs_self t₀])) hxV] with q hq
  have hb : (0 : ℝ) ∈ Ioo (-(|t₀| + 1)) (|t₀| + 1) :=
    ⟨by linarith [abs_nonneg t₀], by linarith [abs_nonneg t₀]⟩
  have hcur' : IsMIntegralCurveOn (I := 𝓡 n) (fun t => ψ' t q.2) (fun y => X y)
      (Ioo (-(|t₀| + 1)) (|t₀| + 1)) := fun t ht =>
    (hψ'.isIntegralCurve q.2 t).hasMFDerivWithinAt.congr_mfderiv
      (congrArg (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ))
        (hY' q.2 hq.2 t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)))
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 n) hb (hX.of_le (by simp))
    ((hφ q.2).isMIntegralCurveOn _) hcur' (by simp [h0, hψ'.map_zero]) hq.1

/-- **Completeness.**  A smooth standard field has a flow. -/
theorem IsStdField.exists_isFlowOf (hXs : E.IsStdField X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    ∃ φ, IsFlowOf φ X :=
  exists_isFlowOf_of_agree hX fun _ hS T => exists_flow_agree hX hXs hS T

open GeneralPosition in
/-- Flows of a smooth family of fields which, near each parameter, are standard off one compact
set are smooth in parameter, time and point together. -/
theorem contMDiff_familyFlow {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {V : P → M → EuclideanSpace ℝ (Fin n)} (hV : IsSmoothFieldFamily V)
    (hVs : ∀ u₀, ∃ K, IsCompact K ∧ ∀ᶠ u in 𝓝 u₀, ∀ x ∉ K, V u x = E.field x)
    {φ : P → ℝ → M → M} (hφ : ∀ u, IsFlowOf (φ u) (V u)) :
    ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod (𝓡 n))) (𝓡 n) ∞
      fun q : P × ℝ × M => φ q.1 q.2.1 q.2.2 := by
  rintro ⟨u₀, t₀, x₀⟩
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  obtain ⟨K, hK, hKV⟩ := hVs u₀
  obtain ⟨S, hS, hxS⟩ := exists_compact_mem_nhds x₀
  obtain ⟨χ, hχ, hψχ⟩ := exists_cutoff E hK hS (|t₀| + 1)
  obtain ⟨r, hr, hrV⟩ := Metric.eventually_nhds_iff.1 hKV
  let β : ContDiffBump u₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  -- the cut-off family as one field of compact support on the product
  let Vs : (q : P × M) → TangentSpace (𝓘(ℝ, P).prod (𝓡 n)) q := fun q =>
    (β q.1 * χ q.2) • ((0 : P), V q.1 q.2)
  have hVsm : ContMDiff (𝓘(ℝ, P).prod (𝓡 n)) (𝓘(ℝ, P).prod (𝓡 n)).tangent ∞
      fun q : P × M => (⟨q, Vs q⟩ : TangentBundle (𝓘(ℝ, P).prod (𝓡 n)) (P × M)) :=
    ((β.contDiff.contMDiff.comp contMDiff_fst).mul
      (χ.contMDiff.comp contMDiff_snd)).smul_section hV
  have hV0 : ∀ q ∉ tsupport β ×ˢ tsupport χ, Vs q = 0 := fun q hq => by
    have : β q.1 * χ q.2 = 0 := by
      by_contra hne
      exact hq ⟨subset_tsupport _ (left_ne_zero_of_mul hne),
        subset_tsupport _ (right_ne_zero_of_mul hne)⟩
    simp only [Vs, this, zero_smul]
    rfl
  have hVK := β.hasCompactSupport.isCompact.prod (show IsCompact (tsupport χ) from hχ)
  obtain ⟨Φ, h0, -, hΦ, -⟩ := exists_flow_of_eq_zero hVsm hVK hV0
  have hs := contMDiff_flow_of_eq_zero hVsm h0 hΦ hVK hV0
  have hone : ∀ u, dist u u₀ < r / 2 → ∀ x ∈ S, ∀ t, |t| < |t₀| + 1 →
      φ u t x = (Φ t (u, x)).2 := fun u hu x hx t ht => by
    have hβ : β u = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall.2 hu.le)
    have hW : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        fun y => (⟨y, χ y • V u y⟩ : TangentBundle (𝓡 n) M) :=
      χ.contMDiff.smul_section (hV.contMDiff_field u)
    have hW0 : ∀ y ∉ tsupport χ, χ y • V u y = 0 := fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    obtain ⟨ψ, g0, gadd, gcurve, -⟩ := exists_flow_of_eq_zero hW hχ hW0
    have hψ : IsFlowOf ψ (fun y => χ y • V u y) :=
      ⟨contMDiff_flow_of_eq_zero hW g0 gcurve hχ hW0, g0, gadd, gcurve⟩
    have hγ : IsMIntegralCurve (I := 𝓘(ℝ, P).prod (𝓡 n)) (fun s => ((u, ψ s x) : P × M)) Vs :=
      fun s => by
        refine ((hasMFDerivAt_const u s).prodMk (hψ.isIntegralCurve x s)).congr_mfderiv ?_
        refine ContinuousLinearMap.ext fun w : ℝ => ?_
        change ((0 : P), w • χ (ψ s x) • V u (ψ s x)) =
          w • ((β u * χ (ψ s x)) • ((0 : P), V u (ψ s x)))
        simp [hβ]
    have e : Φ t (u, x) = (u, ψ t x) :=
      congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
        (hVsm.of_le (by simp)) (hΦ (u, x)) hγ (by rw [h0, hψ.map_zero])) t
    rw [e]
    refine (hψ.eqOn_of_forall_eq (hφ u) (hV.contMDiff_field u) (x := x) (a := -(|t₀| + 1))
      (b := |t₀| + 1) ⟨by linarith [abs_nonneg t₀], by linarith [abs_nonneg t₀]⟩
      (fun s hs => ?_) (abs_lt.1 ht))
    rw [hψχ (V u) (hrV (hu.trans (half_lt_self hr))) ψ hψ x hx s (abs_le.2 ⟨hs.1.le, hs.2.le⟩),
      one_smul]
  refine ((contMDiff_snd.comp (hs.comp ((contMDiff_fst.comp contMDiff_snd).prodMk
    (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))).contMDiffAt).congr_of_eventuallyEq
      ?_
  have h1 : ∀ᶠ q : P × ℝ × M in 𝓝 (u₀, t₀, x₀),
      q ∈ Metric.ball u₀ (r / 2) ×ˢ (Ioo (-(|t₀| + 1)) (|t₀| + 1) ×ˢ S) :=
    prod_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr)) (prod_mem_nhds (Ioo_mem_nhds
      (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀])) hxS)
  filter_upwards [h1] with q hq
  exact hone q.1 hq.1 q.2.2 hq.2.2 q.2.1 (abs_lt.2 hq.2.1)

end Ends

end HandleCalculus

end
