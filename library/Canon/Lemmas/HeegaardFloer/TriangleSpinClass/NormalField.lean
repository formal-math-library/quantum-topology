/-
Continuous positive normals of complex tangencies.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SideSign
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Sheet
import Canon.Lemmas.Manifold.TangentSection
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Continuous positive normals

The positive normals of the complex tangencies of a three-dimensional frame form an open half-space.
So along a family of frames there is a continuous positive normal, with given values on a closed
set.

## Main results

* `FloerAnalysis.TriangleSpinClass.exists_isNormal_iff`: the half-space.
* `FloerAnalysis.TriangleSpinClass.exists_isNormal_eqOn`: the normal.
-/

open scoped Manifold ContDiff Topology
open Set Function Module FloerAnalysis.SpinClass

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

/-- Three vectors are independent if and only if their determinant is not zero. -/
theorem triple_ne_zero_iff {u v w : ℝ × ℂ} :
    triple u v w ≠ 0 ↔ LinearIndependent ℝ ![u, v, w] := by
  rw [← det_stdBasis, ← isUnit_iff_ne_zero, ← stdBasis.is_basis_iff_det]
  exact ⟨fun h => h.1, fun h => ⟨h, h.span_eq_top_of_card_eq_finrank' (by simp)⟩⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- **The positive normals form a half-space.** -/
theorem exists_isNormal_iff {x : X} {J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {ℓ : ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) x} (hJ : ∀ v, J (J v) = -v) (hℓ : Injective ℓ) :
    ∃ m y y' : ℝ × ℂ, triple m y y' ≠ 0 ∧ J (ℓ y) = ℓ y' ∧
      ∀ n, IsNormal J ℓ n ↔ 0 < triple n y y' := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  have h3 : finrank ℝ (ℝ × ℂ) = 3 := by simp
  have h4 : finrank ℝ (TangentSpace (𝓡∂ 4) x) = 4 := finrank_euclideanSpace_fin
  -- a complex tangency
  obtain ⟨⟨y, y'⟩, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (J.comp ℓ).toLinearMap.coprod (-ℓ.toLinearMap))
      (by rw [finrank_prod, h3, h4]; norm_num))
  replace hy : J (ℓ y) = ℓ y' := by
    have h : J (ℓ y) + -ℓ y' = 0 := hy
    exact add_neg_eq_zero.1 h
  have hy' : J (ℓ y') = -ℓ y := by rw [← hy, hJ]
  have hy1 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hy
    exact hy0 (Prod.ext rfl (hℓ (hy.symm.trans (map_zero ℓ).symm)))
  -- a vector that is none
  obtain ⟨m, hm⟩ : ∃ m, ∀ u, J (ℓ m) ≠ ℓ u := by
    by_contra! hall
    obtain ⟨N, hN⟩ : ∃ N, N ∉ LinearMap.range ℓ.toLinearMap := by
      by_contra! h
      have h' := LinearMap.finrank_range_of_inj (f := ℓ.toLinearMap) hℓ
      rw [(LinearMap.range ℓ.toLinearMap).eq_top_iff'.2 h, finrank_top, h3, h4] at h'
      omega
    let B : ℝ × (ℝ × ℂ) →ₗ[ℝ] TangentSpace (𝓡∂ 4) x :=
      (LinearMap.toSpanSingleton ℝ _ N).coprod ℓ.toLinearMap
    have hB : Injective B := (injective_iff_map_eq_zero B).2 fun q hq => by
      have e : q.1 • N + ℓ q.2 = 0 := hq
      have h1 : q.1 = 0 := by
        by_contra h
        refine hN ⟨-(q.1⁻¹ • q.2), ?_⟩
        show ℓ (-(q.1⁻¹ • q.2)) = N
        rw [map_neg, map_smul, eq_neg_of_add_eq_zero_right e, smul_neg, neg_neg, smul_smul,
          inv_mul_cancel₀ h, one_smul]
      rw [h1, zero_smul, zero_add] at e
      exact Prod.ext h1 (hℓ (e.trans (map_zero ℓ).symm))
    obtain ⟨⟨a, p⟩, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_prod, h3, h4, finrank_self])).1 hB (J N)
    replace hp : a • N + ℓ p = J N := hp
    obtain ⟨u, hu⟩ := hall p
    refine hN (((LinearMap.range ℓ.toLinearMap).smul_mem_iff
      (show 1 + a ^ 2 ≠ 0 by positivity)).1 ⟨-u - a • p, ?_⟩)
    have e : J (ℓ p) = -N - a • J N := by
      rw [eq_sub_of_add_eq' hp, map_sub, map_smul, hJ]
    show ℓ (-u - a • p) = _
    rw [map_sub, map_neg, map_smul, ← hu, e, ← hp]
    module
  have hD : triple m y y' ≠ 0 := by
    refine triple_ne_zero_iff.2 (Fintype.linearIndependent_iff.2 fun g hg => ?_)
    simp only [Fin.sum_univ_three, Matrix.cons_val] at hg
    have h1 := congrArg (fun v => J (ℓ v)) hg
    simp only [map_add, map_smul, map_zero, hy, hy'] at h1
    have g0 : g 0 = 0 := by
      by_contra h
      refine hm ((g 0)⁻¹ • (g 2 • y - g 1 • y')) ?_
      rw [map_smul, eq_inv_smul_iff₀ h, map_sub, map_smul, map_smul]
      linear_combination (norm := module) h1
    rw [g0, zero_smul, zero_add] at hg h1
    have h2 : g 1 • y' - g 2 • y = 0 := hℓ <| by
      rw [map_sub, map_smul, map_smul, map_zero]
      linear_combination (norm := module) h1
    have h5 : (g 1 ^ 2 + g 2 ^ 2) • y = 0 := by
      linear_combination (norm := module) g 1 • hg - g 2 • h2
    have h6 := (smul_eq_zero.1 h5).resolve_right hy1
    have g1 : g 1 = 0 := by nlinarith [sq_nonneg (g 2)]
    have g2 : g 2 = 0 := by nlinarith [sq_nonneg (g 1)]
    intro i
    fin_cases i
    exacts [g0, g1, g2]
  -- the complex tangencies are a plane
  have key : ∀ n u, J (ℓ n) = ℓ u → ∃ β γ : ℝ, n = β • y + γ • y' ∧ u = β • y' - γ • y := by
    intro n u hnu
    have hc := triple_cramer m y y' n
    have h0 : triple n y y' = 0 := by
      by_contra h
      refine hm ((triple n y y')⁻¹ •
        (triple m y y' • u - (triple m n y' • y' - triple m y n • y))) ?_
      have h1 := congrArg (fun v => J (ℓ v)) hc
      simp only [map_add, map_smul, hy, hy', hnu] at h1
      rw [map_smul, eq_inv_smul_iff₀ h]
      simp only [map_sub, map_smul]
      linear_combination (norm := module) -h1
    rw [h0, zero_smul, zero_add] at hc
    have hn : n = (triple m n y' / triple m y y') • y + (triple m y n / triple m y y') • y' := by
      rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← hc, smul_smul,
        inv_mul_cancel₀ hD, one_smul]
    refine ⟨_, _, hn, hℓ ?_⟩
    rw [← hnu]
    conv_lhs => rw [hn]
    simp only [map_add, map_sub, map_smul, hy, hy']
    module
  refine ⟨m, y, y', hD, hy, fun n => ⟨fun h => h.2 y y' hy hy1,
    fun h => ⟨fun u e => ?_, fun v v' hv hv0 => ?_⟩⟩⟩
  · obtain ⟨β, γ, rfl, -⟩ := key n u e
    refine h.ne' ?_
    simp [triple]
    ring
  · obtain ⟨β, γ, rfl, rfl⟩ := key v v' hv
    have e : triple n (β • y + γ • y') (β • y' - γ • y) = (β ^ 2 + γ ^ 2) * triple n y y' := by
      simp [triple]
      ring
    rw [e]
    refine mul_pos (lt_of_le_of_ne (by positivity) fun h0 => hv0 ?_) h
    have hβ : β = 0 := by nlinarith [sq_nonneg γ]
    have hγ : γ = 0 := by nlinarith [sq_nonneg β]
    simp [hβ, hγ]

variable [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- Two continuous tangent vectors that differ at a point differ near it. -/
theorem eventually_ne_of_tangent_ne {Z : Type*} [TopologicalSpace Z] {b : Z → X}
    {u v : ∀ z, TangentSpace (𝓡∂ 4) (b z)}
    (hu : Continuous fun z => (⟨b z, u z⟩ : TangentBundle (𝓡∂ 4) X))
    (hv : Continuous fun z => (⟨b z, v z⟩ : TangentBundle (𝓡∂ 4) X)) {z₀ : Z} (h : u z₀ ≠ v z₀) :
    ∀ᶠ z in 𝓝 z₀, u z ≠ v z := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4) : X → Type) (b z₀)
  have hm : b z₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (b z₀)
  have hne : (e ⟨b z₀, u z₀⟩).2 ≠ (e ⟨b z₀, v z₀⟩).2 := fun he => h <| by
    have h1 := e.injOn (e.mem_source.2 hm) (e.mem_source.2 hm)
      (Prod.ext ((e.coe_fst' hm).trans (e.coe_fst' hm).symm) he :
        e ⟨b z₀, u z₀⟩ = e ⟨b z₀, v z₀⟩)
    simpa using h1
  have h1 := ((FiberBundle.continuousAt_totalSpace _ _).1 (hu.continuousAt (x := z₀))).2
  have h2 := ((FiberBundle.continuousAt_totalSpace _ _).1 (hv.continuousAt (x := z₀))).2
  filter_upwards [(h1.sub h2).eventually_ne (sub_ne_zero.2 hne)] with z hz e
  refine hz ?_
  rw [Pi.sub_apply, e, sub_self]

variable {S : AlmostComplexPair oX} {A : Type} [TopologicalSpace A] {p : A → X}
  {ℓ : ∀ a, ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (p a)}

/-- Vectors with continuous coordinates in a continuous frame are continuous. -/
theorem continuous_frame_apply
    (hℓ : ∀ y, Continuous fun a => (⟨p a, ℓ a y⟩ : TangentBundle (𝓡∂ 4) X))
    {Z : Type*} [TopologicalSpace Z] {b : Z → A} {y : Z → ℝ × ℂ} (hb : Continuous b)
    (hy : Continuous y) :
    Continuous fun z => (⟨p (b z), ℓ (b z) (y z)⟩ : TangentBundle (𝓡∂ 4) X) := by
  have h := Manifold.continuous_tangent_smul_add_smul ((hℓ (1, 0)).comp hb)
    (Manifold.continuous_tangent_smul_add_smul ((hℓ (0, 1)).comp hb) ((hℓ (0, Complex.I)).comp hb)
      (Complex.continuous_re.comp hy.snd) (Complex.continuous_im.comp hy.snd)) hy.fst
      (continuous_const (y := (1 : ℝ)))
  refine h.congr fun z => ?_
  refine congrArg (fun v => (⟨p (b z), v⟩ : TangentBundle (𝓡∂ 4) X)) ?_
  simp only [Function.comp_apply, ← map_smul, ← map_add]
  refine congrArg (ℓ (b z)) (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp

/-- Being a positive normal is an open condition. -/
theorem IsNormal.eventually
    (hℓ : ∀ y, Continuous fun a => (⟨p a, ℓ a y⟩ : TangentBundle (𝓡∂ 4) X))
    (hi : ∀ a, Injective (ℓ a)) (hp : ∀ a, p a ∉ S.punctures) {a₀ : A} {n₀ : ℝ × ℂ}
    (h : IsNormal (S.J (p a₀)) (ℓ a₀) n₀) :
    ∀ᶠ q : A × (ℝ × ℂ) in 𝓝 (a₀, n₀), IsNormal (S.J (p q.1)) (ℓ q.1) q.2 := by
  have key : ∀ᶠ q : A × (ℝ × ℂ) in 𝓝 (a₀, n₀), ∀ y ∈ Metric.sphere (0 : (ℝ × ℂ) × (ℝ × ℂ)) 1,
      S.J (p q.1) (ℓ q.1 y.1) = ℓ q.1 y.2 → 0 < triple q.2 y.1 y.2 := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun y hy => ?_
    by_cases e : S.J (p a₀) (ℓ a₀ y.1) = ℓ a₀ y.2
    · have hy0 : y.1 ≠ 0 := fun h0 => by
        rw [h0, map_zero, map_zero] at e
        have h1 : y.2 = 0 := hi a₀ (e.symm.trans (map_zero _).symm)
        rw [show y = 0 from Prod.ext h0 h1] at hy
        simp at hy
      have hc : Continuous fun z : (A × (ℝ × ℂ)) × (ℝ × ℂ) × (ℝ × ℂ) =>
          triple z.1.2 z.2.1 z.2.2 := by
        unfold triple
        fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (h.2 _ _ e hy0))] with z hz _ using hz
    · have h1 : Continuous fun z : (A × (ℝ × ℂ)) × (ℝ × ℂ) × (ℝ × ℂ) =>
          (⟨p z.1.1, ℓ z.1.1 z.2.1⟩ : TangentBundle (𝓡∂ 4) X) :=
        continuous_frame_apply hℓ (by fun_prop) (by fun_prop)
      have h2 : Continuous fun z : (A × (ℝ × ℂ)) × (ℝ × ℂ) × (ℝ × ℂ) =>
          (⟨p z.1.1, ℓ z.1.1 z.2.2⟩ : TangentBundle (𝓡∂ 4) X) :=
        continuous_frame_apply hℓ (by fun_prop) (by fun_prop)
      filter_upwards [eventually_ne_of_tangent_ne (z₀ := ((a₀, n₀), y))
        (FloerTheory.NegativeDefinite.continuous_J h1 fun z => hp _) h2 e] with z hz h3
      exact absurd h3 hz
  filter_upwards [key] with q hq
  obtain ⟨m, y, y', hD, hy, hiff⟩ := exists_isNormal_iff (S.J_J (hp q.1)) (hi q.1)
  refine (hiff _).2 ?_
  have h0 : (y, y') ≠ 0 := fun e => hD (by simp [triple, show y = 0 from congrArg Prod.fst e])
  have h1 := hq (‖(y, y')‖⁻¹ • (y, y')) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]) (by simp [hy])
  have e : triple q.2 (‖(y, y')‖⁻¹ • (y, y')).1 (‖(y, y')‖⁻¹ • (y, y')).2 =
      (‖(y, y')‖⁻¹) ^ 2 * triple q.2 y y' := by
    simp [triple]
    ring
  rw [e] at h1
  exact pos_of_mul_pos_right h1 (by positivity)

/-- **A continuous positive normal** with given values on a closed set. -/
theorem exists_isNormal_eqOn [NormalSpace A] [ParacompactSpace A]
    (hℓ : ∀ y, Continuous fun a => (⟨p a, ℓ a y⟩ : TangentBundle (𝓡∂ 4) X))
    (hi : ∀ a, Injective (ℓ a)) (hp : ∀ a, p a ∉ S.punctures) {w : A → ℝ × ℂ} {K : Set A}
    (hK : IsClosed K) (hw : Continuous w) (hwK : ∀ a ∈ K, IsNormal (S.J (p a)) (ℓ a) (w a)) :
    ∃ n : A → ℝ × ℂ, Continuous n ∧ (∀ a, IsNormal (S.J (p a)) (ℓ a) (n a)) ∧ EqOn n w K := by
  have hs := fun a => exists_isNormal_iff (S.J_J (hp a)) (hi a)
  suffices h : ∃ n : C(A, ℝ × ℂ), ∀ a, n a ∈
      {n | IsNormal (S.J (p a)) (ℓ a) n} ∩ {n | a ∈ K → n = w a} by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, n.continuous, fun a => (hn a).1, fun a ha => (hn a).2 ha⟩
  refine exists_continuous_forall_mem_convex_of_local (fun a => ?_) fun a => ?_
  · refine Convex.inter ?_ ?_
    · obtain ⟨-, y, y', -, -, hiff⟩ := hs a
      intro u hu v hv α β hα hβ hαβ
      have hu' := (hiff u).1 hu
      have hv' := (hiff v).1 hv
      refine (hiff _).2 ?_
      have e : triple (α • u + β • v) y y' = α * triple u y y' + β * triple v y y' := by
        simp [triple]
        ring
      rw [e]
      rcases hα.eq_or_lt with rfl | hα
      · rw [zero_add] at hαβ
        simpa [hαβ] using hv'
      · have := mul_nonneg hβ hv'.le
        have := mul_pos hα hu'
        linarith
    · intro u hu v hv α β _ _ hαβ ha
      rw [hu ha, hv ha, ← add_smul, hαβ, one_smul]
  · by_cases ha : a ∈ K
    · refine ⟨_, ((continuous_id.prodMk hw).tendsto a).eventually
        (IsNormal.eventually hℓ hi hp (hwK a ha)), w, hw.continuousOn,
        fun b hb => ⟨hb, fun _ => rfl⟩⟩
    · obtain ⟨m, y, y', hD, -, hiff⟩ := hs a
      obtain ⟨n₀, h₀⟩ : ∃ n₀, IsNormal (S.J (p a)) (ℓ a) n₀ := by
        rcases hD.lt_or_gt with h | h
        · refine ⟨-m, (hiff _).2 ?_⟩
          have e : triple (-m) y y' = -triple m y y' := by
            simp [triple]
            ring
          rw [e]
          exact neg_pos.2 h
        · exact ⟨m, (hiff _).2 h⟩
      refine ⟨_, Filter.inter_mem (((continuous_id.prodMk continuous_const).tendsto a).eventually
        (IsNormal.eventually hℓ hi hp h₀)) (hK.isOpen_compl.mem_nhds ha), fun _ => n₀,
        continuousOn_const, fun b hb => ⟨hb.1, fun hb' => absurd hb' hb.2⟩⟩

end FloerAnalysis.TriangleSpinClass

end
