/-
Linear models of moves near points of an orbifold whose local groups have order at most two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FixedFibre
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Involution
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.LinearChart
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Model

/-!
# Existence of linear models

Near a point of the manifold over an orbifold whose local group has order at most two there are
coordinates of the manifold and of a bundle in which the moves are linear.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_linearFibres`: coordinates of the fibres.
* `FurtherProofs.Orbifold.two_le_finrank_eqLocus`: automorphisms of the quaternions.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_linearModel`: linear models in dimension four.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Module Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **Coordinates of the fibres** near a fixed point in which the action of a move is constant. -/
theorem MetricBundle.exists_linearFibres {n : ℕ} {T : MetricFrame I X n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (F : MetricBundle T V) {m : Move I X} {y : Cover I X} (hm : y ∈ (move m).source)
    (hy : move m y = y) (hmm : ∀ᶠ u in 𝓝 y, move m (move m u) = u) :
    ∃ (turn : Cover I X → V ≃L[ℝ] V) (B : V →L[ℝ] V), (∀ v, B (B v) = v) ∧
      (∃ k l, B = F.cover.change k l y) ∧
      (∀ᶠ u in 𝓝 y, ∀ f : Cover I X → V,
        F.cover.IsSmoothAt f u ↔ ContMDiffAt I 𝓘(ℝ, V) ∞ (fun z => turn z (f z)) u) ∧
      ∀ᶠ u in 𝓝 y, u ∈ regular → ∀ v, turn (move m u) v = B (turn u v) := by
  have hk := T.cover.mem_source_index y
  have hσy := tendsto_move hm hy
  have hks := (T.cover.isOpen_source _).eventually_mem hk
  have hb := F.eventually_contMDiffAt_fibreMove hm hy
  have hbt := F.eventually_turn_move hm
  have hbb := F.eventually_fibreMove_fibreMove hm hy hmm
  have hB := F.fibreMove_fibreMove hm hy hmm
  have hBc : F.fibreMove m y y = F.cover.change _ _ y :=
    congrArg (F.cover.change (T.cover.index y) (T.carry m (T.cover.index y))) hy
  set k := T.cover.index y
  set b := F.fibreMove m y
  set B := b y
  -- the mean of the two readings
  set G : Cover I X → V →L[ℝ] V := fun u => (1 / 2 : ℝ) • (.id ℝ V + B ∘L b u)
  have hGy : G y = (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) := by
    refine ContinuousLinearMap.ext fun v => ?_
    change (1 / 2 : ℝ) • (v + B (B v)) = v
    rw [hB, ← two_smul ℝ, smul_smul]
    norm_num
  have hG : ∀ᶠ u in 𝓝 y, ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ G u := by
    have h1 : ContDiff ℝ ∞ fun A : V →L[ℝ] V => (1 / 2 : ℝ) • (.id ℝ V + B ∘L A) := by
      fun_prop
    exact hb.mono fun u hu => h1.contMDiff.contMDiffAt.comp u hu
  obtain ⟨g, hg⟩ : ∃ g : Cover I X → V ≃L[ℝ] V, ∀ᶠ u in 𝓝 y, (g u : V →L[ℝ] V) = G u :=
    (hG.self_of_nhds.continuousAt.eventually (hGy ▸ ContinuousLinearEquiv.nhds _)).choice
  refine ⟨fun u => (F.cover.turn k u).toContinuousLinearEquiv.trans (g u), B, hB,
    ⟨_, _, hBc⟩, ?_, ?_⟩
  · filter_upwards [hg.eventually_nhds, hG, hks] with u h1 h2 h3 f
    rw [InstantonKnot.MetricBundle.isSmoothAt_iff h3]
    refine ⟨fun h => (h2.clm_apply h).congr_of_eventuallyEq
      (h1.mono fun z hz => congrArg (fun A : V →L[ℝ] V => A (F.cover.turn k z (f z))) hz),
        fun h => ?_⟩
    have h4 : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (fun z => (G z).inverse) u :=
      (h1.self_of_nhds ▸ contDiffAt_map_inverse (g u)).contMDiffAt.comp u h2
    refine (h4.clm_apply h).congr_of_eventuallyEq (h1.mono fun z hz => ?_)
    simp only [← hz, ContinuousLinearMap.inverse_equiv]
    exact ((g z).symm_apply_apply _).symm
  · filter_upwards [hg, hσy.eventually hg, hbt, hbb] with u h1 h2 h3 h4 hu v
    change (g (move m u) : V →L[ℝ] V) (F.cover.turn k (move m u) v) =
      B ((g u : V →L[ℝ] V) (F.cover.turn k u v))
    rw [h1, h2, h3 hu]
    change (1 / 2 : ℝ) • (b u _ + B (b (move m u) (b u _))) = B ((1 / 2 : ℝ) • (_ + B (b u _)))
    rw [h4 hu, map_smul, map_add, hB, add_comm]
    rfl

/-- An automorphism of order two of the quaternions fixes a space of dimension at least two. -/
theorem two_le_finrank_eqLocus {B : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} (hB : ∀ q, B (B q) = q)
    (hmul : ∀ p q, B (p * q) = B p * B q) :
    2 ≤ finrank ℝ (LinearMap.eqLocus B LinearMap.id) := by
  have hB1 : B 1 = 1 := by
    have h1 : B 1 * B 1 = B 1 := by rw [← hmul, one_mul]
    exact (mul_eq_left₀ fun h => one_ne_zero ((hB 1).symm.trans (by rw [h, map_zero]))).1 h1
  set W := LinearMap.eqLocus B LinearMap.id
  by_contra! h
  have h1 : (⟨1, hB1⟩ : W) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  have h2 : finrank ℝ W = 1 := by
    have := (finrank_pos_iff_exists_ne_zero (R := ℝ)).2 ⟨_, h1⟩
    omega
  have key (q : ℍ[ℝ]) (hq : q.re = 0) (hqq : q * q = -1) : B q = -q := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h2 h1
      ⟨q + B q, show B (q + B q) = q + B q by rw [map_add, hB, add_comm]⟩
    have h3 : B q = c • 1 - q := eq_sub_iff_add_eq'.2 (congrArg Subtype.val hc).symm
    have h4 : B q * B q = -1 := by rw [← hmul, hqq, map_neg, hB1]
    have h5 := congrArg QuaternionAlgebra.re h4
    simp [h3, sub_mul, mul_sub, hqq, hq] at h5
    simpa [h5] using h3
  obtain ⟨i, i0, i1, i2, i3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, j0, j1, j2, j3⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have h3 : B (i * j) = -(i * j) := key _ (by simp [i0, i1, i2, i3, j0, j1, j2, j3])
    (by ext <;> simp [i0, i1, i2, i3, j0, j1, j2, j3])
  rw [hmul, key i i0 (by ext <;> simp [i0, i1, i2, i3]),
    key j j0 (by ext <;> simp [j0, j1, j2, j3]), neg_mul_neg] at h3
  have h4 := congrArg QuaternionAlgebra.imK h3
  simp [i0, i1, i2, i3, j0, j1, j2, j3] at h4
  norm_num at h4

/-- **Linear models near a point** of an orbifold of dimension four and of a bundle of quaternion
algebras.  At least as many values as points are fixed. -/
theorem QuaternionBundle.exists_linearModel {T : MetricFrame I X 4} (F : QuaternionBundle T)
    {y : Cover I X} (h : IsDoubleAt I y) {O : Set (Cover I X)} (hO : O ∈ 𝓝 y) :
    ∃ (s : Finset (Move I X)) (e m : Move I X) (D : F.toMetricBundle.LinearModel m),
      D.chart.source ⊆ O ∧ y ∈ D.chart.source ∧ D.chart y = 0 ∧ IsUniformized D.chart.source s ∧
        (∀ k, k ∈ s ↔ k = e ∨ k = m) ∧ (∀ u ∈ D.chart.source, move e u = u) ∧
        (m = e ∨ move m y = y) ∧
        finrank ℝ (LinearMap.eqLocus D.onBase.toLinearMap LinearMap.id) ≤
          finrank ℝ (LinearMap.eqLocus D.onFibre.toLinearMap LinearMap.id) := by
  obtain ⟨W, s, e, m, hyW, hWO, hW, hs, he, hmm, hem⟩ := h.exists_involution hO
  have hm : m ∈ s := (hs m).2 (.inr rfl)
  have hmy : move m y = y := by
    obtain rfl | h := hem
    exacts [he y hyW, h]
  have hWy : W ∈ 𝓝 y := hW.isOpen.mem_nhds hyW
  have hmm' : ∀ᶠ u in 𝓝 y, move m (move m u) = u := mem_of_superset hWy hmm
  obtain ⟨L, a, hLa, hdet⟩ := T.exists_rotation (hW.subset_source hm hyW) hmy
  obtain ⟨turn, B, hBB, ⟨k, l, rfl⟩, hsm, hturn⟩ :=
    F.exists_linearFibres (hW.subset_source hm hyW) hmy hmm'
  set B := F.cover.change k l y
  obtain ⟨φ, ρ, hφO, hyφ, hφy, htarget, h1, h2, h3⟩ := exists_linearChart
    (mem_of_superset hWy fun u hu => (contMDiffOn_move m).contMDiffAt
      ((move m).open_source.mem_nhds (hW.subset_source hm hu))) hmm' hmy L a hLa
    (inter_mem hWy (inter_mem hsm hturn))
  let D : F.toMetricBundle.LinearModel m := ⟨φ, ρ, turn, a, B, htarget, h1, h2,
    fun hu => (hφO hu).2.1 _, fun hu => (h3 _ hu).2, fun hu => (hφO hu).2.2⟩
  refine ⟨s, e, m, D, fun u hu => hWO (hφO hu).1, hyφ, hφy, ⟨φ.open_source,
    fun hk u hu => hW.subset_source hk (hφO hu).1, fun {k} hk u hu => ?_, fun hu =>
      (hW.surjOn (hφO hu).1).mono subset_rfl (inter_subset_inter_left _ fun z hz => (hφO hz).1),
        fun hu => hW.injOn (hφO hu).1⟩, hs, fun u hu => he u (hφO hu).1, hem, ?_⟩
  · obtain rfl | rfl := (hs k).1 hk
    · rwa [he u (hφO hu).1]
    · exact (h3 u hu).1
  · change finrank ℝ (LinearMap.eqLocus a.toLinearMap LinearMap.id) ≤
      finrank ℝ (LinearMap.eqLocus B.toLinearMap LinearMap.id)
    have hV : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    by_cases ha : ∃ v, a v ≠ v
    · have haa (v) : a (a v) = v := by
        obtain ⟨v, rfl⟩ := L.surjective v
        exact (congrArg a (hLa v)).trans ((hLa _).trans (congrArg L
          (mfderiv_mfderiv_of_involution ((contMDiffOn_move m).contMDiffAt
            ((move m).open_source.mem_nhds (hW.subset_source hm hyW))) hmm' hmy v)))
      have h4 := finrank_eqLocus_add_two_le haa hdet ha
      have h5 := two_le_finrank_eqLocus (B := B.toLinearMap) hBB fun p q => by
        obtain ⟨p, rfl⟩ := (F.cover.turn l y).surjective p
        obtain ⟨q, rfl⟩ := (F.cover.turn l y).surjective q
        simp only [B, ContinuousLinearMap.coe_coe, InstantonKnot.MetricBundle.change_apply,
          LinearIsometryEquiv.symm_apply_apply, ← F.turn_mul]
      omega
    · push Not at ha
      obtain ⟨u, hur, hu⟩ := dense_regular.inter_nhds_nonempty (φ.open_source.mem_nhds hyφ)
      have hmu : move m u = u := φ.injOn (h3 u hu).1 hu (((h3 u hu).2).trans (ha _))
      have h6 : LinearMap.eqLocus B.toLinearMap LinearMap.id = ⊤ := eq_top_iff.2 fun v _ => by
        obtain ⟨v, rfl⟩ := (turn u).surjective v
        have h := (hφO hu).2.2 hur v
        rw [hmu] at h
        exact h.symm
      rw [h6, finrank_top, Quaternion.finrank_eq_four]
      exact (Submodule.finrank_le _).trans_eq hV

end FurtherProofs.Orbifold
