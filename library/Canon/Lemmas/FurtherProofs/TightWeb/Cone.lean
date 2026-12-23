/-
Cone charts at the vertices of a web in space.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.Port.Manifold.MorseFlow.SphereModel.Field
import Canon.Lemmas.FurtherProofs.TightWeb.Basic

/-!
# Cone charts at the vertices of a web in space

Three distinct rays in a plane are carried to the standard tripod by a homeomorphism of space that
is linear on rays and smooth off the origin: a linear map after `x ↦ x + |x| c`, where `c` is a
vector shorter than one.

## Main results

* `FurtherProofs.TightWeb.exists_homeomorph_rays`: the homeomorphism of space.
* `FurtherProofs.TightWeb.isWeb_image_toSphere`: a web in space is a web in the 3-sphere.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open InstantonWeb

/-- For a vector `c` shorter than one, `x ↦ x + |x| c` is a homeomorphism of space, smooth off the
origin. -/
theorem exists_homeomorph_add_norm {c : Space} (hc : ‖c‖ < 1) :
    ∃ P : Space ≃ₜ Space, (∀ x, P x = x + ‖x‖ • c) ∧
      ∀ x ≠ 0, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P x := by
  have hP : ApproximatesLinearOn (fun x : Space => x + ‖x‖ • c)
      (ContinuousLinearEquiv.refl ℝ Space : Space →L[ℝ] Space) univ ‖c‖₊ := fun x _ y _ => by
    have e : x + ‖x‖ • c - (y + ‖y‖ • c) -
        (ContinuousLinearEquiv.refl ℝ Space : Space →L[ℝ] Space) (x - y) = (‖x‖ - ‖y‖) • c := by
      rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply, sub_smul]
      abel
    rw [e, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (norm_nonneg c)
  refine ⟨hP.toHomeomorph _ (Or.inr ?_), fun x => rfl, fun x hx => ?_⟩
  · simpa [← NNReal.coe_lt_coe] using hc
  · have hs : ContDiffOn ℝ ∞ (fun x : Space => x + ‖x‖ • c) {0}ᶜ := fun y hy =>
      (contDiffAt_id.add ((contDiffAt_norm ℝ hy).smul contDiffAt_const)).contDiffWithinAt
    refine Port.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_compl_singleton
      (contMDiffOn_iff_contDiffOn.2 hs) hx ?_
    set N := fderiv ℝ (fun y : Space => ‖y‖) x
    have hN : ∀ v, ‖N v‖ ≤ ‖v‖ := fun v => by
      simpa using N.le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ lipschitzWith_one_norm) v
    have hd : HasFDerivAt (fun x : Space => x + ‖x‖ • c)
        (ContinuousLinearMap.id ℝ Space + N.smulRight c) x :=
      (hasFDerivAt_id x).add
        (((contDiffAt_norm ℝ hx).differentiableAt (n := 1) one_ne_zero).hasFDerivAt.smul_const c)
    have hi : Function.Injective (ContinuousLinearMap.id ℝ Space + N.smulRight c) :=
      (injective_iff_map_eq_zero _).2 fun v hv => by
        have e : v = -(N v • c) := eq_neg_of_add_eq_zero_left hv
        have h1 : ‖v‖ ≤ ‖v‖ * ‖c‖ := by
          conv_lhs => rw [e, norm_neg, norm_smul]
          exact mul_le_mul_of_nonneg_right (hN v) (norm_nonneg c)
        have h2 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
        exact norm_eq_zero.1 h2
    rw [mfderiv_eq_fderiv]
    change Function.Bijective (fderiv ℝ (fun x : Space => x + ‖x‖ • c) x)
    rw [hd.fderiv]
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- Two pairs of independent vectors of space differ by a linear automorphism. -/
theorem exists_map_eq {u v u' v' : Space} (h : LinearIndependent ℝ ![u, v])
    (h' : LinearIndependent ℝ ![u', v']) : ∃ L : Space ≃L[ℝ] Space, L u = u' ∧ L v = v' := by
  have key : ∀ {u v : Space}, LinearIndependent ℝ ![u, v] →
      ∃ B : Module.Basis (Fin 3) ℝ Space, B 0 = u ∧ B 1 = v := fun {u v} h => by
    obtain ⟨w, hw⟩ := exists_linearIndependent_snoc_of_lt_finrank h (by simp)
    refine ⟨basisOfLinearIndependentOfCardEqFinrank hw (by simp), ?_, ?_⟩ <;>
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exacts [rfl, rfl]
  obtain ⟨B, rfl, rfl⟩ := key h
  obtain ⟨B', rfl, rfl⟩ := key h'
  exact ⟨(B.equiv B' (Equiv.refl _)).toContinuousLinearEquiv, by simp, by simp⟩

/-- Of three non-zero numbers two have the same sign. -/
theorem exists_mul_pos {c : Fin 3 → ℝ} (hc : ∀ i, c i ≠ 0) : ∃ k, 0 < c (k + 1) * c (k + 2) := by
  by_contra! h
  have h0 := (h 0).lt_of_ne (mul_ne_zero (hc _) (hc _))
  have h1 := (h 1).lt_of_ne (mul_ne_zero (hc _) (hc _))
  have h2 := (h 2).lt_of_ne (mul_ne_zero (hc _) (hc _))
  have := mul_pos_of_neg_of_neg h0 h1
  have := mul_neg_of_pos_of_neg this h2
  simp at this
  nlinarith [sq_nonneg (c 0 * c 1 * c 2)]

/-- The ends of the three legs of the standard tripod. -/
def foot (k : Fin 3) : Space :=
  !₂[Real.cos (2 * Real.pi * k / 3), Real.sin (2 * Real.pi * k / 3), 0]

theorem tripod_eq_rays : tripod = rays foot := by
  ext x
  constructor
  · rintro ⟨h2, k, t, ht, h0, h1⟩
    refine ⟨k, t, ht, ?_⟩
    ext i
    fin_cases i <;> simp [foot, h0, h1, h2]
  · rintro ⟨k, t, ht, rfl⟩
    exact ⟨by simp [foot], k, t, ht, by simp [foot], by simp [foot]⟩

theorem norm_foot (k : Fin 3) : ‖foot k‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [foot]

theorem foot_eq : foot = ![!₂[1, 0, 0], !₂[-2⁻¹, √3 / 2, 0], !₂[-2⁻¹, -(√3 / 2), 0]] := by
  funext k
  have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have h2 : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
  ext i
  fin_cases k <;> fin_cases i <;> simp [foot, h1, h2, Real.cos_add_pi, Real.sin_add_pi]

theorem foot_add_foot (k : Fin 3) : foot k + foot (k + 1) + foot (k + 2) = 0 := by
  ext i
  fin_cases k <;> fin_cases i <;> simp [foot_eq] <;> norm_num

theorem linearIndependent_foot (k : Fin 3) : LinearIndependent ℝ ![foot k, foot (k + 1)] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h3 : √3 ≠ 0 := by positivity
  fin_cases k <;> simp [foot_eq] at h0 h1
  · constructor <;> linarith
  · have e : t + s = 0 ∧ t - s = 0 :=
      ⟨by linarith, (mul_eq_zero.1 (by linarith : (t - s) * √3 = 0)).resolve_right h3⟩
    constructor <;> linarith
  · constructor <;> linarith

/-- Three distinct rays in a plane are those through the feet of the standard tripod, all moved by
a vector shorter than one, up to a linear automorphism. -/
theorem exists_map_foot {d : Fin 3 → Space} (h0 : ∀ i, d i ≠ 0)
    (hd : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) (hl : ¬ LinearIndependent ℝ d) :
    ∃ (c : Space) (L : Space ≃L[ℝ] Space), ‖c‖ < 1 ∧
      ∀ i, ∃ b : ℝ, 0 < b ∧ L (foot i + c) = b • d i := by
  have hray : ∀ {i j}, i ≠ j → ∀ {r : ℝ}, d i = r • d j → r < 0 := fun {i j} hij r hr => by
    by_contra! h
    exact hd i j hij (hr ▸ SameRay.sameRay_nonneg_smul_left (d j) h)
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hl
  have hsum : ∀ k, g k • d k + g (k + 1) • d (k + 1) + g (k + 2) • d (k + 2) = 0 := fun k => by
    rw [← hg, Fin.sum_univ_three]
    fin_cases k <;> simp <;> abel
  have h12 : ∀ k : Fin 3, k + 1 ≠ k + 2 ∧ k + 1 ≠ k ∧ k + 2 ≠ k := by decide
  have hall : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  obtain ⟨k, p, q, r, hq, hr, e⟩ : ∃ (k : Fin 3) (p q r : ℝ), 0 < q ∧ 0 < r ∧
      p • d k + q • d (k + 1) + r • d (k + 2) = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, 0 < g (k + 1) * g (k + 2) := by
      by_cases hz : ∀ i, g i ≠ 0
      · exact exists_mul_pos hz
      · push Not at hz
        obtain ⟨k, hk⟩ := hz
        have h := hsum k
        rw [hk, zero_smul, zero_add] at h
        have h1 : g (k + 1) ≠ 0 := fun h1 => by
          rw [h1, zero_smul, zero_add, smul_eq_zero_iff_left (h0 _)] at h
          rcases hall k i₀ with rfl | rfl | rfl
          exacts [hi₀ hk, hi₀ h1, hi₀ h]
        have h2 := hray (h12 k).1 (r := -((g (k + 1))⁻¹ * g (k + 2))) (by
          rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h, inv_smul_smul₀ h1])
        refine ⟨k, ?_⟩
        have h3 := mul_pos (sq_pos_of_ne_zero h1) (neg_lt_zero.1 h2)
        rwa [sq, mul_assoc, mul_inv_cancel_left₀ h1] at h3
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hk with h | h
    · exact ⟨k, _, _, _, h.1, h.2, hsum k⟩
    · refine ⟨k, -g k, _, _, neg_pos.2 h.1, neg_pos.2 h.2, ?_⟩
      rw [← neg_eq_zero, ← hsum k]
      simp only [neg_smul]
      abel
  have hi : LinearIndependent ℝ ![d k, d (k + 1)] := by
    refine (LinearIndependent.pair_iff' (h0 k)).2 fun a ha => ?_
    have e2 : d (k + 2) = (-(r⁻¹ * (p + q * a))) • d k := by
      rw [← inv_smul_smul₀ hr.ne' (d (k + 2)), eq_neg_of_add_eq_zero_right e, ← ha]
      module
    have h2 := hray (h12 k).2.2 e2
    have h1 := hray (h12 k).2.1 ha.symm
    have h3 := hray (h12 k).1 (r := a * (-(r⁻¹ * (p + q * a)))⁻¹) (by
      rw [e2, mul_smul, inv_smul_smul₀ h2.ne, ha])
    exact (mul_pos_of_neg_of_neg h1 (inv_lt_zero.2 h2)).not_gt h3
  obtain ⟨s, a, hs, ha, hsa⟩ : ∃ s a : ℝ, |s| < 1 ∧ 0 < a ∧ (1 - 2 * s) * a = (1 + s) * p := by
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · exact ⟨3 / 4, -(7 / 2 * p), by norm_num [abs_lt], by linarith, by ring⟩
    · exact ⟨1 / 2, 1, by norm_num [abs_lt], one_pos, by norm_num⟩
    · exact ⟨0, p, by simp, hp, by ring⟩
  have hs' : 0 < 1 + s := by linarith [(abs_lt.1 hs).1]
  obtain ⟨x, rfl⟩ : ∃ x, a = (1 + s) * x := ⟨a / (1 + s), (mul_div_cancel₀ a hs'.ne').symm⟩
  have hx : 0 < x := pos_of_mul_pos_right ha hs'.le
  obtain rfl : p = (1 - 2 * s) * x := mul_left_cancel₀ hs'.ne' (by rw [← hsa]; ring)
  obtain ⟨L, hL, hL'⟩ := exists_map_eq (linearIndependent_foot k)
    (u' := x • d k) (v' := q • d (k + 1) - (s * x) • d k)
    (LinearIndependent.pair_iff.2 fun m n h => by
      have h := LinearIndependent.pair_iff.1 hi (m * x - n * (s * x)) (n * q) (by rw [← h]; module)
      obtain rfl := (mul_eq_zero.1 h.2).resolve_right hq.ne'
      simpa [hx.ne'] using h.1)
  refine ⟨s • foot k, L, by rwa [norm_smul, norm_foot, mul_one], fun i => ?_⟩
  rcases hall k i with rfl | rfl | rfl
  · refine ⟨_, ha, ?_⟩
    rw [map_add, map_smul, hL]
    module
  · refine ⟨q, hq, ?_⟩
    rw [map_add, map_smul, hL, hL']
    module
  · refine ⟨r, hr, ?_⟩
    rw [eq_neg_of_add_eq_zero_right (foot_add_foot k), eq_neg_of_add_eq_zero_right e, map_add,
      map_neg, map_add, map_smul, hL, hL']
    module

/-- Three distinct rays in a plane are carried to the standard tripod by a homeomorphism of space
that is smooth off the origin. -/
theorem exists_homeomorph_rays {d : Fin 3 → Space} (h0 : ∀ i, d i ≠ 0)
    (hd : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) (hl : ¬ LinearIndependent ℝ d) :
    ∃ h : Space ≃ₜ Space, h 0 = 0 ∧ (∀ x, h x ∈ rays d ↔ x ∈ tripod) ∧
      ∀ x ≠ 0, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x := by
  obtain ⟨c, L, hc, hL⟩ := exists_map_foot h0 hd hl
  obtain ⟨P, hP, hs⟩ := exists_homeomorph_add_norm hc
  have key : ∀ i (t : ℝ), 0 ≤ t → L (P (t • foot i)) = t • L (foot i + c) := fun i t ht => by
    rw [hP, norm_smul, norm_foot, mul_one, Real.norm_of_nonneg ht, ← smul_add, map_smul]
  refine ⟨P.trans L.toHomeomorph, by simp [hP], fun x => ?_, fun x hx => ?_⟩
  · rw [tripod_eq_rays]
    constructor
    · rintro ⟨i, t, ht, hx⟩
      obtain ⟨b, hb, e⟩ := hL i
      refine ⟨i, t / b, by positivity, P.injective (L.injective ?_)⟩
      rw [key i _ (by positivity), e, smul_smul, div_mul_cancel₀ _ hb.ne']
      exact hx
    · rintro ⟨i, t, ht, rfl⟩
      obtain ⟨b, hb, e⟩ := hL i
      refine ⟨i, t * b, by positivity, ?_⟩
      rw [mul_smul, ← e]
      exact key i t ht
  · exact (hs x hx).comp _ _ (L.toDiffeomorph.isLocalDiffeomorph _)

theorem toSphere_eq : toSphere = Port.toSphereThree := by
  funext x
  have h : ‖x‖ ^ 2 = Port.sqLength x := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Port.sqLength]
  ext k
  fin_cases k <;> simp [toSphere, Port.toSphereThree, Port.SphereThree.mk', h]

theorem smul_mem_tripod_iff {t : ℝ} (ht : 0 < t) {x : Space} : t • x ∈ tripod ↔ x ∈ tripod := by
  rw [tripod_eq_rays]
  constructor
  · rintro ⟨i, s, hs, e⟩
    exact ⟨i, t⁻¹ * s, by positivity, by rw [mul_smul, ← e, inv_smul_smul₀ ht.ne']⟩
  · rintro ⟨i, s, hs, rfl⟩
    exact ⟨i, t * s, by positivity, smul_smul _ _ _⟩

/-- A homeomorphism of open sets that is smooth both ways is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_coe {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    {e : OpenPartialHomeomorph Space M} (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target) {x : Space} (hx : x ∈ e.source) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x :=
  ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, he, he'⟩, hx, fun _ _ => rfl⟩

/-- A web in space, seen in the 3-sphere. -/
theorem isWeb_image_toSphere (K : Web) :
    IsWeb (toSphere '' K.carrier) (toSphere '' K.vertices) := by
  rw [toSphere_eq]
  have hinj := Port.toSphereThree_injective
  refine ⟨(K.isCompact_carrier.image Port.continuous_toSphereThree).isClosed,
    K.finite_vertices.image _, ?_, ?_⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hv⟩
    obtain ⟨φ, hpφ, h0, hs, hs', hφ⟩ := K.smooth_edge p ⟨hp, fun h => hv ⟨p, h, rfl⟩⟩
    have hp' := Port.ofSphereThree_toSphereThree p
    refine ⟨Port.stereoChart.trans φ, ⟨Port.toSphereThree_ne_northPole p, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (· ∈ φ.source) hp').mpr hpφ
    · exact (congrArg φ hp').trans h0
    · exact hs.contMDiffOn.comp (Port.contMDiffOn_ofSphereThree.mono inter_subset_left)
        inter_subset_right
    · exact Port.contMDiff_toSphereThree.comp_contMDiffOn (hs'.contMDiffOn.mono inter_subset_left)
    · intro y hy
      have h := hφ (Port.ofSphereThree y) hy.2
      rwa [← hinj.mem_set_image, Port.toSphereThree_ofSphereThree hy.1] at h
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨d, hd0, hd, hl, φ, hvφ, h0, hs, hs', hφ⟩ := K.planar_vertex v hv
    obtain ⟨h, hh0, hh, hsh⟩ := exists_homeomorph_rays hd0 hd hl
    have hφ0 : φ.symm 0 = v := h0 ▸ φ.left_inv hvφ
    have hN := φ.isOpen_inter_preimage_symm (K.finite_vertices.subset
      (sdiff_subset (t := {v}))).isClosed.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hN.preimage h.continuous) 0
      ⟨by rw [hh0, ← h0]; exact φ.map_source hvφ, by simp [hh0, hφ0]⟩
    let σ := OpenPartialHomeomorph.univBall (0 : Space) ε
    have hσ : ∀ x, σ x ∈ ball (0 : Space) ε := fun x => by
      rw [← OpenPartialHomeomorph.univBall_target _ hε]
      exact σ.map_source (by simp [σ])
    have hσt : ∀ x, ∃ t : ℝ, 0 < t ∧ σ x = t • x := fun x =>
      ⟨ε * (√(1 + ‖x‖ ^ 2))⁻¹, by positivity, by
        simp [σ, OpenPartialHomeomorph.univBall, hε, OpenPartialHomeomorph.univUnitBall,
          OpenPartialHomeomorph.unitBallBall, mul_smul]⟩
    let G := (σ.trans h.toOpenPartialHomeomorph).trans φ.symm
    have hσ0 : σ 0 = 0 := by simp [σ]
    have hG : G.source = univ := eq_univ_of_forall fun x =>
      ⟨⟨by simp [σ], trivial⟩, (hball (hσ x)).1⟩
    refine ⟨fun x => Port.toSphereThree (φ.symm (h (σ x))), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact Port.isOpenEmbedding_toSphereThree.comp (G.isOpenEmbedding hG)
    · rintro ⟨x, hx⟩
      obtain ⟨t, ht, e⟩ := hσt x
      have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ σ x :=
        isLocalDiffeomorphAt_coe OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
          (OpenPartialHomeomorph.univBall_target (0 : Space) hε ▸
            OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn) (by simp)
      have h2 := hsh (σ x) (e ▸ smul_ne_zero ht.ne' hx)
      have h3 := isLocalDiffeomorphAt_coe (e := φ.symm) hs'.contMDiffOn hs.contMDiffOn
        (hball (hσ x)).1
      have h4 := isLocalDiffeomorphAt_coe (e := Port.stereoChart.symm)
        Port.contMDiff_toSphereThree.contMDiffOn Port.contMDiffOn_ofSphereThree
        (mem_univ (φ.symm (h (σ x))))
      exact ((h1.comp _ _ h2).comp _ _ h3).comp _ _ h4
    · ext x
      obtain ⟨t, ht, e⟩ := hσt x
      have hx := (hball (hσ x)).1
      rw [mem_preimage, hinj.mem_set_image, hφ _ (φ.map_target hx), φ.right_inv hx, hh, e,
        smul_mem_tripod_iff ht]
    · ext x
      rw [mem_preimage, hinj.mem_set_image, mem_singleton_iff]
      constructor
      · intro hx
        obtain ⟨h1, h2⟩ := hball (hσ x)
        have h3 : φ.symm (h (σ x)) = v := not_not.1 fun h3 => h2 ⟨hx, h3⟩
        obtain ⟨t, ht, e⟩ := hσt x
        have h4 : σ x = 0 := h.injective (by rw [hh0, ← h0, ← h3, φ.right_inv h1])
        exact (smul_eq_zero.1 (e ▸ h4)).resolve_left ht.ne'
      · rintro rfl
        rwa [hσ0, hh0, hφ0]
    · simp only [hσ0, hh0, hφ0]

end FurtherProofs.TightWeb
