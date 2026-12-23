/-
Tubes about discs in closed four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Cell
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# Tubes about discs in closed four-manifolds

An immersion of `ℝᵏ` in a closed four-manifold which is injective has a tube about the image of each
ball: near one point it is flat in suitable coordinates, and an ambient isotopy stretches a small
ball to a large one.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour squash squash_zero norm_squash_lt injective_squash
  isLocalDiffeomorph_squash isInteriorPoint exists_ambientIsotopy_of_family)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {N : ClosedFour} {k l : ℕ} {c : EuclideanSpace ℝ (Fin k) → N.carrier}

/-- An injective linear map is completed to coordinates. -/
theorem exists_complement (hkl : k + l = 4)
    {D : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 4)} (hD : Injective D) :
    ∃ L : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin 4),
      Bijective (D.coprod L) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.range (D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 4)))
  have h1 := Submodule.finrank_add_eq_of_isCompl hq
  rw [LinearMap.finrank_range_of_inj (show Injective (D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 4)) from hD), finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at h1
  let e : EuclideanSpace ℝ (Fin l) ≃ₗ[ℝ] q := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_euclideanSpace_fin]
    omega)
  let L : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (q.subtype ∘ₗ (e : EuclideanSpace ℝ (Fin l) →ₗ[ℝ] q)).toContinuousLinearMap
  have hL : ∀ v, L v = e v := fun v => rfl
  have hinj : Injective (D.coprod L) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨x, v⟩ h => ?_
    have h2 : D x + e v = 0 := h
    have h3 : D x = 0 := Submodule.disjoint_def.1 hq.disjoint _ (LinearMap.mem_range_self _ x) (by
      rw [show D x = -(e v : EuclideanSpace ℝ (Fin 4)) from eq_neg_of_add_eq_zero_left h2]
      exact q.neg_mem (e v).2)
    rw [h3, zero_add, ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff] at h2
    exact Prod.ext (hD (h3.trans (map_zero D).symm)) h2
  exact ⟨L, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D.coprod L : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4))) (by simp [hkl])).1 hinj⟩

/-- An immersion is flat near a point in suitable coordinates. -/
theorem exists_isLocalDiffeomorphAt (hkl : k + l = 4) (hc : ContMDiff (𝓡 k) (𝓡∂ 4) ∞ c)
    (hd : Injective (mfderiv (𝓡 k) (𝓡∂ 4) c 0)) :
    ∃ F : CellModel k l → N.carrier,
      IsLocalDiffeomorphAt ((𝓡 k).prod (𝓡 l)) (𝓡∂ 4) ∞ F 0 ∧ ∀ᶠ x in 𝓝 0, F (x, 0) = c x := by
  have hχ := isLocalDiffeomorphAt_extChartAt (isInteriorPoint (c 0))
  have hg : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin k)),
      ContMDiffAt (𝓡 k) (𝓡 4) ∞ (extChartAt (𝓡∂ 4) (c 0) ∘ c) x := by
    filter_upwards [hc.continuous.continuousAt.eventually_mem
      (chart_source_mem_nhds (EuclideanHalfSpace 4) (c 0))] with x hx
    exact (contMDiffAt_extChartAt' hx).comp x hc.contMDiffAt
  have hgd := (hg.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨L, hL⟩ := exists_complement hkl (D := mfderiv (𝓡 k) (𝓡 4)
    (extChartAt (𝓡∂ 4) (c 0) ∘ c) 0) (by
      rw [mfderiv_comp (0 : EuclideanSpace ℝ (Fin k)) (hχ.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))]
      exact (hχ.mfderivToContinuousLinearEquiv (by simp)).injective.comp hd)
  let G : CellModel k l → EuclideanSpace ℝ (Fin 4) := fun p =>
    extChartAt (𝓡∂ 4) (c 0) (c p.1) + L p.2
  have hG : IsLocalDiffeomorphAt ((𝓡 k).prod (𝓡 l)) (𝓡 4) ∞ G 0 := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [continuousAt_fst.eventually hg] with p hp
      exact (hp.comp p contMDiffAt_fst).add (L.contMDiff.contMDiffAt.comp p contMDiffAt_snd)
    · have h1 := (hgd.comp (0 : CellModel k l) (hasMFDerivAt_fst 0)).add
        (L.hasMFDerivAt.comp (0 : CellModel k l) (hasMFDerivAt_snd 0))
      rw [show mfderiv ((𝓡 k).prod (𝓡 l)) (𝓡 4) G 0 = _ from h1.mfderiv]
      exact hL
  have hG0 : G 0 = extChartAt (𝓡∂ 4) (c 0) (c 0) := by
    simp [G]
  refine ⟨hχ.localInverse ∘ G, hG.comp _ _ (hG0 ▸ hχ.localInverse_isLocalDiffeomorphAt), ?_⟩
  filter_upwards [hc.continuous.continuousAt.eventually hχ.localInverse_eventuallyEq_left] with x hx
  simpa [G] using hx

/-- An immersion has a small tube near each point. -/
theorem exists_tube_near (hkl : k + l = 4) (hc : ContMDiff (𝓡 k) (𝓡∂ 4) ∞ c)
    (hd : Injective (mfderiv (𝓡 k) (𝓡∂ 4) c 0)) {O : Set N.carrier} (hO : IsOpen O) (h0 : c 0 ∈ O)
    {R : ℝ} (hR : 0 < R) :
    ∃ (δ : ℝ) (φ : CellModel k l → N.carrier), 0 < δ ∧ δ ≤ R ∧
      IsLocalDiffeomorph ((𝓡 k).prod (𝓡 l)) (𝓡∂ 4) ∞ φ ∧ Injective φ ∧ range φ ⊆ O ∧
      ∀ x, φ (x, 0) = c (squash δ x) := by
  obtain ⟨F, ⟨Φ, hΦ0, hΦ⟩, hFc⟩ := exists_isLocalDiffeomorphAt hkl hc hd
  have hF0 : F 0 = c 0 := hFc.self_of_nhds
  have h1 : Φ.source ∩ F ⁻¹' O ∩ Prod.fst ⁻¹' {x | F (x, 0) = c x} ∈ 𝓝 (0 : CellModel k l) := by
    refine inter_mem (inter_mem (Φ.open_source.mem_nhds hΦ0) ?_) (continuousAt_fst hFc)
    exact (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hΦ0, hΦ⟩).continuousAt (hO.mem_nhds (hF0 ▸ h0))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
  have hδ : 0 < min ε R := lt_min hε hR
  set δ := min ε R
  let Q : CellModel k l → CellModel k l := Prod.map (squash δ) (squash δ)
  have hQ : ∀ p, Q p ∈ Φ.source ∩ F ⁻¹' O ∩ Prod.fst ⁻¹' {x | F (x, 0) = c x} := fun p => hb (by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨(norm_squash_lt hδ _).trans_le (min_le_left _ _),
      (norm_squash_lt hδ _).trans_le (min_le_left _ _)⟩)
  refine ⟨δ, F ∘ Q, hδ, min_le_right _ _, fun p => ?_, fun p q h => ?_,
    range_subset_iff.2 fun p => (hQ p).1.2, fun x => ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _ ((isLocalDiffeomorph_squash hδ _).prodMap
      (isLocalDiffeomorph_squash hδ _)) ⟨Φ, (hQ p).1.1, hΦ⟩
  · exact (injective_squash hδ).prodMap (injective_squash hδ) (Φ.injOn (hQ p).1.1 (hQ q).1.1
      ((hΦ (hQ p).1.1).symm.trans (h.trans (hΦ (hQ q).1.1))))
  · have := (hQ (x, 0)).2
    simpa [Q, squash_zero] using this

/-- An injective immersion has a tube about each ball. -/
theorem exists_tube (hkl : k + l = 4) (hc : ContMDiff (𝓡 k) (𝓡∂ 4) ∞ c) (hi : Injective c)
    (hd : ∀ x, Injective (mfderiv (𝓡 k) (𝓡∂ 4) c x)) {R : ℝ} (hR : 0 < R) {O : Set N.carrier}
    (hO : IsOpen O) (hcO : ∀ x, ‖x‖ ≤ R → c x ∈ O) :
    ∃ φ : CellModel k l → N.carrier,
      IsLocalDiffeomorph ((𝓡 k).prod (𝓡 l)) (𝓡∂ 4) ∞ φ ∧ Injective φ ∧ range φ ⊆ O ∧
      ∀ x, φ (x, 0) = c (squash R x) := by
  obtain ⟨δ, φ, hδ, hδR, hφ, hφi, hφO, hφc⟩ :=
    exists_tube_near hkl hc (hd 0) hO (hcO 0 (by simpa using hR.le)) hR
  let a : ℝ → ℝ := fun t => 1 + t * (R / δ - 1)
  have ha : ∀ t ∈ Icc (0 : ℝ) 1, 0 < a t ∧ a t * δ ≤ R := fun t ht => by
    have h1 : 1 ≤ R / δ := (one_le_div hδ).2 hδR
    have h2 : a t ≤ R / δ := by
      simp only [a]
      nlinarith [ht.2]
    exact ⟨by simp only [a]; nlinarith [ht.1], (le_div_iff₀ hδ).1 h2⟩
  have hF : ContMDiff (𝓘(ℝ).prod (𝓡 k)) (𝓡 k) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin k) => a p.1 • p.2 :=
    (contMDiff_const.add (contMDiff_fst.mul contMDiff_const)).smul contMDiff_snd
  obtain ⟨Φ, σ, hΦ, -, -, hσ1, -, hΦF⟩ := exists_ambientIsotopy_of_family (Z := N)
    (F := fun p : ℝ × EuclideanSpace ℝ (Fin k) => c (a p.1 • p.2)) isOpen_univ
    (hc.comp hF).contMDiffOn (isCompact_closedBall 0 δ) (subset_univ _)
    (fun t ht x _ y _ h => smul_right_injective _ (ha t ht).1.ne' (hi h))
    (fun t ht x _ => by
      have h1 : HasMFDerivAt (𝓡 k) (𝓡 k) (fun x : EuclideanSpace ℝ (Fin k) => a t • x) x
          (a t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) :=
        ((hasFDerivAt_id x).const_smul (a t)).hasMFDerivAt
      have h2 := ((hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp x h1).mfderiv
      change Injective (mfderiv (𝓡 k) (𝓡∂ 4) (c ∘ fun x => a t • x) x)
      rw [h2]
      exact (hd _).comp (smul_right_injective _ (ha t ht).1.ne')) hO
    (fun t ht x hx => hcO _ (by
      rw [norm_smul, Real.norm_of_nonneg (ha t ht).1.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) (ha t ht).1.le).trans
        (ha t ht).2))
  refine ⟨Φ 1 ∘ φ, fun p => (hφ p).comp _ _ ((Φ 1).isLocalDiffeomorph _),
    (Φ 1).injective.comp hφi, ?_, fun x => ?_⟩
  · rintro _ ⟨p, rfl⟩
    by_contra hc
    have h1 : Φ 1 (φ p) = φ p := (Φ 1).injective (hΦ.apply_of_notMem 1 hc)
    exact hc ((congrArg (· ∈ O) h1).mpr (hφO (mem_range_self p)))
  · have h1 := hΦF 1 (squash δ x) (mem_closedBall_zero_iff.2 (norm_squash_lt hδ x).le)
    simp only [a, hσ1, zero_mul, add_zero, one_smul, one_mul, add_sub_cancel] at h1
    rw [comp_apply, hφc, h1, squash, squash, smul_smul]
    congr 2
    field_simp

/-- **An injective immersion has a positive tube about each ball**, up to an isometry. -/
theorem exists_isCellTube (hkl : k + l = 4) (hc : ContMDiff (𝓡 k) (𝓡∂ 4) ∞ c) (hi : Injective c)
    (hd : ∀ x, Injective (mfderiv (𝓡 k) (𝓡∂ 4) c x)) {R : ℝ} (hR : 0 < R) {O : Set N.carrier}
    (hO : IsOpen O) (hcO : ∀ x, ‖x‖ ≤ R → c x ∈ O) :
    ∃ (r : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
      (φ : CellModel k l → N.carrier), IsCellTube N φ ∧ range φ ⊆ O ∧
      ∀ x, φ (x, 0) = c (squash R (r x)) := by
  obtain ⟨φ, hφ, hφi, hφO, hφc⟩ := exists_tube hkl hc hi hd hR hO hcO
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    ((Manifold.Orientation.euclidean k).prod (Manifold.Orientation.euclidean l)) N.orientation
    (n := ∞) (by simp) isPreconnected_univ (fun p _ => hφ p) with h | h
  · exact ⟨.refl ℝ _, φ, ⟨hφ, hφi, fun p => h p (mem_univ p)⟩, hφO, hφc⟩
  · obtain ⟨r, r', hr⟩ : ∃ (r : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
        (r' : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l)),
        ((Manifold.Orientation.euclidean k).prod (Manifold.Orientation.euclidean l)).Reverses
          ((Manifold.Orientation.euclidean k).prod (Manifold.Orientation.euclidean l))
          (Prod.map r r') := by
      have hr : ∀ n, 0 < n → ∃ r : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
          (Manifold.Orientation.euclidean n).Reverses (Manifold.Orientation.euclidean n) r :=
        fun n hn =>
          have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
            Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
          let ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
          ⟨_, Manifold.Orientation.euclidean_reverses_reflection v hv⟩
      have hm : ∀ {n} (r : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
          MDifferentiable (𝓡 n) (𝓡 n) r := fun r =>
        r.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiable one_ne_zero
      rcases k.eq_zero_or_pos with rfl | hk
      · obtain ⟨r, hr⟩ := hr l (by omega)
        refine ⟨.refl ℝ _, r, ?_⟩
        have h1 := Manifold.Orientation.Preserves.prodMap
          (Manifold.Orientation.Preserves.id (Manifold.Orientation.euclidean 0)) hr
          mdifferentiable_id (hm r)
        rwa [Manifold.Orientation.prod_neg] at h1
      · obtain ⟨r, hr⟩ := hr k hk
        refine ⟨r, .refl ℝ _, ?_⟩
        have h1 := Manifold.Orientation.Preserves.prodMap hr
          (Manifold.Orientation.Preserves.id (Manifold.Orientation.euclidean l))
          (hm r) mdifferentiable_id
        rwa [Manifold.Orientation.neg_prod] at h1
    have hrr : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 l)) ((𝓡 k).prod (𝓡 l)) ∞
        (Prod.map r r' : CellModel k l → CellModel k l) := fun p =>
      (r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph p.1).prodMap
        (r'.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph p.2)
    refine ⟨r, φ ∘ Prod.map r r', ⟨fun p => (hrr p).comp _ _ (hφ _),
      hφi.comp (r.injective.prodMap r'.injective), fun p => ?_⟩,
      (range_comp_subset_range _ _).trans hφO, fun x => ?_⟩
    · have h1 := (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h _ (mem_univ _))).comp (hr p)
        ((hφ _).mdifferentiableAt (by simp)) ((hrr p).mdifferentiableAt (by simp))
      rwa [Manifold.Orientation.neg_neg] at h1
    · simp [hφc]

end HandleCalculus.Gompf
