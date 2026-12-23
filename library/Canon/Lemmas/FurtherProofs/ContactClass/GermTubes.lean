/-
Tubes about the zero set of a complex function that are prescribed near some arcs.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Plane
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.StripRates
import Canon.Lemmas.FurtherProofs.ContactClass.PrescribedTubes

/-!
# Tubes with prescribed germs

The tubes of a link of regular zeros can be prescribed near finitely many disjoint arcs of the link,
by maps that are only known near these arcs.

## Main results

* `FurtherProofs.ContactClass.exists_tube_of_germs`: the tubes.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A neighbourhood of a segment of the line in its product with the plane contains a box. -/
theorem exists_box_subset {a b : ℝ} (hab : a ≤ b) {U : Set (ℝ × ℂ)}
    (hU : ∀ u ∈ Icc a b, U ∈ 𝓝 ((u, 0) : ℝ × ℂ)) :
    ∃ η : ℝ, 0 < η ∧ Ioo (a - η) (b + η) ×ˢ Metric.ball (0 : ℂ) η ⊆ U := by
  obtain ⟨η, hη, h⟩ := (isCompact_Icc.prod isCompact_singleton : IsCompact
    (Icc a b ×ˢ {(0 : ℂ)})).exists_thickening_subset_open isOpen_interior (fun p hp => by
      obtain ⟨u, w⟩ := p
      obtain rfl : w = 0 := hp.2
      exact mem_interior_iff_mem_nhds.2 (hU u hp.1))
  refine ⟨η, hη, fun p hp => interior_subset (h ?_)⟩
  refine Metric.mem_thickening_iff.2 ⟨(max a (min b p.1), 0),
    ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, rfl⟩, max_lt ?_ ?_⟩
  · rw [Real.dist_eq, abs_lt]
    rcases le_total a (min b p.1) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total b p.1 with h2 | h2
      · rw [min_eq_left h2]
        constructor <;> linarith [hp.1.2]
      · rw [min_eq_right h2]
        constructor <;> linarith
    · rw [max_eq_left h1]
      rcases min_le_iff.1 h1 with h2 | h2
      · rw [hab.antisymm h2] at h1 ⊢
        constructor <;> linarith [hp.1.1, hp.1.2]
      · constructor <;> linarith [hp.1.1]
  · rw [dist_zero_right]
    exact mem_ball_zero_iff.1 hp.2

/-- **Tubes with prescribed germs.**  Let the complex function `s` have regular zeros, and near the
segments `[a k, b k]` of the axis let it be a positive multiple of the second coordinate in the
oriented coordinates `e k`, which are disjoint on these segments.  The zeros form a link with
oriented tubes on which `s` is small and a positive multiple of the disc coordinate, and along the
segments the tubes are thin parts of the coordinates. -/
theorem exists_tube_of_germs {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    (o : Manifold.Orientation (𝓡 3) M) {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (hreg : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x)) {κ : Type*} [Finite κ]
    {e : κ → ℝ × ℂ → M} {a b : κ → ℝ} (hab : ∀ k, a k ≤ b k)
    (he : ∀ k, ∀ u ∈ Icc (a k) (b k), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (e k) (u, 0))
    (ho : ∀ k, ∃ u ∈ Icc (a k) (b k), (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (e k) (u, 0))
    (hinj : ∀ k l, ∀ u ∈ Icc (a k) (b k), ∀ v ∈ Icc (a l) (b l), e k (u, 0) = e l (v, 0) →
      k = l ∧ u = v)
    (hse : ∀ k, ∀ u ∈ Icc (a k) (b k), ∀ᶠ p in 𝓝 ((u, 0) : ℝ × ℂ),
      ∃ c : ℝ, 0 < c ∧ s (e k p) = c • p.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ₀ : ℝ, 0 < δ₀ → ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L)
      (δ : ℝ), 0 < δ ∧ δ < δ₀ ∧ L.carrier = {x | s x = 0} ∧ T.PreservesOrientation o ∧
      (∀ i t w, (∃ c : ℝ, 0 < c ∧ s (T i (t, w)) = c • w) ∧ ‖s (T i (t, w))‖ < δ₀) ∧
      (∀ k, ∃ (i : Fin n) (t c : ℝ), 0 < c ∧ ∀ u ∈ Icc (a k) (b k), ∀ w,
        T i (t + c * u, w) = e k (u, OpenPartialHomeomorph.univBall (0 : ℂ) δ w)) ∧
      ∀ k, ∀ u ∈ Icc (a k) (b k), ∀ v ∈ Metric.closedBall (0 : ℂ) r, ∀ i p,
        T i p = e k (u, v) → v = OpenPartialHomeomorph.univBall (0 : ℂ) δ p.2 := by
  classical
  let τ : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  -- near the segments the coordinates are injective together
  have hK : IsCompact (⋃ k, (fun u : ℝ => (k, (u, (0 : ℂ)))) '' Icc (a k) (b k)) :=
    isCompact_iUnion fun k => isCompact_Icc.image (by fun_prop)
  have hmk (k : κ) (p : ℝ × ℂ) : 𝓝 (k, p) = map (Prod.mk k) (𝓝 p) := by
    rw [nhds_prod_eq, nhds_discrete, pure_prod]
  obtain ⟨S, hS, hSi⟩ := InjOn.exists_mem_nhdsSet (f := fun q : κ × (ℝ × ℂ) => e q.1 q.2)
    (s := ⋃ k, (fun u : ℝ => (k, (u, (0 : ℂ)))) '' Icc (a k) (b k)) (by
      rintro x hx y hy h
      obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨l, v, hv, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨rfl, rfl⟩ := hinj k l u hu v hv h
      rfl) hK (by
      rintro x hx
      obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx
      rw [ContinuousAt, hmk, tendsto_map'_iff]
      exact (he k u hu).contMDiffAt.continuousAt) (by
      rintro x hx
      obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨Φ, hx, hΦ⟩ := he k u hu
      refine ⟨Prod.mk k '' Φ.source, ?_, ?_⟩
      · rw [hmk]
        exact image_mem_map (Φ.open_source.mem_nhds hx)
      · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
        simp only [hΦ hp, hΦ hq] at h
        rw [Φ.injOn hp hq h])
  have hU (k : κ) (u : ℝ) (hu : u ∈ Icc (a k) (b k)) : {p | (k, p) ∈ S ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (e k) p ∧ ∃ c : ℝ, 0 < c ∧ s (e k p) = c • p.2} ∈
      𝓝 ((u, 0) : ℝ × ℂ) := by
    have h1 : S ∈ 𝓝 (k, (u, (0 : ℂ))) :=
      nhds_le_nhdsSet (mem_iUnion.2 ⟨k, mem_image_of_mem _ hu⟩) hS
    rw [hmk] at h1
    obtain ⟨Φ, hx, hΦ⟩ := he k u hu
    filter_upwards [h1, Φ.open_source.mem_nhds hx, hse k u hu] with p h1 h2 h3
    exact ⟨h1, ⟨Φ, h2, hΦ⟩, h3⟩
  choose ζ hζ hζU using fun k => exists_box_subset (hab k) (hU k)
  obtain ⟨η, hη, hη1, hηζ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ k, η ≤ ζ k := by
    rcases isEmpty_or_nonempty κ with h | h
    · exact ⟨1, one_pos, le_rfl, fun k => h.elim k⟩
    · obtain ⟨k, hk⟩ := Finite.exists_min ζ
      exact ⟨min 1 (ζ k), lt_min one_pos (hζ k), min_le_left _ _, fun l =>
        (min_le_right _ _).trans (hk l)⟩
  -- the coordinates with the disc of radius `η` enlarged to the unit disc
  let A : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 η hη.ne'))
  have hA (p : ℝ × ℂ) : A p = (p.1, η • p.2) := rfl
  have hAD (k : κ) {p : ℝ × ℂ} (hp : p ∈ Ioo (a k - η) (b k + η) ×ˢ Metric.ball (0 : ℂ) 1) :
      (k, A p) ∈ S ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (e k) (A p) ∧
        ∃ c : ℝ, 0 < c ∧ s (e k (A p)) = c • (A p).2 := by
    refine hζU k ⟨Ioo_subset_Ioo (sub_le_sub le_rfl (hηζ k)) (add_le_add le_rfl (hηζ k)) hp.1, ?_⟩
    have h1 := mem_ball_zero_iff.1 hp.2
    rw [mem_ball_zero_iff, hA, norm_smul, Real.norm_of_nonneg hη.le]
    exact (mul_lt_of_lt_one_right hη h1).trans_le (hηζ k)
  have hAe (k : κ) : ∀ p ∈ Ioo (a k - η) (b k + η) ×ˢ Metric.ball (0 : ℂ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (e k ∘ A) p := fun p hp =>
    IsLocalDiffeomorphAt.comp _ _ (A.toDiffeomorph.isLocalDiffeomorph p) (hAD k hp).2.1
  refine ⟨η / 2, half_pos hη, fun δ₀ hδ₀ => ?_⟩
  obtain ⟨n, L, T, δ, hδ, hδ', hL, hT, hTs, hTe, hTr⟩ := exists_tube_of_pieces o hs hreg
    (e := fun k => e k ∘ A) (a := fun k => a k - η) (b := fun k => b k + η) (a' := a) (b' := b)
    (fun k => sub_lt_self _ hη) hab (fun k => lt_add_of_pos_right _ hη) hAe
    (fun k p hp q hq h => by
      have h1 := hSi (hAD k hp).1 (hAD k hq).1 h
      exact A.injective (Prod.ext_iff.1 h1).2)
    (fun k l hkl => disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
      exact hkl (Prod.ext_iff.1 (hSi (hAD l hq).1 (hAD k hp).1 h)).1.symm))
    (fun k p hp => by
      obtain ⟨u, hu, h⟩ := ho k
      refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
        (by simp) ((convex_Ioo _ _).prod (convex_ball _ _)).isPreconnected (hAe k)
        (x₀ := (u, 0)) ⟨⟨sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos hu.1 hη), lt_add_of_le_of_pos hu.2
            hη⟩, Metric.mem_ball_self
            one_pos⟩ ?_
        hp
      refine Manifold.Orientation.PreservesAt.comp (by rwa [hA, smul_zero])
        (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_) ?_ ?_
      · rw [A.fderiv]
        refine (HalfTwist.det_triangular_real_complex (b := 1) (c := η) 0 fun v => ?_).symm.subst
          (motive := fun x => 0 < x) (by positivity)
        exact Prod.ext (by simp [hA]) (by simp [hA])
      · rw [hA, smul_zero]
        exact (he k u hu).mdifferentiableAt (by simp)
      · exact A.toContinuousLinearMap.mdifferentiableAt)
    (fun k p hp => by
      obtain ⟨c, hc, h⟩ := (hAD k hp).2.2
      exact ⟨c * η, mul_pos hc hη, h.trans (by rw [hA, mul_smul])⟩) hδ₀
  have huni (w : ℂ) : OpenPartialHomeomorph.univBall (0 : ℂ) (η * δ) w =
      η • OpenPartialHomeomorph.univBall (0 : ℂ) δ w := by
    rw [HalfTwist.univBall_apply (mul_pos hη hδ), HalfTwist.univBall_apply hδ, mul_smul]
  refine ⟨n, L, T, η * δ, mul_pos hη hδ, by nlinarith, hL, hT, hTs, fun k => ?_,
    fun k u hu v hv i p h => ?_⟩
  · obtain ⟨i, t, c, hc, h⟩ := hTe k
    refine ⟨i, t, c, hc, fun u hu w => (h u hu w).trans ?_⟩
    rw [huni]
    rfl
  · have h1 := hTr k u hu (η⁻¹ • v) (by
      rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hη.le, inv_mul_le_iff₀ hη]
      linarith) i p (h.trans (by
        show _ = e k (A _)
        rw [hA, smul_inv_smul₀ hη.ne']))
    rw [huni, ← h1, smul_inv_smul₀ hη.ne']

end FurtherProofs.ContactClass
