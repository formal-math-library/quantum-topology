/-
Circles moved off the ring of a handleslide except near one ray.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Squeeze
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry

/-!
# Circles off a ring

The ring of a slide without the part near the negative axis is a disc, so finitely many circles
leave it by an isotopy of the surface with support in the ring.

## Main results

* `exists_ambientIsotopy_off_convex`: a closed set moved off a convex part of a disc.
* `exists_circles_off_slideRing`: circles moved off the ring except near the negative axis.
-/

open Set Metric Function
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy HeegaardFloer Manifold3
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A closed set with dense complement leaves a compact convex part of a disc by an isotopy of the
surface that is supported in the disc. -/
theorem exists_ambientIsotopy_off_convex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] {ψ : ℂ → S} {O R : Set ℂ} (hψ : BP.IsDisc ψ O)
    (hR : IsCompact R) (hRv : Convex ℝ R) (hRO : R ⊆ O) {A : Set S} (hA : IsClosed A)
    (hAd : Dense Aᶜ) :
    ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (ψ '' O)ᶜ, Disjoint (ψ '' R) (Φ.map 1 '' A) := by
  rcases R.eq_empty_or_nonempty with rfl | hRn
  · exact ⟨AmbientIsotopy.refl, by simp⟩
  obtain ⟨r, hr, hrO⟩ := hR.exists_cthickening_subset_open hψ.isOpen hRO
  have hRQ : R ⊆ interior (cthickening r R) :=
    (self_subset_thickening hr R).trans (thickening_subset_interior_cthickening _ _)
  have hQO : interior (cthickening r R) ⊆ O := interior_subset.trans hrO
  obtain ⟨_, ⟨z, hzQ, rfl⟩, hz⟩ := hAd.inter_open_nonempty _
    (hψ.isOpen_image isOpen_interior hQO) ((hRn.mono hRQ).image ψ)
  obtain ⟨Θ, hΘ, hmaps⟩ := FarFloer.Signs.exists_supportedFamily_mapsTo hR.cthickening
    (hRv.cthickening r) hR hRQ
    (hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hA.isOpen_compl) hzQ
    ⟨hQO hzQ, hz⟩
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨Φ, hΦ⟩ := hψ.exists_ambientIsotopy le_rfl (hΘ'.mono hQO)
  refine ⟨Φ, disjoint_left.2 ?_⟩
  rintro _ ⟨w, hw, rfl⟩ ⟨y, hy, he⟩
  obtain ⟨hwO, hwA⟩ := hmaps hw
  have h : Φ.map 1 (ψ (Θ 1 w)) = ψ w := by rw [hΦ 1 _ hwO, (hinv 1 w).1]
  exact hwA (((Φ.map 1).injective (he.trans h.symm)) ▸ hy)

/-- The exponential map brings a rectangle to a ring. -/
theorem mapsTo_exp_ring {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    MapsTo Complex.exp (Ioo (Real.log r) (Real.log R) ×ℂ Ioo (-Real.pi) Real.pi)
      {v | r < ‖v‖ ∧ ‖v‖ < R} := fun w hw => by
  obtain ⟨⟨h1, h2⟩, -⟩ := Complex.mem_reProdIm.1 hw
  rw [mem_ofPred_eq, Complex.norm_exp]
  exact ⟨(Real.log_lt_iff_lt_exp hr).1 h1, (Real.lt_log_iff_exp_lt hR).1 h2⟩

/-- The ring without the negative axis, read by the logarithm, is a disc. -/
theorem isDisc_comp_exp {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {κ : ℂ → S} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hκ : BP.IsDisc κ {v | r < ‖v‖ ∧ ‖v‖ < R}) :
    BP.IsDisc (κ ∘ Complex.exp)
      (Ioo (Real.log r) (Real.log R) ×ℂ Ioo (-Real.pi) Real.pi) := by
  have hmaps := mapsTo_exp_ring hr hR
  refine ⟨isOpen_Ioo.reProdIm isOpen_Ioo, hκ.contMDiffOn.comp
    (Complex.contDiff_exp (𝕜 := ℝ)).contMDiff.contMDiffOn hmaps, fun v hv w hw h => ?_,
    fun w hw => ?_⟩
  · obtain ⟨-, h1, h2⟩ := Complex.mem_reProdIm.1 hv
    obtain ⟨-, h3, h4⟩ := Complex.mem_reProdIm.1 hw
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi h1 h2.le h3 h4.le
      (hκ.injOn (hmaps hv) (hmaps hw) h)
  · have hd := Complex.hasDerivAt_exp w
    refine BP.det_mfderiv_comp_pos
      (hd.hasFDerivAt.restrictScalars ℝ).differentiableAt.mdifferentiableAt
      (hκ.mdifferentiableAt (hmaps hw)) (BP.det_mfderiv_pos_of_complex
        hd.differentiableAt.mdifferentiableAt ?_) (hκ.det_pos _ (hmaps hw))
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    exact mul_left_injective₀ (Complex.exp_ne_zero w)

/-- **Circles leave the ring of a slide** except near the negative axis, by an isotopy off a closed
set that misses the ring, and they are then in general position with other circles. -/
theorem exists_circles_off_slideRing {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {n : ℕ} {κ : ℂ → S}
    (hκ : BP.IsDisc κ {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12}) {A : Set S} (hA : IsClosed A)
    (hAκ : Disjoint A (κ '' {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12})) {a : Fin n → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (haA : ∀ i, Disjoint (range (a i)) A) {ι : Type*} [Finite ι] {b : ι → Circle → S}
    (hb : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) :
    ∃ a' : Fin n → Circle → S,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' i)) ∧
      (Pairwise fun i j => Disjoint (range (a' i)) (range (a' j))) ∧
      (∀ i, Disjoint (range (a' i)) A) ∧ IsSmoothCircleIsotopy A a a' ∧
      (∀ i, Disjoint (range (a' i))
        (κ '' {v | 9 / 20 ≤ ‖v‖ ∧ ‖v‖ ≤ 11 ∧ -v.re ≤ 2 * |v.im|})) ∧
      ∀ i j s t, a' i s = b j t → (conj (velocity (a' i) s) * velocity (b j) t).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha had
  have hFu : F.union = circleSet a := iUnion_congr hF
  set P : Set ℂ := {v | 9 / 20 ≤ ‖v‖ ∧ ‖v‖ ≤ 11 ∧ -v.re ≤ 2 * |v.im|} with hP
  have hPc : IsCompact P := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      (isBounded_closedBall.subset fun v hv => mem_closedBall_zero_iff.2 hv.2.1)
    exact (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le Complex.continuous_re.neg (continuous_const.mul Complex.continuous_im.abs)))
  have hψ := isDisc_comp_exp (by norm_num) (by norm_num) hκ
  set O : Set ℂ := Ioo (Real.log (2 / 5)) (Real.log 12) ×ℂ Ioo (-Real.pi) Real.pi with hO
  set θ : ℝ := Real.arccos (-(9 / 10)) with hθ
  set R : Set ℂ := Icc (Real.log (9 / 20)) (Real.log 11) ×ℂ Icc (-θ) θ with hR
  have hPR : κ '' P ⊆ (κ ∘ Complex.exp) '' R := by
    rintro _ ⟨v, ⟨h1, h2, h3⟩, rfl⟩
    have h0 : 0 < ‖v‖ := by linarith
    refine ⟨Complex.log v, Complex.mem_reProdIm.2 ⟨?_, abs_le.1 ?_⟩,
      congrArg κ (Complex.exp_log (norm_pos_iff.1 h0))⟩
    · rw [Complex.log_re]
      exact ⟨Real.log_le_log (by norm_num) h1, Real.log_le_log h0 h2⟩
    · rw [Complex.log_im, ← Real.arccos_cos (abs_nonneg v.arg) (Complex.abs_arg_le_pi v),
        Real.cos_abs, Complex.cos_arg (norm_pos_iff.1 h0)]
      refine Real.arccos_le_arccos ?_
      rw [le_div_iff₀ h0]
      have h4 := Complex.sq_norm v
      rw [Complex.normSq_apply] at h4
      have h5 := sq_abs v.im
      have h6 := abs_nonneg v.im
      by_contra hlt
      nlinarith
  have hRO : R ⊆ O := fun w hw => by
    have hπ : θ < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) fun h =>
      absurd (Real.arccos_eq_pi.1 h) (by norm_num)
    obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.1 hw
    exact Complex.mem_reProdIm.2 ⟨⟨(Real.log_lt_log (by norm_num) (by norm_num)).trans_le h1.1,
      h1.2.trans_lt (Real.log_lt_log (by norm_num) (by norm_num))⟩,
      by linarith [h2.1], by linarith [h2.2]⟩
  have hψκ : (κ ∘ Complex.exp) '' O ⊆ κ '' {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12} := by
    rw [image_comp]
    exact image_mono (mapsTo_exp_ring (by norm_num) (by norm_num)).image_subset
  obtain ⟨Φ, hΦ⟩ := exists_ambientIsotopy_off_convex hψ (isCompact_Icc.reProdIm isCompact_Icc)
    (convexHull_eq_self.1 (by rw [Complex.convexHull_reProdIm, (convex_Icc _ _).convexHull_eq,
      (convex_Icc _ _).convexHull_eq])) hRO (hFu ▸ F.isClosed_union) (hFu ▸ F.dense_compl_union)
  have hfix : A ⊆ ((κ ∘ Complex.exp) '' O)ᶜ := fun x hx h => disjoint_left.1 hAκ hx (hψκ h)
  have hemb : ∀ (t : ℝ) i,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u => Φ.map t (a i u) :=
    fun t i => (ha i).diffeomorph_comp (Φ.map t)
  have hdisj : ∀ t : ℝ, Pairwise fun i j => Disjoint (range fun u => Φ.map t (a i u))
      (range fun u => Φ.map t (a j u)) := fun t i j hij => by
    simp only [range_comp' (Φ.map t)]
    exact disjoint_image_of_injective (Φ.map t).injective (had hij)
  have hoff : ∀ (t : ℝ) i, Disjoint (range fun u => Φ.map t (a i u)) A := fun t i => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hP
    exact disjoint_left.1 (haA i) (mem_range_self u)
      ((Φ.map t).injective (Φ.map_eq_self t _ (hfix hP)) ▸ hP)
  have hiso₁ : IsSmoothCircleIsotopy A a fun i u => Φ.map 1 (a i u) :=
    ⟨fun i p => Φ.map p.1 (a i p.2), fun i => Φ.contMDiff_map.comp
      (contMDiff_fst.prodMk ((ha i).contMDiff.comp contMDiff_snd)),
      congrArg range (funext fun i => by simp [Φ.map_zero, Function.comp_apply]), rfl,
      fun t _ => ⟨fun i => ⟨hemb t i, hoff t i⟩, hdisj t⟩⟩
  have hZc : IsClosed (A ∪ κ '' P) := hA.union
    (hPc.image_of_continuousOn (hκ.contMDiffOn.continuousOn.mono fun v hv =>
      ⟨by linarith [hv.1], by linarith [hv.2.1]⟩)).isClosed
  obtain ⟨a', -, hemb', hdis', hZ, hiso₂, hcr, -, -, -, -⟩ :=
    MOV.exists_transverse_translate (hemb 1) (hdisj 1) hZc (fun i => disjoint_union_right.2
      ⟨hoff 1 i, (hΦ.mono hPR (by
        rintro _ ⟨u, rfl⟩
        exact mem_image_of_mem _ (mem_iUnion.2 ⟨i, u, rfl⟩))).symm⟩) hb
  exact ⟨a', hemb', hdis', fun i => (hZ i).mono_right subset_union_left,
    MOV.isSmoothCircleIsotopy_trans hiso₁ (isSmoothCircleIsotopy_mono hiso₂ subset_union_left),
    fun i => (hZ i).mono_right subset_union_right, hcr⟩

end FurtherProofs.KuperbergFramed
