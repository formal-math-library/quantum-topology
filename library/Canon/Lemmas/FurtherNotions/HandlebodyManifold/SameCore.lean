/-
Two half tubes with the same core.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HandleUnion
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.IsotopyExtension
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TubeBands
import Canon.Lemmas.Skein.FiniteGeneration.CrossingReparam
import Canon.Lemmas.SkeinCount.Bands.SolidTorus

/-!
# Half tubes with the same core

The band of a half tube is determined up to isotopy by its core and by the directions in which it
leaves the core: a diffeomorphism of the 4-manifold, which is the identity away from the bands,
carries the band of one half tube to that of another one with the same core and the same directions.

The bands are first made thin.  In the coordinates of one half tube, thin bands about the core are
joined by the segments between them (`exists_germ_family`), and the isotopy extends to the
4-manifold (`exists_diffeomorph_of_boundary_bands`).

## Main results

* `FurtherNotions.RelativeHandlebody.exists_diffeomorph_of_core_eq`
-/

open Set Function Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Bands about the core of the solid torus -/

/-- Let a band germ of the solid torus run along the core and leave it in the direction of the
positive real axis.  It is joined by band germs with the same core to a band in the real
direction. -/
theorem exists_germ_family {b : ℝ × ℝ → Circle × ℂ}
    (hb : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun _ : Fin 1 => b) (h0 : ∀ s, (b (s, 0)).2 = 0)
    (hd : ∀ s, ∃ m : ℝ, 0 < m ∧ HasDerivAt (fun t => (b (s, t)).2) m 0) :
    ∃ Φ : ℝ → ℝ × ℝ → Circle × ℂ,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (fun p : ℝ × ℝ × ℝ => Φ p.1 p.2) ∧
      (∀ u s t, Φ u (s + 1, t) = Φ u (s, t)) ∧ (∀ u s, Φ u (s, 0) = b (s, 0)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun _ : Fin 1 => Φ u) ∧ Φ 0 = b ∧
      ∃ φ : ℝ → Circle, Surjective φ ∧ ∀ s t, Φ 1 (s, t) = (φ s, (t : ℂ)) := by
  have hπ := SolidTorus.isLatticeCover_cover
  obtain ⟨g, hg, hgb⟩ := SolidTorus.exists_lift (hb.1 0)
  have hg2 : ∀ p, (g p).2 = (b p).2 := fun p => congrArg Prod.snd (hgb p)
  obtain ⟨γ, hγ, hper⟩ := hπ.exists_period hg.continuous
    (fun s t => (hπ.2.2.2 _ _).1 (by rw [hgb, hgb, hb.2.1 0]))
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hγ
  -- the core upstairs
  let α : ℝ → ℝ := fun s => (g (s, 0)).1
  have hα : ContDiff ℝ ∞ α := (hg.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (s, (0 : ℝ)))).fst
  have hg0 : ∀ s, g (s, 0) = (α s, 0) := fun s => Prod.ext rfl ((hg2 _).trans (h0 s))
  have hα' : ∀ s, deriv α s ≠ 0 ∧ HasDerivAt (fun r => g (r, 0)) (deriv α s, 0) s := fun s => by
    have h2 : HasDerivAt (fun r => g (r, 0)) (deriv α s, 0) s := by
      rw [funext hg0]
      exact (hα.differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s 0)
    refine ⟨fun h3 => ?_, h2⟩
    rw [h3] at h2
    have h4 := SolidTorus.mfderiv_cover_comp (hg.differentiable (by simp) (s, 0)) (1, 0)
    have e : (fun p => SolidTorus.cover (g p)) = b := funext hgb
    rw [(hasDerivAt_fst_of_contDiff hg s 0).unique h2, e] at h4
    exact one_ne_zero (congrArg Prod.fst ((injective_iff_map_eq_zero _).1 (hb.2.2.1 0 s) (1, 0)
      (h4.trans (map_zero _))))
  have hα1 : ∀ s, α (s + 1) = α s + k * (2 * Real.pi) := fun s => by
    simpa using congrArg Prod.fst (hper (s, 0))
  have hk : (k : ℝ) * (2 * Real.pi) ≠ 0 := fun hk => by
    obtain ⟨s, -, hs⟩ := exists_deriv_eq_zero (zero_lt_one (α := ℝ)) hα.continuous.continuousOn
      (by simpa [hk] using (hα1 0).symm)
    exact (hα' s).1 hs
  -- the segments upstairs
  let G : ℝ → ℝ × ℝ → ℝ × ℂ := fun u p => (1 - u) • g p + u • (α p.1, (p.2 : ℂ))
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G p.1 p.2 := by
    have := Complex.ofRealCLM.contDiff (n := ∞)
    exact ((contDiff_const.sub contDiff_fst).smul (hg.comp contDiff_snd)).add
      (contDiff_fst.smul ((hα.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (this.comp (contDiff_snd.comp contDiff_snd))))
  have hG0 : ∀ u s, G u (s, 0) = g (s, 0) := fun u s => by
    simp only [G, hg0, Complex.ofReal_zero]
    module
  have hG1 : ∀ u s t, G u (s + 1, t) - G u (s, t) ∈ SolidTorus.deck := fun u s t => by
    have e : G u (s + 1, t) - G u (s, t) = k • ((2 * Real.pi, 0) : ℝ × ℂ) := by
      simp only [G, hper (s, t), hα1]
      ext <;> simp
      ring
    exact e ▸ hγ
  refine ⟨fun u p => SolidTorus.cover (G u p), hπ.1.comp hG.contMDiff,
    fun u s t => (hπ.2.2.2 _ _).2 (hG1 u s t),
    fun u s => (congrArg SolidTorus.cover (hG0 u s)).trans (hgb _),
    fun u hu => hπ.isBandGerm (b := fun _ => G u) ⟨fun _ => ?_, fun _ => hG1 u, fun _ s => ?_,
      fun i j s s' h => ?_⟩, ?_, fun s => Circle.exp (α s), ?_, fun s t => ?_⟩
  · exact hG.comp (contDiff_const.prodMk contDiff_id)
  · obtain ⟨m, hm, hm'⟩ := hd s
    have hGu : ContDiff ℝ ∞ (G u) := hG.comp (contDiff_const.prodMk contDiff_id)
    have h1 : fderiv ℝ (G u) (s, 0) (1, 0) = (deriv α s, 0) :=
      (hasDerivAt_fst_of_contDiff hGu s 0).unique (by simpa only [hG0] using (hα' s).2)
    have h2 : (fderiv ℝ (G u) (s, 0) (0, 1)).2 = ((1 - u) * m + u : ℝ) := by
      refine ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_snd_of_contDiff hGu s 0)).unique ?_
      have h3 : HasDerivAt (fun t : ℝ => (1 - u) • (g (s, t)).2 + u • (t : ℂ))
          ((1 - u) • (m : ℂ) + u • 1) 0 := by
        simp only [hg2]
        exact (hm'.const_smul (1 - u)).add ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_smul u)
      simpa [G, comp_def] using h3
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [e, map_add, map_smul, map_smul, h1] at hv
    have h3 : v.2 * ((1 - u) * m + u) = 0 := by
      have := congrArg Prod.snd hv
      rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, h2, smul_zero, zero_add, Prod.snd_zero,
        Complex.real_smul] at this
      exact_mod_cast this
    have h4 : 0 < (1 - u) * m + u := by
      rcases hu.1.eq_or_lt with rfl | h
      · simpa using hm
      · have := mul_nonneg (sub_nonneg.2 hu.2) hm.le
        linarith
    have h5 := (mul_eq_zero.1 h3).resolve_right h4.ne'
    rw [h5, zero_smul, add_zero] at hv
    exact Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst hv)).resolve_right (hα' s).1) h5
  · change G u (s, 0) - G u (s', 0) ∈ SolidTorus.deck at h
    rw [hG0, hG0] at h
    exact hb.2.2.2.1 i j s s' (by rw [← hgb, ← hgb]; exact (hπ.2.2.2 _ _).2 h)
  · funext p
    change SolidTorus.cover ((1 - (0 : ℝ)) • g p + (0 : ℝ) • _) = b p
    rw [sub_zero, one_smul, zero_smul, add_zero, hgb]
  · intro u
    obtain ⟨r, rfl⟩ := Circle.exp_surjective u
    obtain ⟨s, hs⟩ := Fibred.surjective_of_add_one (θ := fun s => α s / (k * (2 * Real.pi)))
      (hα.continuous.div_const _) (fun s => by simp only [hα1, add_div, div_self hk])
      (r / (k * (2 * Real.pi)))
    exact ⟨s, congrArg _ ((div_left_inj' hk).1 hs)⟩
  · simp [G, SolidTorus.cover]

/-- A family of strips with the period `1` whose cores lie in an open set lies there near the
cores. -/
theorem exists_pos_forall_mem_of_core {M : Type*} [TopologicalSpace M] {F : ℝ × ℝ × ℝ → M}
    (hF : Continuous F) (hper : ∀ u s t, F (u, s + 1, t) = F (u, s, t)) {U : Set M} (hU : IsOpen U)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, F (u, s, 0) ∈ U) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| < δ → F (u, s, t) ∈ U := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)})) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open (hU.preimage hF) (by
    rintro ⟨u, s, t⟩ ⟨hu, -, rfl⟩
    exact h u hu s)
  refine ⟨δ, hδ, fun u hu s t ht => ?_⟩
  have h1 := apply_add_int_of_periodic (f := fun p => F (u, p)) (hper u) ⌊s⌋ (Int.fract s) t
  rw [Int.fract_add_floor] at h1
  rw [h1]
  refine hδU (Metric.mem_thickening_iff.2 ⟨(u, Int.fract s, 0), ⟨hu, ⟨Int.fract_nonneg s,
    (Int.fract_lt_one s).le⟩, rfl⟩, ?_⟩)
  simpa [Prod.dist_eq, Real.dist_eq, hδ] using ht

/-! ### The coordinates of the boundary of a half tube -/

/-- The foot of a point of the half-space in the plane. -/
def floorCoord (y : EuclideanHalfSpace 3) : ℂ :=
  ⟨y.1 1, y.1 2⟩

/-- A point of the boundary plane is the point over its foot. -/
theorem floorPoint_floorCoord {y : EuclideanHalfSpace 3} (hy : y.1 0 = 0) :
    floorPoint (floorCoord y) = y := Subtype.ext (by
  ext j
  fin_cases j
  exacts [hy.symm, rfl, rfl])

/-- The inclusion of the boundary plane is smooth. -/
theorem contMDiff_floorPoint : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ floorPoint := by
  refine isSmoothDomain_halfSpace.contMDiff_of_comp (ContDiff.contMDiff ?_)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_const, Complex.reCLM.contDiff, Complex.imCLM.contDiff]

/-- The foot of a point of the half-space depends smoothly on it. -/
theorem contMDiff_floorCoord : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ floorCoord :=
  (Complex.equivRealProdCLM.symm.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).contMDiff.comp contMDiff_val_halfSpace

/-- The strip of the model half tube is closed round the circle. -/
theorem stripPoint_add_one (s t : ℝ) : stripPoint (s + 1, t) = stripPoint (s, t) := by
  have h1 : Circle.exp (2 * Real.pi * (s + 1)) = Circle.exp (2 * Real.pi * s) := by
    rw [mul_add, mul_one]
    exact Circle.periodic_exp _
  exact congrArg (fun u => (u, _)) h1

/-- The core of the strip is the core of the model half tube. -/
theorem stripPoint_zero (s : ℝ) :
    stripPoint (s, 0) = (Circle.exp (2 * Real.pi * s), ⟨0, le_rfl⟩) :=
  Prod.ext rfl (Subtype.ext (by
    ext j
    fin_cases j <;> rfl))

/-- Only the translates by integers are the same points of the band. -/
theorem exists_add_int_of_stripPoint_eq {s t s' t' : ℝ}
    (h : stripPoint (s, t) = stripPoint (s', t')) : t = t' ∧ ∃ k : ℤ, s' = s + k := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h).symm
  refine ⟨congrArg (fun p : Circle × EuclideanHalfSpace 3 => p.2.1 1) h, k, ?_⟩
  have h3 : 2 * Real.pi * s' = 2 * Real.pi * (s + k) := by
    rw [hk]
    ring
  exact mul_left_cancel₀ (by positivity) h3

/-- Every point of the circle is given by an angle. -/
theorem exists_exp_two_pi_mul (u : Circle) : ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = u :=
  ⟨(u : ℂ).arg / (2 * Real.pi), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {T T' : Circle × EuclideanHalfSpace 3 → B}

/-- The face of a half tube, in coordinates. -/
def tubeFace (T : Circle × EuclideanHalfSpace 3 → B) (p : Circle × ℂ) : B :=
  T (p.1, floorPoint p.2)

omit [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] in
/-- The face of an injective half tube is injective. -/
theorem injective_tubeFace (hi : Injective T) : Injective (tubeFace T) := fun p q h => by
  have h1 : ((p.1, floorPoint p.2) : Circle × EuclideanHalfSpace 3) = (q.1, floorPoint q.2) := hi h
  exact Prod.ext (Prod.mk.inj h1).1 (congrArg floorCoord (Prod.mk.inj h1).2)

/-- The face of a half tube is smooth. -/
theorem contMDiff_tubeFace (hT : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ T) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) ∞ (tubeFace T) :=
  hT.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_floorPoint.comp contMDiff_snd))

/-- The face of a half tube is an immersion. -/
theorem injective_mfderiv_tubeFace (hT : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ T)
    (p : Circle × ℂ) : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) (tubeFace T) p) := by
  have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod (𝓡∂ 3)) ∞
      fun p : Circle × ℂ => (p.1, floorPoint p.2) :=
    contMDiff_fst.prodMk (contMDiff_floorPoint.comp contMDiff_snd)
  have h2 : ContMDiff ((𝓡 1).prod (𝓡∂ 3)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun q : Circle × EuclideanHalfSpace 3 => (q.1, floorCoord q.2) :=
    contMDiff_fst.prodMk (contMDiff_floorCoord.comp contMDiff_snd)
  have h3 := (h2.mdifferentiable (by simp) (p.1, floorPoint p.2)).hasMFDerivAt.comp p
    (h1.mdifferentiable (by simp) p).hasMFDerivAt
  have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h3 (hasMFDerivAt_id p))
  refine Eq.mpr (congrArg (fun f => Injective f) (congrArg DFunLike.coe (mfderiv_comp p
    ((hT (p.1, floorPoint p.2)).mdifferentiableAt (by simp)) (h1.mdifferentiable (by simp) p)))) ?_
  exact (((hT (p.1, floorPoint p.2)).mfderivToContinuousLinearEquiv (by simp)).injective).comp
    fun v w h => (h4 v).symm.trans ((congrArg _ h).trans (h4 w))

/-- The strip in a half tube is an immersion. -/
theorem injective_mfderiv_comp_stripPoint
    (hT : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ T) (q : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (T ∘ stripPoint) q) := by
  rw [mfderiv_comp q ((hT (stripPoint q)).mdifferentiableAt (by simp))
    (contMDiff_stripPoint.mdifferentiable (by simp) q)]
  exact (((hT (stripPoint q)).mfderivToContinuousLinearEquiv (by simp)).injective).comp
    (injective_mfderiv_stripPoint q)

/-- The points of a half tube in the boundary of the 4-manifold are those of the boundary plane. -/
theorem isBoundaryPoint_halfTube_iff (hT : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ T)
    (p : Circle × EuclideanHalfSpace 3) : (𝓡∂ 4).IsBoundaryPoint (T p) ↔ p.2.1 0 = 0 := by
  refine ((hT p).isBoundaryPoint_iff (by simp)).symm.trans ?_
  have h : p ∈ ((𝓡 1).prod (𝓡∂ 3)).boundary (Circle × EuclideanHalfSpace 3) ↔ p.2.1 0 = 0 := by
    rw [ModelWithCorners.boundary_of_boundaryless_left]
    exact (and_iff_right (mem_univ _)).trans Manifold.HalfSpace.mem_boundary_iff
  exact h

/-! ### Thin bands -/

/-- The band of a half tube is made thin by a diffeomorphism of the 4-manifold. -/
theorem exists_diffeomorph_thin [T2Space B] [IsManifold (𝓡∂ 4) ∞ B]
    (hT : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ T) (hi : Injective T) {W : Set B}
    (hW : IsOpen W) (hTW : ∀ s t, |t| ≤ 1 → T (stripPoint (s, t)) ∈ W) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) : ∃ Ψ : B ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B,
      (∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o Ψ) ∧ (∀ x ∉ W, Ψ x = x) ∧
      ∀ s t, |t| ≤ 1 → Ψ (T (stripPoint (s, t))) = T (stripPoint (s, w * t)) := by
  have hv : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - u + u * w ∧ 1 - u + u * w ≤ 1 := fun u hu => by
    have h1 := mul_le_of_le_one_right hu.1 hw1
    refine ⟨?_, by linarith⟩
    rcases hu.1.eq_or_lt with rfl | h
    · simp
    · have := mul_pos h hw
      linarith [hu.2]
  refine (exists_diffeomorph_of_boundary_bands (n := 1)
    (F := fun u _ p => T (stripPoint (p.1, (1 - u + u * w) * p.2))) (fun _ => ?_) (fun u _ p => ?_)
    (fun u _ s t => ?_) (fun u hu _ s t ht => ?_) (fun u hu i j s t s' t' ht ht' h => ?_) hW
    fun u hu _ s t ht => hTW _ _ ?_).imp fun Ψ h =>
      ⟨h.1, h.2.1, fun s t ht => by simpa using h.2.2 0 s t ht⟩
  · exact hT.contMDiff.comp (contMDiff_stripPoint.comp (by fun_prop : ContDiff ℝ ∞
      fun p : ℝ × ℝ × ℝ => (p.2.1, (1 - p.1 + p.1 * w) * p.2.2)).contMDiff)
  · exact (isBoundaryPoint_halfTube_iff hT _).2 rfl
  · exact congrArg T (stripPoint_add_one _ _)
  · have h := injective_mfderiv_comp_widthAffine (f := T ∘ stripPoint)
      (hT.contMDiff.comp contMDiff_stripPoint) 0 (hv u hu).1.ne' (s, t)
      (injective_mfderiv_comp_stripPoint hT _)
    have e : (fun q => (T ∘ stripPoint) (widthAffine 0 (1 - u + u * w) q)) =
        fun p => T (stripPoint (p.1, (1 - u + u * w) * p.2)) :=
      funext fun p => by simp [widthAffine]
    exact e ▸ h
  · obtain ⟨h1, h2⟩ := exists_add_int_of_stripPoint_eq (hi h)
    exact ⟨Subsingleton.elim _ _, mul_left_cancel₀ (hv u hu).1.ne' h1, h2⟩
  · rw [abs_mul, abs_of_pos (hv u hu).1]
    exact mul_le_one₀ (hv u hu).2 (abs_nonneg t) ht

/-- A thin band of the half tube `T'` about the core of `T`, in the coordinates of `T`. -/
theorem exists_isBandGerm_tubeFace (hT : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ T)
    (hi : Injective T) (hT' : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ T')
    (hi' : Injective T') (hc : ∀ u, ∃ u', T' (u, ⟨0, le_rfl⟩) = T (u', ⟨0, le_rfl⟩))
    (hd : ∀ u, ∃ m > 0, HasDerivAt
      (fun t => (invFun T (T' (u, ⟨!₂[0, t, 0], le_rfl⟩))).2.1) !₂[0, m, 0] 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ b : ℝ × ℝ → Circle × ℂ,
      IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun _ : Fin 1 => b) ∧ (∀ s, (b (s, 0)).2 = 0) ∧
      (∀ s, ∃ m : ℝ, 0 < m ∧ HasDerivAt (fun t => (b (s, t)).2) m 0) ∧
      ∀ s t, |t| ≤ 1 → tubeFace T (b (s, t)) = T' (stripPoint (s, r * t)) := by
  obtain ⟨δ, hδ, hδT⟩ := exists_pos_forall_mem_of_core (F := fun p => T' (stripPoint p.2))
    (hT'.contMDiff.continuous.comp (contMDiff_stripPoint.continuous.comp continuous_snd))
    (fun _ s t => congrArg T' (stripPoint_add_one s t)) hT.isOpen_range fun _ _ s => by
      obtain ⟨u', h⟩ := hc (Circle.exp (2 * Real.pi * s))
      exact ⟨_, h.symm.trans (congrArg T' (stripPoint_zero s).symm)⟩
  let r : ℝ := min (δ / 2) 1
  have hr : 0 < r := by positivity
  have hrδ : r ≤ δ / 2 := min_le_left _ _
  let κ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, r * widthClamp 1 p.2)
  have hκ : ContDiff ℝ ∞ κ := contDiff_fst.prodMk
    (contDiff_const.mul ((contDiff_widthClamp 1).comp contDiff_snd))
  have hκ1 : ∀ s t, |t| ≤ 1 → κ (s, t) = (s, r * t) := fun s t ht => by
    simp only [κ, widthClamp_of_abs_le one_pos (ht.trans (by norm_num : (1 : ℝ) ≤ 1 + 1 / 2))]
  have hκ0 : ∀ s, κ (s, 0) = (s, 0) := fun s => by rw [hκ1 s 0 (by simp), mul_zero]
  have hκT : ∀ p, T' (stripPoint (κ p)) ∈ range T := fun p => hδT 0 ⟨le_rfl, zero_le_one⟩ _ _ (by
    have h1 := abs_widthClamp_lt one_pos p.2
    rw [abs_mul, abs_of_pos hr]
    nlinarith [abs_nonneg (widthClamp 1 p.2)])
  let b : ℝ × ℝ → Circle × ℂ := fun p =>
    ((invFun T (T' (stripPoint (κ p)))).1, floorCoord (invFun T (T' (stripPoint (κ p)))).2)
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ b := fun p => by
    have h1 : ContMDiffAt (𝓡∂ 4) ((𝓡 1).prod (𝓡∂ 3)) ∞ (invFun T) (T' (stripPoint (κ p))) := by
      obtain ⟨q, hq⟩ := hκT p
      rw [← hq]
      refine (hT q).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hT q).localInverse_eventuallyEq_right] with x hx
      conv_lhs => rw [← show T ((hT q).localInverse x) = x from hx]
      exact leftInverse_invFun hi _
    have h2 := h1.comp p ((hT'.contMDiff.comp (contMDiff_stripPoint.comp hκ.contMDiff)) p)
    exact ((contMDiff_fst _).comp p h2).prodMk
      ((contMDiff_floorCoord _).comp p ((contMDiff_snd _).comp p h2))
  have hbT : ∀ p, tubeFace T (b p) = T' (stripPoint (κ p)) := fun p => by
    have h1 : T (invFun T (T' (stripPoint (κ p)))) = T' (stripPoint (κ p)) := invFun_eq (hκT p)
    have h2 := (isBoundaryPoint_halfTube_iff hT' (stripPoint (κ p))).2 rfl
    rw [← h1, isBoundaryPoint_halfTube_iff hT] at h2
    exact (congrArg (fun y => T (_, y)) (floorPoint_floorCoord h2)).trans h1
  refine ⟨r, hr, min_le_right _ _, b, ⟨fun _ => hb, fun _ s t => ?_, fun _ s => ?_,
    fun i j s s' h => ?_, fun _ _ => BoundarylessManifold.isInteriorPoint⟩, fun s => ?_,
    fun s => ?_, fun s t ht => (hbT _).trans (by rw [hκ1 s t ht])⟩
  · have h1 : stripPoint (κ (s + 1, t)) = stripPoint (κ (s, t)) := stripPoint_add_one _ _
    simp only [b, h1]
  · have h1 : tubeFace T ∘ b =ᶠ[𝓝 (s, 0)] fun p => (T' ∘ stripPoint) (widthAffine 0 r p) := by
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (show |((s, (0 : ℝ)) : ℝ × ℝ).2| < 1 by simp)] with p hp
      rw [comp_apply, hbT, hκ1 _ _ hp.le, comp_apply, widthAffine_apply, zero_add]
    have h2 := injective_mfderiv_comp_widthAffine (f := T' ∘ stripPoint)
      (hT'.contMDiff.comp contMDiff_stripPoint) 0 hr.ne' (s, 0)
      (injective_mfderiv_comp_stripPoint hT' _)
    rw [← h1.mfderiv_eq, mfderiv_comp _ ((contMDiff_tubeFace hT).mdifferentiable (by simp) _)
      (hb.mdifferentiable (by simp) _)] at h2
    exact .of_comp h2
  · have h1 := congrArg (tubeFace T) h
    rw [hbT, hbT, hκ0, hκ0] at h1
    exact ⟨Subsingleton.elim _ _, (exists_add_int_of_stripPoint_eq (hi' h1)).2⟩
  · obtain ⟨u', h⟩ := hc (Circle.exp (2 * Real.pi * s))
    have h1 : invFun T (T' (stripPoint (κ (s, 0)))) = (u', ⟨0, le_rfl⟩) := by
      rw [hκ0, stripPoint_zero, h]
      exact leftInverse_invFun hi _
    simp only [b, h1]
    rfl
  · obtain ⟨m, hm, h⟩ := hd (Circle.exp (2 * Real.pi * s))
    refine ⟨r * m, mul_pos hr hm, ?_⟩
    have h1 : HasDerivAt (fun t => r * widthClamp 1 t) (r * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
          (show |(0 : ℝ)| < 1 by simp)] with t ht
        exact widthClamp_of_abs_le one_pos (ht.le.trans (by norm_num)))).const_mul r
    have h2 := (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    have h3 : r * widthClamp 1 0 = 0 := by simp [widthClamp]
    exact (h2.scomp_of_eq (0 : ℝ) h1 h3.symm).congr_deriv (Complex.ext (by simp) (by simp))

/-! ### The bands of two half tubes -/

/-- **Half tubes with the same core.**  Let the half tubes `T` and `T'` have the same core, and let
their bands leave the core in the same directions, inside an open set `W`.  A diffeomorphism of the
4-manifold, which is the identity outside `W` and preserves orientations, carries the band of `T'`
to that of `T`. -/
theorem exists_diffeomorph_of_core_eq [T2Space B] [IsManifold (𝓡∂ 4) ∞ B]
    (hT : IsHalfTubeFamily fun _ : Fin 1 => T) (hT' : IsHalfTubeFamily fun _ : Fin 1 => T')
    (hc : ∀ u, ∃ u', T' (u, ⟨0, le_rfl⟩) = T (u', ⟨0, le_rfl⟩))
    (hd : ∀ u, ∃ m > 0, HasDerivAt
      (fun t => (invFun T (T' (u, ⟨!₂[0, t, 0], le_rfl⟩))).2.1) !₂[0, m, 0] 0)
    {W : Set B} (hW : IsOpen W)
    (hTW : ∀ u, ∀ t ∈ Icc (-1 : ℝ) 1, T (u, ⟨!₂[0, t, 0], le_rfl⟩) ∈ W)
    (hTW' : ∀ u, ∀ t ∈ Icc (-1 : ℝ) 1, T' (u, ⟨!₂[0, t, 0], le_rfl⟩) ∈ W) :
    ∃ Ψ : B ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B, (∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o Ψ) ∧
      (∀ x ∉ W, Ψ x = x) ∧
      Ψ '' {x | ∃ u, ∃ t ∈ Icc (-1 : ℝ) 1, T' (u, ⟨!₂[0, t, 0], le_rfl⟩) = x} =
        {x | ∃ u, ∃ t ∈ Icc (-1 : ℝ) 1, T (u, ⟨!₂[0, t, 0], le_rfl⟩) = x} := by
  have : IsManifold (𝓡∂ 4) 1 B := IsManifold.of_le (n := ∞) (by simp)
  have hTl := hT.isLocalDiffeomorph 0
  have hTl' := hT'.isLocalDiffeomorph 0
  have hi : Injective T := fun p q h => (hT.injective 0 0 p q h).2
  have hi' : Injective T' := fun p q h => (hT'.injective 0 0 p q h).2
  obtain ⟨r, hr, hr1, b, hb, hb0, hbd, hbT⟩ := exists_isBandGerm_tubeFace hTl hi hTl' hi' hc hd
  -- the family of thin bands in the half tube
  obtain ⟨Φ, hΦ, hΦ1, hΦc, hΦb, hΦ0, φ, hφ, hφΦ⟩ := exists_germ_family hb hb0 hbd
  obtain ⟨ε, hε, hεb⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun u _ => Φ u)
    (fun _ => hΦ) hΦb
  obtain ⟨ε', hε', hεW⟩ := exists_pos_forall_mem_of_core (F := fun p => tubeFace T (Φ p.1 p.2))
    ((contMDiff_tubeFace hTl).continuous.comp hΦ.continuous)
    (fun u s t => congrArg (tubeFace T) (hΦ1 u s t)) hW fun u _ s => by
      simp only [hΦc, hbT s 0 (by simp), mul_zero]
      exact hTW' _ _ (by simp)
  let w : ℝ := min (min ε (ε' / 2)) 1
  have hw : 0 < w := by positivity
  have hwε : w ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hwε' : w ≤ ε' / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hw1 : w ≤ 1 := min_le_right _ _
  have hwt : ∀ t : ℝ, |t| ≤ 1 → |w * t| ≤ w := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le ht
  obtain ⟨Ψ₂, ho₂, hid₂, h₂⟩ : ∃ Ψ : B ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B,
      (∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o Ψ) ∧ (∀ x ∉ W, Ψ x = x) ∧
      ∀ (i : Fin 1) s t, |t| ≤ 1 → Ψ (tubeFace T (thinBand w (fun _ : Fin 1 => Φ 0) i (s, t))) =
        tubeFace T (thinBand w (fun _ : Fin 1 => Φ 1) i (s, t)) := by
    refine exists_diffeomorph_of_boundary_bands
      (F := fun u i p => tubeFace T (thinBand w (fun _ : Fin 1 => Φ u) i p)) (fun _ => ?_)
      (fun u _ p => ?_) (fun u i s t => ?_) (fun u hu i s t ht => ?_)
      (fun u hu i j s t s' t' ht ht' h => ?_) hW fun u hu i s t ht => ?_
    · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, widthAffine 0 w p.2) :=
        contDiff_fst.prodMk ((contDiff_widthAffine 0 w).comp contDiff_snd)
      exact (contMDiff_tubeFace hTl).comp (hΦ.comp h1.contMDiff)
    · exact (isBoundaryPoint_halfTube_iff hTl _).2 rfl
    · rw [thinBand_apply, thinBand_apply, hΦ1]
    · have hb := hεb u hu w hw hwε
      have h1 := mfderiv_comp (s, t) ((contMDiff_tubeFace hTl).mdifferentiable (by simp) _)
        ((hb.1 i).mdifferentiable (by simp) (s, t))
      exact Eq.mpr (congrArg (fun f => Injective f) (congrArg DFunLike.coe h1))
        ((injective_mfderiv_tubeFace hTl _).comp (hb.2.2.1 i s t ht))
    · exact (hεb u hu w hw hwε).2.2.2.1 i j s t s' t' ht ht' (injective_tubeFace hi h)
    · rw [thinBand_apply]
      exact hεW u hu s _ ((hwt t ht).trans_lt (by linarith))
  -- the band of one half tube is made thin, and that of the other one thick again
  obtain ⟨Ψ₁, ho₁, hid₁, h₁⟩ := exists_diffeomorph_thin hTl' hi' hW
    (fun s t ht => hTW' _ t (abs_le.1 ht)) (w := r * w) (by positivity) (mul_le_one₀ hr1 hw.le hw1)
  obtain ⟨Ψ₃, ho₃, hid₃, h₃⟩ := exists_diffeomorph_thin hTl hi hW
    (fun s t ht => hTW _ t (abs_le.1 ht)) hw hw1
  have key : ∀ s t, |t| ≤ 1 → Ψ₃.symm (Ψ₂ (Ψ₁ (T' (stripPoint (s, t))))) =
      T (φ s, ⟨!₂[0, t, 0], le_rfl⟩) := fun s t ht => by
    have h1 := h₂ 0 s t ht
    rw [thinBand_apply, thinBand_apply, hΦ0, hbT _ _ ((hwt t ht).trans hw1), ← mul_assoc,
      ← h₁ s t ht, hφΦ] at h1
    obtain ⟨s', hs'⟩ := exists_exp_two_pi_mul (φ s)
    rw [h1, ← hs']
    exact (congrArg Ψ₃.symm (h₃ s' t ht).symm).trans (Ψ₃.symm_apply_apply _)
  refine ⟨Ψ₁.trans (Ψ₂.trans Ψ₃.symm), fun o => (ho₁ o).diffeomorph_trans
    ((ho₂ o).diffeomorph_trans (ho₃ o).diffeomorph_symm), fun x hx => ?_, Subset.antisymm ?_ ?_⟩
  · have h1 : Ψ₃.symm x = x := (congrArg Ψ₃.symm (hid₃ x hx)).symm.trans (Ψ₃.symm_apply_apply x)
    change Ψ₃.symm (Ψ₂ (Ψ₁ x)) = x
    rw [hid₁ x hx, hid₂ x hx, h1]
  · rintro _ ⟨_, ⟨u, t, ht, rfl⟩, rfl⟩
    obtain ⟨s, rfl⟩ := exists_exp_two_pi_mul u
    exact ⟨φ s, t, ht, (key s t (abs_le.2 ht)).symm⟩
  · rintro _ ⟨u, t, ht, rfl⟩
    obtain ⟨s, rfl⟩ := hφ u
    exact ⟨_, ⟨Circle.exp (2 * Real.pi * s), t, ht, rfl⟩, key s t (abs_le.2 ht)⟩

end FurtherNotions.RelativeHandlebody

end
