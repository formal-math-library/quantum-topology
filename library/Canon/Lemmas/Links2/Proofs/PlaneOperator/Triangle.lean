import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Setting
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.OperatorMap
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoordinates
import Canon.Lemmas.Links2.PlaneEnds

/-!
# Cauchy-Riemann operators on the triangle

The official Cauchy-Riemann operators live on any region of the plane with strip-like ends.  The
proofs about holomorphic triangles use the case of the strip without the origin.  Its ends are the
two ends of the strip and the puncture, which has the coordinates `cornerPoint`.  The boundary
condition of the proofs is that of the real vectors.

The coefficients of the proofs need not have limits at the ends, as the official admissible ones do.
They are smooth with bounded derivatives there.

## Main results

* `triangleFieldOperator_eq`, `triangleModelOperator_eq`: the operators.
* `isAdmissible_iff`: the official admissible coefficients are those of the proofs that have limits
  at the three ends.
* `exists_isTriangleField_not_isAdmissible`: some coefficients of the proofs have no limits.
* `isTrianglePotential_iff`: the terms of order zero with exponential limits at the three ends.
-/

open Set HeegaardFloer FarFloer.Signs FloerAnalysis.Orientation Published2.PlaneOperator
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerDerivative
  scaleBy)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip
  halfStrip_subset_strip)
open Published2.Links.PlaneEnds (mem_frontier_triangleStrip hasStripLikeEnds_triangle)
open scoped ContDiff

namespace Published2.Links.PlaneOperator

variable {d : ℕ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The operator of two coefficient fields on the triangle is the official Cauchy-Riemann operator
with these coefficients and the weight of the triangle. -/
theorem triangleFieldOperator_eq (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    triangleFieldOperator A B = cauchyRiemann triangleStrip triangleWeight A B := by
  funext ξ p
  simp only [triangleFieldOperator, cauchyRiemann]
  split_ifs with hp
  · rw [fderivWithin_triangleStrip ξ hp]
  · rfl

/-- The normal form of the operators on the triangle is the official Cauchy-Riemann operator with
the constant complex structure `i`. -/
theorem triangleModelOperator_eq (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    triangleModelOperator S =
      cauchyRiemann triangleStrip triangleWeight (fun _ => FloerAnalysis.Gauge.mulI d) S :=
  triangleFieldOperator_eq _ _

section Limits

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ × ℝ → F} {σ : ℤˣ} {R : ℝ}

/-- The time of a point that is read at an end. -/
private theorem time_endMap (σ : ℤˣ) (p : ℝ × ℝ) : ((σ : ℤ) : ℝ) * (endMap σ p).2 = p.2 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply]

/-- A function that is smooth near an end and has a limit there has bounded derivatives there. -/
theorem exists_hasBoundedDerivs (hf : ContDiffOn ℝ ∞ f (endRegion σ R)) (h : HasLimitAtEnd f σ) :
    ∃ T, HasBoundedDerivs (f ∘ endMap σ) T := by
  obtain ⟨l, hl, h⟩ := h
  set T := R + 1
  have hsm : ContDiffOn ℝ ∞ (f ∘ endMap σ) (halfStrip T) :=
    hf.comp (endMap σ).toContinuousLinearEquiv.contDiff.contDiffOn fun p hp =>
      ⟨endMap_mem_strip σ (halfStrip_subset_strip T hp), by
        show R < ((σ : ℤ) : ℝ) * (endMap σ p).2
        rw [time_endMap]
        exact (lt_add_one R).trans_le hp.2⟩
  have hlb := Transverse.hasBoundedDerivs_end (Transverse.hasUniformDerivBounds_comp_fst hl) σ T
  set g : ℝ × ℝ → F := fun p => f (endMap σ p) - l p.1
  suffices hu : HasBoundedDerivs g T from
    ⟨T, Transverse.hasBoundedDerivs_congr (hasBoundedDerivs_of_uniformBounds
      ((uniformBounds_of_hasBoundedDerivs hu).add (uniformBounds_of_hasBoundedDerivs hlb)
        (uniqueDiffOn_halfStrip T))) fun p _ => by simp [g, endMap_fst]⟩
  have hg : ContDiffOn ℝ ∞ g (halfStrip T) :=
    hsm.sub (hl.comp contDiff_fst.contDiffOn fun p hp => hp.1)
  refine ⟨hg, fun n => ?_⟩
  obtain ⟨R', hR'⟩ := h n 1 one_pos
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := T) (b := max R' T + 1))).exists_bound_of_continuousOn
    ((hg.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast le_top)
      (uniqueDiffOn_halfStrip T)).mono fun p hp => ⟨hp.1, hp.2.1⟩)
  refine ⟨max C 1, fun p hp => ?_⟩
  rcases le_or_gt p.2 (max R' T + 1) with ht | ht
  · exact (hC p ⟨hp.1, hp.2, ht⟩).trans (le_max_left _ _)
  · have hps := halfStrip_subset_strip T hp
    rw [iteratedFDerivWithin_halfStrip g n (by linarith [le_max_right R' T]),
      show (Icc 0 1 ×ˢ univ : Set (ℝ × ℝ)) = strip from rfl,
      show g = (fun q => f q - l q.1) ∘ endMap σ from funext fun q => by simp [g, endMap_fst],
      Transverse.norm_iteratedFDerivWithin_endMap _ σ n hps]
    exact (hR' _ ⟨endMap_mem_strip σ hps, by
      rw [time_endMap]
      linarith [le_max_left R' T]⟩).trans (le_max_right _ _)

/-- Limits at an end only see the function near that end. -/
theorem hasLimitAtEnd_congr (h : EqOn f g (endRegion σ R)) :
    HasLimitAtEnd f σ ↔ HasLimitAtEnd g σ := by
  suffices H : ∀ f g : ℝ × ℝ → F, EqOn f g (endRegion σ R) → HasLimitAtEnd f σ →
      HasLimitAtEnd g σ from ⟨H f g h, H g f h.symm⟩
  rintro f g h ⟨l, hl, hf⟩
  refine ⟨l, hl, fun n ε hε => ?_⟩
  obtain ⟨R', hR'⟩ := hf n ε hε
  refine ⟨max R' R, fun p hp => ?_⟩
  have hR : R < ((σ : ℤ) : ℝ) * p.2 := (le_max_right _ _).trans_lt hp.2
  rw [Filter.EventuallyEq.iteratedFDerivWithin_eq (f := fun q => f q - l q.1)
    (Filter.mem_of_superset (inter_mem_nhdsWithin strip ((isOpen_end σ R).mem_nhds hR))
      fun q hq => by simp [h hq]) (by simp [h ⟨hp.1, hR⟩])]
  exact hR' p ⟨hp.1, (le_max_left _ _).trans_lt hp.2⟩

/-- A constant has a limit. -/
theorem hasLimitAtEnd_const (c : F) (σ : ℤˣ) : HasLimitAtEnd (fun _ => c) σ :=
  ⟨fun _ => c, contDiffOn_const, fun n ε hε => ⟨0, fun p _ => by
    simpa [Pi.zero_def.symm] using hε.le⟩⟩

/-- Exponential limits at an end only see the function near that end. -/
theorem convergesAtEnd_congr {l : ℝ → F} (h : EqOn f g (endRegion σ R)) :
    ConvergesAtEnd f l σ ↔ ConvergesAtEnd g l σ := by
  suffices H : ∀ f g : ℝ × ℝ → F, EqOn f g (endRegion σ R) → ConvergesAtEnd f l σ →
      ConvergesAtEnd g l σ from ⟨H f g h, H g f h.symm⟩
  intro f g h hf n
  obtain ⟨δ, hδ, C, R', hC⟩ := hf n
  refine ⟨δ, hδ, C, max R' (R + 1), fun p hp ht => ?_⟩
  have hR : R < ((σ : ℤ) : ℝ) * p.2 := (lt_add_one R).trans_le ((le_max_right _ _).trans ht)
  rw [Filter.EventuallyEq.iteratedFDerivWithin_eq (f := fun q => f q - l q.1)
    (Filter.mem_of_superset (inter_mem_nhdsWithin strip ((isOpen_end σ R).mem_nhds hR))
      fun q hq => by simp [h hq]) (by simp [h ⟨hp, hR⟩])]
  exact hC p hp ((le_max_left _ _).trans ht)

end Limits

/-! ### The real vectors -/

/-- The imaginary parts of a vector are bounded by the vector. -/
private theorem norm_coordIm_le (v : Fin d → ℂ) : ‖TorusChart.coordIm d v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun k =>
    (Complex.abs_im_le_norm (v k)).trans (norm_le_pi_norm v k)

/-- The distance of a vector from the real vectors is the largest modulus of its imaginary parts. -/
theorem infDist_realSubspace (w : Fin d → ℂ) :
    Metric.infDist w (CR.realSubspace d) = ‖TorusChart.coordIm d w‖ := by
  refine le_antisymm ?_ ((Metric.le_infDist ⟨0, zero_mem _⟩).2 fun r hr => ?_)
  · have hr : (fun k => ((w k).re : ℂ)) ∈ CR.realSubspace d := fun k => Complex.ofReal_im _
    refine (Metric.infDist_le_dist_of_mem hr).trans ?_
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    have : (w - fun k => ((w k).re : ℂ)) k = ((w k).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact norm_le_pi_norm (TorusChart.coordIm d w) k
  · have := norm_coordIm_le (w - r)
    rwa [map_sub, TorusChart.coordIm_eq_zero_iff.2 hr, sub_zero, ← dist_eq_norm] at this

/-- Some projection has the real vectors as its image. -/
theorem exists_isProj_realSubspace (d : ℕ) :
    ∃ P : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), LinearMap.IsProj (CR.realSubspace d) P :=
  ⟨ContinuousLinearMap.pi fun k =>
      (Complex.ofRealCLM.comp Complex.reCLM).comp (ContinuousLinearMap.proj k),
    fun v k => by simp,
    fun v hv => funext fun k => Complex.ext (by simp) (by simpa using (hv k).symm)⟩

/-- If a linear map carries the real vectors away from themselves, they and their image span all
vectors. -/
theorem realSubspace_sup_map_eq_top {J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hJ : ∀ v ∈ CR.realSubspace d, J v ∈ CR.realSubspace d → v = 0) :
    CR.realSubspace d ⊔ (CR.realSubspace d).map (J : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)) = ⊤ := by
  refine Submodule.eq_top_of_disjoint _ _ ?_ (Submodule.disjoint_def.2 ?_)
  · have hi : Function.Injective ((J : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)).domRestrict
        (CR.realSubspace d)) := (injective_iff_map_eq_zero _).2 fun v hv =>
      Subtype.ext (hJ v v.2 (by
        rw [show J v = 0 from hv]
        exact zero_mem _))
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hi, finrank_realSubspace,
      Module.finrank_pi_fintype]
    simp [mul_two]
  · rintro _ hv ⟨w, hw, rfl⟩
    rw [hJ w hw hv, map_zero]

/-! ### The triangle -/

/-- A field on the triangle that is bounded near the three ends is bounded. -/
theorem exists_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    (hf : ContinuousOn f triangleStrip) (hs : ∀ σ : ℤˣ, ∃ T, HasBoundedDerivs (f ∘ endMap σ) T)
    (hc : ∃ T, HasBoundedDerivs ((f ∘ cornerPoint) ∘ endMap (-1)) T) :
    ∃ M, ∀ x ∈ triangleStrip, ‖f x‖ ≤ M := by
  have key : ∀ {g : ℝ × ℝ → F} {σ : ℤˣ}, (∃ T, HasBoundedDerivs (g ∘ endMap σ) T) →
      ∃ T C, ∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 → ‖g q‖ ≤ C := fun {g σ} ⟨T, h⟩ => by
    obtain ⟨C, hC⟩ := h.2 0
    refine ⟨T, C, fun q hq ht => ?_⟩
    have := hC (endMap σ q) ⟨(endMap_mem_strip σ hq).1, by rw [mem_Ici, endMap_apply]; exact ht⟩
    rwa [norm_iteratedFDerivWithin_zero, Function.comp_apply, endMap_endMap] at this
  obtain ⟨T₀, C₀, h₀⟩ := key (hs (-1))
  obtain ⟨T₁, C₁, h₁⟩ := key hc
  obtain ⟨T₂, C₂, h₂⟩ := key (hs 1)
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    at h₀ h₁ h₂
  obtain ⟨K, hK, hKs, hcases⟩ := triangle_cases (max T₀ (max T₁ T₂))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKs)
  refine ⟨max C (max C₀ (max C₁ C₂)), fun x hx => ?_⟩
  rcases hcases x hx with h | h | ⟨q, hq, -, h, rfl⟩
  · exact (hC x h).trans (le_max_left _ _)
  · rcases le_abs.1 h with h | h
    · refine (h₂ x hx.1 (((le_max_right _ _).trans (le_max_right _ _)).trans h)).trans ?_
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · refine (h₀ x hx.1 ((le_max_left _ _).trans h)).trans ?_
      exact (le_max_left _ _).trans (le_max_right _ _)
  · refine (h₁ q hq (((le_max_left _ _).trans (le_max_right _ _)).trans (by linarith))).trans ?_
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- In the coordinates of the strip a term of order zero does not change. -/
theorem termAtEnd_id {q : ℝ × ℝ} (hq : q ∈ strip) : termAtEnd id A B q = B q := by
  rw [termAtEnd, fderivWithin_id (TR.uniqueDiffOn_strip q hq)]
  ext v
  simp

/-- In the coordinates of the middle corner the term of order zero is the one of the proofs. -/
theorem termAtEnd_cornerPoint {q : ℝ × ℝ} (hq : q ∈ strip) (ht : q.2 < 0) :
    termAtEnd cornerPoint A B q = cornerField A B q := by
  rw [termAtEnd, (hasFDerivAt_cornerPoint ht).hasFDerivWithinAt.fderivWithin
    (TR.uniqueDiffOn_strip q hq)]
  ext v
  simp [cornerField, scaleBy, sub_eq_add_neg]

/-- The coordinates of the middle corner are smooth. -/
theorem contDiffOn_cornerPoint_endRegion : ContDiffOn ℝ ∞ cornerPoint (endRegion (-1) 0) :=
  contDiffOn_cornerPoint.mono fun q hq => by simpa using hq.2

/-- The term of order zero at the middle corner is smooth. -/
theorem contDiffOn_cornerField (hA : ContDiffOn ℝ ∞ A triangleStrip)
    (hB : ContDiffOn ℝ ∞ B triangleStrip) :
    ContDiffOn ℝ ∞ (cornerField A B) (endRegion (-1) 0) := by
  have hcp := contDiffOn_cornerPoint_endRegion
  have hc : ContDiffOn ℝ ∞ (fun q => starRingEnd ℂ (cornerDerivative q)) (endRegion (-1) 0) :=
    Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_cornerDerivative.mono fun q hq => by
      simpa using hq.2)
  exact (((Complex.reCLM.contDiff.comp_contDiffOn hc).smul contDiffOn_const).add
    ((Complex.imCLM.contDiff.comp_contDiffOn hc).smul (hA.comp hcp mapsTo_cornerPoint))).clm_comp
      (hB.comp hcp mapsTo_cornerPoint)

/-- Two functions have bounded derivatives on one half strip if each has them on some half strip. -/
private theorem exists_and {f g : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hf : ∃ T, HasBoundedDerivs f T) (hg : ∃ T, HasBoundedDerivs g T) :
    ∃ T, HasBoundedDerivs f T ∧ HasBoundedDerivs g T :=
  let ⟨T, hf⟩ := hf
  let ⟨T', hg⟩ := hg
  ⟨max T T', Transverse.hasBoundedDerivs_mono (le_max_left _ _) hf,
    Transverse.hasBoundedDerivs_mono (le_max_right _ _) hg⟩

/-- **The admissible coefficients.**  The coefficients `A` and `B` on the strip without the origin,
with the real vectors as boundary condition, are admissible in the official sense exactly when they
are coefficient fields of the proofs and have limits at the three ends, that is, `A` and the term of
order zero converge with all derivatives in the coordinates of each end. -/
theorem isAdmissible_iff :
    IsAdmissible triangleStrip (fun _ => CR.realSubspace d) ![id, cornerPoint, id] ![-1, -1, 1]
      A B ↔ IsTriangleField A B ∧ (∀ σ, HasLimitAtEnd A σ ∧ HasLimitAtEnd B σ) ∧
        HasLimitAtEnd (A ∘ cornerPoint) (-1) ∧ HasLimitAtEnd (cornerField A B) (-1) := by
  have hid : ∀ σ, HasLimitAtEnd (termAtEnd id A B) σ ↔ HasLimitAtEnd B σ := fun σ =>
    hasLimitAtEnd_congr (R := 0) fun q hq => termAtEnd_id hq.1
  have hcorner : HasLimitAtEnd (termAtEnd cornerPoint A B) (-1) ↔
      HasLimitAtEnd (cornerField A B) (-1) :=
    hasLimitAtEnd_congr (R := 0) fun q hq => termAtEnd_cornerPoint hq.1 (by simpa using hq.2)
  constructor
  · intro h
    have hA := h.contDiffOn_structure
    have hB := h.contDiffOn_term
    have hs : ∀ σ, HasLimitAtEnd A σ ∧ HasLimitAtEnd B σ := fun σ => by
      rcases Int.units_eq_one_or σ with rfl | rfl
      exacts [⟨h.limit_structure 2, (hid 1).1 (h.limit_term 2)⟩,
        ⟨h.limit_structure 0, (hid (-1)).1 (h.limit_term 0)⟩]
    have hc : HasLimitAtEnd (A ∘ cornerPoint) (-1) := h.limit_structure 1
    have hc' := hcorner.1 (h.limit_term 1)
    have hbs := fun σ => exists_hasBoundedDerivs (hA.mono (endRegion_subset_triangleStrip σ))
      (hs σ).1
    have hbc := exists_hasBoundedDerivs (hA.comp contDiffOn_cornerPoint_endRegion
      mapsTo_cornerPoint) hc
    refine ⟨⟨hA, hB, h.sq, ?_, fun σ => exists_and (hbs σ) (exists_hasBoundedDerivs
      (hB.mono (endRegion_subset_triangleStrip σ)) (hs σ).2), exists_and hbc
        (exists_hasBoundedDerivs (contDiffOn_cornerField hA hB) hc')⟩, hs, hc, hc'⟩
    obtain ⟨M, hM⟩ := exists_norm_le hA.continuousOn hbs hbc
    obtain ⟨c, hc, hreal⟩ := h.totallyReal
    refine ⟨c⁻¹ * (1 + |M|) + 1, fun x hx he v => ?_⟩
    set b : Fin d → ℂ := fun k => ((v k).im : ℂ) * Complex.I
    have hb : ‖b‖ ≤ ‖TorusChart.coordIm d v‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
        exact norm_le_pi_norm (TorusChart.coordIm d v) k
    have ha := hreal x ⟨hx, (mem_frontier_triangleStrip hx).2 he⟩ (v - b) fun k => by simp [b]
    rw [infDist_realSubspace, ← le_inv_mul_iff₀ hc, map_sub, map_sub] at ha
    have h₁ : ‖TorusChart.coordIm d (A x b)‖ ≤ |M| * ‖TorusChart.coordIm d v‖ :=
      (norm_coordIm_le _).trans (((A x).le_opNorm b).trans
        (mul_le_mul ((hM x hx).trans (le_abs_self M)) hb (norm_nonneg _) (abs_nonneg M)))
    have h₂ := norm_sub_le (TorusChart.coordIm d (A x v)) (TorusChart.coordIm d (A x b))
    have h₃ : ‖v‖ ≤ ‖v - b‖ + ‖b‖ := by simpa using norm_add_le (v - b) b
    have h₄ : ‖v - b‖ ≤ c⁻¹ * (‖TorusChart.coordIm d (A x v)‖ +
        |M| * ‖TorusChart.coordIm d v‖) :=
      ha.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h₅ : 0 ≤ c⁻¹ * ‖TorusChart.coordIm d v‖ := by positivity
    have h₆ : 0 ≤ c⁻¹ * (|M| * ‖TorusChart.coordIm d (A x v)‖) := by positivity
    linarith [norm_nonneg (TorusChart.coordIm d (A x v))]
  · rintro ⟨h, hs, hc, hc'⟩
    obtain ⟨k, hk⟩ := h.injective
    obtain ⟨P, hP⟩ := exists_isProj_realSubspace d
    have hreal : ∀ x ∈ triangleStrip ∩ frontier triangleStrip, ∀ v ∈ CR.realSubspace d,
        ‖v‖ ≤ k * ‖TorusChart.coordIm d (A x v)‖ := fun x hx v hv => by
      have := hk x hx.1 ((mem_frontier_triangleStrip hx.1).1 hx.2) v
      rwa [TorusChart.coordIm_eq_zero_iff.2 hv, norm_zero, zero_add] at this
    refine ⟨hasStripLikeEnds_triangle, h.contDiffOn_lead, h.contDiffOn_zero, h.sq, fun i => ?_,
      fun i => ?_, ⟨fun _ => P, contDiffOn_const, fun i => hasLimitAtEnd_const P _, fun _ _ => hP⟩,
      fun x hx => realSubspace_sup_map_eq_top fun v hv hv' => ?_, (max k 1)⁻¹, by positivity,
      fun x hx v hv => ?_⟩
    · fin_cases i
      exacts [(hs (-1)).1, hc, (hs 1).1]
    · fin_cases i
      exacts [(hid (-1)).2 (hs (-1)).2, hcorner.2 hc', (hid 1).2 (hs 1).2]
    · have := hreal x hx v hv
      rwa [TorusChart.coordIm_eq_zero_iff.2 hv', norm_zero, mul_zero, norm_le_zero_iff] at this
    · rw [infDist_realSubspace, inv_mul_le_iff₀ (by positivity)]
      exact (hreal x hx v hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- **Coefficients without limits.**  In positive dimension the fields `i` and `sin t` are
coefficient fields of the proofs on the triangle, but they are not admissible in the official sense,
because `sin t` has no limit. -/
theorem exists_isTriangleField_not_isAdmissible [NeZero d] :
    ∃ A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), IsTriangleField A B ∧
      ¬ IsAdmissible triangleStrip (fun _ => CR.realSubspace d) ![id, cornerPoint, id]
        ![-1, -1, 1] A B := by
  set J := FloerAnalysis.Gauge.mulI d
  set B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => Real.sin p.2 • .id ℝ _ with hB
  have hBs : ContDiff ℝ ∞ B := (Real.contDiff_sin.comp contDiff_snd).smul contDiff_const
  have hb : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip :=
    ((hasUniformDerivBounds_cexp TR.uniqueDiffOn_strip
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I) (B := 0) fun p _ => by simp).clm_comp
        (Complex.imCLM.smulRight (.id ℝ (Fin d → ℂ))) TR.uniqueDiffOn_strip).congr fun _ p _ => by
          simp [hB, Complex.exp_ofReal_mul_I_im]
  have hJ : ∃ T, HasBoundedDerivs (fun _ : ℝ × ℝ => J) T :=
    exists_hasBoundedDerivs (σ := 1) (R := 0) (f := fun _ => J) contDiffOn_const
      (hasLimitAtEnd_const J 1)
  have hc : ∃ T, HasBoundedDerivs (cornerField (fun _ => J) B ∘ endMap (-1)) T := by
    have hΦ : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × ℝ × ℝ =>
        (a.2.1 • ContinuousLinearMap.id ℝ (Fin d → ℂ) - a.2.2 • J).comp (B a.1) :=
      ((contDiff_snd.fst.smul contDiff_const).sub
        (contDiff_snd.snd.smul contDiff_const)).clm_comp (hBs.comp contDiff_fst)
    obtain ⟨T, -, -, -, h, -⟩ := (((endLimit_cornerPoint.prodMk
      (endLimit_cornerPoint.fderivWithin_apply (1, 0))).comp_contDiff hΦ).congr (T₀ := 1)
        fun q hq ht => (termAtEnd_cornerPoint (A := fun _ => J) (B := B) hq (by
          simp at ht
          linarith)).symm).exists_bounds
    exact ⟨T, h⟩
  have h : IsTriangleField (fun _ => J) B := by
    refine ⟨contDiffOn_const, hBs.contDiffOn, fun x _ v => by simp [J, smul_smul],
      ⟨1, fun x _ _ v => ?_⟩, fun σ => ?_, ?_⟩
    · exact Orientation.norm_le_coordIm_mulI v
    · exact exists_and hJ ⟨0, Transverse.hasBoundedDerivs_end hb σ 0⟩
    · exact exists_and hJ hc
  refine ⟨_, B, h, fun h => ?_⟩
  obtain ⟨l, -, hl⟩ := ((isAdmissible_iff.1 h).2.1 1).2
  obtain ⟨R, hR⟩ := hl 0 (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (|R| + 1)
  have hB0 : ∀ t, R < t → ‖Real.sin t • ContinuousLinearMap.id ℝ (Fin d → ℂ) - l 0‖ ≤ 1 / 2 :=
    fun t ht => by
      simpa only [norm_iteratedFDerivWithin_zero] using
        hR (0, t) ⟨⟨⟨le_rfl, zero_le_one⟩, trivial⟩, by simpa using ht⟩
  have hR' : R < -(Real.pi / 2) + n * (2 * Real.pi) := by
    nlinarith [le_abs_self R, abs_nonneg R, Real.pi_gt_three]
  have h₁ := hB0 _ hR'
  have h₂ := hB0 (Real.pi / 2 + n * (2 * Real.pi)) (by linarith [Real.pi_pos])
  rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two] at h₁
  rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two] at h₂
  have h₃ := norm_sub_le_of_le h₂ h₁
  rw [sub_sub_sub_cancel_right] at h₃
  have h₄ : ‖(2 : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤ 1 / 2 + 1 / 2 := by
    refine (congrArg norm ?_).trans_le h₃
    module
  rw [norm_smul, ContinuousLinearMap.norm_id] at h₄
  norm_num at h₄

/-- The potentials on the triangle with the ends `i diag a`, `i diag b` and `i diag c` are the terms
of order zero that have these limits at the three ends in the official sense. -/
theorem isTrianglePotential_iff {a b c : Fin d → ℝ}
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} : IsTrianglePotential a b c S ↔
      HasAsymptotics triangleStrip (fun _ => FloerAnalysis.Gauge.mulI d) ![id, cornerPoint, id]
        ![-1, -1, 1] ![fun _ => diagI a, fun _ => diagI b, fun _ => diagI c] S := by
  have hs : ∀ (σ : ℤˣ) (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ConvergesAtEnd (termAtEnd id (fun _ => FloerAnalysis.Gauge.mulI d) S) l σ ↔
        ConvergesAtEnd S l σ := fun σ l =>
    convergesAtEnd_congr (R := 0) fun q hq => termAtEnd_id hq.1
  have hc : ∀ l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ConvergesAtEnd (termAtEnd cornerPoint (fun _ => FloerAnalysis.Gauge.mulI d) S) l (-1) ↔
        ConvergesAtEnd (cornerPotential S) l (-1) := fun l =>
    convergesAtEnd_congr (R := 0) fun q hq => termAtEnd_cornerPoint hq.1 (by simpa using hq.2)
  constructor
  · intro h
    refine ⟨h.contDiffOn, fun i => ?_⟩
    fin_cases i
    exacts [(hs _ _).2 h.left, (hc _).2 h.corner, (hs _ _).2 h.right]
  · intro h
    exact ⟨h.contDiffOn, (hs _ _).1 (h.convergesAtEnd 0), (hc _).1 (h.convergesAtEnd 1),
      (hs _ _).1 (h.convergesAtEnd 2)⟩

end Published2.Links.PlaneOperator
