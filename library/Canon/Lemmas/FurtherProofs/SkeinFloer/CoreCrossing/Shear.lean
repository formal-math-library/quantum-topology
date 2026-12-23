/-
The shear of a tube which moves a strip across the core.
-/
import Canon.Lemmas.Analysis.DirectionalShear
import Canon.Lemmas.Analysis.NormalInterpolation
import Canon.Lemmas.Analysis.PeriodicReparam
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Shift

/-!
# Shearing a tube

Let `π : ℝ³ → M` be a tube, with coordinates `(t, x, y)`.  A diffeotopy of `M` supported near the
core shifts the points with small `x` by `-2 a * hill (y / e)` in the direction of `x`.  It carries
the strip about the graph `x = a * hill (y / e)` to the strip on the other side of the core.

## Main results

* `FurtherProofs.SkeinFloer.exists_shear`: the diffeotopy.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein CoreComplement

/-- The function which is subtracted from the first normal coordinate of a tube by the shear:
`hill (y / e) * (x - g x)`. -/
def shearHeight (g : ℝ → ℝ) (e : ℝ) (q : ℝ × ℝ) : ℝ :=
  hill (q.2 / e) * (q.1 - g q.1)

variable {g : ℝ → ℝ} {e : ℝ}

/-- The height of the shear is smooth. -/
theorem contDiff_shearHeight (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (shearHeight g e) :=
  (contDiff_hill.comp (contDiff_snd.div_const e)).mul (contDiff_fst.sub (hg.comp contDiff_fst))

/-- The cut-off translation along the first normal coordinate by the height of the shear is a
diffeomorphism of positive Jacobian determinant. -/
theorem exists_diffeomorph_tubeShift_shearHeight (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x)
    {c d : ℝ} (hl : ∀ x ≤ c, g x = x) (hr : ∀ x, d ≤ x → g x = x) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ D : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (∀ z, D z = tubeShift (shearHeight g e) (1, 0) (u, z)) ∧
      ∀ z, 0 < (fderiv ℝ (fun z => tubeShift (shearHeight g e) (1, 0) (u, z)) z).det := by
  set σ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => -(u * shearHeight g e (z 1, z 2)) with hσ
  have hσs : ContDiff ℝ ∞ σ := by
    have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => ((p 1, p 2) : ℝ × ℝ) := by fun_prop
    exact (contDiff_const.mul ((contDiff_shearHeight hg).comp h1)).neg
  have hσd : Differentiable ℝ σ := hσs.differentiable (by simp)
  set v : EuclideanSpace ℝ (Fin 3) := normalVec (1, 0) with hv
  have hpos : ∀ z, 0 < 1 + fderiv ℝ σ z v := fun z => by
    rw [DirectionalShear.fderiv_apply_eq_deriv hσd]
    have h1 : (fun t : ℝ => σ (z + t • v)) =
        fun t => -(u * (hill (z 2 / e) * ((z 1 + t) - g (z 1 + t)))) := by
      funext t
      simp [hσ, hv, shearHeight]
    have h2 : HasDerivAt (fun t : ℝ => g (z 1 + t)) (deriv g (z 1)) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 1)
      have h4 : HasDerivAt g (deriv g (z 1 + 0)) (z 1 + 0) :=
        (hg.differentiable (by simp) _).hasDerivAt
      have h5 := h4.comp (0 : ℝ) h3
      rwa [add_zero, mul_one] at h5
    have h3 : HasDerivAt (fun t : ℝ => -(u * (hill (z 2 / e) * ((z 1 + t) - g (z 1 + t)))))
        (-(u * (hill (z 2 / e) * (1 - deriv g (z 1))))) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).const_add (z 1)).sub h2).const_mul _).const_mul u |>.neg
    rw [h1, h3.deriv]
    have h4 : 0 ≤ u * hill (z 2 / e) := mul_nonneg hu.1 (hill_nonneg _)
    have h5 : u * hill (z 2 / e) ≤ 1 := mul_le_one₀ hu.2 (hill_nonneg _) (hill_le_one _)
    have h6 := hg' (z 1)
    rcases h5.eq_or_lt with h7 | h7
    · linear_combination h6 + (1 - deriv g (z 1)) * h7
    · nlinarith [mul_nonneg h4 h6.le]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x, |x - g x| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
      (f := fun x => x - g x) (continuous_id.sub hg.continuous).continuousOn
    refine ⟨max B 0, fun x => ?_⟩
    by_cases hx : x ∈ Icc c d
    · exact (hB x hx).trans (le_max_left _ _)
    · have h1 : g x = x := by
        rcases lt_or_ge x c with h | h
        · exact hl x h.le
        · exact hr x (not_lt.1 fun h' => hx ⟨h, h'.le⟩)
      simp [h1]
  have hbound : ∀ z, |σ z| ≤ B := fun z => by
    have h5 : u * hill (z 2 / e) ≤ 1 := mul_le_one₀ hu.2 (hill_nonneg _) (hill_le_one _)
    have h6 : |σ z| = u * hill (z 2 / e) * |z 1 - g (z 1)| := by
      simp only [hσ, shearHeight]
      rw [abs_neg, ← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hu.1 (hill_nonneg _))]
    rw [h6]
    exact (mul_le_of_le_one_left (abs_nonneg _) h5).trans (hB _)
  have hfun : (fun z => tubeShift (shearHeight g e) (1, 0) (u, z)) = fun z => z + σ z • v := by
    funext z
    simp only [tubeShift, hσ, neg_smul, sub_eq_add_neg, hv]
  obtain ⟨D, hD⟩ := DirectionalShear.exists_diffeomorph hσs v hpos hbound
  refine ⟨D, fun z => (hD z).trans (congrFun hfun z).symm, fun z => ?_⟩
  rw [hfun, (DirectionalShear.hasFDerivAt hσd v z).fderiv]
  have h := LinearMap.det_id_add_smulRight (fderiv ℝ σ z).toLinearMap v
  exact lt_of_lt_of_eq (hpos z) h.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- **The shear of a tube.**  For `4 * a < e` a diffeotopy of `M`, supported in the square tube of
half side `e`, shifts the points with `|x| ≤ 2 * a` by `-2 * a * hill (y / e)` in the direction of
the first normal coordinate `x`.  Its maps preserve every orientation. -/
theorem exists_shear [T2Space M] [IsManifold I ∞ M] (hE : Module.finrank ℝ E = 3)
    (hπ : IsLatticeCover I π tubeLattice) {a : ℝ} (ha : 0 < a) (hae : 4 * a < e) :
    ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy I Φ ∧
      (∀ u, ∀ x ∉ π '' {p : EuclideanSpace ℝ (Fin 3) | |p 1| < e ∧ |p 2| < e}, Φ u x = x) ∧
      (∀ p : EuclideanSpace ℝ (Fin 3), |p 1| ≤ 2 * a →
        Φ 1 (π p) = π !₂[p 0, p 1 - 2 * a * hill (p 2 / e), p 2]) ∧
      ∀ o : Manifold.Orientation I M, ∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Φ u) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have he : 0 < e := by linarith
  have hfib := hπ.2.2.2
  have hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z := hπ.isLocalDiffeomorphAt hE
  obtain ⟨g, hg, hg', hga, c, d, hc, hd, hl, hr⟩ := SmoothReparam.exists_contDiff_eq_on_Icc
    (φ := fun x => x - 2 * a) (a := -(2 * a)) (b := 2 * a) (c := -e) (d := e)
    (contDiff_id.sub contDiff_const) (fun x _ => by simp) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  -- the moved points lie near the core
  have hβ0 : ∀ z : EuclideanSpace ℝ (Fin 3), ¬(|z 1| < e ∧ |z 2| < e) →
      shearHeight g e (z 1, z 2) = 0 := fun z hz => by
    by_cases h2 : |z 2| < e
    · have h1 : e ≤ |z 1| := not_lt.1 fun h => hz ⟨h, h2⟩
      have h3 : g (z 1) = z 1 := by
        rcases le_abs.1 h1 with h | h
        · exact hr _ (by linarith)
        · exact hl _ (by linarith)
      simp [shearHeight, h3]
    · have h3 : hill (z 2 / e) = 0 := by
        refine hill_of_one_le ?_
        rw [abs_div, abs_of_pos he, one_le_div he]
        exact not_lt.1 h2
      simp [shearHeight, h3]
  set K : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun q : ℝ × ℝ × ℝ =>
      (q.1 • EuclideanSpace.single 0 1 + normalVec q.2 : EuclideanSpace ℝ (Fin 3))) ''
        (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℝ × ℝ) e) with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).image ?_
    unfold normalVec
    fun_prop
  have hid : ∀ (u : ℝ) (z : EuclideanSpace ℝ (Fin 3)), (∀ γ ∈ tubeLattice, z + γ ∉ K) →
      tubeShift (shearHeight g e) (1, 0) (u, z) = z := by
    intro u z hz
    refine tubeShift_of_eq_zero _ u (hβ0 z fun hze => ?_)
    refine hz ((-⌊z 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
      (AddSubgroup.zsmul_mem_zmultiples _ _) ⟨(Int.fract (z 0), (z 1, z 2)), ⟨?_, ?_⟩, ?_⟩
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · rw [mem_closedBall, dist_zero_right, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le hze.1.le hze.2.le
    · ext j
      fin_cases j
      · simp [normalVec, ← Int.self_sub_floor, sub_eq_add_neg]
      · simp [normalVec]
      · simp [normalVec]
  have hequiv : ∀ (u : ℝ) (z : EuclideanSpace ℝ (Fin 3)), ∀ γ ∈ tubeLattice,
      tubeShift (shearHeight g e) (1, 0) (u, z + γ) =
        tubeShift (shearHeight g e) (1, 0) (u, z) + γ := fun u z γ hγ => tubeShift_add _ _ u z hγ
  have hdiff := fun u (hu : u ∈ Icc (0 : ℝ) 1) =>
    exists_diffeomorph_tubeShift_shearHeight (e := e) hg hg' hl hr hu
  have hl' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun z => tubeShift (shearHeight g e) (1, 0) (u, z)) z := by
    intro u hu z
    obtain ⟨D, hD, -⟩ := hdiff u hu
    have h1 : (fun z => tubeShift (shearHeight g e) (1, 0) (u, z)) = D :=
      funext fun z => (hD z).symm
    rw [h1]
    exact D.isLocalDiffeomorph z
  refine ⟨tubeMove π (shearHeight g e) (1, 0), ?_, fun u x hx => ?_, fun p hp => ?_,
    fun o u hu => ?_⟩
  · refine isInteriorDiffeotopy_coverImplant hfib hloc hπ.2.2.1
      (contDiff_tubeShift (contDiff_shearHeight hg) _) hequiv hKc hid (tubeShift_zero _ _)
      (fun u hu => ?_) hl'
    obtain ⟨D, hD, -⟩ := hdiff u hu
    have h1 : (fun z => tubeShift (shearHeight g e) (1, 0) (u, z)) = D :=
      funext fun z => (hD z).symm
    rw [h1]
    exact D.injective
  · by_cases hxr : x ∈ range π
    · obtain ⟨z, rfl⟩ := hxr
      rw [tubeMove_apply hfib, tubeShift_of_eq_zero _ u (hβ0 z fun h => hx ⟨z, h, rfl⟩)]
    · exact coverImplant_of_notMem _ hxr
  · rw [tubeMove_apply hfib]
    congr 1
    have h1 := hga (p 1) ⟨(abs_le.1 hp).1, (abs_le.1 hp).2⟩
    ext j
    fin_cases j
    · simp [tubeShift]
    · simp [tubeShift, shearHeight, h1]
      ring
    · simp [tubeShift]
  · obtain ⟨D, hD, hdet⟩ := hdiff u hu
    have h1 : ∀ o : Manifold.Orientation I M, (Manifold.Orientation.euclidean 3).Preserves o π →
        o.Preserves o (tubeMove π (shearHeight g e) (1, 0) u) := fun o ho =>
      preserves_coverImplant_of_det_pos hfib hloc (hequiv u) (hl' u hu) hKc (hid u) hdet ho
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (Manifold.Orientation.euclidean 3)
      o (n := ∞) (by simp) isPreconnected_univ (fun x _ => hloc x) with h | h
    · exact h1 o fun x => h x (mem_univ x)
    · exact Manifold.Orientation.preserves_neg_neg_iff.1 (h1 (-o) fun x => h x (mem_univ x))

end FurtherProofs.SkeinFloer
