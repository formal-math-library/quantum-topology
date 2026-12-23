/-
Two splittings of a knot, as one knot in sum position cut by a smooth sphere.
-/
import Canon.Lemmas.Analysis.CoordinateUpdate
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.Spanning
import Canon.Lemmas.Knot.LevelInversion
import Canon.Lemmas.Knot.SumPrinciple.RefinementAlgebra
import Canon.Lemmas.Knot.SumPrinciple.RoundChart
import Canon.Lemmas.Knot.SumPrinciple.RoundSeparation
import Canon.Lemmas.Knot.SumPrinciple.RoundSphere
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlong
import Canon.Lemmas.Knot.SumPrinciple.SumLevel
import Canon.Lemmas.Knot.SumPrinciple.SumSlab

/-!
# Two splittings of a knot as a sphere cutting a knot in sum position

Let a knot `K` be a connected sum of `K₁` and `K₂` and also a connected sum of `X` and `Y`.  The
first splitting is realised by three knots `k₁`, `k₂`, `k` in sum position and the second one by
three knots `x`, `y`, `k'` in sum position, where `k` and `k'` are isotopic to `K`.  A large round
sphere through the points `(0, ±1, 0)` cuts `k'` into the arcs of `x` and `y`, and the ambient
diffeomorphism that carries `k'` to `k` carries this sphere to a smooth sphere that cuts `k` into
an arc of type `X` and an arc of type `Y`.  After a level shift, which moves a regular level of
the sphere to the level `0` and keeps the sum position, this gives the configuration of the
refinement lemma: knots in sum position, and a smooth sphere transverse to the plane `x = 0`
that misses the points `(0, ±1, 0)` and cuts the sum into the types `X` and `Y`.

## Main results

* `Knot.IsRegularLevel.image_of_transverse`: a diffeomorphism that maps the planes `x = const` to
  such planes, respecting transversality, maps regular levels of a closed surface to regular
  levels.
* `Knot.exists_isSumPosition_splitsAlong`: the configuration of the refinement lemma from two
  splittings of a knot.
* `Knot.hasSplittingRefinement_of_forall_splitsAlong`: the refinement property of a knot follows
  from the refinement lemma for spheres cutting its representatives in sum position.
* `Knot.hasSplittingRefinement_of_forall_genus_lt`: the refinement property of all knots follows
  from the refinement lemma for spheres under the induction hypothesis on the genus.
-/

open scoped Manifold ContDiff

namespace Knot

/-- Let the diffeomorphism `Λ` of `ℝ³` map the plane `x = c` onto the plane `x = 0`, and its
derivative map the vectors that are not parallel to the planes `x = const` to such vectors.  If
the plane `x = c` is transverse to the set `S`, the plane `x = 0` is transverse to its image. -/
theorem IsRegularLevel.image_of_transverse {S : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ}
    (h : IsRegularLevel ∅ S c)
    (Λ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hlevel : ∀ p, Λ p 0 = 0 ↔ p 0 = c)
    (htr : ∀ p w, w 0 ≠ 0 → fderiv ℝ Λ p w 0 ≠ 0) : IsRegularLevel ∅ (Λ '' S) 0 := by
  have hΛ : ContDiff ℝ ∞ Λ := contMDiff_iff_contDiff.1 Λ.contMDiff
  refine ⟨?_, fun p hp => absurd hp (Set.notMem_empty p)⟩
  rintro _ ⟨q, hq, rfl⟩ hq0
  obtain ⟨w, hw, hw0⟩ := h.1 q hq ((hlevel q).1 hq0)
  exact ⟨fderiv ℝ Λ q w, hw.image (hΛ.differentiable (by simp) q), htr q w hw0⟩

/-- **Two splittings of a knot as a sphere cutting a knot in sum position.**  Let the knot `K`
be a connected sum of `K₁` and `K₂` and a connected sum of `X` and `Y`.  Then there are knots
`k₁`, `k₂`, `k` in sum position, isotopic to `K₁`, `K₂`, `K`, and a smooth sphere `S` transverse
to the plane `x = 0` that misses the points `(0, ±1, 0)` and cuts the knot `k` into an arc of
type `X` and an arc of type `Y`. -/
theorem exists_isSumPosition_splitsAlong {K₁ K₂ K X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsConnectedSum K₁ K₂ K) (h₂ : IsConnectedSum X Y K) :
    ∃ (k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (S : Set (EuclideanSpace ℝ (Fin 3)))
      (a b : ℝ), k₁.IsotopicB K₁ ∧ k₂.IsotopicB K₂ ∧ k.IsotopicB K ∧
      IsSumPosition (k₁ 0) (k₂ 0) (k 0) ∧ IsSmoothSphere S ∧ IsRegularLevel ∅ S 0 ∧
      levelPoint 0 1 ∉ S ∧ levelPoint 0 (-1) ∉ S ∧ SplitsAlong S k a b X Y := by
  obtain ⟨k₁, k₂, k, hk₁, hk₂, hk, hsum⟩ := h₁
  obtain ⟨x, y, k', hx, hy, hk', hsum'⟩ := h₂
  -- the ambient diffeomorphism that carries `k'` to `k`
  obtain ⟨Φ, hΦdet, hΦk⟩ := (hk'.trans hk.symm).exists_mapDiffeo
  have hΦ : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.1 Φ.contMDiff
  have hΦinj : Function.Injective
      (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) := Φ.injective
  have hΦk' : ∀ t, Φ (k' 0 t) = k 0 t := fun t => by rw [← hΦk]; rfl
  -- a large round sphere through `(0, ±1, 0)` cuts `k'` at the two points
  obtain ⟨R, hR, hsep⟩ := exists_forall_dist_lt_of_isSumPosition (k'.contDiff 0).continuous
    (k'.periodic 0) hsum'
  have hsepR := hsep R le_rfl
  obtain ⟨τ₀, hτ₀, hτ₀inj, hτ₀det, hτ₀C, -, hτ₀eq⟩ := exists_roundChart hR
  have hρ : 0 < Real.sqrt (R ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  set S₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
    Metric.sphere (!₂[-R, 0, 0] : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (R ^ 2 + 1)) with hS₀
  have hk'S : ∀ t, k' 0 t ∈ S₀ → Real.cos t = 0 := fun t ht => by
    rw [hS₀, Metric.mem_sphere] at ht
    rcases lt_trichotomy (Real.cos t) 0 with h | h | h
    · exact absurd ht ((hsepR t).1 h).ne
    · exact h
    · exact absurd ht ((hsepR t).2 h).ne'
  -- the image sphere, which cuts `k`
  have hΦS : IsSmoothSphere (Φ '' S₀) :=
    (isSmoothSphere_sphere _ hρ).image_diffeomorph Φ
  have hkS₀ : ∀ t, k 0 t ∈ Φ '' S₀ → Real.cos t = 0 := fun t ht => by
    rw [← hΦk', hΦinj.mem_set_image] at ht
    exact hk'S t ht
  -- a regular level of the image sphere inside the slab of the sum position
  obtain ⟨η, hη, hη1, hs₁, hs₁', hs₂, hs₂'⟩ := hsum.exists_slab (k₁.contDiff 0).continuous
    (k₁.periodic 0) (k₂.contDiff 0).continuous (k₂.periodic 0)
  obtain ⟨c, ⟨hc0, hcη⟩, hreg⟩ := hΦS.isSpanning.exists_isRegularLevel (s := Set.Ioo 0 η)
    isOpen_Ioo ⟨η / 2, by constructor <;> linarith⟩
  have hcabs : |c| < η := by rwa [abs_of_pos hc0]
  -- the level shift
  obtain ⟨Λ, φ, k₁', k₂', kk, hΛdet, hΛ0, hΛtr, hφ, hφpos, hφper, hφsurj, hΛC, hcosφ, hkk, hi₁,
    hi₂, hi, hsum''⟩ := exists_isSumPosition_levelShift k₁ k₂ k hsum hη hη1 hs₁ hs₁' hs₂ hs₂' hcabs
  have hΛ : ContDiff ℝ ∞ Λ := contMDiff_iff_contDiff.1 Λ.contMDiff
  have hΛinj : Function.Injective
      (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) := Λ.injective
  -- the points of the unit circle at the level `c` are not on the image sphere
  have hpole : ∀ s, Real.cos s = 0 → unknotCurve s ∉ Λ '' (Φ '' S₀) := by
    rintro s hs ⟨q, hq, hqs⟩
    obtain ⟨t, rfl⟩ := hφsurj s
    have hct : Real.cos t = c := (hcosφ t).1 hs
    rw [← hΛC t] at hqs
    rw [hΛinj hqs] at hq
    have hkt : k 0 t = unknotCurve t := by
      rw [hsum.2.2.1 t (by rw [hct]; exact hc0.le), hs₂ t (by rw [hct]; exact hcη)]
    rw [← hkt] at hq
    have := hkS₀ t hq
    rw [hct] at this
    exact hc0.ne' this
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    have h2 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h2, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    have h2 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h2, Real.sin_add_pi, Real.sin_pi_div_two]
  have hp1 : levelPoint 0 1 = unknotCurve (Real.pi / 2) := by
    rw [unknotCurve, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [levelPoint]
  have hp2 : levelPoint 0 (-1) = unknotCurve (3 * Real.pi / 2) := by
    rw [unknotCurve, hcos3, hsin3]
    simp [levelPoint]
  -- the second splitting near the plane `x = 0`
  obtain ⟨⟨c₁, hc₁, hxC, -⟩, ⟨c₂, hc₂, hyC, -⟩, hk'y, hk'x⟩ := hsum'
  -- the framed chart
  set τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => Λ (Φ (τ₀ p)) with hτ
  have hτC : ∀ t, τ (unknotCurve t) = Λ (Φ (unknotCurve t)) := fun t => by
    rw [hτ]
    simp only
    rw [hτ₀C]
  have hchart : IsFramedChart (Λ '' (Φ '' S₀)) (k.mapDiffeo Λ 0) τ := by
    refine ⟨hΛ.comp (hΦ.comp hτ₀), hΛinj.comp (hΦinj.comp hτ₀inj), fun p => ?_,
      fun p => ?_, ⟨min (-c₁) c₂, lt_min (by linarith) hc₂, fun t ht => ?_⟩, fun t ht => ?_⟩
    · have h1 : DifferentiableAt ℝ (Φ ∘ τ₀) p :=
        (hΦ.differentiable (by simp) _).comp p (hτ₀.differentiable (by simp) p)
      have h2 : (fderiv ℝ (Λ ∘ (Φ ∘ τ₀)) p).det =
          (fderiv ℝ Λ ((Φ ∘ τ₀) p)).det * (fderiv ℝ (Φ ∘ τ₀) p).det :=
        CoordinateUpdate.det_fderiv_comp (hΛ.differentiable (by simp) _) h1
      have h3 : (fderiv ℝ (Φ ∘ τ₀) p).det = (fderiv ℝ Φ (τ₀ p)).det * (fderiv ℝ τ₀ p).det :=
        CoordinateUpdate.det_fderiv_comp (hΦ.differentiable (by simp) _)
          (hτ₀.differentiable (by simp) p)
      change 0 < (fderiv ℝ (Λ ∘ (Φ ∘ τ₀)) p).det
      rw [h2, h3]
      exact mul_pos (hΛdet _) (mul_pos (hΦdet _) (hτ₀det p))
    · rw [hτ]
      simp only
      rw [hΛinj.mem_set_image, hΦinj.mem_set_image, hS₀, Metric.mem_sphere, hτ₀eq]
    · have htl := lt_of_lt_of_le ht (min_le_left _ _)
      have htr := lt_of_lt_of_le ht (min_le_right _ _)
      have hk't : k' 0 t = unknotCurve t := by
        rcases le_total 0 (Real.cos t) with h | h
        · rw [hk'y t h]
          exact hyC t (lt_of_le_of_lt (le_abs_self _) htr)
        · rw [hk'x t h]
          exact hxC t (by linarith [neg_abs_le (Real.cos t)])
      change Λ (k 0 t) = τ (unknotCurve t)
      rw [hτC, ← hk't, hΦk']
    · change Λ (k 0 t) ∈ Λ '' (Φ '' S₀) at ht
      rw [hΛinj.mem_set_image] at ht
      exact hkS₀ t ht
  refine ⟨k₁', k₂', kk, Λ '' (Φ '' S₀), φ (Real.pi / 2), φ (3 * Real.pi / 2), hi₁.trans hk₁,
    hi₂.trans hk₂, hi.trans hk, hsum'', hΦS.image_diffeomorph Λ,
    hreg.image_of_transverse Λ hΛ0 hΛtr, ?_, ?_, φ, k.mapDiffeo Λ, (x.mapDiffeo Φ).mapDiffeo Λ,
    (y.mapDiffeo Φ).mapDiffeo Λ, τ, ⟨hφ, hφpos, hφper, rfl, rfl⟩, fun t => (hkk t).symm, hchart,
    fun t => ?_, fun t => ?_, ?_, ?_⟩
  · rw [hp1]
    exact hpole _ Real.cos_pi_div_two
  · rw [hp2]
    exact hpole _ hcos3
  · change Λ (Φ (x 0 t)) = _
    split_ifs with h
    · change Λ (Φ (x 0 t)) = Λ (k 0 t)
      rw [← hk'x t h, hΦk']
    · rw [hτC, hxC t (by linarith [not_le.1 h])]
      rfl
  · change Λ (Φ (y 0 t)) = _
    split_ifs with h
    · rw [hτC, hyC t (by linarith)]
      rfl
    · change Λ (Φ (y 0 t)) = Λ (k 0 t)
      rw [← hk'y t (not_le.1 h).le, hΦk']
  · exact ((Link.isotopic_mapDiffeo_of_det_pos _ Λ hΛdet).trans
      (Link.isotopic_mapDiffeo_of_det_pos x Φ hΦdet)).trans hx
  · exact ((Link.isotopic_mapDiffeo_of_det_pos _ Λ hΛdet).trans
      (Link.isotopic_mapDiffeo_of_det_pos y Φ hΦdet)).trans hy

/-- **The refinement property from the refinement lemma for spheres.**  Suppose that, for all
knots `k₁`, `k₂`, `k` in sum position with `k` isotopic to `K` and every smooth sphere `S`
transverse to the plane `x = 0` that misses the points `(0, ±1, 0)` and cuts `k` into an arc of
type `X` and an arc of type `Y`, the splittings `(k₁, k₂)` and `(X, Y)` have a common
refinement.  Then any two splittings of `K` have a common refinement. -/
theorem hasSplittingRefinement_of_forall_splitsAlong
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : ∀ (k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (S : Set (EuclideanSpace ℝ (Fin 3))) (a b : ℝ)
      (X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1), k.IsotopicB K →
      IsSumPosition (k₁ 0) (k₂ 0) (k 0) → IsSmoothSphere S → IsRegularLevel ∅ S 0 →
      levelPoint 0 1 ∉ S → levelPoint 0 (-1) ∉ S → SplitsAlong S k a b X Y →
      HasCommonRefinement k₁ k₂ X Y) : HasSplittingRefinement K := by
  intro A B X Y hAB hXY
  obtain ⟨k₁, k₂, k, S, a, b, hk₁, hk₂, hk, hsum, hS, hreg, hp₁, hp₂, hsplit⟩ :=
    exists_isSumPosition_splitsAlong hAB hXY
  exact (h k₁ k₂ k S a b X Y hk hsum hS hreg hp₁ hp₂ hsplit).congr hk₁ hk₂ (.refl _) (.refl _)

/-- **The refinement property of all knots from the refinement lemma for spheres.**  Suppose
that, for all knots `k₁`, `k₂`, `k` in sum position and every smooth sphere `S` transverse to the
plane `x = 0` that misses the points `(0, ±1, 0)` and cuts `k` into an arc of type `X` and an arc
of type `Y`, the splittings `(k₁, k₂)` and `(X, Y)` have a common refinement provided that the
knots of smaller genus than `k` have the refinement property.  Then every knot has the
refinement property. -/
theorem hasSplittingRefinement_of_forall_genus_lt
    (h : ∀ (k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (S : Set (EuclideanSpace ℝ (Fin 3))) (a b : ℝ)
      (X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      IsSumPosition (k₁ 0) (k₂ 0) (k 0) → IsSmoothSphere S → IsRegularLevel ∅ S 0 →
      levelPoint 0 1 ∉ S → levelPoint 0 (-1) ∉ S → SplitsAlong S k a b X Y →
      (∀ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, genus M < genus k →
        HasSplittingRefinement M) → HasCommonRefinement k₁ k₂ X Y)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : HasSplittingRefinement K := by
  induction hn : genus K using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    refine hasSplittingRefinement_of_forall_splitsAlong
      fun k₁ k₂ k S a b X Y hk hsum hS hreg hp₁ hp₂ hsplit =>
        h k₁ k₂ k S a b X Y hsum hS hreg hp₁ hp₂ hsplit fun M hM => ih (genus M) ?_ M rfl
    rw [← hn, ← genus_eq_of_isotopic hk]
    exact hM

end Knot
