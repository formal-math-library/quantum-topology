/-
Framed links made of core circles of the thickened annulus, and translates of the annulus.
-/
import Canon.Homfly.AnnulusStack
import Canon.Lemmas.Homfly.Satellite.CoreLink
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Examples made of core circles

## Main definitions

* `Homfly.twoCores c`: the core circle of the thickened annulus and its translate by the vector
  `c`, both with the vertical framing.
* `Homfly.leaningCore`: the core circle with a framing whose length and whose lean along the
  circle change from point to point.

## Main results

* `Homfly.isEmbeddingFamily_translate`: translates of the thickened annulus that do not meet are
  a family of disjoint embeddings.
-/

noncomputable section

namespace Homfly

open Set
open scoped Manifold ContDiff
open Braid.ClosedBraid (cyl)

/-- The core circle and its translate by a vector `c` that moves it off itself, both run
counterclockwise with the vertical framing. -/
def twoCores (c : EuclideanSpace ℝ (Fin 3))
    (hc : ∀ s t, cyl (3 / 2, 0) s ≠ c + cyl (3 / 2, 0) t) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2 where
  toFun i t := (![0, c] : Fin 2 → EuclideanSpace ℝ (Fin 3)) i + cyl (3 / 2, 0) t
  contMDiff' i := by
    have h := (coreLink 1 1 0).contMDiff' 0
    rw [contMDiff_iff_contDiff] at h ⊢
    exact contDiff_const.add (by simpa [coreLink] using h)
  periodic' i t := by
    have h := (coreLink 1 1 0).periodic' 0 t
    simpa [coreLink] using h
  mfderiv_ne_zero' i t h := by
    rw [mfderiv_eq_fderiv] at h
    have h' := congrArg (fun l : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => l 1) h
    have hd := (hasDerivAt_core 1 t).const_add ((![0, c] : Fin 2 → EuclideanSpace ℝ (Fin 3)) i)
    simp only [one_mul, one_smul] at hd
    rw [hd.hasFDerivAt.fderiv] at h'
    exact coreVelocity_ne_zero t (by rwa [← one_smul ℝ (coreVelocity t)])
  injective' i j s t h := by
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, cyl_core_inj (by simpa using h)⟩
    · exact absurd (by simpa using h) (hc s t)
    · exact absurd (by simpa using h.symm) (hc t s)
    · exact ⟨rfl, cyl_core_inj (by simpa using h)⟩
  framing _ _ := vertical
  contDiff_framing' _ := contDiff_const
  periodic_framing' _ _ := rfl
  not_tangent' i t a h := by
    have hd := (hasDerivAt_core 1 t).const_add ((![0, c] : Fin 2 → EuclideanSpace ℝ (Fin 3)) i)
    simp only [one_mul, one_smul] at hd
    rw [hd.deriv] at h
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
    simp [coreVelocity, vertical] at this

/-- The core circle lifted by the vertical vector lies above the core circle. -/
theorem cyl_core_ne_vertical_add (s t : ℝ) : cyl (3 / 2, 0) s ≠ vertical + cyl (3 / 2, 0) t :=
  fun h => by simpa [cyl, vertical] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h

/-- The vector of length `5` along the first axis. -/
def sideways : EuclideanSpace ℝ (Fin 3) :=
  !₂[5, 0, 0]

/-- The core circle moved sideways lies beside the core circle. -/
theorem cyl_core_ne_sideways_add (s t : ℝ) : cyl (3 / 2, 0) s ≠ sideways + cyl (3 / 2, 0) t :=
  fun h => by
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
    simp [cyl, sideways] at this
    linarith [Real.cos_le_one s, Real.neg_one_le_cos t]

/-- The core circle with the framing `(2 + cos t)` times the vertical vector plus `sin t` times
the velocity: its length and its lean along the circle change from point to point. -/
def leaningCore : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 where
  toLink := (coreLink 1 1 0).toLink
  framing _ t := (2 + Real.cos t) • vertical + Real.sin t • coreVelocity t
  contDiff_framing' _ := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp [coreVelocity, vertical] <;> fun_prop
  periodic_framing' _ t := by
    ext k
    fin_cases k <;> simp [coreVelocity, vertical]
  not_tangent' i t c h := by
    rw [show (coreLink 1 1 0).toFun i = fun t => cyl (3 / 2, 0) (1 * t) from
      funext fun t => by rw [coreLink_toFun]; simp, (hasDerivAt_core 1 t).deriv] at h
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
    simp [coreVelocity, vertical] at this
    linarith [Real.neg_one_le_cos t]

/-- Translates of the thickened annulus that do not meet are a family of disjoint embeddings. -/
theorem isEmbeddingFamily_translate {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i j, ∀ p ∈ thickening Annulus.region, ∀ q ∈ thickening Annulus.region,
      v i + p = v j + q → i = j) :
    IsEmbeddingFamily (fun _ => Annulus.region) univ fun i p => v i + p where
  contDiffOn _ := (contDiff_const.add contDiff_id).contDiffOn
  preservesAt i p _ := by
    obtain ⟨A, hA, ho⟩ :=
      Manifold.Orientation.preservesAt_id (Manifold.Orientation.euclidean 3) p
    refine ⟨A, fun w => (hA w).trans ?_, ho⟩
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    exact congrArg (fun l : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => l w)
      (fderiv_const_add (f := id) (v i)).symm
  eq_imp i j p hp q hq h := by
    obtain rfl := hv i j p hp q hq h
    exact ⟨rfl, add_left_cancel h⟩
  mapsTo _ _ _ := by simp [thickening]

/-- The thickened annulus and its translate by the vector `sideways` do not meet. -/
theorem sideways_add_ne {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ thickening Annulus.region)
    (hq : q ∈ thickening Annulus.region) : sideways + p ≠ q := fun h => by
  have hb : ∀ x ∈ thickening Annulus.region, |x 0| < 2 := fun x hx => by
    have h2 : shadow x ∈ Metric.ball (0 : ℂ) 2 := by
      have := interior_mono (sdiff_subset : Annulus.region ⊆ Metric.closedBall 0 2) hx
      rwa [interior_closedBall _ (by norm_num)] at this
    exact (Complex.abs_re_le_norm (shadow x)).trans_lt (by simpa using h2)
  have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
  simp [sideways] at h0
  linarith [(abs_lt.1 (hb p hp)).1, (abs_lt.1 (hb q hq)).2]

end Homfly
