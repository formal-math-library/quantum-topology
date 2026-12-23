/-
The bridge number does not depend on the orientation of the knot, on the direction of the height
or on the choice between a knot and its mirror image; the number of maxima of a single Morse knot
is not an invariant.
-/
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.Knot.Height

/-!
# Invariance of the bridge number

* `Knot.heightMaxima_rotX_unknot`: the height on the vertical circle has the single maximum
  `(0, 0, 1)`.
* `Knot.heightMaxima_reverse`, `Knot.bridgeNumber_reverse`: a knot and its reverse have the same
  maxima and the same bridge number.
* `Knot.bridgeNumber_mapEquiv_rotX`: rotating a knot about the first coordinate axis does not
  change its bridge number, so the bridge number does not depend on the choice of the third
  coordinate as the height among the directions orthogonal to the first axis.
* `Knot.encard_heightMinima_eq`: on a Morse knot the height has as many minima as maxima.
* `Knot.encard_critical_eq_two_mul_encard_heightMaxima`: and twice as many critical points.
* `Knot.bridgeNumber_mirror`: a knot and its mirror image have the same bridge number.
* `Knot.bridgeNumber_eq_sInf_direction`: the bridge number is the least number of maxima in any
  fixed direction `v`, not only in the vertical one.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The height on the vertical circle `(cos t, 0, sin t)` has exactly one maximum, the top point
`(0, 0, 1)`. -/
theorem heightMaxima_rotX_unknot :
    heightMaxima (unknot.mapEquiv (rotX (Real.pi / 2))) = {!₂[0, 0, 1]} :=
  setOf_isLocalMax_rotX_unknot

/-- A function of `-s` has a local maximum at `t` exactly when the function has one at `-t`. -/
theorem isLocalMax_comp_neg_iff (f : ℝ → ℝ) (t : ℝ) :
    IsLocalMax (fun s => f (-s)) t ↔ IsLocalMax f (-t) := by
  constructor
  · intro h
    have h1 : IsLocalMax (fun s => f (-s)) (- -t) := by rwa [neg_neg]
    have h2 := h1.comp_continuous (g := fun s : ℝ => -s) continuous_neg.continuousAt
    have e : ((fun s => f (-s)) ∘ fun s : ℝ => -s) = f := by
      funext s
      simp
    rwa [e] at h2
  · intro h
    exact h.comp_continuous (g := fun s : ℝ => -s) continuous_neg.continuousAt

/-- A knot and its reverse have the same maxima of the height. -/
theorem heightMaxima_reverse
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    heightMaxima K.reverse = heightMaxima K := by
  ext p
  constructor
  · rintro ⟨t, rfl, ht⟩
    exact ⟨-t, rfl, (isLocalMax_comp_neg_iff (K.height 0) t).1 ht⟩
  · rintro ⟨t, rfl, ht⟩
    refine ⟨-t, ?_, (isLocalMax_comp_neg_iff (K.height 0) (-t)).2 ?_⟩
    · rw [Link.reverse_apply, neg_neg]
    · rwa [neg_neg]

/-- A knot and its reverse have the same bridge number: the bridge number does not depend on the
orientation of the knot. -/
theorem bridgeNumber_reverse
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    bridgeNumber K.reverse = bridgeNumber K := by
  apply le_antisymm
  · obtain ⟨K', h, hM, hn⟩ := exists_isMorse_encard_eq_bridgeNumber K
    exact bridgeNumber_le_of_isMorse h.reverse ((Link.isMorse_reverse K').2 hM)
      (by rw [heightMaxima_reverse]; exact hn)
  · obtain ⟨K', h, hM, hn⟩ := exists_isMorse_encard_eq_bridgeNumber K.reverse
    have h' : K.IsotopicB K'.reverse := by
      have h2 := h.reverse
      rwa [Link.reverse_reverse] at h2
    exact bridgeNumber_le_of_isMorse h' ((Link.isMorse_reverse K').2 hM)
      (by rw [heightMaxima_reverse]; exact hn)

/-- Rotating a knot about the first coordinate axis does not change its bridge number. -/
theorem bridgeNumber_mapEquiv_rotX
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (θ : ℝ) :
    bridgeNumber (K.mapEquiv (rotX θ)) = bridgeNumber K :=
  (bridgeNumber_eq_of_isotopic (K.isotopic_mapEquiv_rotX θ)).symm

/-- On a Morse knot the height has as many minima as maxima. -/
theorem encard_heightMinima_eq
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    {p | ∃ t, K 0 t = p ∧ IsLocalMin (K.height 0) t}.encard = (heightMaxima K).encard :=
  K.encard_setOf_isLocalMin_coord_eq 0 2 (hK 0)

/-- On a Morse knot the height has twice as many critical parameters in a period as maxima. -/
theorem encard_critical_eq_two_mul_encard_heightMaxima
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ deriv (K.height 0) t = 0}.encard =
      2 * (heightMaxima K).encard :=
  K.encard_critical_coord_eq_two_mul 0 2 (hK 0)

/-- The maxima of the height on the mirror image of a knot are the mirror images of the minima of
the height on the knot. -/
theorem heightMaxima_mirror
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    heightMaxima K.mirror = mirrorMap '' {p | ∃ t, K 0 t = p ∧ IsLocalMin (K.height 0) t} := by
  have key : ∀ t, IsLocalMax (K.mirror.height 0) t ↔ IsLocalMin (K.height 0) t := by
    intro t
    rw [Link.height_mirror]
    constructor
    · intro h
      have h2 := h.neg
      simpa using h2
    · intro h
      exact h.neg
  ext p
  constructor
  · rintro ⟨t, rfl, ht⟩
    exact ⟨K 0 t, ⟨t, rfl, (key t).1 ht⟩, rfl⟩
  · rintro ⟨q, ⟨t, rfl, ht⟩, rfl⟩
    exact ⟨t, rfl, (key t).2 ht⟩

/-- A Morse knot and its mirror image have the same number of maxima of the height. -/
theorem encard_heightMaxima_mirror
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    (heightMaxima K.mirror).encard = (heightMaxima K).encard := by
  rw [heightMaxima_mirror, mirrorMap.injective.injOn.encard_image, encard_heightMinima_eq hK]

/-- The mirror image of the mirror image of a link is the link. -/
theorem Link.mirror_mirror_eq {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.mirror.mirror = L := by
  ext1 i t
  change mirrorMap (mirrorMap (L i t)) = L i t
  rw [mirrorMap_apply, mirrorMap_apply]
  ext j
  fin_cases j <;> simp

/-- A knot and its mirror image have the same bridge number. -/
theorem bridgeNumber_mirror
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    bridgeNumber K.mirror = bridgeNumber K := by
  have key : ∀ K₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      bridgeNumber K₀.mirror ≤ bridgeNumber K₀ := by
    intro K₀
    obtain ⟨K', h, hM, hn⟩ := exists_isMorse_encard_eq_bridgeNumber K₀
    have h' : K₀.mirror.IsotopicB K'.mirror := h.map _ _ _ _
    exact bridgeNumber_le_of_isMorse h' ((Link.isMorse_mirror K').2 hM)
      (by rw [encard_heightMaxima_mirror hM]; exact hn)
  refine le_antisymm (key K) ?_
  have h2 := key K.mirror
  rwa [Link.mirror_mirror_eq] at h2

/-- The bridge number does not depend on the direction of the height: for every unit vector `v`
of `ℝ³` it is the least number of local maxima of the function `⟪v, ·⟫` on a knot of the isotopy
class on which this function has only non-degenerate critical points. -/
theorem bridgeNumber_eq_sInf_direction
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) :
    bridgeNumber K =
      sInf {n : ℕ | ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧
        (∀ t, deriv (fun s => inner ℝ v (K' 0 s)) t = 0 →
          deriv (deriv fun s => inner ℝ v (K' 0 s)) t ≠ 0) ∧
        {p | ∃ t, K' 0 t = p ∧ IsLocalMax (fun s => inner ℝ v (K' 0 s)) t}.encard = n} := by
  unfold bridgeNumber
  congr 1
  ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, exists_isotopic_direction_iff K v hv n]
  constructor
  · rintro ⟨K', h1, h2, h3⟩
    exact ⟨K', h1, h2 0, h3⟩
  · rintro ⟨K', h1, h2, h3⟩
    refine ⟨K', h1, fun i t => ?_, h3⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact h2 t

end Knot
