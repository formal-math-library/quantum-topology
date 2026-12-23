import Canon.Lemmas.Links2.Proofs.Kontsevich.LinkIntegral
import Canon.Other.Proofs.FiniteType.Kontsevich.Final

/-!
# The final Kontsevich integral of knots

`Canon.Knot.IsFinalKontsevichIntegral` and `Canon.Knot.IsRenormalizedKontsevichIntegral` are
relations between a knot of period one and a series of unframed chord diagrams on the circle.  A
knot that is not a Morse knot is related to no series, a Morse knot to exactly one: the official
`Kontsevich.finalIntegral` and `Kontsevich.normalizedIntegral` of the same knot with period `2π`.
Every knot of period one is an official knot read in period one, by
`SharedLemmasB.toPeriodOneKnot_surjective`.

## Main results

* `Published2.Links.Kontsevich.circleSeriesEquiv`: the series on the circle.
* `Published2.Links.Kontsevich.isFinalKontsevichIntegral_iff`
* `Published2.Links.Kontsevich.isRenormalizedKontsevichIntegral_toPeriodOneKnot_iff`
-/

noncomputable section

open scoped Manifold
open Canon.FiniteType (Skeleton ChordSpace UnframedCircleSeries)
open ChordDiagram (Completed)

namespace Published2.Links.Kontsevich

/-- The completed algebra of unframed chord diagrams on the circle of the proofs is the official
one, for every commutative ring. -/
def circleSeriesEquiv {R : Type*} [CommRing R] : UnframedCircleSeries R ≃+* Completed R 1 where
  toFun := Completed.ofCircleSeries
  invFun z := UnframedCircleSeries.mk (ChordDiagram.unframedSeriesEquiv.symm z)
  left_inv z := UnframedCircleSeries.ext fun m ↦ by
    rw [UnframedCircleSeries.component_mk]
    exact congrFun (ChordDiagram.unframedSeriesEquiv.symm_apply_apply
      fun m ↦ UnframedCircleSeries.component R m z) m
  right_inv z := by
    rw [Completed.ofCircleSeries_mk, ← ChordDiagram.unframedSeriesEquiv_apply]
    exact ChordDiagram.unframedSeriesEquiv.apply_symm_apply z
  map_mul' := Completed.ofCircleSeries_mul
  map_add' x y :=
    (congrArg ChordDiagram.unframedSeriesEquiv (funext fun m ↦ map_add _ x y)).trans
      (map_add ChordDiagram.unframedSeriesEquiv _ _)

variable (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {I : UnframedCircleSeries ℂ}

/-- The series related to an official knot, read in period one, by
`Canon.Knot.IsKontsevichIntegral` is the official Kontsevich integral if the knot is a Morse knot,
and there is none otherwise. -/
theorem isKontsevichIntegral_toPeriodOneKnot_iff {Z : ∀ m, ChordSpace ℂ Skeleton.circle m} :
    K.toPeriodOneKnot.IsKontsevichIntegral Z ↔
      K.IsMorse ∧ circleSeriesEquiv (UnframedCircleSeries.mk Z) = _root_.Kontsevich.integral K := by
  have hc : (fun _ : Fin 1 ↦ K.toPeriodOneKnot.curve) = K.toPeriodOne.curve :=
    funext fun i ↦ by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl
  have h : K.toPeriodOneKnot.IsKontsevichIntegral Z ↔ K.toPeriodOne.IsKontsevichIntegral Z := by
    rw [Canon.Knot.IsKontsevichIntegral, hc]
    rfl
  rw [h, isKontsevichIntegral_toPeriodOne_iff]
  exact and_congr_right' (Eq.congr_left (Completed.ofCircleSeries_mk Z).symm)

/-- The height has as many critical points on an official knot as on the same knot in period one. -/
theorem numCriticalPoints_toPeriodOneKnot :
    K.toPeriodOneKnot.numCriticalPoints = _root_.Kontsevich.numCritical K 0 :=
  K.numCriticalPoints_toPeriodOne 0

/-- The series whose product with the `m`-th power of the integral of the hump is the integral of a
knot is the official quotient. -/
theorem exists_mul_hump_pow_iff (m : ℕ) :
    (∃ Z H : ∀ m, ChordSpace ℂ Skeleton.circle m, K.toPeriodOneKnot.IsKontsevichIntegral Z ∧
        Canon.Kontsevich.hump.IsKontsevichIntegral H ∧
          I * UnframedCircleSeries.mk H ^ m = UnframedCircleSeries.mk Z) ↔
      K.IsMorse ∧ circleSeriesEquiv I = Ring.inverse (_root_.Kontsevich.integral
        _root_.Kontsevich.hump) ^ m * _root_.Kontsevich.integral K := by
  have hu := _root_.Kontsevich.isUnit_integral _root_.Kontsevich.hump
  have hH : ∀ {H}, Canon.Kontsevich.hump.IsKontsevichIntegral H → circleSeriesEquiv
      (UnframedCircleSeries.mk H) = _root_.Kontsevich.integral _root_.Kontsevich.hump := fun h ↦
    (Completed.ofCircleSeries_mk _).trans (_root_.Kontsevich.ofUnframedTerms_eq_integral_hump h)
  constructor
  · rintro ⟨Z, H, hZ, h, e⟩
    obtain ⟨hK, hZ⟩ := (isKontsevichIntegral_toPeriodOneKnot_iff K).1 hZ
    refine ⟨hK, ?_⟩
    rw [← hZ, ← e, map_mul, map_pow, hH h, mul_left_comm, ← mul_pow, Ring.inverse_mul_cancel _ hu,
      one_pow, mul_one]
  · rintro ⟨hK, e⟩
    obtain ⟨H, -, h, -⟩ := Canon.SpatialFramedLink.exists_nu
    obtain ⟨Z, hZ⟩ : ∃ Z, circleSeriesEquiv (UnframedCircleSeries.mk Z) =
        _root_.Kontsevich.integral K :=
      ⟨ChordDiagram.unframedSeriesEquiv.symm (_root_.Kontsevich.integral K),
        circleSeriesEquiv.apply_symm_apply _⟩
    refine ⟨Z, H, (isKontsevichIntegral_toPeriodOneKnot_iff K).2 ⟨hK, hZ⟩, h,
      circleSeriesEquiv.injective ?_⟩
    rw [map_mul, map_pow, hH h, hZ, e, mul_right_comm, ← mul_pow, Ring.inverse_mul_cancel _ hu,
      one_pow, one_mul]

/-- The series related to an official knot, read in period one, by
`Canon.Knot.IsFinalKontsevichIntegral` is the official final Kontsevich integral if the knot is a
Morse knot, and there is none otherwise. -/
theorem isFinalKontsevichIntegral_iff :
    K.toPeriodOneKnot.IsFinalKontsevichIntegral I ↔
      K.IsMorse ∧ circleSeriesEquiv I = _root_.Kontsevich.finalIntegral K := by
  refine (exists_mul_hump_pow_iff K _).trans (and_congr_right fun hK ↦ Eq.congr_right ?_)
  rw [_root_.Kontsevich.finalIntegral_of_isMorse hK, numCriticalPoints_toPeriodOneKnot]
  rfl

/-- The series related to an official knot, read in period one, by
`Canon.Knot.IsRenormalizedKontsevichIntegral` is the official normalised Kontsevich integral if the
knot is a Morse knot, and there is none otherwise. -/
theorem isRenormalizedKontsevichIntegral_toPeriodOneKnot_iff :
    K.toPeriodOneKnot.IsRenormalizedKontsevichIntegral I ↔
      K.IsMorse ∧ circleSeriesEquiv I = _root_.Kontsevich.normalizedIntegral K := by
  refine (exists_mul_hump_pow_iff K _).trans (and_congr_right fun hK ↦ Eq.congr_right ?_)
  rw [_root_.Kontsevich.normalizedIntegral_of_isMorse hK, numCriticalPoints_toPeriodOneKnot]
  rfl

end Published2.Links.Kontsevich
