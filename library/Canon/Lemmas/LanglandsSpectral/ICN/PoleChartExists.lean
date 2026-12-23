import Canon.Lemmas.LanglandsSpectral.ICN.AdaptedPoleChart
import Canon.Lemmas.LanglandsSpectral.ICN.CoordinateDual
import Canon.Lemmas.LanglandsSpectral.ICN.ScaledCechSurjective
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.Cover

/-!
# Charts with poles of high order

A smooth projective curve has two coordinate charts, and on them fields dual to the coordinates.
Multiplying the field of the first chart by a high power `tʲ` of its coordinate gives charts with
poles along `tʲ`; for `j` large the Čech map of a given family of torsors scaled by their ratio is
surjective.

## Main results

* `LanglandsSpectral.exists_isAdapted_poleChart`: the charts.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TensorProduct
open DeRhamCrystal (IsCoordinateChart)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open ClassicalLanglands.BunG (TwoChartTorsor)
open HopfAlgebra (AffineTorsor)

universe u

namespace LanglandsSpectral

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] in
/-- **Adapted charts with poles along which connections on a family exist to first order.**  On
coordinate charts the coordinate fields, the first multiplied by a high power of `t`, form adapted
charts with poles on which the scaled Čech map of the family is surjective. -/
theorem exists_isAdapted_poleChart (C : TwoChartCover X.hom) (h₀ : IsCoordinateChart C.ι₀)
    (h₁ : IsCoordinateChart C.ι₁) (T : TwoChartTorsor H C.toTwoChartCurve R) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) :
    ∃ (F : C.toTwoChartCurve.CoordinateFields) (h : C.toTwoChartCurve.A₀)
      (dvd : ∀ a, h ∣ F.D₀ a),
      PoleChart.IsAdapted ⟨C.toTwoChartCurve, F, h, dvd, C.ι₀, C.ι₁, C.isPullback_ι.w⟩ ∧
      Function.Surjective (T.scaledCech c F.g) := by
  obtain ⟨hι₀, φ₀, hφ₀⟩ := h₀
  obtain ⟨hι₁, φ₁, hφ₁⟩ := h₁
  obtain ⟨F₀, hF₀⟩ := exists_dualFields C.toTwoChartCurve φ₀ φ₁ hφ₀ hφ₁
  obtain ⟨j, hj⟩ := exists_forall_surjective_scaledCech T F₀.g hc
  let C' := C.toTwoChartCurve
  let u : C'.Aˣ := Units.mkOfMulEqOne _ _ C'.mul_eq_one
  let F : C'.CoordinateFields :=
    { D₀ := C'.t ^ j • F₀.D₀
      D₁ := F₀.D₁
      D := F₀.D
      g := F₀.g * (u ^ j)⁻¹
      map₀ := fun a => by
        have e : C'.i₀ C'.t ^ j = ((u ^ j : C'.Aˣ) : C'.A) := by simp [u]
        rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_pow, F₀.map₀, e, Units.val_mul,
          mul_assoc, Units.inv_mul_cancel_left]
      map₁ := F₀.map₁ }
  have dvd : ∀ a, C'.t ^ j ∣ F.D₀ a := fun a => ⟨F₀.D₀ a, rfl⟩
  refine ⟨F, C'.t ^ j, dvd, ⟨hι₀, hι₁, C.range_ι_union, C.isPullback_ι,
    ⟨φ₀, hφ₀, ?_⟩, ⟨φ₁, hφ₁, hF₀.2⟩, ?_⟩, hj j le_rfl F.g ?_⟩
  · exact (congrArg (C'.t ^ j * ·) hF₀.1).trans (mul_one _)
  · simpa using (IsUnit.of_mul_eq_one _ C'.mul_eq_one).pow j
  · have e : C'.i₀ C'.t ^ j = ((u ^ j : C'.Aˣ) : C'.A) := by simp [u]
    rw [e]
    exact (Units.val_mul _ _).symm.trans (congrArg Units.val (inv_mul_cancel_right _ _))

end LanglandsSpectral

end
