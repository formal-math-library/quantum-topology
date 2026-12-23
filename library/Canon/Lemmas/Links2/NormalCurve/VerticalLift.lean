/-
Vertical bands over the curves of a multicurve.
-/
import Canon.Export.Skein.FibreFramedLink
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Published2.NormalCurve.Basic

/-!
# Vertical bands over a multicurve

* `Published2.NormalCurve.IsCurveSystem.isBandFamily_verticalBand`: the vertical bands over the
  curves of a multicurve are a family of disjoint embedded annuli, and so a framed link.
* `Published2.NormalCurve.isFibreFramedOver_verticalBand`: vertical bands over curves without
  stationary points carry the vertical framing. -/

open scoped Manifold ContDiff

namespace Published2.NormalCurve

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The vertical bands over the curves of a multicurve are disjoint embedded annuli. -/
theorem IsCurveSystem.isBandFamily_verticalBand {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem I γ) :
    Skein.IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => Skein.verticalBand (γ i) (fun _ => (0 : ℝ)) 1 :=
  Skein.isBandFamily_verticalBand_const (m := fun _ => (0 : ℝ)) (r := fun _ => (1 : ℝ))
    (fun _ => one_pos) hγ.contMDiff hγ.periodic
    (fun i t h => hγ.velocity_ne_zero i t (by rw [h]; rfl))
    (fun i t t' h => (hγ.eq_of_apply_eq i i t t' h).2)
    (fun i j hij ⟨t, t', h⟩ => absurd (hγ.eq_of_apply_eq i j t t' h).1 hij) hγ.isInteriorPoint

/-- A framed link that is swept out by vertical bands, over curves whose velocity vanishes nowhere,
has the vertical framing. -/
theorem isFibreFramedOver_verticalBand {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t (1 : ℝ) ≠ 0) {h : Fin n → ℝ → ℝ} {r : ℝ}
    {L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hb : Skein.IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => Skein.verticalBand (γ i) (h i) r)
    (hL : (L : Set (S × ℝ)) = Skein.bandSet fun i => Skein.verticalBand (γ i) (h i) r) :
    Export.IsFibreFramedOver I Prod.fst L fun i => Skein.verticalBand (γ i) (h i) r := by
  have key : ∀ D : ℝ →L[ℝ] E', D 1 ≠ 0 → Function.Injective D := fun D hD =>
    (injective_iff_map_eq_zero D).2 fun x hx => (smul_eq_zero.1
      (by rw [← map_smul, smul_eq_mul, mul_one, hx] : x • D 1 = 0)).resolve_right hD
  exact ⟨contMDiff_fst, hb, hL, fun i t => key _ (hγ i t), fun i t => mfderiv_const (c := γ i t)⟩

end Published2.NormalCurve
