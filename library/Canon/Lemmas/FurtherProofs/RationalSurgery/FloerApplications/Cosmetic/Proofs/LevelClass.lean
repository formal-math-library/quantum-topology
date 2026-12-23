/-
The map of a winding frame as a class on the surface of a diagram in a manifold.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SurgeryLabels

/-!
# The class of the frame's map on the surface in the manifold

The surface of a diagram is embedded onto the common boundary of the two handlebodies, so the map
of a winding frame is a class of maps of that boundary to the circle.  Its degree along a closed
curve is read on a lift: it is zero on the lower circles, the twisting on the curve of a surgery,
zero on the shifted cores and one on the core of the meridian.

## Main results

* `FarFloer.Cosmetic.exists_levelClass`: the class and its degrees.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Metric FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery KnotFloer KnotFloer.SurgeryFormula
  FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

variable {N : Type*} [TopologicalSpace N] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {t : ℕ} (F : WindingFrame S (t + 1))

/-- **The class of the map.**  On the image `A` of an embedding `j` of the surface there is a class
with the degrees of the frame's map: along a loop `l` which is the image of `c` the increase of a
lift along `c`, zero along the lower circles and one along the core of the meridian. -/
theorem exists_levelClass {j : S → N} (hj : Topology.IsEmbedding j) {A : Set N}
    (hA : range j = A) :
    ∃ f : Bruschlinsky.H1 A,
      (∀ (l : C(Circle, A)) (c : Circle → S), (∀ z, (l z : N) = j (c z)) →
        ∀ (H : ℝ → ℝ) (d : ℤ), IsCircleLift F.map c H →
          (∀ θ, H (θ + 2 * π) = H θ + d * (2 * π)) → Bruschlinsky.degree l f = d) ∧
      (∀ (l : C(Circle, A)) (i : Fin (t + 1)), (∀ z, (l z : N) = j (F.lower i z)) →
        Bruschlinsky.degree l f = 0) ∧
      (∀ l : C(Circle, A), (∀ z, (l z : N) = j (F.core F.μ z)) →
        Bruschlinsky.degree l f = 1) := by
  subst hA
  let e := hj.toHomeomorph
  let u : C(range j, Circle) := F.map.comp ⟨e.symm, e.symm.continuous⟩
  have hu : ∀ (x : range j) (y : S), (x : N) = j y → u x = F.map y := fun x y h => by
    show F.map (e.symm x) = F.map y
    congr 1
    rw [e.symm_apply_eq]
    exact Subtype.ext h
  refine ⟨Bruschlinsky.cls u, fun l c hl H d hH hd => ?_, fun l i hl => ?_, fun l hl => ?_⟩
  · rw [Bruschlinsky.degree_cls]
    exact Circle.degree_eq_of_lift (F := H) hH.1
      (fun θ => by rw [hH.2, ContinuousMap.comp_apply, hu _ _ (hl _)]) (t := 0) (hd 0)
  · rw [Bruschlinsky.degree_cls]
    exact Circle.degree_eq_of_lift (F := fun _ => 0) continuous_const
      (fun θ => by rw [Circle.exp_zero, ContinuousMap.comp_apply, hu _ _ (hl _), F.map_lower])
      (t := 0) (by simp)
  · rw [Bruschlinsky.degree_cls]
    obtain ⟨H, hH⟩ := Circle.exists_lift (u.comp l)
    have hH' : IsCircleLift F.map (F.core F.μ) H := ⟨H.continuous, fun θ => by
      rw [hH, ContinuousMap.comp_apply, hu _ _ (hl _)]⟩
    exact Circle.degree_eq_of_lift (F := H) H.continuous hH (t := 0) (by
      rw [F.degree_core F.μ H hH' 0, if_pos rfl]
      push_cast
      ring)

/-- **The degrees on the curves of a surgery**: the twisting on the curve at the meridian and zero
on the shifted cores. -/
theorem degree_shiftedFamily {A : Set N} {f : Bruschlinsky.H1 A} {j : S → N}
    (hf : ∀ (l : C(Circle, A)) (c : Circle → S), (∀ z, (l z : N) = j (c z)) →
      ∀ (H : ℝ → ℝ) (d : ℤ), IsCircleLift F.map c H →
        (∀ θ, H (θ + 2 * π) = H θ + d * (2 * π)) → Bruschlinsky.degree l f = d)
    {a₀ δ₀ φ : ℝ} {q : ℕ} {n : ℤ} {ε b : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
    {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
    (hM : F.IsBandLifts Hb M) (hHw : IsFractionalLift F a₀ δ₀ q n ε b L γ (M F.μ) R Hw)
    (l : C(Circle, A)) (k : Fin (t + 1)) (hl : ∀ z, (l z : N) = j (shiftedFamily F φ γ k z)) :
    Bruschlinsky.degree l f = update (fun _ => (0 : ℤ)) F.μ n k :=
  have hs := IsFractionalLift.family_lifts (shiftHeight_spec φ).2.1
    (shiftHeight_spec φ).1.continuous hM hHw k
  hf l _ hl _ _ hs.1 hs.2

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
