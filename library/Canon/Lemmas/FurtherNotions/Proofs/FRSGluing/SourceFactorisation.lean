/-
Factorisation of correlators with the gluing maps of the source.
-/
import Canon.DefectTQFT.FRS.Factorisation.Proofs
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.CutTwice

/-!
# Factorisation of correlators with the gluing maps of the source

The gluing map of a cut world sheet comes from its double, cut twice, with balls in the spheres.  It
is the value of a gluing cobordism, so the theorem on factorisation holds with the gluing maps.

## Main results

* `FurtherNotions.FRSGluing.factorisation_gluingMap`: factorisation with the gluing maps.
-/

open CategoryTheory MonoidalCategory DGGPR TensorCat
open DefectTQFT DefectTQFT.FRS
open FurtherTheory.FRSGluing

noncomputable section

namespace FurtherNotions.FRSGluing

open MonObj ComonObj in
/-- **Bulk and boundary factorisation with the source's gluing maps.**  The glued correlators in the
sums over dual bases are the images of the correlators of the cut world sheets under the gluing maps
that come from the double, cut twice, with balls in the spheres. -/
theorem factorisation_gluingMap {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModularTensorCategory ℂ θ) {D : ℂ}
    (hD : D ^ 2 = premodularDim ℂ θ) {A : C} [FrobeniusObj A]
    (hA : IsSpecialSymmetricFrobenius ℂ θ A) (hmΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (hεη : η[A] ≫ ε[A] = ribbonDim θ A) (I : Type) [Fintype I] (U : I → C) (bar : I → I)
    (e : ∀ i, U i ≅ (U (bar i))ᘁ) (hU : ∀ i, Simple (U i))
    (hI : ∀ S : C, Simple S → ∃! i, Nonempty (S ≅ U i)) (Z : RTTheory ℂ θ D) :
    (∃ P : ∀ i j, bulkFields ℂ A (U i) (U j) →ₗ[ℂ]
          bulkFields ℂ A (U (bar i)) (U (bar j)) →ₗ[ℂ] ℂ,
      (∀ i j, IsBulkPairing Z (e i) (e j) (P i j) ∧ (P i j).IsPerfPair) ∧
      ∀ (X : WorldSheet ℂ A) f r, IsCircleCollar X f r → ∀ Xd : Double X,
      ∃ G : ∀ i j, bulkFields ℂ A (U i) (U j) →ₗ[ℂ]
          bulkFields ℂ A (U (bar i)) (U (bar j)) →ₗ[ℂ] Z.obj Xd.surface,
        (∀ i j φ φ' w, w = G i j φ φ' ↔
          ∃ (Y : CircleCut X f r (U i) (U j) (U (bar i)) (U (bar j)) φ φ') (Yd : Double Y.sheet)
            (g : Z.obj Yd.surface ⟶ Z.obj Xd.surface) (y : Z.obj Yd.surface),
            IsCircleGluingMap Z Y (e i) (e j) Xd Yd g ∧ IsCorrelator Z Yd y ∧ g y = w) ∧
        ∀ (n : I → I → ℕ) (b : ∀ i j, Module.Basis (Fin (n i j)) ℂ (bulkFields ℂ A (U i) (U j)))
          (b' : ∀ i j, Module.Basis (Fin (n i j)) ℂ (bulkFields ℂ A (U (bar i)) (U (bar j)))),
          (∀ i j α β, P i j (b i j α) (b' i j β) = (Pi.single α 1 : _ → ℂ) β) →
          IsCorrelator Z Xd (∑ i, ∑ j,
            (ribbonScalarDim ℂ θ (U i) * ribbonScalarDim ℂ θ (U j)) •
              ∑ α, G i j (b i j α) (b' i j α))) ∧
    ∀ M N : Mod C A, ∃ P : ∀ k, boundaryFields ℂ M N (U k) →ₗ[ℂ]
          boundaryFields ℂ N M (U (bar k)) →ₗ[ℂ] ℂ,
      (∀ k, IsBoundaryPairing Z (e k) (P k) ∧ (P k).IsPerfPair) ∧
      ∀ (X : WorldSheet ℂ A) f r, IsIntervalCollar X f r M N → ∀ Xd : Double X,
      ∃ G : ∀ k, boundaryFields ℂ M N (U k) →ₗ[ℂ]
          boundaryFields ℂ N M (U (bar k)) →ₗ[ℂ] Z.obj Xd.surface,
        (∀ k ψ ψ' w, w = G k ψ ψ' ↔
          ∃ (Y : IntervalCut X f r M N (U k) (U (bar k)) ψ ψ') (Yd : Double Y.sheet)
            (g : Z.obj Yd.surface ⟶ Z.obj Xd.surface) (y : Z.obj Yd.surface),
            IsIntervalGluingMap Z Y (e k) Xd Yd g ∧ IsCorrelator Z Yd y ∧ g y = w) ∧
        ∀ (n : I → ℕ) (b : ∀ k, Module.Basis (Fin (n k)) ℂ (boundaryFields ℂ M N (U k)))
          (b' : ∀ k, Module.Basis (Fin (n k)) ℂ (boundaryFields ℂ N M (U (bar k)))),
          (∀ k α β, P k (b k α) (b' k β) = (Pi.single α 1 : _ → ℂ) β) →
          IsCorrelator Z Xd
            (∑ k, ribbonScalarDim ℂ θ (U k) • ∑ α, G k (b k α) (b' k α)) := by
  obtain ⟨-, -, ⟨P, hP, hbulk⟩, hbdry⟩ := ((factorisation_correlator_proved hθ hD hA hmΔ hεη).2 I U
    bar e hU hI).2 Z
  have hm : IsModular ℂ θ := by
    classical
    obtain ⟨h, hfin, hS⟩ := hθ
    exact ⟨h, Finite.of_fintype _, Matrix.nondegenerate_iff_det_ne_zero.2
      ((Matrix.isUnit_iff_isUnit_det _).1 hS).ne_zero⟩
  refine ⟨⟨P, hP, fun X f r hf Xd => ?_⟩, fun M N => ?_⟩
  · obtain ⟨G, hG, h⟩ := hbulk X f r hf Xd
    refine ⟨G, fun i j φ φ' w => (hG i j φ φ' w).trans ?_, h⟩
    simp only [SurfaceGluing.isCircleGluingMap_iff Z hm hD]
    exact ⟨fun ⟨Y, Yd, Pc, glue, N, y, hH, hN, hy, hw⟩ =>
      ⟨Y, Yd, _, y, ⟨Pc, glue, N, hH, hN, rfl⟩, hy, hw⟩,
      fun ⟨Y, Yd, _, y, ⟨Pc, glue, N, hH, hN, h⟩, hy, hw⟩ =>
        ⟨Y, Yd, Pc, glue, N, y, hH, hN, hy, h ▸ hw⟩⟩
  · obtain ⟨P, hP, h⟩ := hbdry M N
    refine ⟨P, hP, fun X f r hf Xd => ?_⟩
    obtain ⟨G, hG, h⟩ := h X f r hf Xd
    refine ⟨G, fun k ψ ψ' w => (hG k ψ ψ' w).trans ?_, h⟩
    simp only [SurfaceGluing.isIntervalGluingMap_iff Z hm hD]
    exact ⟨fun ⟨Y, Yd, Pc, glue, W, y, hH, hW, hy, hw⟩ =>
      ⟨Y, Yd, _, y, ⟨Pc, glue, W, hH, hW, rfl⟩, hy, hw⟩,
      fun ⟨Y, Yd, _, y, ⟨Pc, glue, W, hH, hW, h⟩, hy, hw⟩ =>
        ⟨Y, Yd, Pc, glue, W, y, hH, hW, hy, h ▸ hw⟩⟩

end FurtherNotions.FRSGluing

end
