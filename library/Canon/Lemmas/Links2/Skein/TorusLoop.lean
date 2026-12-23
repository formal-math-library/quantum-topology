import Canon.Lemmas.Links2.Skein.LaminationClass
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.MullerEnds
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.Skein.VerticalLoopLift
import Canon.Surface.Torus

/-!
# The loop `Circle × {1}` of the torus in the skein algebra of Muller

On the torus without marked points the loop `Circle × {1}` has a vertical band over it.  With a
weight, it is a collection of curves with one product, in which the class of the band enters.
-/

open Set Skein Skein.MullerSkein
open scoped Manifold ContDiff

namespace Published2.MarkedSurface.TorusLoop

/-- The vertical band over the loop `Circle × {1}` of the torus is one closed band. -/
theorem isBandFamily : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (fun _ : Fin 1 => verticalBand (Torus.slopeParam 1 0) (fun _ => 0) 1) :=
  isBandFamily_verticalBand_fin_one one_pos (Torus.contMDiff_slopeParam 1 0) contDiff_const
    (Torus.periodic_slopeParam 1 0) (fun _ => rfl)
    (fun t => Torus.mfderiv_slopeParam_ne_zero (Or.inl one_ne_zero) t)
    (fun _ _ e => Or.inl ((Torus.slopeParam_eq_iff isCoprime_one_left).1 e))
    (fun _ => BoundarylessManifold.isInteriorPoint)

/-- The loop `Circle × {1}` of the torus with the weight `n ≥ 1` has the product `F ⟨K⟩ n`, with
the exponent `0`, for the class `⟨K⟩` of the vertical band over it. -/
theorem isWeightedProduct (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    {R : Type*} [CommRing R] {q : Rˣ}
    (F : MullerSkein o (∅ : Set (Circle × Circle)) R q → ℕ → MullerSkein o ∅ R q) {n : ℕ}
    (hn : n ≠ 0) :
    IsWeightedProduct o ∅ R q F (Finsupp.single {p : Circle × Circle | p.2 = 1} n) 0
      (F (mk o ∅ R q (linkTangle ∅ Unit isBandFamily)) n) := by
  classical
  have himage : Torus.slopeParam 1 0 '' Icc 0 1 = {p : Circle × Circle | p.2 = 1} := by
    rw [image_Icc_eq_range_of_periodic (Torus.periodic_slopeParam 1 0),
      range_slopeParam_eq_torusCurve]
    ext p
    simp only [torusCurve, mem_range, zpow_one, zpow_zero, mem_ofPred_eq]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun hp => ⟨p.1, Prod.ext rfl hp.symm⟩⟩
  have hband : IsQuantumBracelet.IsBandOver
      (linkTangle (∅ : Set (Circle × Circle)) Unit isBandFamily) (Torus.slopeParam 1 0)
        (fun _ => 0) 1 :=
    ⟨one_pos,
      fun t ht t' ht' e => eq_or_ends_of_exists_int
        (fun _ _ e => (Torus.slopeParam_eq_iff isCoprime_one_left).1 e) ht ht' e,
      bandSet_verticalBand_eq_image one_pos (Torus.periodic_slopeParam 1 0) (fun _ => rfl),
      Or.inl (isTangleParam_of_isBandFamily isBandFamily _)⟩
  refine ⟨1, fun _ => {p : Circle × Circle | p.2 = 1}, fun _ => Torus.slopeParam 1 0,
    fun _ _ => 0, fun _ => 1, fun _ => linkTangle ∅ Unit isBandFamily, ?_,
    fun _ => ⟨himage, hband⟩, ?_, ?_⟩
  · rw [Finsupp.support_single _ hn, Finset.toList_singleton]
    simp
  · simp [IsQuantumBracelet.exponent, IsQuantumBracelet.selfExponent]
  · simp

/-- The skein algebra of the torus is not zero, over a nontrivial ring with `q + q⁻¹ = 1`. -/
theorem one_ne_zero_skein (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    {R : Type*} [CommRing R] [Nontrivial R] {q : Rˣ} (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) :
    (1 : MullerSkein o (∅ : Set (Circle × Circle)) R q) ≠ 0 := fun h =>
  mk_ne_zero_of_hasSimpleEnds o ∅ hq (StatedTangle.hasSimpleEnds_of_forall_eq_empty fun _ => rfl)
    (by rw [← one_def]; exact h)

end Published2.MarkedSurface.TorusLoop
