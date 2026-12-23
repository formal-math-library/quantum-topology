/-
Drawings moved by similarities of the plane and translations of space.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FloerLinks.Moved.Moves
import Canon.Lemmas.Knot.Cobordism.GenericExamples
import Canon.Lemmas.Knot.Translate

/-!
# Drawings moved along

A drawing of a link, moved by an affine map of the plane and with the link translated in space,
is a drawing, once the affine map is the end of an isotopy; similarities are.

## Main results

* `FloerLinks.MorseFlat.exists_planeIsotopy_similarity`: similarities are ends of isotopies.
* `FloerLinks.MorseFlat.draws_moved`: the moved drawing.
-/

open Set GlFoam FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A similarity is the end of an isotopy. -/
theorem exists_planeIsotopy_similarity {k : ℝ} (hk : 0 < k) (a : ℝ × ℝ) :
    ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = a + k • p := by
  refine ⟨⟨fun z => (Homeomorph.smulOfNeZero (Real.exp (z * Real.log k))
    (Real.exp_pos _).ne').trans (Homeomorph.addLeft (z • a)), ?_, fun p => ?_⟩, fun p => ?_⟩
  · show Continuous fun x : ℝ × (ℝ × ℝ) => x.1 • a + Real.exp (x.1 * Real.log k) • x.2
    fun_prop
  · show (0 : ℝ) • a + Real.exp (0 * Real.log k) • p = p
    simp
  · show (1 : ℝ) • a + Real.exp (1 * Real.log k) • p = a + k • p
    rw [one_smul, one_mul, Real.exp_log hk]

/-- The projection of a sum. -/
theorem planeProj_add (x v : R3) : planeProj (x + v) = planeProj x + planeProj v := rfl

/-- **A moved drawing is a drawing** of the translated link, placed by a chart that is the old one
between the two moves. -/
theorem draws_moved {D : DrawnDiagram} {n : ℕ} {L : Knot.Link 𝓘(ℝ, R3) R3 n}
    {h g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h) (A : OrientedAffine) (v : R3)
    (hA : ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = A.map.symm p)
    (hg : ∀ p, g (A.map p) = h p + planeProj v) : Draws (A.diagram D) (L.translate v) g := by
  obtain ⟨⟨φ, hφ⟩, hP, comp, u, hu, hjoin, hall, hover⟩ := hD
  obtain ⟨ψ, hψ⟩ := hA
  have hmap : ∀ e s, AffineMap.lineMap ((A.diagram D).tail e) ((A.diagram D).head e) s =
      A.map (AffineMap.lineMap (D.tail e) (D.head e) s) := fun e s =>
    (A.map.toAffineMap.apply_lineMap _ _ _).symm
  refine ⟨⟨⟨fun z => ((ψ.toFun z).trans (φ.toFun z)).trans
      (Homeomorph.addRight (z • planeProj v)), ?_, fun p => ?_⟩, fun p => ?_⟩,
    Diagram.exists_isProjectionOf_translate hP v, comp, u,
    fun e => ⟨(hu e).1, (hu e).2.1, fun s hs => ?_⟩, fun e e' he => ?_, fun i θ => ?_,
    fun c s hs s' hs' he => ?_⟩
  · show Continuous fun x : ℝ × (ℝ × ℝ) => φ.1 x.1 (ψ.1 x.1 x.2) + x.1 • planeProj v
    exact (φ.2.1.comp (continuous_fst.prodMk ψ.2.1)).add (by fun_prop)
  · show φ.1 0 (ψ.1 0 p) + (0 : ℝ) • planeProj v = p
    rw [ψ.2.2, φ.2.2, zero_smul, add_zero]
  · show φ.toFun 1 (ψ.toFun 1 p) + (1 : ℝ) • planeProj v = g p
    rw [hψ, hφ, one_smul, ← hg, AffineEquiv.apply_symm_apply]
  · rw [Knot.Link.translate_apply, planeProj_add, (hu e).2.2 s hs, hmap, hg]
  · simp only [Knot.Link.translate_apply, hjoin e e' (A.map.injective he)]
  · obtain ⟨e, s, hs, he⟩ := hall i θ
    exact ⟨e, s, hs, by simp [he]⟩
  · rw [hmap, hmap] at he
    have := hover c s hs s' hs' (A.map.injective he)
    simpa using this

end FloerLinks.MorseFlat

end
