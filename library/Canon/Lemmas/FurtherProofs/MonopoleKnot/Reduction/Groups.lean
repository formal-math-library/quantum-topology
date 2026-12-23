/-
Monopole Floer groups are the homology of any data of their spin-c structure.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LineValue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Transport
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Homology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Homology

/-!
# Monopole Floer groups and other data

The homology of the complex of a slice depends only on the spin-c structure.  So it is the monopole
Floer group for all data, also on a diffeomorphic manifold.

## Main results

* `FurtherProofs.MonopoleKnot.Values.nonempty_addEquiv`: the group is the homology.
* `FurtherProofs.MonopoleKnot.Values.subsingleton_of_isOver`: it vanishes if the homology does.
-/

open scoped Manifold ContDiff Polynomial
open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable (V : Values) {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y} {θ : Y → ℂ} {k : ℤ}
  (hk : k ≠ 0) (hθ : HasChernValue o s θ k) {A : ModuleCat.{0} ℤ[X]} (hA : IsCheckHomology o s A)
  {K : FramedSlice} {N : K.FloerData} {f : K.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  (hf : N.toSliceDatum.IsOver o s f)

include V hk hθ hA hf

/-- **The group is the homology of all data**, if `U` acts on the homology. -/
theorem Values.nonempty_addEquiv (hU : CutLaw) :
    Nonempty (A ≃+ Homology (boundary fun _ : Fin 1 => N)) := by
  obtain ⟨e, he, N', m, ho, ⟨hu, rfl⟩, hm, ⟨g⟩⟩ := exists_floerData hk hθ hA
  obtain ⟨e₁⟩ := V.nonempty_homology_equiv (N'.toSliceDatum.isOver_refl ho hu) hf
  obtain ⟨e₂⟩ := N'.nonempty_homology_equiv
  obtain ⟨ε, hε⟩ := hU N' hm
  have h (x) : matrixEndomorphism N'.count (matrixEndomorphism m x) =
      ε • matrixEndomorphism m (matrixEndomorphism N'.count x) := LinearMap.congr_fun hε x
  obtain ⟨e₃⟩ := nonempty_matrixModuleHomology_addEquiv (k := N'.count) (v := m)
    (fun x hx => by rw [h, hx, map_zero, smul_zero]) fun x => ⟨ε • matrixEndomorphism m x, by
      rw [Units.smul_def, map_smul, h, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]⟩
  exact ⟨g.symm.toAddEquiv.trans (e₃.trans (e₂.symm.toAddEquiv.trans e₁.toAddEquiv))⟩

/-- The group vanishes if some data have no homology. -/
theorem Values.subsingleton_of_isOver (h : Subsingleton (Homology (boundary fun _ : Fin 1 => N))) :
    Subsingleton A := by
  obtain ⟨e, he, N', m, ho, ⟨hu, rfl⟩, -, ⟨g⟩⟩ := exists_floerData hk hθ hA
  obtain ⟨e₁⟩ := V.nonempty_homology_equiv (N'.toSliceDatum.isOver_refl ho hu) hf
  have := e₁.toEquiv.subsingleton
  have := subsingleton_matrixModuleHomology (v := m)
    N'.nonempty_homology_equiv.some.symm.toEquiv.subsingleton
  exact g.symm.toEquiv.subsingleton

end FurtherProofs.MonopoleKnot
