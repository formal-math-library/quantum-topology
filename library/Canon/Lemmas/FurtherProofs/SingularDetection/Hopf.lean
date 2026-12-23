/-
The homology of the Hopf link with its arc.
-/
import Canon.Lemmas.InstantonFloer.TangentFieldExists
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Homology
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TangentPath
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalGroups
import Canon.Lemmas.FurtherProofs.SingularDetection.HopfSlice
import Canon.Lemmas.FurtherProofs.SingularForms.Part

/-!
# Links with arcs and their slices

A slice which presents a link with an arc, with non-degenerate critical connections, has data of
instanton homology with these generators.  The Hopf link with its arc has one generator.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Presents.isLocallyDouble`: the local groups.
* `FurtherProofs.Orbifold.SliceDatum.exists_floerSlice_of_presents`: **links with arcs**.
* `FurtherProofs.Orbifold.exists_presents_greatDisk`: **the Hopf link**.
-/

open scoped Manifold
open Set SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The local groups of an orbifold which presents a link with an arc. -/
theorem QuaternionBundle.Presents.isLocallyDouble {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T} {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : F.Presents Γ) :
    IsLocallyDouble (𝓡 3) X := by
  obtain ⟨ζ, j, -, -, -, -, hs, -, hj, -⟩ := h
  refine hasOrder_two_iff.1 fun y => ?_
  obtain ⟨e, he⟩ := hj (proj y)
  have h1 := he.symm.hasOrderAt (hasOrder_two_iff.2 IsInvolutive.isLocallyDouble _)
  rw [j.left_inv (hs ▸ mem_univ _)] at h1
  exact h1.of_proj_eq (proj_lift _)

/-- **Links with arcs.**  Data of instanton homology exist over a slice which presents a link with
an arc and has non-degenerate critical connections. -/
theorem SliceDatum.exists_floerSlice_of_presents {N : SliceDatum (𝓡 3)} {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : N.bundle.Presents Γ)
    (hN : N.term.IsSmoothTerm) (hr : N.term.IsRegular) :
    ∃ (M : FloerSlice) (S : SliceTerm N.bundle), M.datum = { N with term := S } ∧
      (∀ A, S.IsCritical A ↔ N.term.IsCritical A) ∧
        Nat.card M.Generator = Nat.card N.CriticalClass := by
  have hd := h.isLocallyDouble
  obtain ⟨ζ, j, G, A, R, hζ, hs, ht, hj, -, h⟩ := h
  have : ConnectedSpace N.Slice := by
    have h1 : Function.Surjective j.symm := fun x =>
      ⟨j x, j.left_inv (hs ▸ mem_univ x)⟩
    exact h1.connectedSpace (continuousOn_univ.1 (ht ▸ j.continuousOn_symm))
  obtain ⟨U, o, e, -, hU⟩ := h.exists_isPart fun y hy => by
    obtain ⟨e, he⟩ := hj (proj y)
    rw [← lift_mem_regular_iff, ← he.mem_regular_iff he.lift_mem_source, he.apply_lift]
    exact mem_regular_coneSphere hζ (by rwa [proj_lift])
  obtain ⟨J⟩ := nonempty_tangentField Γ.link
  obtain ⟨f, hf, -⟩ := SliceDatum.exists_unitForm_readField hζ hj h J
  exact SliceDatum.exists_floerSlice_isCritical hd hU hN hr hf (f _).norm_eq_one

/-- The Hopf link with its arc has the homology of a point. -/
theorem exists_presents_greatDisk : ∃ N : FloerSlice, N.bundle.Presents greatDisk.arcLink ∧
    Nonempty (N.homology ≃+ ℤ) := by
  obtain ⟨N, h, hN, hr, -, h1⟩ := exists_hopfSlice
  obtain ⟨M, S, hM, -, h2⟩ := N.exists_floerSlice_of_presents h hN hr
  exact ⟨M, (congrArg (fun K : SliceDatum (𝓡 3) => K.bundle.Presents greatDisk.arcLink) hM).mpr h,
    M.nonempty_homology_equiv_int (h2.trans h1)⟩

end FurtherProofs.Orbifold
