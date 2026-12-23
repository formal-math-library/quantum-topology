/-
Slices whose bundle is that of a model connection of a link.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Independence
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelGround
import Canon.Lemmas.FurtherProofs.SingularForms.Transport

/-!
# Independence for modelled slices

The homology of a slice depends only on the link and the arc whose model connection its bundle has.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsModelled.map`: diffeomorphic links.
* `FurtherProofs.Orbifold.FloerSlice.nonempty_equiv_of_isModelled`: **independence**.
-/

open Manifold Metric Set SingularInstanton
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

variable {n k : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}

/-- A diffeomorphism may carry the link and the arc to other ones. -/
theorem QuaternionBundle.IsModelled.map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
    {F : QuaternionBundle T} (h : F.IsModelled Γ)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (hl : Φ '' Γ.link.carrier = Γ'.link.carrier)
    (ha : Φ '' (Γ.arc '' Icc 0 1) = Γ'.arc '' Icc 0 1) : F.IsModelled Γ' := by
  obtain ⟨ζ, T', F', j, U, hF', h⟩ := h
  exact ⟨ζ, T', F', j, U, hF'.map hΦ hl ha, h⟩

/-- **Independence**: the homology of a slice whose bundle is that of a model connection. -/
theorem FloerSlice.nonempty_equiv_of_isModelled {N K : FloerSlice} (h : N.bundle.IsModelled Γ)
    (h' : K.bundle.Presents Γ) : Nonempty (N.homology ≃+ K.homology) := by
  obtain ⟨ζ, T, F, j, U, hF, hs, ht, hj, hU, hFU⟩ := h
  have hj' {y} : y ∈ j.target := ht.ge trivial
  obtain ⟨φ, V, hφ, hφ', h1, h2, h3⟩ := hF.exists_isCovered h'
  obtain ⟨f, hf⟩ := exists_surjective (φ := j.trans φ) (U := fun x => (U x).trans (V (j x)))
    (eq_univ_of_forall fun x => ⟨hs.ge trivial, hφ.ge trivial⟩)
    (eq_univ_of_forall fun x => ⟨hφ'.ge trivial, hj'⟩) (hj.trans h1) (by simp [hU, h2])
    (hFU.trans h3)
  obtain ⟨φ, V, hφ, hφ', h1, h2, h3⟩ := h'.exists_isCovered hF
  obtain ⟨g, hg⟩ := exists_surjective (φ := φ.trans j.symm)
    (U := fun x => (V x).trans (U (j.symm (φ x))).symm)
    (eq_univ_of_forall fun x => ⟨hφ.ge trivial, hj'⟩)
    (eq_univ_of_forall fun x => ⟨hs.ge trivial, hφ'.ge trivial⟩) (h1.trans hj.symm)
    (fun x p q => (U (j.symm (φ x))).injective (by simp [hU, h2])) (h3.trans hFU.symm)
  exact nonempty_equiv_of_surjective hf hg

end FurtherProofs.Orbifold
