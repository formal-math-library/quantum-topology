/-
The instanton homology of a knot on one closure does not depend on the data.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Summands
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Data
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official

/-!
# The choices in the instanton homology of a knot

On a connected closure whose manifold has an oriented frame, other metrics, perturbations and
orientations of the generators give the same instanton homology of the knot, summand by summand and
with the same Euler characteristics.

## Main results

* `FurtherNotions.ClosureFrame.exists_homology_equiv`: an isomorphism that respects all structure.
* `FurtherNotions.ClosureFrame.nonempty_knotHomology_equiv`: the homology of the knot, its summands and
  their Euler characteristics are the same.
-/

open Set Module
open scoped Manifold ContDiff
open InstantonFloer.Admissible FurtherProofs.InstantonKnot FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherNotions.ClosureFrame

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1} {oZ : Manifold.Orientation (𝓡 3) Z}

/-- The homology is the sum of its even and its odd part. -/
private theorem isCompl_parityPart (D : KnotData K oZ) :
    IsCompl (D.orientations.parityPart 0) (D.orientations.parityPart 1) := by
  obtain ⟨ε, hε⟩ := exists_isCanonicalParity D.orientations
  rw [parityPart_eq_degreePart hε]
  exact OrientationData.isCompl_parityPart D.meetsOddly.1 (isParity_of_isCanonicalParity hε)

variable (D : KnotData K oZ) [ConnectedSpace D.geometry.Y]
  (hD : Nonempty (InstantonFloer.Closed.OrientedFrame D.geometry.orientation))
  {b : FloerData D.geometry.orientation D.curve} (d : OrientationData b)
include hD

/-- **Other data on one closure** give an isomorphic homology; the isomorphism respects the homology
of the knot, its summands, and the even and the odd part. -/
theorem exists_homology_equiv :
    let D' : KnotData K oZ := ⟨D.geometry, D.curve, D.isOddCurve, D.disjoint_inclM, b, d, _, rfl⟩
    ∃ L : D.orientations.homology ≃ₗ[ℂ] D'.orientations.homology,
      (∀ x, L x ∈ D'.knotHomology ↔ x ∈ D.knotHomology) ∧
      (∀ i x, L x ∈ D'.khi i ↔ x ∈ D.khi i) ∧
      ∀ p x, L x ∈ D'.orientations.parityPart p ↔ x ∈ D.orientations.parityPart p := by
  intro D'
  obtain ⟨L, h1, h2, h3⟩ : ∃ L : D.orientations.homology ≃ₗ[ℂ] D'.orientations.homology, _ :=
    Marked.exists_equiv_homology (A := .ofClosure D.geometry.closure D.meetsOddly
      ⟨D.geometry.closure.contMDiff_dual, D.geometry.closure.norm_dual⟩) hD D.orientations d
  have hR (R : FibreSurface (𝓡 3) D.geometry.Y) (x) :
      L (D.orientations.mu R x) = D'.orientations.mu R (L x) :=
    h1 R.map ⟨R.2.2.1, R.2.2.2.1⟩ x
  have h4 (x) : L x ∈ D'.knotHomology ↔ x ∈ D.knotHomology := by
    rw [D.knotHomology_eq, D'.knotHomology_eq, OrientationData.suturedHomology_eq _ D.meetsOddly,
      OrientationData.suturedHomology_eq _ D'.meetsOddly]
    exact apply_mem_topEigenspace_iff L (hR _) h2 _ x
  refine ⟨L, h4, fun i x => and_congr (h4 x) (apply_mem_maxGenEigenspace_iff L (hR _) _ x),
    fun p x => ⟨fun h => ?_, h3 p x⟩⟩
  have key {q : ZMod 2} (hd : IsCompl (D.orientations.parityPart p) (D.orientations.parityPart q))
      (hd' : Disjoint (D'.orientations.parityPart p) (D'.orientations.parityPart q)) :
      x ∈ D.orientations.parityPart p := by
    obtain ⟨u, hu, v, hv, rfl⟩ :=
      Submodule.mem_sup.1 (hd.sup_eq_top.ge (Submodule.mem_top (x := x)))
    have h5 : L v = 0 := Submodule.disjoint_def.1 hd' _
      ((Submodule.add_mem_iff_right _ (h3 p u hu)).1 (map_add L u v ▸ h)) (h3 q v hv)
    exact add_mem hu (L.map_eq_zero_iff.1 h5 ▸ zero_mem _)
  rcases (by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1) p with rfl | rfl
  · exact key (isCompl_parityPart D) (isCompl_parityPart D').disjoint
  · exact key (isCompl_parityPart D).symm (isCompl_parityPart D').symm.disjoint

omit hD b d in
/-- **The data do not matter**: on one connected closure with one curve, whose manifold has an
oriented frame, all data give the same instanton homology of the knot, the same summands and the
same Euler characteristics. -/
theorem nonempty_knotHomology_equiv {D D' : KnotData K oZ} [ConnectedSpace D.geometry.Y]
    (hG : D'.geometry = D.geometry) (hw : hG ▸ D'.curve = D.curve)
    (hD : Nonempty (InstantonFloer.Closed.OrientedFrame D.geometry.orientation)) :
    Nonempty (D.knotHomology ≃ₗ[ℂ] D'.knotHomology) ∧
      ∀ i, Nonempty (D.khi i ≃ₗ[ℂ] D'.khi i) ∧
        D.orientations.euler (D.khi i) = D'.orientations.euler (D'.khi i) := by
  obtain ⟨G, w, _, _, a, d, _, rfl⟩ := D'
  obtain rfl : G = D.geometry := hG
  obtain rfl : w = D.curve := hw
  refine (exists_homology_equiv D hD d).elim fun L h =>
    ⟨⟨restrictEquiv L h.1⟩, fun i => ⟨⟨restrictEquiv L (h.2.1 i)⟩, ?_⟩⟩
  have h4 (p : ZMod 2) := (restrictEquiv (S := _ ⊓ _) (S' := _ ⊓ _) L fun x =>
    and_congr (h.2.1 i x) (h.2.2 p x)).finrank_eq
  exact congrArg₂ (fun m n : ℕ => (m : ℤ) - n) (h4 0) (h4 1)

end FurtherNotions.ClosureFrame

end
