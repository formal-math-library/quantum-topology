/-
The instanton homology of closed three-manifolds with admissible bundles as an invariant.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Data

/-!
# The invariance of instanton homology

On each closed three-manifold with an admissible bundle the differential of the instanton complex
squares to zero, and the homology is the sum of its even and its odd part.  It is the same for all
data.  The manifold is given with an oriented frame of its tangent bundle, which exists by Stiefel's
theorem.

## Main definition

* `InstantonFloer.Admissible.FloerData.marked`: the manifold with its curve and a surface.

## Main results

* `InstantonFloer.Admissible.OrientationData.differential_comp_differential`: the square of the
  differential.
* `InstantonFloer.Admissible.OrientationData.isCompl_even_odd`: the even and the odd part.
* `InstantonFloer.Admissible.OrientationData.exists_equiv_homology`: **other data give the same
  homology**.
-/

open scoped Manifold ContDiff
open FurtherProofs.InstantonKnot

noncomputable section

namespace InstantonFloer.Admissible

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a b : FloerData o w}

/-- The manifold of the data with its curve and with a surface that makes the bundle admissible. -/
def FloerData.marked (a : FloerData o w) : Marked :=
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  let R := a.isAdmissible.choose
  { Y := M
    orientation := o
    surface := R.map
    contMDiff_surface := R.2.2.1
    norm_surface := R.2.2.2.1
    regular_surface := R.2.2.2.2
    grading := R.map
    contMDiff_grading := R.2.2.1
    norm_grading := R.2.2.2.1
    curve := w
    isTransverseCurve := a.isAdmissible.choose_spec.1
    odd_ncard := R.2.1 ▸ a.isAdmissible.choose_spec.2
    genus := 0 }

namespace OrientationData

variable (d : OrientationData a) (d' : OrientationData b)

/-- **The differential squares to zero.** -/
theorem differential_comp_differential (e : Closed.OrientedFrame o) :
    d.differential ∘ₗ d.differential = 0 :=
  Marked.differential_comp_differential (A := a.marked) ⟨e⟩ d

/-- **The homology is the sum of its even and its odd part.** -/
theorem isCompl_even_odd : IsCompl (d.parityPart 0) (d.parityPart 1) := by
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨ε, hε⟩ := exists_isCanonicalParity d
  rw [parityPart_eq_degreePart hε]
  exact isCompl_parityPart a.isAdmissible.choose_spec.1 (isParity_of_isCanonicalParity hε)

/-- **Other data give the same homology**, with the same even and odd part. -/
theorem exists_equiv_homology (e : Closed.OrientedFrame o) : ∃ L : d.homology ≃ₗ[ℂ] d'.homology,
    ∀ p x, L x ∈ d'.parityPart p ↔ x ∈ d.parityPart p := by
  obtain ⟨L, -, -, hL⟩ : ∃ L : d.homology ≃ₗ[ℂ] d'.homology, _ :=
    Marked.exists_equiv_homology (A := a.marked) ⟨e⟩ d d'
  refine ⟨L, fun p x => ⟨fun h => ?_, hL p x⟩⟩
  have key {q : ZMod 2} (hd : IsCompl (d.parityPart p) (d.parityPart q))
      (hd' : Disjoint (d'.parityPart p) (d'.parityPart q)) : x ∈ d.parityPart p := by
    obtain ⟨u, hu, v, hv, rfl⟩ :=
      Submodule.mem_sup.1 (hd.sup_eq_top.ge (Submodule.mem_top (x := x)))
    have h1 : L v = 0 := Submodule.disjoint_def.1 hd' _
      ((Submodule.add_mem_iff_right _ (hL p u hu)).1 (map_add L u v ▸ h)) (hL q v hv)
    exact add_mem hu (L.map_eq_zero_iff.1 h1 ▸ zero_mem _)
  rcases (by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1) p with rfl | rfl
  · exact key d.isCompl_even_odd d'.isCompl_even_odd.disjoint
  · exact key d.isCompl_even_odd.symm d'.isCompl_even_odd.symm.disjoint

end OrientationData

end InstantonFloer.Admissible
