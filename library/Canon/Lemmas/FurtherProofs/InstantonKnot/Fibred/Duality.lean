/-
The duality of instanton homology.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Adjoint
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights

/-!
# Duality

The instanton homologies of a closed three-manifold with its two orientations are dual to each
other.  So the top summands for a surface have the same dimension.

## Main definitions

* `FurtherProofs.InstantonKnot.DualityLaw`

## Main results

* `FurtherProofs.InstantonKnot.DualityLaw.finrank_topEigenspace_eq`
-/

noncomputable section

open Set Function Module
open InstantonFloer.Admissible
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- **Duality.**  A diffeomorphism that reverses the orientation gives a perfect pairing of the
instanton homologies.  The operators of a point are adjoint for it, and those of surfaces up to the
sign. -/
def DualityLaw : Prop :=
  ∀ {A B : Marked} (f : A.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.Y), A.orientation.Reverses B.orientation f →
    BoundsModTwo (symmDiff (f '' A.curve) B.curve) →
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a)
      {b : FloerData B.orientation B.curve} (d' : OrientationData b),
    ∃ P : d.homology →ₗ[ℂ] d'.homology →ₗ[ℂ] ℂ, P.Nondegenerate ∧
      (∀ θ, IsCircleMap θ → ∀ x y, P (d.muOfMap (θ ∘ f) x) y = -P x (d'.muOfMap θ y)) ∧
      ∀ x y, P (d.muPoint x) y = P x (d'.muPoint y)

/-- Each closed curve is homologous to itself. -/
theorem boundsModTwo_symmDiff_self {Y : Type*} [TopologicalSpace Y] (w : Set Y) :
    BoundsModTwo (symmDiff w w) := by
  rw [symmDiff_self]
  exact ⟨fun _ _ => 1, fun z _ => ⟨univ, Filter.univ_mem, by simp⟩, fun z hz => hz.elim⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {w : Set N} {E : N → ℂ} {g : ℕ}

/-- **The top summands for the two orientations** have the same dimension. -/
theorem DualityLaw.finrank_topEigenspace_eq (D : DualityLaw) (L : Laws) (h : IsOddSurface w E g)
    (h' : IsOddSurface w (fun y => conj (E y)) g) {a : FloerData o w} (d : OrientationData a)
    {a' : FloerData (-o) w} (d' : OrientationData a') :
    finrank ℂ ↥(topEigenspace (d.muOfMap E) d.muPoint g) =
      finrank ℂ ↥(topEigenspace (d'.muOfMap fun y => conj (E y)) d'.muPoint g) := by
  have hE : IsCircleMap E := h.toIsCircleMap
  have hE' : IsCircleMap fun y => conj (E y) := h'.toIsCircleMap
  obtain ⟨P, hP, h1, h2⟩ : ∃ P : d.homology →ₗ[ℂ] d'.homology →ₗ[ℂ] ℂ, P.Nondegenerate ∧
      (∀ x y, P (d.muOfMap E x) y = -P x (d'.muOfMap E y)) ∧
      ∀ x y, P (d.muPoint x) y = P x (d'.muPoint y) := by
    obtain ⟨P, hP, h1, h2⟩ := D (A := h.marked o) (B := h'.marked (-o)) (.refl _ N ∞)
      (fun x => (Manifold.Orientation.neg_neg o).symm ▸ o.preservesAt_id x)
      ((congrArg (fun v => BoundsModTwo (symmDiff v w)) (image_id w)).mpr
        (boundsModTwo_symmDiff_self w)) d d'
    exact ⟨P, hP, h1 E hE, h2⟩
  have h3 : d'.muOfMap (fun y => conj (E y)) = -d'.muOfMap E := by
    have h4 := L.isAdditive_mu (A := h'.marked (-o)) d'
    refine eq_neg_of_add_eq_zero_left ((h4.mul hE' hE).symm.trans ?_)
    refine (congrArg d'.muOfMap (funext fun y => ?_)).trans
        (h4.exp (f := fun _ => 0) contMDiff_const)
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hE.norm_eq_one]
    simp
  have : FiniteDimensional ℂ d.homology := Marked.finiteDimensional_homology (A := h.marked o) d
  have : FiniteDimensional ℂ d'.homology :=
    Marked.finiteDimensional_homology (A := h'.marked (-o)) d'
  exact finrank_inf_maxGenEigenspace_eq hP (fun x y => (h1 x y).trans ((map_neg (P x) _).symm.trans
    (congrArg (P x) (LinearMap.congr_fun h3 y).symm))) h2
    (L.commute_muPoint (A := h.marked o) d hE) (L.commute_muPoint (A := h'.marked (-o)) d' hE') _ _

end FurtherProofs.InstantonKnot

end
