/-
Isomorphic Hilbert representations of the affine Temperley–Lieb category are unitarily equivalent.
-/
import Canon.Lemmas.Analysis.InnerProductSpace.UnitaryPart
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.StarFunctor

/-!
# Isomorphic Hilbert representations are unitarily equivalent

Hilbert representations of the affine Temperley–Lieb category are the functors to Hilbert spaces
that take reflection to adjoints.  If two of them are isomorphic as functors, so by bounded
operators, then the unitary parts of these operators also intertwine.

## Main results

* `FurtherNotions.AffineHilbertRep.unitarilyEquivalent_iff_exists_equiv`: bounded invertible operators
  that intertwine suffice.
* `FurtherNotions.AffineHilbertRep.unitarilyEquivalent_iff_nonempty_iso`: unitary equivalence is
  isomorphism of functors.
-/

universe u v

open AnnularTL CategoryTheory ContinuousLinearMap

namespace FurtherNotions.AffineHilbertRep

variable {δ : ℝ}

/-- The reflected diagram acts as the adjoint. -/
theorem adjoint_map (V : AffineHilbertRep.{u} δ) {x y : ShadedObj} (D : ShadedDiagram x y) :
    adjoint (V.map D) = V.map ⟨D.1.adjoint, D.2.adjoint⟩ :=
  ((eq_adjoint_iff _ _).2 fun v w => by
    rw [← inner_conj_symm, ← V.inner_map, inner_conj_symm]).symm

/-- Two Hilbert representations of the affine category are unitarily equivalent exactly if bounded
invertible operators between their spaces intertwine the operators of all diagrams. -/
theorem unitarilyEquivalent_iff_exists_equiv {V : AffineHilbertRep.{u} δ}
    {W : AffineHilbertRep.{v} δ} :
    V.UnitarilyEquivalent W ↔ ∃ T : ∀ x, V.space x ≃L[ℂ] W.space x,
      ∀ (x y : ShadedObj) (D : ShadedDiagram x y) a, T y (V.map D a) = W.map D (T x a) := by
  refine ⟨fun ⟨U, h⟩ => ⟨fun x => (U x).toContinuousLinearEquiv, h⟩, fun ⟨T, h⟩ => ?_⟩
  obtain ⟨U, hU⟩ := ContinuousLinearEquiv.exists_unitary_intertwining T
  refine ⟨U, fun x y D => hU x y _ _ (h x y D) fun a => ?_⟩
  rw [adjoint_map, adjoint_map, h]

/-- **Unitary equivalence is isomorphism.** Two Hilbert representations of the affine category are
unitarily equivalent exactly if they are isomorphic as functors from it to the category of Hilbert
spaces and bounded operators. -/
theorem unitarilyEquivalent_iff_nonempty_iso {V W : AffineHilbertRep.{u} δ} :
    V.UnitarilyEquivalent W ↔ Nonempty (V.toFunctor ≅ W.toFunctor) := by
  rw [unitarilyEquivalent_iff_exists_equiv]
  constructor
  · rintro ⟨T, h⟩
    have hT : ∀ (x y : ShadedObj) (f : ShadedDiagram x y →₀ ℂ) a,
        T y (V.operator x y f a) = W.operator x y f (T x a) := by
      intro x y f a
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [map_add, _root_.add_apply, hf, hg]
      | single D c => simp only [operator_single, _root_.smul_apply, map_smul, h]
    exact ⟨NatIso.ofComponents (fun x =>
      { hom := (T x.circle : V.space x.circle →L[ℂ] W.space x.circle)
        inv := ((T x.circle).symm : W.space x.circle →L[ℂ] V.space x.circle)
        hom_inv_id := (T x.circle).coe_symm_comp_coe
        inv_hom_id := (T x.circle).coe_comp_coe_symm })
      fun {x y} f => ContinuousLinearMap.ext (hT x.circle y.circle f)⟩
  · rintro ⟨e⟩
    have hV : ∀ (V : AffineHilbertRep.{u} δ) {x y : ShadedObj} (D : ShadedDiagram x y),
        V.toFunctor.map (AffineCategory.diagram δ D) = V.map D := fun V x y D =>
      (V.operator_single D 1).trans (one_smul ℂ _)
    refine ⟨fun x => .equivOfInverse (e.hom.app ⟨x⟩) (e.inv.app ⟨x⟩)
      (fun a => DFunLike.congr_fun (e.hom_inv_id_app ⟨x⟩) a)
      fun a => DFunLike.congr_fun (e.inv_hom_id_app ⟨x⟩) a, fun x y D a => ?_⟩
    have h := e.hom.naturality (AffineCategory.diagram δ D)
    rw [hV, hV] at h
    exact DFunLike.congr_fun h a

end FurtherNotions.AffineHilbertRep
