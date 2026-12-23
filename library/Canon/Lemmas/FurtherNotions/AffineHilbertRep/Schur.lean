/-
Endomorphisms of irreducible Hilbert representations of the affine Temperley-Lieb category.
-/
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.Basic

/-!
# Schur's lemma for Hilbert representations of the affine Temperley–Lieb category

A Hilbert representation is irreducible if it has no invariant families of closed subspaces but zero
and the whole.  The orthogonal projections to such a family commute with all diagrams, and the
spectral theorem turns operators that commute with all diagrams into such projections.

## Main results

* `FurtherNotions.AffineHilbertRep.isIrreducible_iff_endomorphism`: a representation is irreducible
  exactly if it is not zero and its only endomorphisms are the scalars.
-/

universe u

open scoped ComplexStarModule InnerProductSpace
open AnnularTL AnnularTL.HilbertRep

namespace FurtherNotions.AffineHilbertRep

variable {δ : ℝ} {V : AffineHilbertRep.{u} δ}

/-- An operator on one space of an irreducible representation that commutes with the diagrams there
is a scalar. -/
theorem IsIrreducible.exists_eq_smul_id (hV : V.IsIrreducible) {x : ShadedObj}
    {T : V.space x →L[ℂ] V.space x} (hT : ∀ D : ShadedDiagram x x, Commute T (V.map D)) :
    ∃ c : ℂ, T = c • 1 := by
  have hstar (D : ShadedDiagram x x) : star (V.map D) = V.map ⟨D.1.adjoint, D.2.adjoint⟩ := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_).symm
    rw [← inner_conj_symm, ← V.inner_map, inner_conj_symm]
  have hT' (D : ShadedDiagram x x) : Commute (star T) (V.map D) := by
    have h := (hT ⟨D.1.adjoint, D.2.adjoint⟩).star_star
    rwa [← hstar, star_star] at h
  have key {B : V.space x →L[ℂ] V.space x} (hB : IsSelfAdjoint B)
      (h : ∀ D : ShadedDiagram x x, Commute B (V.map D)) : ∃ r : ℝ, B = (r : ℂ) • 1 := by
    obtain ⟨r, hr⟩ := StarFamily.exists_eq_algebraMap_of_isSelfAdjoint (H := ScaledDiagram)
      (V := V.space) (act := V.act) (scaledComp δ) V.act_scaledComp scaledId V.act_scaledId
      hV.closedIrreducible hB fun f => (h f.2).smul_right f.1
    exact ⟨r, hr.trans (by rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul])⟩
  obtain ⟨r, hr⟩ := key (ℜ T).2 fun D => by
    rw [realPart_apply_coe]
    exact ((hT D).add_left (hT' D)).smul_left _
  obtain ⟨s, hs⟩ := key (ℑ T).2 fun D => by
    rw [imaginaryPart_apply_coe]
    exact (((hT D).sub_left (hT' D)).smul_left _).smul_left _
  refine ⟨r + Complex.I * s, ?_⟩
  rw [← realPart_add_I_smul_imaginaryPart T, hr, hs, add_smul, mul_smul]

/-- **Schur's lemma.**  A Hilbert representation of the affine Temperley–Lieb category is
irreducible exactly if it is not zero and its only endomorphisms, the families of bounded operators
that commute with all diagrams, are the scalars. -/
theorem isIrreducible_iff_endomorphism : V.IsIrreducible ↔
    (∃ x, Nontrivial (V.space x)) ∧ ∀ T : ∀ x, V.space x →L[ℂ] V.space x,
      (∀ (x y : ShadedObj) (D : ShadedDiagram x y) (v : V.space x),
        T y (V.map D v) = V.map D (T x v)) → ∃ c : ℂ, ∀ x v, T x v = c • v := by
  constructor
  · intro hV
    obtain ⟨x, hx⟩ := hV.1
    refine ⟨⟨x, hx⟩, fun T hT => ?_⟩
    obtain ⟨c, hc⟩ := hV.exists_eq_smul_id (T := T x) fun D => ContinuousLinearMap.ext (hT x x D)
    obtain ⟨v, hv⟩ := exists_ne (0 : V.space x)
    refine ⟨c, fun y => DFunLike.congr_fun (ContinuousLinearMap.ext_on
      (g := c • ContinuousLinearMap.id ℂ (V.space y)) (hV.dense_span_range_map hv y) ?_)⟩
    rintro _ ⟨D, rfl⟩
    show T y (V.map D v) = c • V.map D v
    rw [hT, hc]
    exact map_smul (V.map D) c v
  · refine fun ⟨hx, hV⟩ => ⟨hx, fun W hW hD => ?_⟩
    have (y : ShadedObj) : CompleteSpace (W y) := (hW y).completeSpace_coe
    obtain ⟨c, hc⟩ := hV (fun y => (W y).starProjection) fun y z D v =>
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (hD y z D _ (Submodule.starProjection_apply_mem _ _)) fun w hw => by
          rw [← map_sub, V.inner_map]
          exact Submodule.starProjection_inner_eq_zero _ _ (hD z y ⟨D.1.adjoint, D.2.adjoint⟩ w hw)
    rcases eq_or_ne c 0 with rfl | h
    · exact .inl fun y => (Submodule.eq_bot_iff _).2 fun w hw => by
        rw [← Submodule.starProjection_eq_self_iff.2 hw, hc, zero_smul]
    · exact .inr fun y => Submodule.eq_top_iff'.2 fun w =>
        (Submodule.smul_mem_iff _ h).1 (hc y w ▸ Submodule.starProjection_apply_mem _ _)

end FurtherNotions.AffineHilbertRep
