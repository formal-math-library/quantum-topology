import Canon.Lemmas.LanglandsSpectral.SL.CurveCharts
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ChartOrthogonal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.CurveOrthogonal

/-!
# Pullback along a projection from a smooth curve keeps orthogonality to connective sheaves

Let `X` be a separated quasi-compact smooth curve over a field of characteristic zero and `S` a
prestack with a strongly initial dg point.  Pullback to the product with the de Rham prestack of
`X` keeps orthogonality to connective sheaves, as it does for affine curves with an étale
coordinate.

## Main results

* `LanglandsSpectral.isOrthogonalToConnective_sheafPullback_fst_curve`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- An étale coordinate on an open is one on the open subscheme. -/
theorem exists_etaleCoordinate_openOver {V : X.left.Opens}
    {g : MvPolynomial (Fin 1) k →+* Γ(X.left, V)} (hg : g.comp MvPolynomial.C = constantsMap V)
    (hge : g.Etale) :
    ∃ g' : MvPolynomial (Fin 1) k →+* Γ((openOver V).left, ⊤),
      g'.comp MvPolynomial.C = constantsMap (X := openOver V) ⊤ ∧ g'.Etale := by
  refine ⟨V.topIso.inv.hom.comp g, ?_,
    RingHom.Etale.respectsIso.1 g V.topIso.symm.commRingCatIsoToRingEquiv hge⟩
  rw [RingHom.comp_assoc, hg, ← CommRingCat.hom_comp, Category.assoc]
  refine congrArg (fun φ => CommRingCat.Hom.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ φ)) ?_
  have e : V.ι.appLE V ⊤ V.ι_preimage_self.ge = V.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    exact congrArg (fun h => X.left.presheaf.map h) (Subsingleton.elim _ _)
  rw [← e]
  exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _

variable [CharZero k]

/-- **Pullback to the product with the de Rham prestack of a smooth curve keeps orthogonality to
connective sheaves.** -/
theorem isOrthogonalToConnective_sheafPullback_fst_curve (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [Nonempty X.left]
    {S : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
    {M : qcohHo.obj (op S)} (hM : IsOrthogonalToConnective M) :
    IsOrthogonalToConnective ((sheafPullback (prod.fst S ((schemeDeRham k).obj X))).obj M) := by
  obtain ⟨ι, _, _, U, hcov, hU⟩ := exists_etaleCover X
  refine isOrthogonalToConnective_sheafPullback_fst_of_cover U hcov fun t ht => ?_
  obtain ⟨hA, g, hg, hge⟩ := hU t ht
  obtain ⟨g', hg', hge'⟩ := exists_etaleCoordinate_openOver hg hge
  have : IsAffine (openOver (t.inf U)).left := hA
  refine isOrthogonalToConnective_sheafPullback_schemeDeRham_fst hw hM _ g' ?_ hge'
  exact hg'.trans (congrArg (fun φ => CommRingCat.Hom.hom
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ φ)) (Scheme.Hom.appLE_eq_app _))

end LanglandsSpectral

end
