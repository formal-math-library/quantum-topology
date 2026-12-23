import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.StandardSmooth

/-!
# A smooth curve is covered by finitely many opens with étale coordinate

A quasi-compact separated scheme smooth of relative dimension one over a field is covered by
finitely many opens such that every intersection of some of them is affine and has an étale map
to the affine line over the field.

## Main results

* `LanglandsSpectral.exists_etaleCoordinate`: near each point.
* `LanglandsSpectral.exists_etaleCover`: the cover.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The constants in the functions on an open. -/
abbrev constantsMap (V : X.left.Opens) : k →+* Γ(X.left, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    X.hom.appLE ⊤ V (le_top.trans X.hom.preimage_top.ge)).hom

/-- **A point of a smooth curve has an affine neighbourhood with an étale coordinate.** -/
theorem exists_etaleCoordinate [SmoothOfRelativeDimension 1 X.hom] (x : X.left) :
    ∃ V : X.left.Opens, IsAffineOpen V ∧ x ∈ V ∧
      ∃ g : MvPolynomial (Fin 1) k →+* Γ(X.left, V),
        g.comp MvPolynomial.C = constantsMap V ∧ g.Etale := by
  obtain ⟨U, -, V, hV, hx, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := X.hom) x
  obtain rfl : U = ⊤ := by
    refine top_le_iff.1 fun y _ => ?_
    have hy : y = X.hom x := Subsingleton.elim (α := PrimeSpectrum k) _ _
    exact hy ▸ e hx
  have h := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv hf
  exact ⟨V, hV, hx, RingHom.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial
    (f := constantsMap V) h⟩

/-- An étale coordinate restricts to an affine open. -/
theorem exists_etaleCoordinate_of_le {V V' : X.left.Opens} (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') (e : V' ≤ V) {g : MvPolynomial (Fin 1) k →+* Γ(X.left, V)}
    (hg : g.comp MvPolynomial.C = constantsMap V) (hge : g.Etale) :
    ∃ g' : MvPolynomial (Fin 1) k →+* Γ(X.left, V'),
      g'.comp MvPolynomial.C = constantsMap V' ∧ g'.Etale := by
  refine ⟨(X.left.presheaf.map (homOfLE e).op).hom.comp g, ?_,
    RingHom.Etale.stableUnderComposition _ _ hge ?_⟩
  · rw [RingHom.comp_assoc, hg, ← CommRingCat.hom_comp, Category.assoc, Scheme.Hom.appLE_map]
  · have h := HasRingHomProperty.appLE @Etale (𝟙 X.left) inferInstance ⟨V, hV⟩ ⟨V', hV'⟩ e
    have he : (𝟙 X.left : X.left ⟶ X.left).appLE V V' e = X.left.presheaf.map (homOfLE e).op :=
      (congrArg (· ≫ X.left.presheaf.map (homOfLE e).op) (Scheme.Hom.id_app V)).trans
        (Category.id_comp _)
    rwa [he] at h

/-- **A smooth curve has a finite cover by opens all of whose intersections are affine with
étale coordinates.** -/
theorem exists_etaleCover (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [Nonempty X.left] :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : Nonempty ι) (U : ι → X.left.Opens),
      (∀ x, ∃ a, x ∈ U a) ∧ ∀ t : Finset ι, t.Nonempty → IsAffineOpen (t.inf U) ∧
        ∃ g : MvPolynomial (Fin 1) k →+* Γ(X.left, t.inf U),
          g.comp MvPolynomial.C = constantsMap (t.inf U) ∧ g.Etale := by
  choose V hV hx g hg hge using fun x => exists_etaleCoordinate (X := X) x
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.left))
    (fun x => (V x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩
  have hcov : ∀ x : X.left, ∃ a : s, x ∈ V a := fun x => by
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
    exact ⟨⟨a, ha⟩, hxa⟩
  have : IsSeparated (terminal.from X.left) := by
    rw [← terminal.comp_from X.hom]
    infer_instance
  have : Nonempty s := ⟨(hcov (Classical.arbitrary _)).choose⟩
  refine ⟨s, inferInstance, this, fun a => V a, hcov, fun t ht => ?_⟩
  have hA : IsAffineOpen (t.inf fun a : s => V a) := by
    induction ht using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hV a
    | cons a t ha ht ih =>
      rw [Finset.inf_cons]
      exact (hV a).inf ih
  obtain ⟨a, ha⟩ := ht
  exact ⟨hA, exists_etaleCoordinate_of_le (hV a) hA (Finset.inf_le ha) (hg a) (hge a)⟩

end LanglandsSpectral

end
