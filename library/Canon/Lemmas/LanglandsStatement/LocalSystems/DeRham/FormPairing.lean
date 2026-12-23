import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Pairing
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.Derivative

/-!
# Sections of the dual bundle and one-forms with values in a bundle

An invariant form pairs a section of the bundle of `V'` with a one-form with values in the bundle
of `V` to a function on the first neighbourhood that vanishes on the diagonal, a one-form. With
the derivative of a section this is the difference of the inverse images of the pairing exactly
when the section of the bundle of `V'` is horizontal.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.formPairing`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.formPairing_derivative`: for horizontal
  sections.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.transportSection_eq_of_formPairing`: and
  only for those.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct
open ClassicalLanglands hiding associatedBundle

namespace AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

/-- The pairing of a section with a one-form with values in the bundle. -/
def formPairing (W : (X ⊗ S).left.Opens) :
    Γ(P.associatedBundle V', W) →+ Γ(formsModule P V, W) →+
      Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W) where
  toFun s' :=
    ((P.pullback (firstFst X ▷ S)).bundlePairing B hB _
      (pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V' s')).toAddMonoidHom.comp (formValue V)
  map_zero' := AddMonoidHom.ext fun _ => LinearMap.congr_fun ((congrArg _
    (map_zero ((bundleComparison (MapOver.ofPullback P (firstFst X ▷ S)) V').app W).hom)).trans
      (map_zero ((P.pullback (firstFst X ▷ S)).bundlePairing B hB _))) _
  map_add' a b := AddMonoidHom.ext fun _ => LinearMap.congr_fun ((congrArg _
    (map_add ((bundleComparison (MapOver.ofPullback P (firstFst X ▷ S)) V').app W).hom a b)).trans
      (map_add ((P.pullback (firstFst X ▷ S)).bundlePairing B hB _) _ _)) _

omit c in
/-- The value of the pairing. -/
theorem formPairing_apply {W : (X ⊗ S).left.Opens} (s' : Γ(P.associatedBundle V', W))
    (m : Γ(formsModule P V, W)) :
    formPairing B hB W s' m = (P.pullback (firstFst X ▷ S)).bundlePairing B hB _
      (pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V' s') (formValue V m) :=
  rfl

omit c in
/-- The pairing is semilinear in the form. -/
theorem formPairing_smul_right {W : (X ⊗ S).left.Opens} (a : Γ((X ⊗ S).left, W))
    (s' : Γ(P.associatedBundle V', W)) (m : Γ(formsModule P V, W)) :
    formPairing B hB W s' (a • m) =
      (firstFst X ▷ S).left.appLE W _ le_rfl a * formPairing B hB W s' m := by
  rw [formPairing_apply, formPairing_apply, formValue_smul, map_smul, smul_eq_mul]

omit c in
/-- The pairing commutes with restriction. -/
theorem formPairing_map {W W' : (X ⊗ S).left.Opens} (h : W' ≤ W)
    (s' : Γ(P.associatedBundle V', W)) (m : Γ(formsModule P V, W)) :
    (firstOver X ⊗ S).left.presheaf.map (homOfLE
        (show (firstFst X ▷ S).left ⁻¹ᵁ W' ≤ (firstFst X ▷ S).left ⁻¹ᵁ W from
          fun _ hx => h hx)).op (formPairing B hB W s' m) =
      formPairing B hB W' ((P.associatedBundle V').presheaf.map (homOfLE h).op s')
        ((formsModule P V).presheaf.map (homOfLE h).op m) := by
  rw [formPairing_apply, formPairing_apply, bundlePairing_map, formValue_map, pullSection_map]

omit c in
/-- The pairing vanishes on the diagonal. -/
theorem appLE_formPairing {W : (X ⊗ S).left.Opens}
    (h₀ : W ≤ (firstDiag X ▷ S).left ⁻¹ᵁ (firstFst X ▷ S).left ⁻¹ᵁ W)
    (s' : Γ(P.associatedBundle V', W)) (m : Γ(formsModule P V, W)) :
    (firstDiag X ▷ S).left.appLE _ W h₀ (formPairing B hB W s' m) = 0 := by
  have hm : (bundleComparison (onDiagonal P) V).app ((firstFst X ▷ S).left ⁻¹ᵁ W)
      (formValue V m) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun φ => Scheme.Modules.Hom.app φ W)
      (kernel.condition ((Scheme.Modules.pushforward (firstFst X ▷ S).left).map
        (bundleComparison (onDiagonal P) V)))) m
  rw [Scheme.Hom.appLE, CategoryTheory.comp_apply, formPairing_apply,
    bundlePairing_bundleComparison _ B hB (onDiagonal P)]
  exact (congrArg _ ((congrArg _ hm).trans (map_zero (P.bundlePairing B hB _ _)))).trans
    (map_zero _)

/-- The transport commutes with restriction. -/
theorem transportSection_map (V : FDComod.{u, u} k H) {W W' : (X ⊗ S).left.Opens} (h : W' ≤ W)
    (s : Γ(P.associatedBundle V, W)) :
    c.transportSection V ((P.associatedBundle V).presheaf.map (homOfLE h).op s) =
      ((P.pullback (firstFst X ▷ S)).associatedBundle V).presheaf.map
        (homOfLE ((firstFst X ▷ S).left.preimage_mono h)).op (c.transportSection V s) := by
  rw [transportSection, transportSection, pullSection_map, ← CategoryTheory.comp_apply,
    ← CategoryTheory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The pairing of transported sections. -/
theorem bundlePairing_transportSection {W : (X ⊗ S).left.Opens}
    (s' : Γ(P.associatedBundle V', W)) (s : Γ(P.associatedBundle V, W)) :
    (P.pullback (firstFst X ▷ S)).bundlePairing B hB _ (c.transportSection V' s')
        (c.transportSection V s) =
      (firstSnd X ▷ S).left.appLE W _ (preimage_firstSnd_whisker W)
        (P.bundlePairing B hB W s' s) := by
  rw [transportSection, transportSection, ← bundlePairing_map, pullSection, pullSection,
    ← bundlePairing_bundleComparison]
  rfl

omit c [IsSeparated X.hom] in
/-- The pairing of inverse images. -/
theorem bundlePairing_pullSection {W : (X ⊗ S).left.Opens}
    (s' : Γ(P.associatedBundle V', W)) (s : Γ(P.associatedBundle V, W)) :
    (P.pullback (firstFst X ▷ S)).bundlePairing B hB _
        (pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V' s')
        (pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V s) =
      (firstFst X ▷ S).left.appLE W _ le_rfl (P.bundlePairing B hB W s' s) := by
  rw [pullSection, pullSection, ← bundlePairing_bundleComparison, Scheme.Hom.app_eq_appLE]

variable {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)

/-- The pairing with a derivative. -/
theorem formPairing_derivativeApp {W : (X ⊗ S).left.Opens}
    (s' : Γ(P.associatedBundle V', W)) (s : Γ(P.associatedBundle V, W)) :
    formPairing B hB W s' (c.derivativeApp sA V W s) =
      (P.pullback (firstFst X ▷ S)).bundlePairing B hB _
          (pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V' s') (c.transportSection V s) -
        (firstFst X ▷ S).left.appLE W _ le_rfl (P.bundlePairing B hB W s' s) := by
  rw [formPairing_apply, formValue_derivativeApp, map_sub, bundlePairing_pullSection]

/-- A section is horizontal exactly when it is transported to its inverse image. -/
theorem derivativeApp_eq_zero_iff {W : (X ⊗ S).left.Opens} (s : Γ(P.associatedBundle V, W)) :
    c.derivativeApp sA V W s = 0 ↔
      c.transportSection V s = pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V s := by
  rw [← (formValue_injective V W).eq_iff, map_zero, formValue_derivativeApp, sub_eq_zero]

/-- **The pairing of a horizontal section with a derivative is exact.** -/
theorem formPairing_derivative {W : (X ⊗ S).left.Opens} {s' : Γ(P.associatedBundle V', W)}
    (hs : c.derivativeApp sA V' W s' = 0) (s : Γ(P.associatedBundle V, W)) :
    formPairing B hB W s' (c.derivativeApp sA V W s) =
      (firstSnd X ▷ S).left.appLE W _ (preimage_firstSnd_whisker W)
          (P.bundlePairing B hB W s' s) -
        (firstFst X ▷ S).left.appLE W _ le_rfl (P.bundlePairing B hB W s' s) := by
  rw [formPairing_derivativeApp, ← (c.derivativeApp_eq_zero_iff sA s').1 hs,
    bundlePairing_transportSection]

/-- **Only horizontal sections pair with derivatives to exact forms.** -/
theorem transportSection_eq_of_formPairing (hperf : Function.Bijective B)
    {W : (X ⊗ S).left.Opens} {e : Fin (Module.finrank k V) → Γ(P.associatedBundle V, W)}
    (he : P.IsSpanning V e) {s' : Γ(P.associatedBundle V', W)}
    (h : ∀ i, formPairing B hB W s' (c.derivativeApp sA V W (e i)) =
      (firstSnd X ▷ S).left.appLE W _ (preimage_firstSnd_whisker W)
          (P.bundlePairing B hB W s' (e i)) -
        (firstFst X ▷ S).left.appLE W _ le_rfl (P.bundlePairing B hB W s' (e i))) :
    c.transportSection V' s' = pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V' s' := by
  refine sub_eq_zero.1 (eq_zero_of_bundlePairing_eq_zero B hB hperf
    ((span_bundleComparison c.transport he).res (preimage_firstSnd_whisker W)) fun i => ?_)
  have hi := h i
  rw [formPairing_derivativeApp] at hi
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact (c.bundlePairing_transportSection B hB s' (e i)).trans (sub_left_inj.1 hi).symm

end AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
