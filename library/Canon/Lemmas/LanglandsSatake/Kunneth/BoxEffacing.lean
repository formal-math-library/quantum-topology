import Canon.Lemmas.LanglandsSatake.Kunneth.AdaptedExtension
import Canon.Lemmas.LanglandsSatake.Kunneth.BoxPairing
import Canon.Lemmas.LanglandsSatake.Kunneth.ChartSurjective
import Canon.Lemmas.LanglandsSatake.Kunneth.SurjectiveTensor

/-!
# Boxes of modules extended from a chart are adapted to the transfer along `f × Z`

Let `M` be extended from a chart of `f : X ⟶ Y`, with sections over it on which the derivations
along the fibres are each surjective on the common kernel of those before it, and let `b M` be
paired on products of affine opens as `M(U) ⊗ C(V)`. Then `b M` has an injective resolution that
`Hom` out of the transfer bimodule of `f × Z` keeps exact in positive degrees.

## Main results

* `LanglandsSatake.surjectiveBelow_pairing_prodFibreChart`
* `LanglandsSatake.exists_adapted_resolution_box`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.SheafRightQuotient
open scoped TensorProduct

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra sectionsScalars

variable {k : Type u} [Field k]

/-- A product of separated schemes over a field is separated. -/
theorem isSeparated_of_isPullback {X Z P : Over (Spec (CommRingCat.of k))} {p : P ⟶ X}
    {q : P ⟶ Z} (H : IsPullback p.left q.left X.hom Z.hom) [IsSeparated X.hom]
    [IsSeparated Z.hom] : IsSeparated P.hom := by
  have : IsSeparated p.left :=
    MorphismProperty.of_isPullback (P := @IsSeparated) H.flip
      (inferInstanceAs (IsSeparated Z.hom))
  rw [← Over.w p]
  infer_instance

/-- A quasi-coherent module extended from an open `D` has an adapted resolution for the transfer
along `F`, if near every point of the base `D` is cut out by charts divisible on the module. -/
theorem exists_adapted_resolution_of_charts {P Q : Over (Spec (CommRingCat.of k))} [CharZero k]
    [IsSeparated Q.hom] (F : P ⟶ Q) {d : ℕ} (D : P.left.Opens)
    (hD : ∀ V : P.left.Opens, IsAffineOpen V → IsAffineOpen (D ⊓ V))
    {N : SheafOfModules.{u} (differentialOperatorSheaf P)} (hN : isQuasicoherentDModule P N)
    [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf P)).app N)]
    (hchart : ∀ (V : Q.left.Opens), ∀ y ∈ V, ∃ V' ≤ V, y ∈ V' ∧ IsAffineOpen V' ∧
      ∃ c : FibreChart F d, D ⊓ F.left ⁻¹ᵁ V' = c.source ⊓ F.left ⁻¹ᵁ V' ∧
        SurjectiveBelow c.ops (N.val.obj (op c.source))) :
    ∃ R : InjectiveResolution N, ∀ n,
      (((transferBimodule F).sheafHom.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        R.cocomplex).ExactAt (n + 1) := by
  obtain ⟨R, hR⟩ := exists_adapted_resolution_extendFromOpen D (transferBimodule F)
    (functionSetting_isSheaf F) (d := d) hD hN fun V y hy => by
      obtain ⟨V', hle, hyV', hV', c, heq, hsurj⟩ := hchart V y hy
      have key : ∀ (T : P.left.Opens) (hT : T ≤ c.source), T = c.source ⊓ F.left ⁻¹ᵁ V' →
          SurjectiveBelow (resElts (differentialOperatorSheaf P) c.ops hT)
            (N.val.obj (op T)) := fun T hT e' => by
        subst e'
        exact surjectiveBelow_source_inf_preimage c hN hV' hsurj
      exact ⟨V', hle, hyV', heq ▸ isAffineOpen_source_inf_preimage c hV', c.source,
        pullbackOperator F c.source, c.ops, heq.le.trans inf_le_left,
        c.isPresentedBy, c.commute_ops, c.isLocallyRightRegular_ops, key _ _ heq⟩
  exact exists_injectiveResolution_of_iso
    (p := fun J => ∀ n, (((transferBimodule F).sheafHom.mapHomologicalComplex
      (ComplexShape.up ℕ)).obj J).ExactAt (n + 1))
    (asIso ((extendFromOpenUnit D (differentialOperatorSheaf P)).app N)) ⟨R, hR⟩

variable [CharZero k] {X Y Z P Q : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] {f : X ⟶ Y}
  {p : P ⟶ X} {q : P ⟶ Z} (H : IsPullback p.left q.left X.hom Z.hom) {pY : Q ⟶ Y} {qY : Q ⟶ Z}
  (HY : IsPullback pY.left qY.left Y.hom Z.hom) {F : P ⟶ Q} (hp : F ≫ pY = p ≫ f)
  (hq : F ≫ qY = q) {d n : ℕ} (c : FibreChart f d) {W : Z.left.Opens} (hW : IsAffineOpen W)
  (e : CoordinateSystem k Γ(Z.left, W) (Fin n))
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {C : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf P)}
  (φ : DModulePairing p q M C E)

/-- Divisibility passes to the products of a chart with coordinates, for a pairing bijective
there. -/
theorem surjectiveBelow_pairing_prodFibreChart
    (hbij : Function.Bijective (pairingTensor φ c.source W))
    (hsurj : SurjectiveBelow c.ops (M.val.obj (op c.source))) :
    SurjectiveBelow (prodFibreChart H HY hp hq c hW e).ops
      (E.val.obj (op (prodFibreChart H HY hp hq c hW e).source)) := by
  have : SMulCommClass k ((differentialOperatorSheaf X).obj.obj (op c.source))
      (M.val.obj (op c.source)) := ⟨fun r P m => by
    change constantOperator X (op c.source) r • P • m = P • constantOperator X (op c.source) r • m
    rw [smul_smul, smul_smul, constantOperator_comm]⟩
  refine surjectiveBelow_of_tensorEquiv
    (AddEquiv.ofBijective (pairingTensor φ c.source W).toAddMonoidHom hbij) (fun l x => ?_) hsurj
  change pairingTensor φ c.source W (c.ops l • x) =
    (prodFibreChart H HY hp hq c hW e).ops l •
      (show E.val.obj (op (prodFibreChart H HY hp hq c hW e).source) from
        pairingTensor φ c.source W x)
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [smul_zero, map_zero]
    exact (smul_zero (A := E.val.obj (op (prodFibreChart H HY hp hq c hW e).source)) _).symm
  | add x y hx hy =>
    rw [smul_add, map_add, map_add, hx, hy]
    exact (smul_add (A := E.val.obj (op (prodFibreChart H HY hp hq c hW e).source)) _ _ _).symm
  | tmul m t => exact (ops_pairing_prodFibreChart H HY hp hq c hW e φ l m t).symm

omit hW e φ

variable [IsSeparated X.hom] [IsSeparated Y.hom] [IsSeparated Z.hom]
  {b : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf P)}

include H HY hp hq in
/-- **Adapted resolutions of boxes.** For `M` extended from a chart of `f`, divisible over it, its
box has an injective resolution that `Hom` out of the transfer bimodule of `f × Z` keeps exact in
positive degrees. -/
theorem exists_adapted_resolution_box
    (φ : DModulePairing p q M C (b.obj M))
    (hqc : isQuasicoherentDModule P (b.obj M))
    (hbij : ∀ U V, IsAffineOpen U → IsAffineOpen V → Function.Bijective (pairingTensor φ U V))
    [IsIso ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)]
    (hsurj : SurjectiveBelow c.ops (M.val.obj (op c.source))) :
    ∃ R : InjectiveResolution (b.obj M), ∀ n,
      (((transferBimodule F).sheafHom.mapHomologicalComplex
        (ComplexShape.up ℕ)).obj R.cocomplex).ExactAt (n + 1) := by
  have := isSeparated_of_isPullback HY
  have : X.left.IsSeparated := ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩
  let D : P.left.Opens := p.left ⁻¹ᵁ c.source
  have hD : ∀ V : P.left.Opens, IsAffineOpen V → IsAffineOpen (D ⊓ V) := fun V hV => by
    have : IsAffine (V : Scheme) := hV
    have : IsAffineHom ((V.ι ≫ p.left) ≫ X.hom) := inferInstance
    have : IsAffineHom (V.ι ≫ p.left) := IsAffineHom.of_comp _ X.hom
    have h := c.isAffineOpen_source.preimage (V.ι ≫ p.left)
    rwa [Scheme.Hom.comp_preimage, ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion V.ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm] at h
  have := isIso_extendFromOpenUnit_preimage_fst φ H hqc hbij c.isAffineOpen_source
  refine exists_adapted_resolution_of_charts (d := d) F D hD hqc fun V y hy => ?_
  obtain ⟨W, hyW, hW, n, ⟨e⟩⟩ := exists_isAffineOpen_coordinateSystem Z (qY.left y)
  obtain ⟨V', hV', hyV', hle⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ V ⊓ qY.left ⁻¹ᵁ W from ⟨hy, hyW⟩)
  refine ⟨V', fun z hz => (hle hz).1, hyV', hV', prodFibreChart H HY hp hq c hW e,
    le_antisymm (fun x hx => ⟨⟨hx.1, ?_⟩, hx.2⟩) (inf_le_inf_right _ inf_le_left),
    surjectiveBelow_pairing_prodFibreChart H HY hp hq c hW e φ
      (hbij _ _ c.isAffineOpen_source hW) hsurj⟩
  have h := (hle hx.2).2
  change (F ≫ qY).left x ∈ W at h
  rw [hq] at h
  exact h

end LanglandsSatake

end
