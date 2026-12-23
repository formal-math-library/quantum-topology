import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ResidueEquiv

/-!
# Residue duality under maps of representations

For transposed maps `φ : W ⟶ V` and `ψ : V' ⟶ W'` of representations with invariant forms, the
residue pairing of a section of the bundle of `V'` with the image of a form with values in the
bundle of `W` is that of the image of the section.  So, the pairing for `W` being a duality, the
functional of a horizontal section kills the image exactly when the section goes to zero in the
bundle of `W'`; for `W` a parabolic subalgebra of the adjoint representation this is the condition
of lying in its annihilator.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.bundleMap`: the map of associated bundles.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.formsMap`: the map of one-forms.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.formsMap_derivative`: the derivative is
  natural, so that horizontal sections go to horizontal sections and relations to relations.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.formPairing_formsMap`: adjointness.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsResiduePairing.forall_formsMap_eq_zero_iff`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle

namespace ClassicalLanglands.SquareRoot

/-- The pairings with coefficients of transposed maps are adjoint. -/
theorem pairTensor_lTensor {k V V' W W' : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    (B : V' →ₗ[k] V →ₗ[k] k) (B' : W' →ₗ[k] W →ₗ[k] k) {φ : W →ₗ[k] V} {ψ : V' →ₗ[k] W'}
    (h : ∀ v' w, B v' (φ w) = B' (ψ v') w) {A : Type*} [CommRing A] [Algebra k A]
    (x : A ⊗[k] V') (y : A ⊗[k] W) :
    pairTensor B A x (φ.lTensor A y) = pairTensor B' A (ψ.lTensor A x) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a v' =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | tmul b w => simp [h]

end ClassicalLanglands.SquareRoot

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y' : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)
  {V V' W W' : FDComod.{u, u} k H}

/-- The map of the associated bundles of a map of representations. -/
abbrev bundleMap (φ : V ⟶ W) : P.associatedBundle V ⟶ P.associatedBundle W :=
  (associatedBundleFunctor Y.hom P.proj.left P.schemeAct P.schemeAct_proj).map φ

/-- The comparisons along maps of torsors are natural in the representation. -/
theorem bundleComparison_naturality
    {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
    {f : Y' ⟶ Y} (m : MapOver f Q P) (φ : V ⟶ W) :
    P.bundleMap φ ≫ bundleComparison m W =
      bundleComparison m V ≫ (Scheme.Modules.pushforward f.left).map (Q.bundleMap φ) :=
  (associatedBundleComparison Y.hom Y'.hom P.proj.left Q.proj.left P.schemeAct P.schemeAct_proj
    Q.schemeAct Q.schemeAct_proj f.left (Over.w f) m.hom.left
    (congrArg CommaMorphism.left m.isPullback.w) (schemeAct_comp_mapOver m)).naturality φ

/-- The pairings of transposed maps of representations are adjoint. -/
theorem bundlePairing_bundleMap (B : V' →ₗ[k] V →ₗ[k] k)
    (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
      (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
    (B' : W' →ₗ[k] W →ₗ[k] k)
    (hB' : ∀ w' w, SquareRoot.pairTensor B' H (TensorProduct.comm k W' H (W'.coact w'))
      (TensorProduct.comm k W H (W.coact w)) = algebraMap k H (B' w' w))
    {φ : W ⟶ V} {ψ : V' ⟶ W'}
    (h : ∀ v' w, B v' (FDComod.Hom.toLinearMap φ w) = B' (FDComod.Hom.toLinearMap ψ v') w)
    (U : Y.left.Opens) (s' : Γ(P.associatedBundle V', U)) (t : Γ(P.associatedBundle W, U)) :
    P.bundlePairing B hB U s' ((P.bundleMap φ).app U t) =
      P.bundlePairing B' hB' U ((P.bundleMap ψ).app U s') t := by
  refine SquareRoot.app_injective Y.hom P.proj.left P.schemeAct P.schemeAct_proj
    P.isTorsorAction.existsUnique_toTotal U ?_
  refine (SquareRoot.app_sectionPairing Y.hom P.proj.left P.schemeAct P.schemeAct_proj B hB
    P.isTorsorAction.existsUnique_toTotal U s' _).trans ?_
  refine Eq.trans ?_ (SquareRoot.app_sectionPairing Y.hom P.proj.left P.schemeAct P.schemeAct_proj
    B' hB' P.isTorsorAction.existsUnique_toTotal U _ t).symm
  exact SquareRoot.pairTensor_lTensor B B' h s'.1 t.1

namespace ConnectionAlongFst

variable {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S))

/-- The map of one-forms with values in the bundles of a map of representations. -/
def formsMap (φ : V ⟶ W) : formsModule P V ⟶ formsModule P W :=
  kernel.map _ _
    ((Scheme.Modules.pushforward (firstFst X ▷ S).left).map
      ((P.pullback (firstFst X ▷ S)).bundleMap φ))
    ((Scheme.Modules.pushforward (firstFst X ▷ S).left).map
      ((Scheme.Modules.pushforward (firstDiag X ▷ S).left).map (P.bundleMap φ)))
    (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ ((P.pullback (firstFst X ▷ S)).bundleComparison_naturality
        (onDiagonal P) φ).symm)

/-- The map of one-forms on the neighbourhood. -/
theorem formValue_formsMap (φ : V ⟶ W) {U : (X ⊗ S).left.Opens} (m : Γ(formsModule P V, U)) :
    formValue W ((formsMap P φ).app U m) =
      ((P.pullback (firstFst X ▷ S)).bundleMap φ).app _ (formValue V m) :=
  ConcreteCategory.congr_hom
    (congrArg (fun a => Scheme.Modules.Hom.app a U) (kernel.lift_ι _ _ _)) m

omit [IsSeparated X.hom] in
variable {P} in
/-- Transports and inverse images commute with maps of representations. -/
theorem pullSection_bundleMap {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver
      (Spec (CommRingCat.of k))) Y'} {f : Y' ⟶ X ⊗ S} (m : MapOver f Q P) (φ : V ⟶ W)
    {U : (X ⊗ S).left.Opens} (s : Γ(P.associatedBundle V, U)) :
    pullSection m W ((P.bundleMap φ).app U s) = (Q.bundleMap φ).app _ (pullSection m V s) :=
  ConcreteCategory.congr_hom
    (congrArg (fun a => Scheme.Modules.Hom.app a U) (P.bundleComparison_naturality m φ)) s

variable {P} in
/-- The derivative commutes with maps of representations. -/
theorem formsMap_derivative (c : P.ConnectionAlongFst) {A : CommRingCat.{u}}
    (sA : S.left ⟶ Spec A) (φ : V ⟶ W) (U : (X ⊗ S).left.Opens)
    (s : Γ(P.associatedBundle V, U)) :
    (formsMap P φ).app U (c.derivativeApp sA V U s) =
      c.derivativeApp sA W U ((P.bundleMap φ).app U s) := by
  apply formValue_injective W U
  rw [formValue_formsMap, formValue_derivativeApp, formValue_derivativeApp, map_sub,
    transportSection, transportSection, pullSection_bundleMap, pullSection_bundleMap]
  exact congrArg (· - _) (ConcreteCategory.congr_hom
    (((P.pullback (firstFst X ▷ S)).bundleMap φ).mapPresheaf.naturality
      (homOfLE (preimage_firstSnd_whisker U)).op) (pullSection c.transport V s))

variable {P} in
/-- Maps of representations send relations among one-forms to relations. -/
theorem map_chartRelations_le (c : P.ConnectionAlongFst) {A : CommRingCat.{u}}
    (sA : S.left ⟶ Spec A) (φ : V ⟶ W) (U₀ U₁ : (X ⊗ S).left.Opens) :
    (c.chartRelations sA V U₀ U₁).map
        (((scalars (X := X) sA).map (formsMap P φ)).hom.app (op (U₀ ⊓ U₁))).hom ≤
      c.chartRelations sA W U₀ U₁ := by
  rw [chartRelations, Submodule.map_sup, Submodule.map_sup]
  refine sup_le_sup (sup_le_sup ?_ ?_) ?_
  all_goals rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  · exact ⟨_, (ConcreteCategory.congr_hom (((scalars (X := X) sA).map (formsMap P φ)).hom.naturality
      (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op) x).symm⟩
  · exact ⟨_, (ConcreteCategory.congr_hom (((scalars (X := X) sA).map (formsMap P φ)).hom.naturality
      (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op) x).symm⟩
  · exact ⟨_, (formsMap_derivative c sA φ (U₀ ⊓ U₁) x).symm⟩

variable {P} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  (B' : W' →ₗ[k] W →ₗ[k] k)
  (hB' : ∀ w' w, SquareRoot.pairTensor B' H (TensorProduct.comm k W' H (W'.coact w'))
    (TensorProduct.comm k W H (W.coact w)) = algebraMap k H (B' w' w))
  {φ : W ⟶ V} {ψ : V' ⟶ W'}
  (hadj : ∀ v' w, B v' (FDComod.Hom.toLinearMap φ w) = B' (FDComod.Hom.toLinearMap ψ v') w)

include hadj in
/-- The pairings with one-forms of transposed maps of representations are adjoint. -/
theorem formPairing_formsMap (U : (X ⊗ S).left.Opens) (s' : Γ(P.associatedBundle V', U))
    (m : Γ(formsModule P W, U)) :
    formPairing B hB U s' ((formsMap P φ).app U m) =
      formPairing B' hB' U ((P.bundleMap ψ).app U s') m := by
  rw [formPairing_apply, formPairing_apply, formValue_formsMap,
    bundlePairing_bundleMap _ B hB B' hB' hadj]
  exact DFunLike.congr_fun (congrArg _ (ConcreteCategory.congr_hom (congrArg (fun a =>
    Scheme.Modules.Hom.app a U) (P.bundleComparison_naturality
      (MapOver.ofPullback P (firstFst X ▷ S)) ψ)) s').symm) _

variable {A : CommRingCat.{u}} {sA : S.left ⟶ Spec A} {c : P.ConnectionAlongFst}
  {U₀ U₁ : (X ⊗ S).left.Opens} [Algebra A Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  {θ : Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] →+
    Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ (U₀ ⊓ U₁))}
  {ρ : Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] →ₗ[A] A}
  {e : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom ≃ₗ[A] Module.Dual A
    (((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (U₀ ⊓ U₁)) ⧸
      c.chartRelations sA V U₀ U₁)}
  {e' : LinearMap.ker ((c.derivative sA W').hom.app (op ⊤)).hom ≃ₗ[A] Module.Dual A
    (((scalars (X := X) sA).obj (formsModule P W)).obj.obj (op (U₀ ⊓ U₁)) ⧸
      c.chartRelations sA W U₀ U₁)}

include hadj in
/-- **The residue duality is natural in the representation**: the functional of a horizontal
section at the image of a form is that of the image of the section at the form. -/
theorem IsResiduePairing.apply_formsMap (he : IsResiduePairing c B hB sA θ ρ e)
    (he' : IsResiduePairing c B' hB' sA θ ρ e') (hθ : IsFormsMap θ)
    (s : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c.derivative sA W').hom.app (op ⊤)).hom)
    (hs : (((scalars (X := X) sA).map (P.bundleMap ψ)).hom.app (op ⊤)).hom s.1 = s'.1)
    (m : ((scalars (X := X) sA).obj (formsModule P W)).obj.obj (op (U₀ ⊓ U₁))) :
    e s (Submodule.Quotient.mk
        ((((scalars (X := X) sA).map (formsMap P φ)).hom.app (op (U₀ ⊓ U₁))).hom m)) =
      e' s' (Submodule.Quotient.mk m) := by
  let σ : Γ(P.associatedBundle V', ⊤) := Scheme.Modules.sectionOfConstants _ s.1
  let σ' : Γ(P.associatedBundle W', ⊤) := Scheme.Modules.sectionOfConstants _ s'.1
  let μ : Γ(formsModule P W, U₀ ⊓ U₁) := Scheme.Modules.sectionOfConstants _ m
  have hσ : (P.bundleMap ψ).app ⊤ σ = σ' :=
    (Scheme.Modules.sectionOfConstants_map _ _ _).symm.trans
      (congrArg (Scheme.Modules.sectionOfConstants _) hs)
  obtain ⟨χ, hχ⟩ := hθ.exists_pairingMap B' hB' (V := W)
    ((P.associatedBundle W').presheaf.map (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op σ')
  have hres : (P.bundleMap ψ).app (U₀ ⊓ U₁)
      ((P.associatedBundle V').presheaf.map (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op σ) =
      (P.associatedBundle W').presheaf.map (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op σ' :=
    (ConcreteCategory.congr_hom ((P.bundleMap ψ).mapPresheaf.naturality
      (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op) σ).trans
        (congrArg ((P.associatedBundle W').presheaf.map
          (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op) hσ)
  have hx : θ (χ μ) = formPairing B hB (U₀ ⊓ U₁)
      ((P.associatedBundle V').presheaf.map (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op σ)
        ((formsMap P φ).app (U₀ ⊓ U₁) μ) := by
    rw [formPairing_formsMap B hB B' hB' hadj, hres]
    exact hχ μ
  exact (he s _ _ hx).trans (he' s' m _ (hχ μ)).symm

include hadj in
/-- The functional of a horizontal section kills the image of the forms exactly when the section
goes to zero. -/
theorem IsResiduePairing.forall_formsMap_eq_zero_iff (he : IsResiduePairing c B hB sA θ ρ e)
    (he' : IsResiduePairing c B' hB' sA θ ρ e') (hθ : IsFormsMap θ)
    (s : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c.derivative sA W').hom.app (op ⊤)).hom)
    (hs : (((scalars (X := X) sA).map (P.bundleMap ψ)).hom.app (op ⊤)).hom s.1 = s'.1) :
    (∀ m, e s (Submodule.Quotient.mk
      ((((scalars (X := X) sA).map (formsMap P φ)).hom.app (op (U₀ ⊓ U₁))).hom m)) = 0) ↔
        s' = 0 := by
  have key := he.apply_formsMap B hB B' hB' hadj he' hθ s s' hs
  refine ⟨fun h => e'.map_eq_zero_iff.1 (Submodule.linearMap_qext _
    (LinearMap.ext fun m => (key m).symm.trans (h m))), fun h m => (key m).trans ?_⟩
  rw [h, map_zero, LinearMap.zero_apply]

end ConnectionAlongFst

end AlgebraicGeometry.SchemeTorsor

end
