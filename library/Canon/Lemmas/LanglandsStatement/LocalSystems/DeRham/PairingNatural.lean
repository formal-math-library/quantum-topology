import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonSquare
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.FormsMap

/-!
# The pairing with one-forms under change of parameters

Along a map `q : S' ⟶ S` of parameters and a map over it of torsors on `X × S'` and `X × S`, the
pairing of inverse images of a section and a form is the inverse image of their pairing, and the
identifications of differentials with functions on the neighbourhood commute with inverse
images.  So residues that commute with inverse images give pairings that do.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.neighbourhoodMap`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.formPairing_pullback`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.exists_pullbackForm`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsFormsMap.map_pullback`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsFormsMap.residue_pullback`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle

namespace AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S S' : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] (q : S' ⟶ S)

omit [IsSeparated X.hom] in
/-- The first projection commutes with change of parameters. -/
theorem firstFst_whisker_exchange :
    (firstFst X ▷ S').left ≫ (X ◁ q).left =
      (firstOver X ◁ q).left ≫ (firstFst X ▷ S).left := by
  rw [← Over.comp_left, ← Over.comp_left, whisker_exchange]

/-- The second projection commutes with change of parameters. -/
theorem firstSnd_whisker_exchange :
    (firstSnd X ▷ S').left ≫ (X ◁ q).left =
      (firstOver X ◁ q).left ≫ (firstSnd X ▷ S).left := by
  rw [← Over.comp_left, ← Over.comp_left, whisker_exchange]

variable {q} {W : (X ⊗ S).left.Opens} {W' : (X ⊗ S').left.Opens}

omit [IsSeparated X.hom] in
/-- The preimage of an open over the preimage of another. -/
theorem preimage_firstFst_le (h : W' ≤ (X ◁ q).left ⁻¹ᵁ W) :
    (firstFst X ▷ S').left ⁻¹ᵁ W' ≤
      (firstOver X ◁ q).left ⁻¹ᵁ (firstFst X ▷ S).left ⁻¹ᵁ W := by
  rw [← Scheme.Hom.comp_preimage, ← firstFst_whisker_exchange, Scheme.Hom.comp_preimage]
  exact (firstFst X ▷ S').left.preimage_mono h

variable {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S')}
  {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  (m : MapOver (X ◁ q) P' P)
  (mN : MapOver (firstOver X ◁ q) (P'.pullback (firstFst X ▷ S'))
    (P.pullback (firstFst X ▷ S)))
  (hm : (MapOver.ofPullback P' (firstFst X ▷ S')).hom ≫ m.hom =
    mN.hom ≫ (MapOver.ofPullback P (firstFst X ▷ S)).hom)
  (h : W' ≤ (X ◁ q).left ⁻¹ᵁ W)

include hm in
/-- **The pairing of inverse images is the inverse image of the pairing.** -/
theorem formPairing_pullback (s : Γ(P.associatedBundle V', W)) (x : Γ(formsModule P V, W))
    (μ : Γ(formsModule P' V, W'))
    (hμ : formValue V μ = ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map
      (homOfLE (preimage_firstFst_le h)).op (pullSection mN V (formValue V x))) :
    formPairing B hB W' ((P'.associatedBundle V').presheaf.map (homOfLE h).op
        (pullSection m V' s)) μ =
      (firstOver X ◁ q).left.appLE _ _ (preimage_firstFst_le h) (formPairing B hB W s x) := by
  rw [formPairing_apply, formPairing_apply, hμ, Scheme.Hom.appLE, CategoryTheory.comp_apply,
    bundlePairing_bundleComparison _ B hB mN]
  refine Eq.trans ?_ (bundlePairing_map _ B hB (preimage_firstFst_le h) _ _).symm
  refine congrArg (fun z => (P'.pullback (firstFst X ▷ S')).bundlePairing B hB _ z _) ?_
  rw [pullSection_map]
  exact bundleComparison_square m (MapOver.ofPullback P' (firstFst X ▷ S'))
    (MapOver.ofPullback P (firstFst X ▷ S)) mN hm V' W _ (preimage_firstFst_le h) s

variable (q) in
/-- The map of the inverse images on the neighbourhoods of a map of torsors. -/
def neighbourhoodMap (m : MapOver (X ◁ q) P' P) :
    MapOver (firstOver X ◁ q) (P'.pullback (firstFst X ▷ S')) (P.pullback (firstFst X ▷ S)) :=
  m.restrict (firstOver X ◁ q) (whisker_exchange (firstFst X) q)

omit [IsSeparated X.hom] in
/-- It commutes with the projections. -/
theorem neighbourhoodMap_ofPullback :
    (MapOver.ofPullback P' (firstFst X ▷ S')).hom ≫ m.hom =
      (neighbourhoodMap q m).hom ≫ (MapOver.ofPullback P (firstFst X ▷ S)).hom :=
  (MapOver.restrict_hom_fst m _ _).symm

/-- It commutes with the restrictions to the diagonals. -/
theorem onDiagonal_neighbourhoodMap :
    (onDiagonal P').hom ≫ (neighbourhoodMap q m).hom = m.hom ≫ (onDiagonal P).hom := by
  refine (P.isPullback_pullbackFst (firstFst X ▷ S)).hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (neighbourhoodMap_ofPullback m).symm).trans ((Category.assoc _ _ _).symm.trans ?_))
    refine (congrArg (· ≫ _) (onDiagonal_ofPullback P')).trans ((Category.id_comp _).trans ?_)
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (onDiagonal_ofPullback P)).trans
      (Category.comp_id _))).symm
  · rw [Category.assoc, (neighbourhoodMap q m).isPullback.w,
      (onDiagonal P').isPullback.w_assoc, Category.assoc, (onDiagonal P).isPullback.w,
      m.isPullback.w_assoc, whisker_exchange]

/-- **The inverse image of a one-form with values in the bundle.** -/
theorem exists_pullbackForm (x : Γ(formsModule P V, W)) :
    ∃ μ : Γ(formsModule P' V, W'), formValue V μ =
      ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map
        (homOfLE (preimage_firstFst_le h)).op
          (pullSection (neighbourhoodMap q m) V (formValue V x)) := by
  set y := ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map
    (homOfLE (preimage_firstFst_le h)).op
      (pullSection (neighbourhoodMap q m) V (formValue V x))
  have : Mono (kernel.ι ((Scheme.Modules.pushforward (firstFst X ▷ S').left).map
    (bundleComparison (onDiagonal P') V))) := inferInstance
  refine Scheme.Modules.exists_app_eq_of_exact
    (S := ShortComplex.mk _ _ (kernel.condition ((Scheme.Modules.pushforward
      (firstFst X ▷ S').left).map (bundleComparison (onDiagonal P') V))))
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)) W' y ?_
  have hx : (bundleComparison (onDiagonal P) V).app ((firstFst X ▷ S).left ⁻¹ᵁ W)
      (formValue V x) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun φ => Scheme.Modules.Hom.app φ W)
      (kernel.condition ((Scheme.Modules.pushforward (firstFst X ▷ S).left).map
        (bundleComparison (onDiagonal P) V)))) x
  have h₂ : (firstDiag X ▷ S').left ⁻¹ᵁ (firstFst X ▷ S').left ⁻¹ᵁ W' ≤
      (X ◁ q).left ⁻¹ᵁ (firstDiag X ▷ S).left ⁻¹ᵁ (firstFst X ▷ S).left ⁻¹ᵁ W := by
    have e := (firstDiag X ▷ S').left.preimage_mono (preimage_firstFst_le h)
    rwa [← Scheme.Hom.comp_preimage (firstDiag X ▷ S').left (firstOver X ◁ q).left,
      ← Over.comp_left, ← whisker_exchange, Over.comp_left, Scheme.Hom.comp_preimage] at e
  refine ((ConcreteCategory.congr_hom ((bundleComparison (onDiagonal P') V).mapPresheaf.naturality
    (homOfLE (preimage_firstFst_le h)).op) _).trans ?_)
  refine (bundleComparison_square (neighbourhoodMap q m) (onDiagonal P') (onDiagonal P) m
    (onDiagonal_neighbourhoodMap m) V _ ((firstDiag X ▷ S').left.preimage_mono
      (preimage_firstFst_le h)) h₂ (formValue V x)).trans ?_
  rw [hx]
  exact (congrArg _ (map_zero _)).trans (map_zero _)

variable {K K' : Type u} [CommRing K] [CommRing K'] [Algebra K K']
  [Algebra K Γ((X ⊗ S).left, W)] [Algebra K' Γ((X ⊗ S').left, W')]
  [Algebra K Γ((X ⊗ S').left, W')] [IsScalarTower K K' Γ((X ⊗ S').left, W')]
  [Algebra Γ((X ⊗ S).left, W) Γ((X ⊗ S').left, W')]
  [IsScalarTower K Γ((X ⊗ S).left, W) Γ((X ⊗ S').left, W')]
  (happ : ∀ a, algebraMap Γ((X ⊗ S).left, W) Γ((X ⊗ S').left, W') a =
    (X ◁ q).left.appLE W W' h a)
  {θ : Ω[Γ((X ⊗ S).left, W)⁄K] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W)}
  {θ' : Ω[Γ((X ⊗ S').left, W')⁄K'] →+
    Γ((firstOver X ⊗ S').left, (firstFst X ▷ S').left ⁻¹ᵁ W')}

include happ in
/-- **The identifications of differentials commute with inverse images.** -/
theorem IsFormsMap.map_pullback (hθ : IsFormsMap θ) (hθ' : IsFormsMap θ')
    (ω : Ω[Γ((X ⊗ S).left, W)⁄K]) :
    θ' (KaehlerDifferential.map K K' Γ((X ⊗ S).left, W) Γ((X ⊗ S').left, W') ω) =
      (firstOver X ◁ q).left.appLE _ _ (preimage_firstFst_le h) (θ ω) := by
  have hcongr : ∀ {Z Y : Scheme.{u}} {f g : Z ⟶ Y} (_ : f = g) {U : Y.Opens} {U' : Z.Opens}
      (e : U' ≤ f ⁻¹ᵁ U) (e' : U' ≤ g ⁻¹ᵁ U) (a : Γ(Y, U)),
      f.appLE U U' e a = g.appLE U U' e' a := fun hfg _ _ e e' a => by subst hfg; rfl
  have hfst : ∀ a, (firstFst X ▷ S').left.appLE W' _ le_rfl ((X ◁ q).left.appLE W W' h a) =
      (firstOver X ◁ q).left.appLE _ _ (preimage_firstFst_le h)
        ((firstFst X ▷ S).left.appLE W _ le_rfl a) := fun a => by
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    exact hcongr (firstFst_whisker_exchange q) _ _ a
  have hsnd : ∀ a, (firstSnd X ▷ S').left.appLE W' _ (preimage_firstSnd_whisker W')
        ((X ◁ q).left.appLE W W' h a) =
      (firstOver X ◁ q).left.appLE _ _ (preimage_firstFst_le h)
        ((firstSnd X ▷ S).left.appLE W _ (preimage_firstSnd_whisker W) a) := fun a => by
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    exact hcongr (firstSnd_whisker_exchange q) _ _ a
  induction (span_range_derivation K Γ((X ⊗ S).left, W) ▸ Submodule.mem_top :
    ω ∈ Submodule.span Γ((X ⊗ S).left, W) (Set.range (D K Γ((X ⊗ S).left, W))))
    using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [KaehlerDifferential.map_D, hθ'.D_eq, hθ.D_eq, happ, map_sub, hfst, hsnd]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    rw [LinearMap.map_smul, ← algebraMap_smul Γ((X ⊗ S').left, W') a, hθ'.smul_eq, hx,
      hθ.smul_eq, map_mul, happ, hfst]

include happ hm in
/-- **Residues commuting with inverse images give pairings commuting with them.** -/
theorem IsFormsMap.residue_pullback (hθ : IsFormsMap θ) (hθ' : IsFormsMap θ')
    {ρ : Ω[Γ((X ⊗ S).left, W)⁄K] →ₗ[K] K} {ρ' : Ω[Γ((X ⊗ S').left, W')⁄K'] →ₗ[K'] K'}
    (hρ : ∀ ω, ρ' (KaehlerDifferential.map K K' Γ((X ⊗ S).left, W) Γ((X ⊗ S').left, W') ω) =
      algebraMap K K' (ρ ω))
    (s : Γ(P.associatedBundle V', W)) (x : Γ(formsModule P V, W))
    (μ : Γ(formsModule P' V, W'))
    (hμ : formValue V μ = ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map
      (homOfLE (preimage_firstFst_le h)).op (pullSection mN V (formValue V x)))
    (ω : Ω[Γ((X ⊗ S).left, W)⁄K]) (hω : θ ω = formPairing B hB W s x)
    (ω' : Ω[Γ((X ⊗ S').left, W')⁄K'])
    (hω' : θ' ω' = formPairing B hB W' ((P'.associatedBundle V').presheaf.map (homOfLE h).op
      (pullSection m V' s)) μ) :
    ρ' ω' = algebraMap K K' (ρ ω) := by
  rw [← hρ]
  refine congrArg ρ' (hθ'.injective ?_)
  rw [hθ.map_pullback h happ hθ', hω, hω', formPairing_pullback B hB m mN hm h s x μ hμ]

end AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
