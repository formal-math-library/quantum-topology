import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.BoxExtend
import Canon.Lemmas.LanglandsSpectral.HK.ComparisonOpen
import Canon.Lemmas.LanglandsSpectral.LS.Closed.InverseImageForms
import Canon.Lemmas.LanglandsSpectral.LS.Closed.NeighbourhoodPreimage
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.FormValues

/-!
# Inverse images span the forms with values in an associated bundle

Over the product of an affine open of the curve with an affine scheme of parameters the first
neighbourhood is affine, so after a change of affine parameters the sections of the inverse image
bundle are combinations, over the new constants, of inverse images.  A section minus the inverse
image of its value on the diagonal is the value of a one-form, and this splitting commutes with
inverse images.  So the one-forms are combinations of inverse images of one-forms.

## Main definitions

* `LanglandsSpectral.formPart`: the one-form part of a section on the neighbourhood.

## Main results

* `LanglandsSpectral.IsPullbackForm.mem_of_forall_smul_mem`
* `LanglandsSpectral.IsInverseImageForm.span_eq_top`: the forms on the overlap of two charts are
  spanned by inverse images.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
open AlgebraicGeometry.DetCohomology (box Total)

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

section Torsors

variable {S S' : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- The neighbourhood on the products with the parameters lies over that on the curve. -/
theorem preimage_neighbourhood (S : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) :
    (firstFst X ▷ S).left ⁻¹ᵁ (fst X S).left ⁻¹ᵁ U =
      (fst (firstOver X) S).left ⁻¹ᵁ (firstFst X).left ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, whiskerRight_fst, Over.comp_left,
    Scheme.Hom.comp_preimage]

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- Over affine parameters as well it is affine. -/
theorem isAffineOpen_neighbourhood [IsAffine S.left] (hU : IsAffineOpen U) :
    IsAffineOpen ((firstFst X ▷ S).left ⁻¹ᵁ (fst X S).left ⁻¹ᵁ U) := by
  rw [preimage_neighbourhood]
  have : IsAffineHom S.hom := inferInstance
  have : IsAffineHom (fst (firstOver X) S).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback (firstOver X).hom S.hom).flip this
  exact (isAffineOpen_firstNeighbourhood hU).preimage _

variable (q : S' ⟶ S) [IsAffine S'.left] (hU : IsAffineOpen U)

include hU in
omit [SmoothOfRelativeDimension 1 X.hom] in
/-- **The functions on the neighbourhood after a change of parameters** are sums of products of
new constants and inverse images. -/
theorem mem_closure_neighbourhood
    (c : Γ((firstOver X ⊗ S').left, (firstFst X ▷ S').left ⁻¹ᵁ (fst X S').left ⁻¹ᵁ U)) :
    c ∈ AddSubmonoid.closure {z | ∃ a g, z =
      (snd (firstOver X) S').left.appLE ⊤ _ le_top a *
        (firstOver X ◁ q).left.appLE ((firstFst X ▷ S).left ⁻¹ᵁ (fst X S).left ⁻¹ᵁ U) _
          (preimage_firstFst_le (preimage_fst_le_whiskerLeft q U)) g} := by
  let f : (firstOver X).left ⟶ Spec (CommRingCat.of k) := (firstOver X).hom
  have gen : ∀ (O : (Total f S').Opens) (_ : O = box f S' ((firstFst X).left ⁻¹ᵁ U) ⊤)
      (h₁ : O ≤ pullback.fst f S'.hom ⁻¹ᵁ (firstFst X).left ⁻¹ᵁ U) (c : Γ(Total f S', O)),
      c ∈ AddSubmonoid.closure {z | ∃ a g, z = (pullback.snd f S'.hom).appLE ⊤ O le_top a *
        (pullback.fst f S'.hom).appLE _ O h₁ g} := by
    rintro O rfl h₁ c
    let _ : Module k Γ((firstOver X).left, (firstFst X).left ⁻¹ᵁ U) :=
      Module.compHom _ (ClassicalLanglands.CurveBridge.constants f ((firstFst X).left ⁻¹ᵁ U))
    let _ : Module Γ(S'.left, ⊤) Γ(Total f S', box f S' ((firstFst X).left ⁻¹ᵁ U) ⊤) :=
      Module.compHom _ ((pullback.snd f S'.hom).appLE ⊤ _ 
        (AlgebraicGeometry.DetCohomology.box_le_preimage ((firstFst X).left ⁻¹ᵁ U) ⊤)).hom
    have hc := (AlgebraicGeometry.DetCohomology.isBaseChangeMap_appLE_fst (f := f) (S := S')
      (isAffineOpen_firstNeighbourhood hU)
      (isAffineOpen_top _)).span_range.ge (Submodule.mem_top (x := c))
    rw [← Submodule.mem_toAddSubmonoid, Submodule.span_eq_closure] at hc
    refine AddSubmonoid.closure_mono ?_ hc
    rintro _ ⟨a, -, _, ⟨g, rfl⟩, rfl⟩
    exact ⟨a, g, rfl⟩
  refine AddSubmonoid.closure_mono ?_ (gen _ ((preimage_neighbourhood S' U).trans ?_)
    (preimage_neighbourhood S' U).le c)
  · rintro _ ⟨a, g, rfl⟩
    refine ⟨a, (fst (firstOver X) S).left.appLE _ _ (preimage_neighbourhood S U).le g,
      congrArg _ (appLE_appLE_of_eq ?_ _ _ _ g).symm⟩
    rw [← Over.comp_left, whiskerLeft_fst]
    rfl
  · exact (inf_of_le_left le_top).symm

variable {q} {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S')}
  {V : FDComod.{u, u} k H} {m : MapOver (X ◁ q) P' P}

variable (P V) in
/-- A section on the neighbourhood minus the inverse image of its restriction to the diagonal. -/
def formPart (W : (X ⊗ S).left.Opens) :
    Γ((P.pullback (firstFst X ▷ S)).associatedBundle V, (firstFst X ▷ S).left ⁻¹ᵁ W) →+
      Γ((P.pullback (firstFst X ▷ S)).associatedBundle V, (firstFst X ▷ S).left ⁻¹ᵁ W) :=
  AddMonoidHom.id _ - (comparisonHom (MapOver.ofPullback P (firstFst X ▷ S)) V le_rfl).comp
    (comparisonHom (onDiagonal P) V (le_firstDiag_preimage W))

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- It is the identity on one-forms. -/
theorem formPart_formValue {W : (X ⊗ S).left.Opens} (x : Γ(formsModule P V, W)) :
    formPart P V W (formValue V x) = formValue V x := by
  have hx : comparisonHom (onDiagonal P) V (le_firstDiag_preimage W) (formValue V x) = 0 :=
    (congrArg ((P.associatedBundle V).presheaf.map (homOfLE (le_firstDiag_preimage W)).op)
      (ConcreteCategory.congr_hom (congrArg (fun φ => Scheme.Modules.Hom.app φ W)
        (kernel.condition ((Scheme.Modules.pushforward (firstFst X ▷ S).left).map
          (bundleComparison (onDiagonal P) V)))) x)).trans (map_zero _)
  show formValue V x - comparisonHom (MapOver.ofPullback P (firstFst X ▷ S)) V le_rfl
    (comparisonHom (onDiagonal P) V (le_firstDiag_preimage W) (formValue V x)) = _
  rw [hx, map_zero, sub_zero]

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- Its values are one-forms. -/
theorem exists_formValue_eq_formPart {W : (X ⊗ S).left.Opens}
    (y : Γ((P.pullback (firstFst X ▷ S)).associatedBundle V, (firstFst X ▷ S).left ⁻¹ᵁ W)) :
    ∃ x : Γ(formsModule P V, W), formValue V x = formPart P V W y := by
  have hle : (firstDiag X ▷ S).left ⁻¹ᵁ (firstFst X ▷ S).left ⁻¹ᵁ W ≤ W := by
    rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, firstDiag_whisker_fst]
    exact le_rfl
  let d := comparisonHom (onDiagonal P) V (le_firstDiag_preimage W)
  let p := comparisonHom (MapOver.ofPullback P (firstFst X ▷ S)) V
    (le_refl ((firstFst X ▷ S).left ⁻¹ᵁ W))
  have hdp : ∀ t, d (p t) = t := fun t => by
    refine (comparisonHom_res (onDiagonal P) V (le_firstDiag_preimage W) le_rfl
      (pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V t)).trans ?_
    refine (congrArg ((P.associatedBundle V).presheaf.map (homOfLE (le_firstDiag_preimage W)).op)
      (bundleComparison_section (MapOver.ofPullback P (firstFst X ▷ S)) (onDiagonal P)
        (onDiagonal_ofPullback P) V W hle t)).trans ?_
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact ConcreteCategory.congr_hom ((P.associatedBundle V).presheaf.map_id _) t
  have h₀ : pullSection (onDiagonal P) V (y - p (d y)) = 0 := by
    refine Scheme.Modules.res_injective_of_le (M := P.associatedBundle V)
      (le_firstDiag_preimage W) hle (Eq.trans ?_ (map_zero _).symm)
    show d (y - p (d y)) = 0
    rw [map_sub, hdp, sub_self]
  obtain ⟨x, hx⟩ := exists_formValueMap_eq S.left.toSpecΓ V (y - p (d y)) h₀
  exact ⟨((formsIso P S.left.toSpecΓ V).inv.hom.app (op W)).hom x, hx⟩

omit [IsAffine S'.left] [SmoothOfRelativeDimension 1 X.hom] in
/-- It commutes with inverse images. -/
theorem comparisonHom_formPart {W : (X ⊗ S).left.Opens} {W' : (X ⊗ S').left.Opens}
    (h : W' ≤ (X ◁ q).left ⁻¹ᵁ W)
    (y : Γ((P.pullback (firstFst X ▷ S)).associatedBundle V, (firstFst X ▷ S).left ⁻¹ᵁ W)) :
    comparisonHom (neighbourhoodMap q m) V (preimage_firstFst_le h) (formPart P V W y) =
      formPart P' V W' (comparisonHom (neighbourhoodMap q m) V (preimage_firstFst_le h) y) := by
  let n := neighbourhoodMap q m
  refine (map_sub _ _ _).trans (congrArg₂ (· - ·) rfl ?_)
  refine (comparisonHom_square V (MapOver.ofPullback P (firstFst X ▷ S)) n m
    (MapOver.ofPullback P' (firstFst X ▷ S')) (neighbourhoodMap_ofPullback m).symm le_rfl
      (preimage_firstFst_le h) h le_rfl
      (comparisonHom (onDiagonal P) V (le_firstDiag_preimage W) y)).trans
        (congrArg (comparisonHom (MapOver.ofPullback P' (firstFst X ▷ S')) V le_rfl) ?_)
  exact comparisonHom_square V (onDiagonal P) m n (onDiagonal P')
    (onDiagonal_neighbourhoodMap m).symm _ _ _ _ y

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- It is linear over the constants. -/
theorem formPart_smul {W : (X ⊗ S).left.Opens} (b : Γ(S.left, ⊤))
    (y : Γ((P.pullback (firstFst X ▷ S)).associatedBundle V, (firstFst X ▷ S).left ⁻¹ᵁ W)) :
    formPart P V W ((snd (firstOver X) S).left.appLE ⊤ ((firstFst X ▷ S).left ⁻¹ᵁ W) le_top b • y) =
      (snd (firstOver X) S).left.appLE ⊤ ((firstFst X ▷ S).left ⁻¹ᵁ W) le_top b •
        formPart P V W y := by
  refine Eq.trans ?_ (smul_sub _ _ _).symm
  refine congrArg₂ (· - ·) rfl ((congrArg
    (comparisonHom (MapOver.ofPullback P (firstFst X ▷ S)) V le_rfl)
      (comparisonHom_smul (onDiagonal P) V _ _ _)).trans
    ((comparisonHom_smul (MapOver.ofPullback P (firstFst X ▷ S)) V _ _ _).trans ?_))
  refine congrArg (fun z => z • comparisonHom (MapOver.ofPullback P (firstFst X ▷ S)) V le_rfl
    (comparisonHom (onDiagonal P) V (le_firstDiag_preimage W) y)) ((congrArg _
      (appLE_appLE_of_eq (h := (snd X S).left) ?_ _ _ le_top b)).trans
        (appLE_appLE_of_eq ?_ _ _ le_top b))
  · rw [← Over.comp_left, whiskerRight_snd]
  · rw [← Over.comp_left, whiskerRight_snd]

variable [IsAffine S.left] {A' : CommRingCat.{u}} (sA' : S'.left ⟶ Spec A') [IsIso sA']

include hU in
set_option maxHeartbeats 400000 in -- unifying the sections over the nested preimages is slow
omit [SmoothOfRelativeDimension 1 X.hom] in
/-- **Inverse images span the one-forms**: a subgroup with the multiples of all inverse images by
constants contains every one-form. -/
theorem IsPullbackForm.mem_of_forall_smul_mem
    (M : AddSubgroup Γ(formsModule P' V, (fst X S').left ⁻¹ᵁ U))
    (hM : ∀ (a : A') x ν, IsPullbackForm m (preimage_fst_le_whiskerLeft q U) x ν →
      bundleConstant sA' ((fst X S').left ⁻¹ᵁ U) a • ν ∈ M)
    (μ : Γ(formsModule P' V, (fst X S').left ⁻¹ᵁ U)) : μ ∈ M := by
  let W := (fst X S).left ⁻¹ᵁ U
  let W' := (fst X S').left ⁻¹ᵁ U
  let h : W' ≤ (X ◁ q).left ⁻¹ᵁ W := preimage_fst_le_whiskerLeft q U
  let pull := comparisonHom (neighbourhoodMap q m) V (preimage_firstFst_le h)
  have : IsIso sA'.appTop := inferInstanceAs (IsIso (Scheme.Γ.map sA'.op))
  have hgen : ∀ (a : Γ(S'.left, ⊤)) y, ∃ ν ∈ M, formValue V ν = formPart P' V W'
      ((snd (firstOver X) S').left.appLE ⊤ ((firstFst X ▷ S').left ⁻¹ᵁ W') le_top a • pull y) :=
      fun a y => by
    obtain ⟨a, rfl⟩ : ∃ a₀, Scheme.Modules.globalScalars sA' a₀ = a :=
      (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso A').inv ≫ sA'.appTop)).2 a
    obtain ⟨x, hx⟩ := exists_formValue_eq_formPart (P := P) (V := V) y
    obtain ⟨ν, hν⟩ := exists_pullbackForm (q := q) (m := m) (h := h) (W' := W') x
    refine ⟨bundleConstant sA' W' a • ν, hM a x ν hν, ?_⟩
    rw [formValue_smul, hν, hx, formPart_smul]
    refine congrArg₂ (· • ·) ?_ (comparisonHom_formPart h y)
    rw [show bundleConstant sA' W' a =
        (snd X S').left.appLE ⊤ W' le_top (Scheme.Modules.globalScalars sA' a) from rfl]
    refine appLE_appLE_of_eq ?_ _ _ _ _
    rw [← Over.comp_left, whiskerRight_snd]
  have key : ∀ z c, ∃ ν ∈ M, formValue V ν = formPart P' V W' (c • z) := fun z => by
    have hz := ((isBaseChangeMap_comparisonHom (neighbourhoodMap q m) V
      (isAffineOpen_neighbourhood hU)
      (isAffineOpen_neighbourhood hU) (preimage_firstFst_le h)).span_range).ge
        (Submodule.mem_top (x := z))
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, rfl⟩ := hz
      intro c
      have hc := mem_closure_neighbourhood q hU c
      induction hc using AddSubmonoid.closure_induction with
      | mem c hc =>
        obtain ⟨a, g, rfl⟩ := hc
        obtain ⟨ν, hν, e⟩ := hgen a (g • y)
        exact ⟨ν, hν, e.trans (congrArg _ ((congrArg (_ • ·)
          (comparisonHom_smul (neighbourhoodMap q m) V (preimage_firstFst_le h) g y)).trans
            (smul_smul _ _ _)))⟩
      | zero => exact ⟨0, M.zero_mem, (map_zero _).trans
        ((map_zero _).symm.trans (congrArg _ (zero_smul _ _).symm))⟩
      | add c e _ _ hc he =>
        obtain ⟨ν, hν, hc⟩ := hc
        obtain ⟨ω, hω, he⟩ := he
        exact ⟨ν + ω, M.add_mem hν hω, (map_add _ _ _).trans
          ((congrArg₂ (· + ·) hc he).trans ((map_add _ _ _).symm.trans
            (congrArg _ (add_smul c e _).symm)))⟩
    | zero => exact fun c => ⟨0, M.zero_mem, (map_zero _).trans
      ((map_zero _).symm.trans (congrArg _ (smul_zero c).symm))⟩
    | add y z _ _ hy hz =>
      intro c
      obtain ⟨ν, hν, hy⟩ := hy c
      obtain ⟨ω, hω, hz⟩ := hz c
      exact ⟨ν + ω, M.add_mem hν hω, (map_add _ _ _).trans
        ((congrArg₂ (· + ·) hy hz).trans ((map_add _ _ _).symm.trans
          (congrArg _ (smul_add c y z).symm)))⟩
    | smul r z _ hz =>
      intro c
      rw [smul_smul]
      exact hz (c * r)
  obtain ⟨ν, hν, e⟩ := key (formValue V μ) 1
  obtain rfl : ν = μ := by
    refine formValue_injective V W' (e.trans ?_)
    rw [one_smul, formPart_formValue]
  exact hν

end Torsors

variable {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  (C : ClassicalLanglands.Picard.TwoChartCover X.hom) (V : FDComod.{u, u} k H)

/-- **Inverse images span the forms on the overlap.** -/
theorem IsInverseImageForm.span_eq_top (m : A ⟶ A') :
    Submodule.span (CommRingCat.of A'.toBunPoint.algebra)
      {μ : overlapForms C V A' | ∃ x, IsInverseImageForm C V m x μ} = ⊤ := by
  refine top_le_iff.1 fun μ _ => ?_
  have : IsAffine ((algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).left :=
    inferInstanceAs (IsAffine (Spec _))
  have : IsAffine ((algSpec (CommRingCat.of k)).obj (op A'.toBunPoint.algebra)).left :=
    inferInstanceAs (IsAffine (Spec _))
  let T := Submodule.span (CommRingCat.of A'.toBunPoint.algebra)
    {μ : overlapForms C V A' | ∃ x, IsInverseImageForm C V m x μ}
  let i : Γ(formsModule A'.toBunPoint.torsor V,
      (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ (C.U₀ ⊓ C.U₁)) →+ overlapForms C V A' :=
    AddMonoidHom.mk' (fun ν => ν) fun _ _ => rfl
  have : @IsIso Scheme _ ((algSpec (CommRingCat.of k)).obj (op A'.toBunPoint.algebra)).left
      (Spec (CommRingCat.of A'.toBunPoint.algebra)) (𝟙 _) :=
    inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of A'.toBunPoint.algebra))))
  exact IsPullbackForm.mem_of_forall_smul_mem
    (q := (algSpec (CommRingCat.of k)).map m.toBunHom.map.op)
    (U := C.U₀ ⊓ C.U₁) (m := m.toBunHom.torsor) (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t)
    (A' := CommRingCat.of A'.toBunPoint.algebra) (𝟙 _) (T.toAddSubgroup.comap i)
    (fun a x ν hν => T.smul_mem a (Submodule.subset_span ⟨x, hν⟩)) μ

end LanglandsSpectral

end
