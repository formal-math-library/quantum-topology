import Canon.Lemmas.LanglandsSatake.Convolution.RepresentingClasses
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyPartsFactor
import Canon.Lemmas.LanglandsSatake.Fibre.FibreBaseChange
import Canon.Lemmas.LanglandsSatake.Fibre.PushforwardParts
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic

/-!
# One class from the module of a family to that of a fibre

Let `f : S ⟶ T` be smooth with fibre `f₀ : S₀ ⟶ T₀` along closed immersions, the relative
dimensions of `f₀` being those of `f`, `Ψ` a family of classes by codimension out of `f^* L` into
`K` and `e` a class of degree one of the fibre of `K`.  When `N`, the lowest cohomology of the
direct image of the fibre, carries a universal family `ψ` by codimension and `L` has no map to its
next cohomology, one class of degree one from `L` to `N` followed by `ψ` is `Ψ` followed by `e`.
The fibres enter through exact functors with exchange `θ` which agree with the direct images on
holonomic modules, as the images of slices do.

## Main results

* `LanglandsSatake.preimage_codimensionLocus_of_square`: the parts of the fibre.
* `LanglandsSatake.exists_jointFactor_codimension`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory CategoryTheory.Abelian

noncomputable section

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts

section Parts

/-- **The parts of a fibre** are the preimages of those of the family, when the inclusions of the
fibres in the source and in the target lower the dimensions by the same number. -/
theorem preimage_codimensionLocus_of_square {k : Type u} [Field k]
    {X Y X₀ Y₀ : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth X₀.hom]
    [Smooth Y₀.hom] (f : X ⟶ Y) (f₀ : X₀ ⟶ Y₀) (γ : X₀ ⟶ X) (ι : Y₀ ⟶ Y) (h : γ ≫ f = f₀ ≫ ι)
    (c : ℕ) (hγ : ∀ m x, x ∈ dimensionLocus X₀ m → γ.left x ∈ dimensionLocus X (m + c))
    (hι : ∀ m y, y ∈ dimensionLocus Y₀ m → ι.left y ∈ dimensionLocus Y (m + c)) (δ n : ℕ) :
    γ.left ⁻¹ᵁ codimensionLocus f δ n = codimensionLocus f₀ δ n := by
  rw [codimensionLocus_eq_relativeDimensionPart, codimensionLocus_eq_relativeDimensionPart]
  refine TopologicalSpace.Opens.ext (Set.ext fun x => ?_)
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X₀) x
  obtain ⟨l, hl⟩ := exists_mem_dimensionLocus (X := Y₀) (f₀.left x)
  have hx : f.left (γ.left x) = ι.left (f₀.left x) :=
    congrArg (fun e : X₀ ⟶ Y => e.left x) h
  show γ.left x ∈ relativeDimensionPart f _ ↔ x ∈ relativeDimensionPart f₀ _
  rw [mem_relativeDimensionPart_iff f (hγ m x hm) (hx ▸ hι l _ hl),
    mem_relativeDimensionPart_iff f₀ hm hl]
  omega

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] (f : X ⟶ Y) (δ : ℕ)

/-- A part of another relative dimension dies on that of the classes of codimension `n`. -/
theorem clopenProjection_codimensionLocus_comp_unit {n : ℕ} {r : ℤ} (h : r - δ ≠ n)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (clopenProjection _ (isClosed_codimensionLocus f δ n)).app M ≫
      (extendFromOpenUnit (relativeDimensionPart f r) (differentialOperatorSheaf X)).app M = 0 := by
  let W := relativeDimensionPart f r
  have hW : IsClosed (W : Set X.left) := isClosed_relativeDimensionPart f r
  have hd : codimensionLocus f δ n ⊓ W = ⊥ := by
    rw [codimensionLocus_eq_relativeDimensionPart]
    exact pairwise_disjoint_relativeDimensionPart f fun e => h (by omega)
  have e : (clopenProjection _ (isClosed_codimensionLocus f δ n)).app M ≫
      (clopenProjection _ hW).app M = 0 := by
    rw [← NatTrans.comp_app, clopenProjection_comp,
      clopenProjection_congr hd _ (by rw [TopologicalSpace.Opens.coe_bot]; exact isClosed_empty),
      clopenProjection_bot]
    rfl
  rw [← clopenProjection_unit hW M]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans zero_comp)

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- A class of one degree after a family by codimension lives one degree higher on each part. -/
theorem gradedComp_gradedSingle_mem_parts {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {K Q : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {Ψ : ∀ n, Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) K n}
    (hΨ : Ψ ∈ codimensionClasses f δ M K) (e : Ext K Q 1) :
    gradedComp Ψ (gradedSingle e) ∈ partsClasses (partBicone (isClosed_relativeDimensionIndex f)
      (pairwise_disjoint_relativeDimensionIndex f) Q) (fun r => r.1 - (δ : ℤ) + 1)
        ((transferBimodule f).sheafTensorOnSheaves.obj M) := by
  intro n r h
  change (gradedComp Ψ (gradedSingle e) n).comp (Ext.mk₀ ((extendFromOpenUnit
    (relativeDimensionPart f r.1) (differentialOperatorSheaf X)).app Q)) (add_zero n) = 0
  match n with
  | 0 => rw [gradedComp_gradedSingle_eq_zero _ _ one_pos, Ext.zero_comp]
  | m + 1 =>
    rw [gradedComp_gradedSingle, ← mem_codimensionClasses_iff_post.1 hΨ m,
      Ext.comp_assoc_of_second_deg_zero, mk₀_clopenProjection_comp,
      Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    refine (congrArg (fun t => (Ψ m).comp (e.comp (Ext.mk₀ t) (add_zero 1)) rfl)
      (clopenProjection_codimensionLocus_comp_unit f δ (n := m) (r := r.1)
        (fun hm => h (show r.1 - (δ : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega)) Q)).trans ?_
    exact (congrArg (fun t => (Ψ m).comp t rfl) (by rw [Ext.mk₀_zero, Ext.comp_zero])).trans
      (Ext.comp_zero _ _ _ _ _)

variable [CharZero k] {X₀ Y₀ : Over (Spec (CommRingCat.of k))} [Smooth X₀.hom] [Smooth Y₀.hom]
  (f₀ : X₀ ⟶ Y₀) (g : X₀ ⟶ X) [IsClosedImmersion g.left]
  (G : SheafOfModules.{u} (differentialOperatorSheaf X₀) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X)) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X₀))]
  {A : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {A₀ : SheafOfModules.{u} (differentialOperatorSheaf Y₀)}
  {K₀ : SheafOfModules.{u} (differentialOperatorSheaf X₀)}

/-- A family on a fibre whose image under a functor that agrees with the direct image on the parts
has the degrees of the parts is one by codimension, when the functor is injective on classes. -/
theorem mem_codimensionClasses_of_pushforward
    (hparts : ∀ n, g.left ⁻¹ᵁ codimensionLocus f δ n = codimensionLocus f₀ δ n)
    {φ : ∀ n, Ext ((transferBimodule f₀).sheafTensorOnSheaves.obj A₀) K₀ n}
    (hinj : ∀ n, Function.Injective
      fun z : Ext ((transferBimodule f₀).sheafTensorOnSheaves.obj A₀) K₀ n =>
        z.mapExactFunctor G)
    (hG : ∀ W : X₀.left.Opens, IsClosed (W : Set X₀.left) →
      Nonempty (G.obj ((extendFromOpen W (differentialOperatorSheaf X₀)).obj K₀) ≅
        (pushforwardDModule g).obj ((extendFromOpen W (differentialOperatorSheaf X₀)).obj K₀)))
    (θ : (transferBimodule f).sheafTensorOnSheaves.obj A ≅
      G.obj ((transferBimodule f₀).sheafTensorOnSheaves.obj A₀))
    [Fintype {r : ℤ // relativeDimensionPart f r ≠ ⊥}]
    (hφ : gradedMap G φ ∈ partsClasses
      (partBicone (isClosed_relativeDimensionIndex f) (pairwise_disjoint_relativeDimensionIndex f)
        (G.obj K₀)) (fun r => r.1 - (δ : ℤ))
          (G.obj ((transferBimodule f₀).sheafTensorOnSheaves.obj A₀))) :
    φ ∈ codimensionClasses f₀ δ A₀ K₀ := by
  refine mem_codimensionClasses_iff_post.2 fun n => ?_
  have hfix := (mem_codimensionClasses_iff_partsClasses (f := f) (δ := δ) (M := A)
    (x := gradedPre θ.hom (gradedMap G φ))).2 fun n r h =>
      (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n)).trans
        ((congrArg (fun t => (Ext.mk₀ θ.hom).comp t (zero_add n)) (hφ n r h)).trans
          (Ext.comp_zero _ _ _ _ _))
  have h₂ := congrArg (fun t => (Ext.mk₀ θ.inv).comp t (zero_add n))
    (mem_codimensionClasses_iff_post.1 hfix n)
  simp only [gradedPre, gradedMap, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    Iso.inv_hom_id, Ext.mk₀_id_comp] at h₂
  have hcl : IsClosed ((g.left ⁻¹ᵁ codimensionLocus f δ n : X₀.left.Opens) : Set X₀.left) :=
    (isClosed_codimensionLocus f δ n).preimage g.left.continuous
  have h₃ := clopenProjection_comp_of_map g G (isClosed_codimensionLocus f δ n) hcl hG (hinj n) h₂
  rw [clopenProjection_congr (hparts n) hcl (isClosed_codimensionLocus f₀ δ n)] at h₃
  exact h₃

end Parts

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {S S₀ T T₀ : SmoothVariety k} (f : S ⟶ T) (f₀ : S₀ ⟶ T₀) (γ : S₀ ⟶ S) (ι : T₀ ⟶ T)
  [Smooth S.obj.hom] [Smooth S₀.obj.hom] [Smooth T.obj.hom] [Smooth T₀.obj.hom]
  [CompactSpace S.obj.left] [Smooth f.hom.left]
  [IsClosedImmersion (toSchemeHom γ)] [IsClosedImmersion (toSchemeHom ι)]
  (hsq : γ ≫ f = f₀ ≫ ι)
  [PreservesFiniteLimits (modulePullback f.hom)] [PreservesFiniteColimits (modulePullback f.hom)]
  (i : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf T.obj))
  (i' : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf S.obj))
  [i'.Additive] [PreservesFiniteLimits i'] [PreservesFiniteColimits i']
  (θ : i ⋙ modulePullback f.hom ≅ modulePullback f₀.hom ⋙ i')
  (hi' : ∀ M, IsHolonomicDModule M →
    Nonempty (i'.obj M ≅ (pushforwardDModule γ.hom).obj M))
  (δ : ℕ) (hparts : ∀ n, γ.hom.left ⁻¹ᵁ codimensionLocus f.hom δ n = codimensionLocus f₀.hom δ n)
  {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)} (hK₀ : IsHolonomicDModule K₀)
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  [((directImage f₀.hom).obj ((singleFunctor _ 0).obj K₀)).IsGE (-(δ : ℤ))]
  (eN : (homologyFunctor _ (-(δ : ℤ))).obj
    ((directImage f₀.hom).obj ((singleFunctor _ 0).obj K₀)) ≅ N)
  (eι : Nonempty (i.obj N ≅ (pushforwardDModule ι.hom).obj N))
  {ψ : ∀ n, Ext ((modulePullback f₀.hom).obj N) K₀ n}
  (hψ : ∀ φ ∈ codimensionClasses f₀.hom δ N K₀,
    ∃ g : N ⟶ N, gradedPre ((modulePullback f₀.hom).map g) ψ = φ)
  (hγ : ∀ n, Function.Bijective fun φ : Ext ((modulePullback f₀.hom).obj N) K₀ n =>
    φ.mapExactFunctor i')
  {L : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
  (hL : ∀ g : L ⟶ (pushforwardDModule ι.hom).obj ((homologyFunctor _ (-(δ : ℤ) + 1)).obj
    ((directImage f₀.hom).obj ((singleFunctor _ 0).obj K₀))), g = 0)
  {K : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
  {Ψ : ∀ n, Ext ((modulePullback f.hom).obj L) K n} (hΨ : Ψ ∈ codimensionClasses f.hom δ L K)
  (e : Ext K (i'.obj K₀) 1)

include hsq hparts hK₀ hi' eN eι hψ hγ hL hΨ in
/-- **One class from the module of a family to that of a fibre.** -/
theorem exists_jointFactor_codimension :
    ∃ g : Ext L (i.obj N) 1, ∀ n, (Ψ n).comp e (add_comm n 1) =
      ((g.mapExactFunctor (modulePullback f.hom)).comp (Ext.mk₀ (θ.hom.app N)) (add_zero 1)).comp
        ((ψ n).mapExactFunctor i') rfl := by
  classical
  have P : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := P)
  have : IsClosedImmersion γ.hom.left := ‹IsClosedImmersion (toSchemeHom γ)›
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf S.obj)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf S.obj)
  have hflat := isStalkFlat_transferBimodule f.hom
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  let κ := {r : ℤ // relativeDimensionPart f.hom r ≠ ⊥}
  let : Fintype κ := (finite_relativeDimensionPart_ne_bot f.hom).fintype
  let adj₀ : (transferBimodule f.hom).sheafTensorOnSheaves ⊣ (transferBimodule f.hom).sheafHom :=
    (transferBimodule f.hom).sheafTensorAdjunction
  let adj := adj₀.mapDerivedCategory
  obtain ⟨eK⟩ := hi' K₀ hK₀
  obtain ⟨d⟩ : Nonempty ((directImage f.hom).obj ((singleFunctor _ 0).obj
      ((pushforwardDModule γ.hom).obj K₀)) ≅
        (directImage f.hom).obj ((singleFunctor _ 0).obj (i'.obj K₀))) :=
    ⟨(directImage f.hom).mapIso ((singleFunctor _ 0).mapIso eK.symm)⟩
  obtain ⟨E, -⟩ := exists_kInjectiveDerived_parts_iso f.hom (δ : ℤ) (κ := κ)
    (r := (Subtype.val : κ → ℤ)) Subtype.val_injective fun i hi => ⟨⟨i, hi⟩, rfl⟩
  have hc : ⨆ a : κ, relativeDimensionPart f.hom a.1 = ⊤ :=
    eq_top_iff.2 fun y hy => by
      obtain ⟨r, hr⟩ :=
        TopologicalSpace.Opens.mem_iSup.1 ((iSup_relativeDimensionPart f.hom).ge hy)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨r, fun e => Set.notMem_empty y
        ((TopologicalSpace.Opens.coe_bot (α := S.obj.left)) ▸ e ▸ hr)⟩, hr⟩
  let bQ := partBicone (isClosed_relativeDimensionIndex f.hom)
    (pairwise_disjoint_relativeDimensionIndex f.hom) (i'.obj K₀)
  let D := (directImage f.hom).obj ((singleFunctor _ 0).obj (i'.obj K₀))
  have := isGE_directImage_fibre P I f f₀ γ ι hsq hK₀ (-(δ : ℤ)) inferInstance
  have hD : D.IsGE (-(δ : ℤ)) := TStructure.t.isGE_of_iso d _
  have : (D⟦-(δ : ℤ)⟧).IsGE 0 := TStructure.t.isGE_shift D (-(δ : ℤ)) (-(δ : ℤ)) 0 (by omega)
  have := TStructure.t.isGE_of_iso (E (i'.obj K₀)).symm 0
  let sh := (homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf T.obj)) 0).shiftIso
    (-(δ : ℤ))
  obtain ⟨t₀⟩ := nonempty_homology_directImage_fibre_iso P I f f₀ γ ι hsq hK₀ (-(δ : ℤ))
  obtain ⟨t₁⟩ := nonempty_homology_directImage_fibre_iso P I f f₀ γ ι hsq hK₀ (-(δ : ℤ) + 1)
  let e₀ := (homologyFunctor _ 0).mapIso (E (i'.obj K₀)) ≪≫ (sh 0 (-(δ : ℤ)) (by omega)).app D ≪≫
    (homologyFunctor _ _).mapIso d.symm ≪≫ t₀ ≪≫ (pushforwardDModule ι.hom).mapIso eN ≪≫
    eι.some.symm
  let e₁ := (homologyFunctor _ 1).mapIso (E (i'.obj K₀)) ≪≫
    (sh 1 (-(δ : ℤ) + 1) (by omega)).app D ≪≫ (homologyFunctor _ _).mapIso d.symm ≪≫ t₁
  refine exists_jointFactor_parts i (modulePullback f.hom)
    (modulePullback f₀.hom) i' θ adj (K₀ := K₀) (π := bQ.π) (ι := bQ.ι)
    (hιπ := bQ.ι_π) (isBilimitPartBicone (isClosed_relativeDimensionIndex f.hom)
      (pairwise_disjoint_relativeDimensionIndex f.hom) hc (i'.obj K₀))
    (fun a : κ => a.1 - (δ : ℤ)) ⟨e₀⟩
    (fun n => (hγ n).2) (fun φ hφ => hψ φ ?_)
    (fun g => (cancel_mono e₁.hom).1 ((hL _).trans zero_comp.symm)) Ψ e
    (gradedComp_gradedSingle_mem_parts f.hom δ hΨ e)
  refine mem_codimensionClasses_of_pushforward f.hom δ f₀.hom γ.hom i' hparts (fun n => (hγ n).1)
    (fun W hW => hi' _ ?_) (θ.app N) hφ
  have : IsClosedImmersion W.ι := IsClosedImmersion.of_isPreimmersion W.ι (by
    rw [Scheme.Opens.range_ι]; exact hW)
  exact isHolonomicDModule_extendFromOpen W hK₀

end LanglandsSatake

end
