import Canon.Lemmas.ClassicalLanglands.ChernClass.FrameSplitting
import Canon.Lemmas.ClassicalLanglands.ChernClass.TwoCharts
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Locality
import Canon.Lemmas.LanglandsSatake.Pinning.AugmentationPullback
import Canon.Lemmas.LanglandsSatake.Pinning.SupportedGlue

/-!
# The inverse image of the logarithmic extension of a line bundle

Let `f : X ⟶ Y` be a morphism of smooth schemes, `L` and `L'` line bundles on `Y` and `X` and
`φ : L ⟶ f_* L'` a map that takes frames to frames. Then the logarithmic extension of `L` stays
exact under inverse image, and that of `L'` maps to it: over the preimage of an open with a frame
both are split, and the transitions correspond by the chain rule for `dlog`.

## Main results

* `LanglandsSatake.shortExact_map_logSequence`: exactness.
* `LanglandsSatake.exists_logSequence_hom`: the map of the extensions.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule sectionOperatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth Y.hom]

/-- **The inverse image keeps the logarithmic extension of a line bundle short exact.** -/
theorem shortExact_map_logSequence {L : Y.left.Modules} (hL : HasFrames L) :
    ((logSequence Y L).map (transferBimodule f).sheafTensorOnSheaves).ShortExact := by
  refine shortExact_map_transferPullback f (logSequence_shortExact Y L hL) fun y => ?_
  obtain ⟨U, hy, e, he⟩ := hL y
  have hι : Function.Bijective
      (stalkFunctionMap (sectionsSupportedInι (augmentationIdeal Y) U) y) :=
    (ConcreteCategory.isIso_iff_bijective _).1
      (isIso_stalkAb_sectionsSupportedInι (augmentationIdeal Y) hy)
  refine ⟨stalkFunctionMap (frameSplitting he) y ∘ₗ (LinearEquiv.ofBijective _ hι).symm.toLinearMap,
    LinearMap.ext fun t => ?_⟩
  obtain ⟨s, rfl⟩ := (LinearEquiv.ofBijective _ hι).surjective t
  show stalkFunctionMap (logExtensionToAugmentation Y L) y (stalkFunctionMap (frameSplitting he) y
    ((LinearEquiv.ofBijective _ hι).symm ((LinearEquiv.ofBijective _ hι) s))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact (ConcreteCategory.congr_hom (((stalkAb (differentialOperatorSheaf Y) y).map_comp
    (frameSplitting he) (logExtensionToAugmentation Y L)).symm.trans
      (congrArg _ (frameSplitting_comp he))) s)

section Supported

variable (U : Y.left.Opens)

theorem isIso_stalkAb_map_sectionsSupportedInι {x : X.left} (hx : x ∈ f.left ⁻¹ᵁ U) :
    IsIso ((stalkAb (differentialOperatorSheaf X) x).map
      ((transferBimodule f).sheafTensorOnSheaves.map
        (sectionsSupportedInι (augmentationIdeal Y) U))) :=
  isIso_stalkAb_map_transferPullback f _ x ((ConcreteCategory.isIso_iff_bijective _).1
    (isIso_stalkAb_sectionsSupportedInι (augmentationIdeal Y) (U := U) (x := f.left x) hx))

instance mono_map_sectionsSupportedInι : Mono ((transferBimodule f).sheafTensorOnSheaves.map
    (sectionsSupportedInι (augmentationIdeal Y) U)) := by
  refine Preadditive.mono_of_cancel_zero _ fun g hg => hom_ext_stalkAb fun x => ?_
  have : Mono ((stalkAb (differentialOperatorSheaf X) x).map
      ((transferBimodule f).sheafTensorOnSheaves.map
        (sectionsSupportedInι (augmentationIdeal Y) U))) := by
    by_cases hx : x ∈ f.left ⁻¹ᵁ U
    · have := isIso_stalkAb_map_sectionsSupportedInι f U hx
      infer_instance
    · have :
          Subsingleton (StalkModule Y (sectionsSupportedIn (augmentationIdeal Y) U) (f.left x)) :=
        AddCommGrpCat.subsingleton_of_isZero
          (isZero_stalkAb_sectionsSupportedIn (augmentationIdeal Y) (U := U) (x := f.left x) hx)
      exact (AddCommGrpCat.mono_iff_injective _).2 (injective_stalkAb_map_transferPullback f _ x 0
        (LinearMap.ext fun _ => Subsingleton.elim _ _))
  rw [Functor.map_zero, ← cancel_mono ((stalkAb (differentialOperatorSheaf X) x).map
    ((transferBimodule f).sheafTensorOnSheaves.map
      (sectionsSupportedInι (augmentationIdeal Y) U))), zero_comp, ← Functor.map_comp, hg,
    Functor.map_zero]

theorem isIso_sectionsSupportedInMap_map_ι : IsIso (sectionsSupportedInMap
    ((transferBimodule f).sheafTensorOnSheaves.map
      (sectionsSupportedInι (augmentationIdeal Y) U)) (f.left ⁻¹ᵁ U)) :=
  isIso_sectionsSupportedInMap_of_stalks _ fun _ hx => isIso_stalkAb_map_sectionsSupportedInι f U hx

/-- The chain rule map on the operators supported in the preimage of an open, with values in the
inverse image of those supported in the open. -/
def supportedPullback :
    sectionsSupportedIn (augmentationIdeal X) (f.left ⁻¹ᵁ U) ⟶
      transferPullback f (sectionsSupportedIn (augmentationIdeal Y) U) :=
  sectionsSupportedInMap (augmentationPullback f) _ ≫
    @inv _ _ _ _ _ (isIso_sectionsSupportedInMap_map_ι f U) ≫ sectionsSupportedInι _ _

theorem supportedPullback_comp :
    supportedPullback f U ≫ (transferBimodule f).sheafTensorOnSheaves.map
        (sectionsSupportedInι (augmentationIdeal Y) U) =
      sectionsSupportedInι (augmentationIdeal X) (f.left ⁻¹ᵁ U) ≫ augmentationPullback f := by
  have := isIso_sectionsSupportedInMap_map_ι f U
  rw [supportedPullback, Category.assoc, Category.assoc, ← sectionsSupportedInMap_ι,
    IsIso.inv_hom_id_assoc, sectionsSupportedInMap_ι]

theorem supportedPullback_ofLE {V : Y.left.Opens} (h : U ≤ V)
    (h' : f.left ⁻¹ᵁ U ≤ f.left ⁻¹ᵁ V) :
    sectionsSupportedInOfLE (augmentationIdeal X) h' ≫ supportedPullback f V =
      supportedPullback f U ≫ (transferBimodule f).sheafTensorOnSheaves.map
        (sectionsSupportedInOfLE (augmentationIdeal Y) h) := by
  rw [← cancel_mono ((transferBimodule f).sheafTensorOnSheaves.map
    (sectionsSupportedInι (augmentationIdeal Y) V)), Category.assoc, supportedPullback_comp,
    ← Category.assoc, sectionsSupportedInOfLE_ι, Category.assoc, ← Functor.map_comp,
    sectionsSupportedInOfLE_ι, supportedPullback_comp]

/-- The chain rule for the operators supported in an open. -/
theorem supportedPullback_vectorField {T : Y.left.Opens} (hT : IsAffineOpen T) {n : ℕ}
    (c : CoordinateSystem k Γ(Y.left, T) (Fin n)) (hTU : T ≤ U) {A : X.left.Opens}
    (h : A ≤ f.left ⁻¹ᵁ T) (hA : A ≤ f.left ⁻¹ᵁ U) {v : differentialOperatorsOn X A}
    (hv : IsVectorField v) :
    (supportedPullback f U).val.app (op A) (vectorFieldSection hA hv) =
      ∑ l, functionSMul (transferPullback f (sectionsSupportedIn (augmentationIdeal Y) U))
        (v.1 ⟨A, le_rfl⟩ (pullbackSections f h (c.coord l)))
        (transferUnitOn f (sectionsSupportedIn (augmentationIdeal Y) U) h
          (vectorFieldSection hTU (v := (differentialFrameOn Y hT c).op l)
            fun W => isVectorField_restrictOperators_op hT c (le_refl T) l W)) := by
  let j := (transferBimodule f).sheafTensorOnSheaves.map
    (sectionsSupportedInι (augmentationIdeal Y) U)
  refine app_injective_of_mono j A ?_
  refine (congrArg (fun ψ : sectionsSupportedIn (augmentationIdeal X) (f.left ⁻¹ᵁ U) ⟶
      transferPullback f (augmentationIdeal Y) => ψ.val.app (op A) (vectorFieldSection hA hv))
    (supportedPullback_comp f U)).trans ?_
  refine (augmentationPullback_vectorField f hT c h hv).trans ?_
  refine Eq.trans ?_ (map_sum (j.val.app (op A)).hom _ _).symm
  refine Finset.sum_congr rfl fun l _ => ?_
  let z : DSections (sectionsSupportedIn (augmentationIdeal Y) U) T :=
    vectorFieldSection hTU (v := (differentialFrameOn Y hT c).op l)
      fun W => isVectorField_restrictOperators_op hT c (le_refl T) l W
  refine Eq.trans ?_ ((j.val.app (op A)).hom.map_smul
    (mulOn X A (v.1 ⟨A, le_rfl⟩ (pullbackSections f h (c.coord l))))
    (transferUnitOn f (sectionsSupportedIn (augmentationIdeal Y) U) h z)).symm
  exact congrArg (functionSMul (transferPullback f (augmentationIdeal Y))
      (v.1 ⟨A, le_rfl⟩ (pullbackSections f h (c.coord l))))
    (transferPullback_map_transferUnitOn f (sectionsSupportedInι (augmentationIdeal Y) U) h z).symm

end Supported

variable {L : Y.left.Modules} {L' : X.left.Modules}
  (φ : L ⟶ (Scheme.Modules.pushforward f.left).obj L')

omit [Smooth Y.hom] [CharZero k] in
/-- A change of frame below gives the change of frame above by the pulled back function. -/
theorem map_frame_eq_smul {U V T : Y.left.Opens} {eU : Γ(L, U)} {eV : Γ(L, V)} (hTU : T ≤ U)
    (hTV : T ≤ V) (g : Γ(Y.left, T))
    (hg : L.presheaf.map (homOfLE hTV).op eV = g • L.presheaf.map (homOfLE hTU).op eU)
    {A : X.left.Opens} (h : A ≤ f.left ⁻¹ᵁ T) (hAU : A ≤ f.left ⁻¹ᵁ U) (hAV : A ≤ f.left ⁻¹ᵁ V) :
    L'.presheaf.map (homOfLE hAV).op (φ.app V eV) =
      pullbackSections f h g • L'.presheaf.map (homOfLE hAU).op (φ.app U eU) := by
  have hnat : ∀ {W : Y.left.Opens} (hT : T ≤ W) (hA : A ≤ f.left ⁻¹ᵁ W) (z : Γ(L, W)),
      L'.presheaf.map (homOfLE hA).op (φ.app W z) =
        L'.presheaf.map (homOfLE h).op (φ.app T (L.presheaf.map (homOfLE hT).op z)) := by
    intro W hT hA z
    refine Eq.trans ?_ (congrArg (L'.presheaf.map (homOfLE h).op)
      (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hT).op) z)).symm
    exact (map_map_sections ((Opens.map f.left.base).map (homOfLE hT)).le h (φ.app W z)).symm
  rw [hnat hTV hAV eV, hnat hTU hAU eU, hg]
  refine (congrArg (L'.presheaf.map (homOfLE h).op) (Scheme.Modules.Hom.app_smul φ g _)).trans ?_
  refine (Scheme.Modules.map_smul L' (homOfLE h) ((f.left.app T).hom g) _).trans ?_
  rfl

variable [Smooth X.hom]

/-- **The transition of two frames pulls back to that of their images.** -/
theorem supportedPullback_frameTransition (hL : HasFrames L) (hL' : HasFrames L')
    {U V : Y.left.Opens} {eU : Γ(L, U)} {eV : Γ(L, V)} (heU : IsFrame L eU) (heV : IsFrame L eV)
    {eU' : Γ(L', f.left ⁻¹ᵁ U)} {eV' : Γ(L', f.left ⁻¹ᵁ V)} (hU : φ.app U eU = eU')
    (hV : φ.app V eV = eV') (heU' : IsFrame L' eU') (heV' : IsFrame L' eV') :
    supportedPullback f (U ⊓ V) ≫
        (transferBimodule f).sheafTensorOnSheaves.map (frameTransition heU hL heV) =
      frameTransition heU' hL' heV' ≫ (transferPullbackEvalIso f).inv := by
  subst hU hV
  refine (Iso.eq_comp_inv _).2 ?_
  refine augmentation_hom_ext fun x hx => ?_
  obtain ⟨T, hxT, hTle, hT, n, ⟨c⟩⟩ :=
    exists_coordinateSystem_le (Y := Y) (show f.left x ∈ U ⊓ V from hx)
  refine ⟨f.left ⁻¹ᵁ T, hxT, fun A hA h hAW v hv => ?_⟩
  obtain ⟨g, hg⟩ := IsFrame.exists_unit (heU.map (hTle.trans inf_le_left))
    (heV.map (hTle.trans inf_le_right))
  let g' : Γ(X.left, A)ˣ := Units.map (pullbackSections f h : Γ(Y.left, T) →* Γ(X.left, A)) g
  have hg' := map_frame_eq_smul f φ (hTle.trans inf_le_left) (hTle.trans inf_le_right)
    (g : Γ(Y.left, T)) hg h (fun _ hy => (hAW hy).1) (fun _ hy => (hAW hy).2)
  have hv' : ∀ a b, (operatorAt v ⟨A, hA⟩ le_rfl).1 (a * b) =
      a * (operatorAt v ⟨A, hA⟩ le_rfl).1 b + b * (operatorAt v ⟨A, hA⟩ le_rfl).1 a :=
    fun a b => hv ⟨A, le_rfl⟩ a b
  let a : Fin n → Γ(X.left, A) := fun l => v.1 ⟨A, le_rfl⟩ (pullbackSections f h (c.coord l))
  have hop : ∀ l, IsVectorField ((differentialFrameOn Y hT c).op l) := fun l W =>
    isVectorField_restrictOperators_op hT c (le_refl T) l W
  let N := sectionsSupportedIn (augmentationIdeal Y) (U ⊓ V)
  let j := (transferBimodule f).sheafTensorOnSheaves.map
    (sectionsSupportedInι (augmentationIdeal Y) (U ⊓ V))
  have hz : (supportedPullback f (U ⊓ V)).val.app (op A) (vectorFieldSection hAW hv) =
      ∑ l, functionSMul (transferPullback f N) (a l)
        (transferUnitOn f N h (vectorFieldSection hTle (hop l))) :=
    supportedPullback_vectorField f (U ⊓ V) hT c hTle h hAW hv
  have htr : ∀ l, (frameTransition heU hL heV).val.app (op T) (vectorFieldSection hTle (hop l)) =
      (↑g⁻¹ : Γ(Y.left, T)) * c.deriv l (g : Γ(Y.left, T)) := fun l => by
    refine (frameTransition_app heU hL heV ⟨T, hT⟩ hTle g hg _).trans ?_
    refine (logDerivative_of_leibniz g _ fun p q => hop l ⟨T, le_rfl⟩ p q).trans ?_
    exact congrArg ((↑g⁻¹ : Γ(Y.left, T)) * ·) (differentialFrameOn_op_apply Y hT c l _)
  let E := (transferBimodule f).sheafTensorOnSheaves.map (frameTransition heU hL heV) ≫
    transferPullbackEval f
  refine (congrArg (E.val.app (op A)) hz).trans ?_
  refine (map_sum (E.val.app (op A)).hom _ _).trans ?_
  refine Eq.trans ?_ ((frameTransition_app heU' hL' heV' ⟨A, hA⟩ hAW g' hg'
    (vectorFieldSection hAW hv)).trans (logDerivative_of_leibniz g' _ hv')).symm
  refine Eq.trans ?_ (congrArg ((↑g'⁻¹ : Γ(X.left, A)) * ·)
    (vectorField_pullbackSections f c h hv (g : Γ(Y.left, T)))).symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine ((E.val.app (op A)).hom.map_smul _ _).trans ?_
  have hE : E.val.app (op A) (transferUnitOn f N h (vectorFieldSection hTle (hop l))) =
      pullbackSections f h ((↑g⁻¹ : Γ(Y.left, T)) * c.deriv l (g : Γ(Y.left, T))) := by
    refine (congrArg ((transferPullbackEval f).val.app (op A))
      (transferPullback_map_transferUnitOn f (frameTransition heU hL heV) h _)).trans ?_
    exact (transferPullbackEval_transferUnitOn f h _).trans (congrArg _ (htr l))
  refine (congrArg _ hE).trans ?_
  show restrictSections X le_rfl (a l) * _ = _
  rw [restrictSections_self, map_mul, show (↑g'⁻¹ : Γ(X.left, A)) =
    pullbackSections f h (↑g⁻¹ : Γ(Y.left, T)) from rfl]
  ring

/-- Sums of a retraction and a lift agree on an overlap where the transitions do. -/
theorem comp_add_comp_eq_of_transition {C : Type*} [Category C] [Preadditive C]
    {Q Qc Qd O L A Ac Ad T : C} {fn : O ⟶ L} [Mono fn] {o' : O ⟶ T} {oc : Q ⟶ Qc} {od : Q ⟶ Qd}
    {ιc : Qc ⟶ L} {ιd : Qd ⟶ L} (hι : oc ≫ ιc = od ≫ ιd) {E : Q ⟶ A} {lc : A ⟶ Ac} {ld : A ⟶ Ad}
    {mc : Qc ⟶ Ac} {md : Qd ⟶ Ad} (hmc : oc ≫ mc = E ≫ lc) (hmd : od ≫ md = E ≫ ld)
    {sc : Ac ⟶ L} {sd : Ad ⟶ L} {rc : Qc ⟶ O} {rd : Qd ⟶ O} (hrc : rc ≫ fn = ιc - mc ≫ sc)
    (hrd : rd ≫ fn = ιd - md ≫ sd) {tr : A ⟶ O} (htr : tr ≫ fn = lc ≫ sc - ld ≫ sd)
    {kc : Ac ⟶ T} {kd : Ad ⟶ T} (hk : lc ≫ kc - ld ≫ kd = tr ≫ o') :
    oc ≫ (rc ≫ o' + mc ≫ kc) = od ≫ (rd ≫ o' + md ≫ kd) := by
  have h : oc ≫ rc - od ≫ rd = -(E ≫ tr) := by
    refine (cancel_mono fn).1 ?_
    simp only [Preadditive.sub_comp, Preadditive.neg_comp, Category.assoc, hrc, hrd, htr,
      Preadditive.comp_sub, hι, reassoc_of% hmc, reassoc_of% hmd]
    abel
  rw [← sub_eq_zero, Preadditive.comp_add, Preadditive.comp_add, reassoc_of% hmc,
    reassoc_of% hmd, add_sub_add_comm, ← Category.assoc, ← Category.assoc od,
    ← Preadditive.sub_comp, ← Preadditive.comp_sub, h, hk, Preadditive.neg_comp, Category.assoc,
    neg_add_cancel]

/-- The difference of two lifts along the image of a functor, from their transition. -/
theorem sub_comp_map_eq {C : Type*} [Category C] [Preadditive C] {D : Type*} [Category D]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {P P₁ P₂ O' : D} {S S₁ S₂ E O : C}
    {p : P ⟶ F.obj S} {i : S ⟶ S₁} {j : S ⟶ S₂} {sc : S₁ ⟶ E} {sd : S₂ ⟶ E} {l₁ : P ⟶ P₁}
    {p₁ : P₁ ⟶ F.obj S₁} (h₁ : l₁ ≫ p₁ = p ≫ F.map i) {l₂ : P ⟶ P₂} {p₂ : P₂ ⟶ F.obj S₂}
    (h₂ : l₂ ≫ p₂ = p ≫ F.map j) {t : S ⟶ O} {ι : O ⟶ E} (hst : t ≫ ι = i ≫ sc - j ≫ sd)
    {t' : P ⟶ O'} {e : O' ⟶ F.obj O} (htr : p ≫ F.map t = t' ≫ e) :
    l₁ ≫ p₁ ≫ F.map sc - l₂ ≫ p₂ ≫ F.map sd = t' ≫ e ≫ F.map ι := by
  rw [reassoc_of% h₁, reassoc_of% h₂, ← Preadditive.comp_sub, ← F.map_comp, ← F.map_comp,
    ← F.map_sub, ← hst, F.map_comp, reassoc_of% htr]

/-- **The logarithmic extension upstairs maps to the inverse image of the one downstairs.** -/
theorem exists_logSequence_hom (hL : HasFrames L) (hL' : HasFrames L')
    (hφ : ∀ (U : Y.left.Opens) (e : Γ(L, U)), IsFrame L e →
      IsFrame L' (V := f.left ⁻¹ᵁ U) (φ.app U e)) :
    ∃ G : logExtension X L' ⟶ transferPullback f (logExtension Y L),
      functionsToLogExtension X L' ≫ G = (transferPullbackEvalIso f).inv ≫
          (transferBimodule f).sheafTensorOnSheaves.map (functionsToLogExtension Y L) ∧
        G ≫ (transferBimodule f).sheafTensorOnSheaves.map (logExtensionToAugmentation Y L) =
          logExtensionToAugmentation X L' ≫ augmentationPullback f := by
  let F := (transferBimodule f).sheafTensorOnSheaves
  have := (shortExact_map_logSequence f hL).mono_f
  let fn := functionsToLogExtension X L'
  let pr := logExtensionToAugmentation X L'
  let O' := (transferPullbackEvalIso f).inv ≫ F.map (functionsToLogExtension Y L)
  have := (logSequence_shortExact X L' hL').mono_f
  -- the open and the frame upstairs
  let W : Frame L ⊤ → X.left.Opens := fun c => f.left ⁻¹ᵁ c.support.1
  let vec : ∀ c : Frame L ⊤, Γ(L', W c) := fun c => φ.app c.support.1 c.vec
  have hfr : ∀ c : Frame L ⊤, IsFrame L' (vec c) := fun c => hφ _ _ c.isFrame
  have hcov : ∀ x : X.left, ∃ c, x ∈ W c := fun x =>
    hL.exists_frame (U := ⊤) (x := f.left x) trivial
  -- the retraction of the extension upstairs over that open
  have hr : ∀ c, ∃ r : sectionsSupportedIn (logExtension X L') (W c) ⟶ structureModule X,
      r ≫ fn =
        sectionsSupportedInι _ _ - sectionsSupportedInMap pr (W c) ≫ frameSplitting (hfr c) :=
    fun c => ⟨(logSequence_shortExact X L' hL').exact.lift _ (by
      show (_ - _) ≫ pr = 0
      rw [Preadditive.sub_comp, Category.assoc, frameSplitting_comp, sectionsSupportedInMap_ι,
        sub_self]), (logSequence_shortExact X L' hL').exact.lift_f _ _⟩
  choose r hr using hr
  have : Mono fn := (logSequence_shortExact X L' hL').mono_f
  let lift : ∀ c, sectionsSupportedIn (augmentationIdeal X) (W c) ⟶
      transferPullback f (logExtension Y L) :=
    fun c => supportedPullback f c.support.1 ≫ F.map (frameSplitting c.isFrame)
  let G₀ : ∀ c, sectionsSupportedIn (logExtension X L') (W c) ⟶
      transferPullback f (logExtension Y L) :=
    fun c => r c ≫ O' + sectionsSupportedInMap pr (W c) ≫ lift c
  have key : ∀ c d, sectionsSupportedInOfLE _ (inf_le_left : W c ⊓ W d ≤ W c) ≫ G₀ c =
      sectionsSupportedInOfLE _ (inf_le_right : W c ⊓ W d ≤ W d) ≫ G₀ d := by
    intro c d
    let tr := frameTransition (hfr c) hL' (hfr d)
    let lc := sectionsSupportedInOfLE (augmentationIdeal X) (inf_le_left : W c ⊓ W d ≤ W c)
    let ld := sectionsSupportedInOfLE (augmentationIdeal X) (inf_le_right : W c ⊓ W d ≤ W d)
    have h2 : lc ≫ lift c - ld ≫ lift d = tr ≫ O' :=
      sub_comp_map_eq F
        (supportedPullback_ofLE f (c.support.1 ⊓ d.support.1)
          (inf_le_left : c.support.1 ⊓ d.support.1 ≤ c.support.1) (inf_le_left : W c ⊓ W d ≤ W c))
        (supportedPullback_ofLE f (c.support.1 ⊓ d.support.1)
          (inf_le_right : c.support.1 ⊓ d.support.1 ≤ d.support.1) (inf_le_right : W c ⊓ W d ≤ W d))
        (frameTransition_comp c.isFrame hL d.isFrame)
        (supportedPullback_frameTransition f φ hL hL' c.isFrame d.isFrame rfl rfl (hfr c) (hfr d))
    exact comp_add_comp_eq_of_transition (fn := fn) (o' := O') (lc := lc) (ld := ld) (tr := tr)
      (mc := sectionsSupportedInMap pr (W c)) (md := sectionsSupportedInMap pr (W d))
      (sc := frameSplitting (hfr c)) (sd := frameSplitting (hfr d)) (kc := lift c) (kd := lift d)
      (E := sectionsSupportedInMap pr (W c ⊓ W d))
      (ιc := sectionsSupportedInι (logExtension X L') (W c))
      (ιd := sectionsSupportedInι (logExtension X L') (W d)) (rc := r c) (rd := r d)
      (oc := sectionsSupportedInOfLE (logExtension X L') (inf_le_left : W c ⊓ W d ≤ W c))
      (od := sectionsSupportedInOfLE (logExtension X L') (inf_le_right : W c ⊓ W d ≤ W d))
      ((sectionsSupportedInOfLE_ι _ _).trans (sectionsSupportedInOfLE_ι _ _).symm)
      rfl rfl (hr c) (hr d) (frameTransition_comp (hfr c) hL' (hfr d)) h2
  obtain ⟨G, hG⟩ := exists_hom_of_sectionsSupportedIn W hcov G₀ key
  refine ⟨G, hom_ext_sectionsSupportedIn W hcov fun c => ?_,
    hom_ext_sectionsSupportedIn W hcov fun c => ?_⟩
  · have h0 : fn ≫ pr = 0 := (logSequence X L').zero
    have hEpr : sectionsSupportedInMap fn (W c) ≫ sectionsSupportedInMap pr (W c) = 0 := by
      refine (cancel_mono (sectionsSupportedInι _ _)).1 ?_
      rw [Category.assoc, sectionsSupportedInMap_ι, ← Category.assoc, sectionsSupportedInMap_ι,
        Category.assoc, h0, comp_zero, zero_comp]
    have hr1 : sectionsSupportedInMap fn (W c) ≫ r c = sectionsSupportedInι _ _ := by
      refine (cancel_mono fn).1 ?_
      rw [Category.assoc, hr, Preadditive.comp_sub, ← Category.assoc _ _ (frameSplitting (hfr c)),
        hEpr, zero_comp, sub_zero, sectionsSupportedInMap_ι]
    show sectionsSupportedInι _ _ ≫ fn ≫ G = sectionsSupportedInι _ _ ≫ O'
    rw [← Category.assoc, ← sectionsSupportedInMap_ι, Category.assoc, hG, Preadditive.comp_add,
      ← Category.assoc, hr1, ← Category.assoc _ _ (lift c), hEpr, zero_comp, add_zero]
  · have hF : F.map (functionsToLogExtension Y L ≫ logExtensionToAugmentation Y L) = 0 :=
      (congrArg F.map (logSequence Y L).zero).trans (F.map_zero _ _)
    have hO : O' ≫ F.map (logExtensionToAugmentation Y L) = 0 := by
      rw [Category.assoc, ← Functor.map_comp, hF, comp_zero]
    have hlift : lift c ≫ F.map (logExtensionToAugmentation Y L) =
        sectionsSupportedInι _ _ ≫ augmentationPullback f := by
      rw [Category.assoc, ← Functor.map_comp, frameSplitting_comp, supportedPullback_comp]
    rw [← Category.assoc, hG, Preadditive.add_comp, Category.assoc, hO, comp_zero, zero_add,
      Category.assoc, hlift, ← Category.assoc, sectionsSupportedInMap_ι, Category.assoc]

end LanglandsSatake

end
