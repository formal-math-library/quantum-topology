import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionExtension
import Canon.Lemmas.BraidedDualizability.MopDual.Evaluation
import Canon.Lemmas.Links2.Proofs.ModuleCategory.LinearOverDense
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.VectLinearRight
import Canon.Published3.ModuleCategory.Flip

/-!
# The evaluation and the coevaluation of a tensor category

The evaluation of the duality between a tensor category `C` in the presentable setting and its
monoidal opposite has the underlying category `C`, on which `c ⊠ d` acts by `m ↦ (c ⊗ m) ⊗ d`: it is
the identity bimodule category of `C` with the right action moved to the left. The proofs use
`BraidedDualizability.TensDual.evaluation P`, in which the action of the product of `C` and its
opposite is a chosen extension of the action of pairs. A bimodule category is a flip of the identity
bimodule category (`Published2.Links.ModuleCategory.LeftFlip`), with no choice of an extension,
exactly when it is equivalent to that one, as a bimodule category
(`Published2.Links.ModuleCategory.nonempty_leftFlip_iff`). The same is proved for the coevaluation
(`Published2.Links.ModuleCategory.nonempty_rightFlip_iff`).

For this a functor that commutes with the actions of the objects `c ⊠ d` is extended to a bimodule
functor, since these objects are dense.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite TensorCat PrTensor
open BraidedDualizability BraidedDualizability.TensDual
open Functor.OplaxLeftLinear Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction

namespace Published2.Links.ModuleCategory

universe v u v₁ u₁ v₂ u₂

section Flip

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]

attribute [local instance] Published3.flipToLeft Published3.flipToRight

/-- The left module category `N` over `P` is the flip of the `C`–`D`-bimodule category `M`, the
right action being moved to the left, where the monoidal functor `T` takes `c` and `d` to `c ⊠ d`:
an equivalence `E : M ⥤ N` and isomorphisms `E ((c ⊙ₗ m) ⊙ᵣ d) ≅ (c ⊠ d) ⊙ₗ E m`, natural in `c`,
`m` and `d` and compatible with the associators and the unitors of the two actions. -/
structure LeftFlip (T : C × Dᴹᵒᵖ ⥤ P) [T.Monoidal] (M : Type u) [Category.{v} M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M] (N : Type u₂)
    [Category.{v₂} N] [MonoidalLeftAction P N] where
  /-- The functor from the bimodule category to the module category. -/
  functor : M ⥤ N
  isEquivalence : functor.IsEquivalence
  /-- The functor takes the action of `C × Dᴹᵒᵖ` to the action of `P`. -/
  iso (x : C × Dᴹᵒᵖ) (m : M) : functor.obj (x ⊙ₗ m) ≅ T.obj x ⊙ₗ functor.obj m
  naturality_left {x x' : C × Dᴹᵒᵖ} (f : x ⟶ x') (m : M) :
    functor.map (f ⊵ₗ m) ≫ (iso x' m).hom = (iso x m).hom ≫ T.map f ⊵ₗ functor.obj m
  naturality_right (x : C × Dᴹᵒᵖ) {m m' : M} (g : m ⟶ m') :
    functor.map (x ⊴ₗ g) ≫ (iso x m').hom = (iso x m).hom ≫ T.obj x ⊴ₗ functor.map g
  associativity (x x' : C × Dᴹᵒᵖ) (m : M) :
    (iso (x ⊗ x') m).hom ≫ Functor.OplaxMonoidal.δ T x x' ⊵ₗ functor.obj m ≫
        (αₗ (T.obj x) (T.obj x') (functor.obj m)).hom =
      functor.map (αₗ x x' m).hom ≫ (iso x (x' ⊙ₗ m)).hom ≫ T.obj x ⊴ₗ (iso x' m).hom
  unitality (m : M) :
    (iso (𝟙_ (C × Dᴹᵒᵖ)) m).hom ≫ Functor.OplaxMonoidal.η T ⊵ₗ functor.obj m ≫
        (λₗ (functor.obj m)).hom =
      functor.map (λₗ m).hom

/-- The right module category `N` over `P` is the flip of the `C`–`D`-bimodule category `M`, the
left action being moved to the right, where the monoidal functor `T` takes `c` and `d` to `c ⊠ d`:
an equivalence `E : M ⥤ N` and isomorphisms `E ((c ⊙ₗ m) ⊙ᵣ d) ≅ E m ⊙ᵣ (c ⊠ d)`, natural in `c`,
`m` and `d` and compatible with the associators and the unitors of the two actions. -/
structure RightFlip (T : Cᴹᵒᵖ × D ⥤ P) [T.Monoidal] (M : Type u) [Category.{v} M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M] (N : Type u₂)
    [Category.{v₂} N] [MonoidalRightAction P N] where
  /-- The functor from the bimodule category to the module category. -/
  functor : M ⥤ N
  isEquivalence : functor.IsEquivalence
  /-- The functor takes the action of `Cᴹᵒᵖ × D` to the action of `P`. -/
  iso (m : M) (x : Cᴹᵒᵖ × D) : functor.obj (m ⊙ᵣ x) ≅ functor.obj m ⊙ᵣ T.obj x
  naturality_left {m m' : M} (g : m ⟶ m') (x : Cᴹᵒᵖ × D) :
    functor.map (g ⊵ᵣ x) ≫ (iso m' x).hom = (iso m x).hom ≫ functor.map g ⊵ᵣ T.obj x
  naturality_right (m : M) {x x' : Cᴹᵒᵖ × D} (f : x ⟶ x') :
    functor.map (m ⊴ᵣ f) ≫ (iso m x').hom = (iso m x).hom ≫ functor.obj m ⊴ᵣ T.map f
  associativity (m : M) (x x' : Cᴹᵒᵖ × D) :
    (iso m (x ⊗ x')).hom ≫ functor.obj m ⊴ᵣ Functor.OplaxMonoidal.δ T x x' ≫
        (αᵣ (functor.obj m) (T.obj x) (T.obj x')).hom =
      functor.map (αᵣ m x x').hom ≫ (iso (m ⊙ᵣ x) x').hom ≫ (iso m x).hom ⊵ᵣ T.obj x'
  unitality (m : M) :
    (iso m (𝟙_ (Cᴹᵒᵖ × D))).hom ≫ functor.obj m ⊴ᵣ Functor.OplaxMonoidal.η T ≫
        (ρᵣ (functor.obj m)).hom =
      functor.map (ρᵣ m).hom

end Flip

variable {k : Type u} [Field k] {C E : TensCat k}

/-- An equivalence is linear and preserves colimits if it takes the multiples of the identity of
`(𝟙 ⊗ m) ⊗ 𝟙`, for every object `m`, to multiples by the same scalar. -/
private theorem isCocontinuousLinear_of_scalar {L : Type (u + 1)} [Category.{u} L] [Preadditive L]
    [Linear k L] (F : C.carrier ⥤ L) [F.IsEquivalence]
    (h : ∀ (r : k) (m : C.carrier), F.map (r • 𝟙 ((𝟙_ C.carrier ⊗ m) ⊗ 𝟙_ C.carrier)) = r • 𝟙 _) :
    PrTensor.IsCocontinuousLinear k F := by
  have := PrTensorLemmas.hasColimits_of_isLocallyPresentable C.isPrTensor.locallyPresentable
  have : HasBinaryBiproducts C.carrier := HasBinaryBiproducts.of_hasBinaryCoproducts
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  refine ⟨this, ⟨fun {m m'} f r => ?_⟩, inferInstance⟩
  have e : r • f = (ρ_ _ ≪≫ λ_ m).inv ≫ (r • 𝟙 ((𝟙_ C.carrier ⊗ m) ⊗ 𝟙_ C.carrier)) ≫
      (ρ_ _ ≪≫ λ_ m).hom ≫ f := by
    simp
  rw [e, F.map_comp, F.map_comp, h, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    ← F.map_comp, Iso.inv_hom_id_assoc]

section Left

/-- The left action of `C × Cᴹᵒᵖ` on `C`: the right action of `C` on itself is moved to the left. -/
@[instance_reducible]
private def leftAction (C : TensCat k) :
    MonoidalLeftAction (C.carrier × (TensDual.mop C).carrier) C.carrier :=
  Published3.flipToLeft C.carrier C.carrier C.carrier

attribute [local instance] leftAction

/-- The functor `(c, d) ↦ c ⊠ d` of a product of `C` and its monoidal opposite. -/
abbrev leftBox (P : TensCat.Product C (mop C) E) : C.carrier × C.carrierᴹᵒᵖ ⥤ E.carrier :=
  P.functor

instance instMonoidalLeftBox (P : TensCat.Product C (mop C) E) : (leftBox P).Monoidal :=
  P.monoidal

/-- The identity of `C`, with values in the category of the evaluation. -/
private noncomputable def toEvaluation (P : TensCat.Product C (mop C) E) :
    C.carrier ⥤ (TensDual.evaluation P).carrier :=
  𝟭 C.carrier

/-- The identity of `C` commutes with the action of pairs and with the action of the product on the
evaluation. -/
private noncomputable def evaluationOver (P : TensCat.Product C (mop C) E) :
    letI := (TensDual.evaluation P).leftAction
    LeftLinearOver P.functor (toEvaluation P) :=
  letI := (evaluationData P).leftAction
  letI θ := (evaluationData P).linearOver
  { iso := letI := envelopingLeftAction C; θ.iso
    naturality_left := letI := envelopingLeftAction C; θ.naturality_left
    naturality_right := letI := envelopingLeftAction C; θ.naturality_right
    associativity := letI := envelopingLeftAction C; θ.associativity
    unitality := letI := envelopingLeftAction C; θ.unitality }

/-- The functor of a flip of the identity bimodule category to the left is linear and preserves
colimits. -/
private theorem isCocontinuousLinear_leftFlip {P : TensCat.Product C (mop C) E}
    {N : BimodCatB E (BrTensCat.vect k).toTensCat}
    (F : LeftFlip (leftBox P) C.carrier N.carrier) :
    PrTensor.IsCocontinuousLinear k F.functor := by
  have := F.isEquivalence
  have := C.isPrTensor.monoidalPreadditiveB
  have := C.isPrTensor.monoidalLinear
  refine isCocontinuousLinear_of_scalar F.functor fun r m => ?_
  let φ : 𝟙_ (C.carrier × C.carrierᴹᵒᵖ) ⟶ 𝟙_ (C.carrier × C.carrierᴹᵒᵖ) := (r • 𝟙 _, 𝟙 _)
  have e₁ : ((r • 𝟙 (𝟙_ C.carrier)) ▷ m) ⊗ₘ 𝟙 (𝟙_ C.carrier) = r • 𝟙 _ := by simp
  have e₂ : (leftBox P).map φ = r • 𝟙 _ :=
    ((P.isDeligneKellyProduct.isCocontinuousBilinear.2 _).2.1.map_smul (𝟙 _) r).trans
      (congrArg (r • ·) (P.functor.map_id _))
  have e₃ : (leftBox P).map φ ⊵ₗ F.functor.obj m = r • 𝟙 _ :=
    (congrArg (· ⊵ₗ F.functor.obj m) e₂).trans
      (((N.leftAction_bilinear.2 _).2.1.map_smul (𝟙 _) r).trans
        (congrArg (r • ·) (MonoidalLeftAction.id_actionHomLeft _ _)))
  have h := F.naturality_left φ m
  rw [e₃, Linear.comp_smul, Category.comp_id] at h
  rw [← cancel_mono (F.iso (𝟙_ _) m).hom, Linear.smul_comp, Category.id_comp, ← e₁]
  exact h

/-- A cocontinuous linear functor of left module categories that commutes with the actions of dense
generators is the functor of a bimodule functor. -/
private theorem exists_hom_of_leftLinearOver {X : Type (u + 1)} [Category.{u} X]
    [MonoidalCategory X] {U : X ⥤ E.carrier} [U.Monoidal] (hU : IsCocontDense k U)
    {M N : BimodCatB E (BrTensCat.vect k).toTensCat} [MonoidalLeftAction X M.carrier]
    {F : M.carrier ⥤ N.carrier} (hF : PrTensor.IsCocontinuousLinear k F)
    (r : LeftLinearOver U (𝟭 M.carrier)) (r₂ : LeftLinearOver U F) :
    ∃ G : M ⟶ N, G.toBimoduleFunctor.toFunctor = F := by
  have := N.isLocallyPresentable
  obtain ⟨l, -⟩ := exists_leftLinearOver_of_dense M.leftAction_bilinear N.leftAction_bilinear
    E.isPrTensor.isCocontinuousBilinear_curriedTensor hU hF r r₂
  let : F.LeftLinear E.carrier := leftLinearOfLineator F (fun x y => l.iso x y)
    l.naturality_left l.naturality_right (fun x x' y => by simpa using l.associativity x x' y)
    (fun y => by simpa using l.unitality y)
  exact AdjointOne.exists_bimodHom_of_leftLinear F hF

/-- A bimodule category `N` is a flip of the identity bimodule category of `C`, the right action
being moved to the left, exactly when a bimodule functor from the evaluation of the proofs to `N` is
an equivalence. -/
theorem nonempty_leftFlip_iff (P : TensCat.Product C (mop C) E)
    (N : BimodCatB E (BrTensCat.vect k).toTensCat) :
    Nonempty (LeftFlip (leftBox P) C.carrier N.carrier) ↔
      ∃ G : TensDual.evaluation P ⟶ N, G.toBimoduleFunctor.toFunctor.IsEquivalence := by
  constructor
  · rintro ⟨F⟩
    let : MonoidalLeftAction (C.carrier × (TensDual.mop C).carrier)
      (TensDual.evaluation P).carrier := leftAction C
    obtain ⟨G, h⟩ := exists_hom_of_leftLinearOver (M := TensDual.evaluation P)
      (isCocontDense_tensProduct P) (isCocontinuousLinear_leftFlip F) (evaluationOver P)
      ⟨F.iso, F.naturality_left, F.naturality_right, F.associativity, F.unitality⟩
    exact ⟨G, h ▸ F.isEquivalence⟩
  · rintro ⟨G, h⟩
    let F := G.toBimoduleFunctor.toFunctor
    let : F.LeftLinear E.carrier := G.toBimoduleFunctor.leftLinear
    let g : LeftLinearOver (𝟭 E.carrier) F :=
      { iso := fun d m => (Functor.LeftLinear.μₗIso F d m).symm
        naturality_left := fun g m => δₗ_naturality_left F g m
        naturality_right := fun d {m m'} f => δₗ_naturality_right F d f
        associativity := fun d d' m => by simp
        unitality := fun m => by simp }
    let := (TensDual.evaluation P).leftAction
    let l := ((evaluationOver P).comp g).ofIso (Functor.rightUnitor _)
    exact ⟨⟨F, h, l.iso, l.naturality_left, l.naturality_right, l.associativity, l.unitality⟩⟩

end Left

section Right

/-- The right action of `Cᴹᵒᵖ × C` on `C`: the left action of `C` on itself is moved to the right.
-/
@[instance_reducible]
private def rightAction (C : TensCat k) :
    MonoidalRightAction ((TensDual.mop C).carrier × C.carrier) C.carrier :=
  Published3.flipToRight C.carrier C.carrier C.carrier

attribute [local instance] rightAction

/-- The functor `(d, c) ↦ d ⊠ c` of a product of the monoidal opposite of `C` and `C`. -/
abbrev rightBox (P : TensCat.Product (mop C) C E) : C.carrierᴹᵒᵖ × C.carrier ⥤ E.carrier :=
  P.functor

instance instMonoidalRightBox (P : TensCat.Product (mop C) C E) : (rightBox P).Monoidal :=
  P.monoidal

/-- The identity of `C`, with values in the category of the coevaluation. -/
private noncomputable def toCoevaluation (P : TensCat.Product (mop C) C E) :
    C.carrier ⥤ (TensDual.coevaluation P).carrier :=
  𝟭 C.carrier

/-- The identity of `C` commutes with the action of pairs and with the action of the product on the
coevaluation. -/
private noncomputable def coevaluationOver (P : TensCat.Product (mop C) C E) :
    letI := (TensDual.coevaluation P).rightAction
    RightLinearOver P.functor (toCoevaluation P) :=
  letI := (coevaluationData P).rightAction
  letI θ := (coevaluationData P).linearOver
  { iso := letI := envelopingRightAction C; θ.iso
    naturality_left := letI := envelopingRightAction C; θ.naturality_left
    naturality_right := letI := envelopingRightAction C; θ.naturality_right
    associativity := letI := envelopingRightAction C; θ.associativity
    unitality := letI := envelopingRightAction C; θ.unitality }

/-- The functor of a flip of the identity bimodule category to the right is linear and preserves
colimits. -/
private theorem isCocontinuousLinear_rightFlip {P : TensCat.Product (mop C) C E}
    {N : BimodCatB (BrTensCat.vect k).toTensCat E}
    (F : RightFlip (rightBox P) C.carrier N.carrier) :
    PrTensor.IsCocontinuousLinear k F.functor := by
  have := F.isEquivalence
  have := C.isPrTensor.monoidalPreadditiveB
  have := C.isPrTensor.monoidalLinear
  refine isCocontinuousLinear_of_scalar F.functor fun r m => ?_
  let φ : 𝟙_ (C.carrierᴹᵒᵖ × C.carrier) ⟶ 𝟙_ (C.carrierᴹᵒᵖ × C.carrier) := (𝟙 _, r • 𝟙 _)
  have e₁ : (𝟙 (𝟙_ C.carrier) ▷ m) ⊗ₘ (r • 𝟙 (𝟙_ C.carrier)) = r • 𝟙 _ := by simp
  have e₂ : (rightBox P).map φ = r • 𝟙 _ :=
    ((P.isDeligneKellyProduct.isCocontinuousBilinear.1 _).2.1.map_smul (𝟙 _) r).trans
      (congrArg (r • ·) (P.functor.map_id _))
  have e₃ : F.functor.obj m ⊴ᵣ (rightBox P).map φ = r • 𝟙 _ :=
    (congrArg (F.functor.obj m ⊴ᵣ ·) e₂).trans
      (((N.rightAction_bilinear.2 _).2.1.map_smul (𝟙 _) r).trans
        (congrArg (r • ·) (MonoidalRightAction.actionHomRight_id _ _)))
  have h := F.naturality_right m φ
  rw [e₃, Linear.comp_smul, Category.comp_id] at h
  rw [← cancel_mono (F.iso m (𝟙_ _)).hom, Linear.smul_comp, Category.id_comp, ← e₁]
  exact h

/-- A cocontinuous linear functor of right module categories that commutes with the actions of dense
generators is the functor of a bimodule functor. -/
private theorem exists_hom_of_rightLinearOver {X : Type (u + 1)} [Category.{u} X]
    [MonoidalCategory X] {U : X ⥤ E.carrier} [U.Monoidal] (hU : IsCocontDense k U)
    {M N : BimodCatB (BrTensCat.vect k).toTensCat E} [MonoidalRightAction X M.carrier]
    {F : M.carrier ⥤ N.carrier} (hF : PrTensor.IsCocontinuousLinear k F)
    (r : RightLinearOver U (𝟭 M.carrier)) (r₂ : RightLinearOver U F) :
    ∃ G : M ⟶ N, G.toBimoduleFunctor.toFunctor = F := by
  have := N.isLocallyPresentable
  have : NatTrans.IsMonoidal U.rightUnitor.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal U.rightUnitor.inv)
  have h : PrTensor.IsCocontinuousLinear k (𝟭 E.carrier) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨r', -⟩ := TensBridge.exists_rightLinearOver_of_dense M.rightAction_bilinear
    N.rightAction_bilinear E.isPrTensor.isCocontinuousBilinear_curriedTensor hU h hF r
    (r₂.ofIso (Functor.rightUnitor U).symm)
  obtain ⟨l⟩ := TensBridge.exists_leftLinearOver_vect (M := M) (Q := N) hF
  exact ⟨
    { toBimoduleFunctor :=
        { toFunctor := F
          leftLinear := leftLinearOfLineator F (fun x y => l.iso x y) l.naturality_left
            l.naturality_right (fun x x' y => by simpa using l.associativity x x' y)
            (fun y => by simpa using l.unitality y)
          rightLinear := rightLinearOfLineator F (fun m c => r'.iso m c) r'.naturality_right
            r'.naturality_left (fun m c c' => by simpa using r'.associativity m c c')
            (fun m => by simpa using r'.unitality m)
          isRightExactLinear := hF.isRightExactLinear k
          middle := TensBridge.isBilinearOver_vect (M := M) (Q := N) hF l r' }
      preservesColimits := hF.2.2 }, rfl⟩

/-- A bimodule category `N` is a flip of the identity bimodule category of `C`, the left action
being moved to the right, exactly when a bimodule functor from the coevaluation of the proofs to `N`
is an equivalence. -/
theorem nonempty_rightFlip_iff (P : TensCat.Product (mop C) C E)
    (N : BimodCatB (BrTensCat.vect k).toTensCat E) :
    Nonempty (RightFlip (rightBox P) C.carrier N.carrier) ↔
      ∃ G : TensDual.coevaluation P ⟶ N, G.toBimoduleFunctor.toFunctor.IsEquivalence := by
  constructor
  · rintro ⟨F⟩
    let : MonoidalRightAction ((TensDual.mop C).carrier × C.carrier)
      (TensDual.coevaluation P).carrier := rightAction C
    obtain ⟨G, h⟩ := exists_hom_of_rightLinearOver (M := TensDual.coevaluation P)
      (isCocontDense_tensProduct P) (isCocontinuousLinear_rightFlip F) (coevaluationOver P)
      ⟨F.iso, F.naturality_left, F.naturality_right, F.associativity, F.unitality⟩
    exact ⟨G, h ▸ F.isEquivalence⟩
  · rintro ⟨G, h⟩
    let F := G.toBimoduleFunctor.toFunctor
    let : F.RightLinear E.carrier := G.toBimoduleFunctor.rightLinear
    let g : RightLinearOver (𝟭 E.carrier) F :=
      { iso := fun m d => (Functor.RightLinear.μᵣIso F m d).symm
        naturality_left := fun g d => δᵣ_naturality_left F g d
        naturality_right := fun m {d d'} f => δᵣ_naturality_right F m f
        associativity := fun m d d' => by simp
        unitality := fun m => by simp }
    let := (TensDual.coevaluation P).rightAction
    let r := ((coevaluationOver P).comp g).ofIso (Functor.rightUnitor _)
    exact ⟨⟨F, h, r.iso, r.naturality_left, r.naturality_right, r.associativity, r.unitality⟩⟩

end Right

end Published2.Links.ModuleCategory
