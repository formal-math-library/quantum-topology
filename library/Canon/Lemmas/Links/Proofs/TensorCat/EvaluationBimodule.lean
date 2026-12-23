/-
The evaluation and the coevaluation of a finite tensor category are the flips of its identity
bimodule category.
-/
import Canon.Lemmas.CategoryTheory.MonoidalMopMap
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse
import Canon.Lemmas.TensorCat.Dual.DenseLeftLinear
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.LeftLinearVectHom
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective
import Canon.Published3.ModuleCategory.ProductFlip

/-!
# The evaluation and the coevaluation of a finite tensor category

The evaluation and the coevaluation of the duality between a finite tensor category `C` and its
monoidal opposite are both the category `C`, with one of its two actions on itself moved to the
other side. The proofs use chosen bimodule categories (`TensorCat.FinTensorCat.Product.evaluation`,
`TensorCat.FinTensorCat.Product.coevaluation`), in which the action of the product `C ⊠ Cᴹᵒᵖ` or
`Cᴹᵒᵖ ⊠ C` extends that of the pairs of objects. For every presentation of the product, the finite
bimodule categories equivalent to the chosen one are exactly those that are a flip of the identity
bimodule category of `C` (`Published3.LeftFlip`, `Published3.RightFlip`).

* `Published.Links.EvaluationBimodule.nonempty_leftFlip_iff`: the evaluation.
* `Published.Links.EvaluationBimodule.nonempty_rightFlip_iff`: the coevaluation.

For the evaluation, the functor `C ⥤ M` of a flip commutes with the actions of the objects `X ⊠ Y`,
so it is linear and commutes with the action of the whole product, because these objects generate it
(`TensorCat.IsRexDense.exists_leftLinear`). The coevaluation follows in the same way, after reading
right actions as left actions of the monoidal opposite (`mopLinearOver`, `exists_rightLinear`).
-/

universe w v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅

namespace Published.Links.EvaluationBimodule

open CategoryTheory Limits MonoidalCategory MonoidalOpposite TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

section Left

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W]
  {Y : Type u₃} [Category.{v₃} Y] [MonoidalLeftAction X Y]
  {M : Type u₄} [Category.{v₄} M] [MonoidalLeftAction W M]
  {N : Type u₅} [Category.{v₅} N] [MonoidalLeftAction W N]
  {U : X ⥤ W} [U.Monoidal]

/-- A functor that commutes with left actions through `U`, followed by a module functor, commutes
with left actions through `U`. -/
def leftPostcomp {V : Y ⥤ M} (l : LeftLinearOver U V) (Φ : M ⥤ N) [Φ.LeftLinear W] :
    LeftLinearOver U (V ⋙ Φ) where
  iso x y := Φ.mapIso (l.iso x y) ≪≫ (Functor.LeftLinear.μₗIso Φ (U.obj x) (V.obj y)).symm
  naturality_left {x x'} f y := by
    change Φ.map (V.map (f ⊵ₗ y)) ≫ Φ.map (l.iso x' y).hom ≫ δₗ Φ (U.obj x') (V.obj y) =
      (Φ.map (l.iso x y).hom ≫ δₗ Φ (U.obj x) (V.obj y)) ≫ U.map f ⊵ₗ Φ.obj (V.obj y)
    rw [← Φ.map_comp_assoc, l.naturality_left, Φ.map_comp_assoc, Category.assoc,
      δₗ_naturality_left]
  naturality_right x {y y'} g := by
    change Φ.map (V.map (x ⊴ₗ g)) ≫ Φ.map (l.iso x y').hom ≫ δₗ Φ (U.obj x) (V.obj y') =
      (Φ.map (l.iso x y).hom ≫ δₗ Φ (U.obj x) (V.obj y)) ≫ U.obj x ⊴ₗ Φ.map (V.map g)
    rw [← Φ.map_comp_assoc, l.naturality_right, Φ.map_comp_assoc, Category.assoc,
      δₗ_naturality_right]
  associativity x x' y := by
    change (Φ.map (l.iso (x ⊗ x') y).hom ≫ δₗ Φ (U.obj (x ⊗ x')) (V.obj y)) ≫
        δ U x x' ⊵ₗ Φ.obj (V.obj y) ≫ (αₗ (U.obj x) (U.obj x') (Φ.obj (V.obj y))).hom =
      Φ.map (V.map (αₗ x x' y).hom) ≫
        (Φ.map (l.iso x (x' ⊙ₗ y)).hom ≫ δₗ Φ (U.obj x) (V.obj (x' ⊙ₗ y))) ≫
          U.obj x ⊴ₗ (Φ.map (l.iso x' y).hom ≫ δₗ Φ (U.obj x') (V.obj y))
    rw [Category.assoc, ← δₗ_naturality_left_assoc, δₗ_associativity,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc, ← δₗ_naturality_right_assoc,
      ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc,
      Category.assoc, l.associativity, Category.assoc]
  unitality y := by
    change (Φ.map (l.iso (𝟙_ X) y).hom ≫ δₗ Φ (U.obj (𝟙_ X)) (V.obj y)) ≫
        η U ⊵ₗ Φ.obj (V.obj y) ≫ (λₗ (Φ.obj (V.obj y))).hom = Φ.map (V.map (λₗ y).hom)
    rw [Category.assoc, ← δₗ_naturality_left_assoc, δₗ_unitality_hom, ← Φ.map_comp, ← Φ.map_comp,
      l.unitality]

end Left

section Evaluation

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}

/-- An equivalence from a finite tensor category `C` to a linear category is linear if it takes
multiples of the identity of `(𝟙 ⊗ m) ⊗ 𝟙`, for every object `m`, to multiples by the same scalar.
-/
theorem isRightExactLinear_of_scalar {L : Type (w + 1)} [Category.{w} L] [Preadditive L]
    [Linear k L] (F : C.carrier ⥤ L) [F.IsEquivalence]
    (h : ∀ (r : k) (m : C.carrier), F.map (r • 𝟙 ((𝟙_ C.carrier ⊗ m) ⊗ 𝟙_ C.carrier)) = r • 𝟙 _) :
    IsRightExactLinear k F := by
  obtain ⟨_, -⟩ := C.isFiniteAbelian.abelian
  have : HasBinaryCoproducts C.carrier := inferInstance
  have : HasBinaryBiproducts C.carrier := HasBinaryBiproducts.of_hasBinaryCoproducts
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  refine ⟨this, ⟨fun {m m'} f r => ?_⟩, inferInstance⟩
  have e : r • f = (ρ_ _ ≪≫ λ_ m).inv ≫ (r • 𝟙 ((𝟙_ C.carrier ⊗ m) ⊗ 𝟙_ C.carrier)) ≫
      (ρ_ _ ≪≫ λ_ m).hom ≫ f := by
    simp
  rw [e, F.map_comp, F.map_comp, h, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    ← F.map_comp, Iso.inv_hom_id_assoc]

/-- The left action of `C × Cᴹᵒᵖ` on a finite tensor category `C`: the right action of `C` on itself
is moved to the left. -/
@[instance_reducible]
def leftAction (C : FinTensorCat.{w, w, w + 1} k) :
    MonoidalLeftAction (C.carrier × C.mop.carrier) C.carrier :=
  Published3.flipToLeft C.carrier C.carrier C.carrier

attribute [local instance] leftAction

/-- The identity of `C`, with values in the category of the evaluation. -/
noncomputable def toEvaluation (T : FinTensorCat.Product C C.mop E) :
    C.carrier ⥤ T.evaluation.carrier :=
  𝟭 C.carrier

/-- The identity of `C` commutes with the two-sided action and the action of the product on the
evaluation. -/
noncomputable def evaluationLinearOver (T : FinTensorCat.Product C C.mop E) :
    LeftLinearOver T.functor (toEvaluation T) where
  iso x m := (T.evaluationIso x m).symm
  naturality_left {x x'} f m :=
    comp_inv_eq_inv_comp (T.evaluationIso x m) (T.evaluationIso x' m)
      (T.evaluationIso_naturality_left f m)
  naturality_right x {m m'} g :=
    comp_inv_eq_inv_comp (T.evaluationIso x m) (T.evaluationIso x m')
      (T.evaluationIso_naturality_right x g)
  associativity x x' m :=
    leftComparison_inv_associativity (μ T.functor x x') (δ T.functor x x')
      (Functor.Monoidal.δ_μ _ _ _) _ _ _ _ (T.evaluationIso_associativity x x' m)
  unitality m :=
    leftComparison_inv_unitality (ε T.functor) (η T.functor) (Functor.Monoidal.η_ε _) _ _
      (T.evaluationIso_unitality m)

/-- The functor `(c, d) ↦ c ⊠ d` of a product of `C` and its monoidal opposite. -/
abbrev leftBox (T : FinTensorCat.Product C C.mop E) : C.carrier × C.carrierᴹᵒᵖ ⥤ E.carrier :=
  T.functor

instance instMonoidalLeftBox (T : FinTensorCat.Product C C.mop E) : (leftBox T).Monoidal :=
  T.monoidal

open FinBimodCat FinTensorCat in
/-- The functor of a flip of the identity bimodule category of `C` to the left is linear. -/
theorem isRightExactLinear_leftFlip {T : FinTensorCat.Product C C.mop E}
    {M : FinBimodCat k E (FinTensorCat.vect k)}
    (F : Published3.LeftFlip T (regular C) M) :
    IsRightExactLinear k F.functor := by
  let G : C.carrier ⥤ M.carrier := F.functor
  have : G.IsEquivalence := F.isEquivalence
  suffices hG : IsRightExactLinear k G from hG
  refine isRightExactLinear_of_scalar G fun r m => ?_
  let φ : 𝟙_ (C.carrier × C.carrierᴹᵒᵖ) ⟶ 𝟙_ (C.carrier × C.carrierᴹᵒᵖ) := (r • 𝟙 _, 𝟙 _)
  have e₁ : ((r • 𝟙 (𝟙_ C.carrier)) ▷ m) ⊗ₘ 𝟙 (𝟙_ C.carrier) = r • 𝟙 _ := by simp
  have e₂ : (leftBox T).map φ = r • 𝟙 _ :=
    ((T.isDeligneTensorProduct.isRightExactBilinear.2 _).2.1.map_smul (𝟙 _) r).trans
      (congrArg (r • ·) (T.functor.map_id _))
  have e₃ : (leftBox T).map φ ⊵ₗ G.obj m = r • 𝟙 _ :=
    (congrArg (· ⊵ₗ G.obj m) e₂).trans
      (((M.leftAction_bilinear.2 _).2.1.map_smul (𝟙 _) r).trans
        (congrArg (r • ·) (MonoidalLeftAction.id_actionHomLeft _ _)))
  let i : G.obj ((𝟙_ C.carrier ⊗ m) ⊗ 𝟙_ C.carrier) ≅
      (leftBox T).obj (𝟙_ (C.carrier × C.carrierᴹᵒᵖ)) ⊙ₗ G.obj m := F.iso (𝟙_ _) m
  have h : G.map (((r • 𝟙 (𝟙_ C.carrier)) ▷ m) ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ i.hom =
      i.hom ≫ (leftBox T).map φ ⊵ₗ G.obj m := F.naturality_left φ m
  rw [e₃, Linear.comp_smul, Category.comp_id] at h
  rw [← cancel_mono i.hom, Linear.smul_comp, Category.id_comp, ← e₁]
  exact h

open FinBimodCat FinTensorCat in
/-- A finite bimodule category from `C ⊠ Cᴹᵒᵖ` to `Vect` is a flip of the identity bimodule category
of `C`, the right action being moved to the left, exactly if it is equivalent, as a bimodule
category, to `TensorCat.FinTensorCat.Product.evaluation`. -/
theorem nonempty_leftFlip_iff (T : FinTensorCat.Product C C.mop E)
    (M : FinBimodCat k E (FinTensorCat.vect k)) :
    Nonempty (Published3.LeftFlip T (regular C) M) ↔
      Nonempty (Bicategory.Equivalence T.evaluation M) := by
  constructor
  · rintro ⟨F⟩
    let Φ : T.evaluation.carrier ⥤ M.carrier := F.functor
    have hΦ : IsRightExactLinear k Φ := (isRightExactLinear_leftFlip F :)
    have hV : IsRexDense k (toEvaluation T) := isRexDense_id (k := k) (P := C.carrier)
    let l : LeftLinearOver T.functor (toEvaluation T ⋙ Φ) :=
      ⟨F.iso, F.naturality_left, F.naturality_right, F.associativity, F.unitality⟩
    obtain ⟨_, -⟩ := T.isRexDense.exists_leftLinear hV M.isFiniteAbelian.abelian
      T.evaluation.leftAction_bilinear M.leftAction_bilinear hΦ (evaluationLinearOver T) l
    obtain ⟨f, hf⟩ := FinBimodCat.exists_hom_of_leftLinear Φ hΦ
    have hΦe : Φ.IsEquivalence := F.isEquivalence
    obtain ⟨g, ⟨η'⟩, ⟨ε'⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence f (hf ▸ hΦe)
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η'.symm ε'⟩
  · rintro ⟨e⟩
    have he := FinBimodCat.isEquivalence_of_equivalence e
    let l := leftPostcomp (evaluationLinearOver T) e.hom.toFunctor
    exact ⟨⟨e.hom.toFunctor, he, l.iso, l.naturality_left, l.naturality_right, l.associativity,
      l.unitality⟩⟩

end Evaluation

section Right

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W]
  {Y : Type u₃} [Category.{v₃} Y] [MonoidalRightAction X Y]
  {M : Type u₄} [Category.{v₄} M] [MonoidalRightAction W M]
  {N : Type u₅} [Category.{v₅} N] [MonoidalRightAction W N]
  {U : X ⥤ W} [U.Monoidal]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- A functor that commutes with right actions through `U` commutes with the left actions of the
monoidal opposites. -/
noncomputable def mopLinearOver {V : Y ⥤ M} (r : RightLinearOver U V) :
    LeftLinearOver U.mopLift V where
  iso x y := r.iso y x.unmop
  naturality_left f y := r.naturality_right y f.unmop
  naturality_right x _ _ g := r.naturality_left g x.unmop
  associativity x x' y := r.associativity y x'.unmop x.unmop
  unitality y := r.unitality y

/-- A functor that commutes with the left actions of the monoidal opposites through `U` commutes
with right actions through `U`. -/
noncomputable def unmopLinearOver {V : Y ⥤ M} (l : LeftLinearOver U.mopLift V) :
    RightLinearOver U V where
  iso y x := l.iso (mop x) y
  naturality_left g x := l.naturality_right (mop x) g
  naturality_right y _ _ f := l.naturality_left f.mop y
  associativity y x x' := l.associativity (mop x') (mop x) y
  unitality y := l.unitality y

/-- A functor that commutes with right actions commutes with the left actions of the monoidal
opposite. -/
@[instance_reducible]
def mopLinear (Φ : M ⥤ N) [Φ.RightLinear W] : Φ.LeftLinear Wᴹᵒᵖ :=
  leftLinearOfLineator Φ (fun a m => (Functor.RightLinear.μᵣIso Φ m a.unmop).symm)
    (fun f m => δᵣ_naturality_right Φ m f.unmop) (fun a _ _ g => δᵣ_naturality_left Φ g a.unmop)
    (fun a a' m => δᵣ_associativity Φ m a'.unmop a.unmop) (fun m => δᵣ_unitality_hom Φ m)

/-- A functor that commutes with the left actions of the monoidal opposite commutes with right
actions. -/
@[instance_reducible]
def unmopLinear (Φ : M ⥤ N) [Φ.LeftLinear Wᴹᵒᵖ] : Φ.RightLinear W :=
  rightLinearOfLineator Φ (fun m (a : W) => (Functor.LeftLinear.μₗIso Φ (mop a) m).symm)
    (fun m _ _ f => δₗ_naturality_left Φ f.mop m) (fun g a => δₗ_naturality_right Φ (mop a) g)
    (fun m a a' => δₗ_associativity Φ (mop a') (mop a) m) (fun m => δₗ_unitality_hom Φ m)

/-- A functor that commutes with right actions through `U`, followed by a module functor, commutes
with right actions through `U`. -/
noncomputable def rightPostcomp {V : Y ⥤ M} (r : RightLinearOver U V) (Φ : M ⥤ N)
    [Φ.RightLinear W] : RightLinearOver U (V ⋙ Φ) :=
  letI := mopLinear (W := W) Φ
  unmopLinearOver (leftPostcomp (mopLinearOver r) Φ)

end Right

section Extension

variable {k : Type w} [Field k]
  {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalRightAction X Y]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalRightAction A P]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalRightAction A Q]
  {U : X ⥤ A} [U.Monoidal] {V : Y ⥤ P} {Φ : P ⥤ Q}

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction mopPreadditiveStructure
  mopLinearStructure

omit [MonoidalCategory X] [MonoidalCategory A] [U.Monoidal] in
/-- A functor dense for right exact functors is dense between the monoidal opposites. -/
theorem isRexDense_mopLift (hU : IsRexDense k U) : IsRexDense k U.mopLift := by
  refine ⟨fun p => ?_, fun L _ _ _ F G hF hG τ => ?_⟩
  · obtain ⟨x, π, hπ⟩ := hU.1 p.unmop
    have : (mopFunctor A).IsEquivalence := (mopEquiv A).isEquivalence_functor
    exact ⟨mop x, π.mop, (mopFunctor A).map_epi π⟩
  · obtain ⟨γ, hγ⟩ := hU.2 L (mopFunctor A ⋙ F) (mopFunctor A ⋙ G)
      ((isRightExactLinear_mopFunctor A).comp hF) ((isRightExactLinear_mopFunctor A).comp hG)
      { app := fun x => τ.app (mop x), naturality := fun _ _ f => τ.naturality f.mop }
    exact ⟨{ app := fun a => γ.app a.unmop, naturality := fun _ _ f => γ.naturality f.unmop },
      fun x => hγ x.unmop⟩

/-- A right action, right exact and linear in each variable, is so as a left action of the monoidal
opposite. -/
theorem isRightExactBilinear_mop
    (hP : IsRightExactBilinear k (MonoidalRightAction.curriedAction A P)) :
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction Aᴹᵒᵖ P) :=
  ⟨fun a => hP.1 a.unmop, fun p => (isRightExactLinear_unmopFunctor A).comp (hP.2 p)⟩

/-- A right exact linear functor commutes with right actions if it does so on generators. -/
theorem exists_rightLinear (hU : IsRexDense k U) (hV : IsRexDense k V)
    (hQ : ∃ a : Abelian Q, a.toPreadditive = ‹Preadditive Q›)
    (hP : IsRightExactBilinear k (MonoidalRightAction.curriedAction A P))
    (hQa : IsRightExactBilinear k (MonoidalRightAction.curriedAction A Q))
    (hΦ : IsRightExactLinear k Φ) (r : RightLinearOver U V) (s : RightLinearOver U (V ⋙ Φ)) :
    Nonempty (Φ.RightLinear A) := by
  obtain ⟨_, -⟩ := (isRexDense_mopLift hU).exists_leftLinear hV hQ (isRightExactBilinear_mop hP)
    (isRightExactBilinear_mop hQa) hΦ (mopLinearOver r) (mopLinearOver s)
  exact ⟨unmopLinear Φ⟩

end Extension

section Coevaluation

variable {k : Type w} [Field k]

/-- The inverse of the middle associator is natural in the object that acts from the left. -/
theorem middle_inv_natural {C D M : Type (w + 1)} [Category.{w} C] [MonoidalCategory C]
    [Category.{w} D] [MonoidalCategory D] [Category.{w} M] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory C D M] {c c' : C} (g : c ⟶ c') (m : M) (d : D) :
    g ⊵ₗ (m ⊙ᵣ d) ≫ (BimoduleCategory.middleAssocIso c' m d).inv =
      (BimoduleCategory.middleAssocIso c m d).inv ≫ (g ⊵ₗ m) ⊵ᵣ d := by
  rw [Iso.comp_inv_eq, Category.assoc, BimoduleCategory.actionHomLeft_middleAssocIso_hom,
    Iso.inv_hom_id_assoc]

/-- A right exact linear functor between finite bimodule categories from `Vect` to `A` that commutes
with the right actions of `A` underlies a 2-morphism. -/
theorem exists_hom_of_rightLinear {A : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k (FinTensorCat.vect k) A} (F : M.carrier ⥤ N.carrier)
    [F.RightLinear A.carrier] (hF : IsRightExactLinear k F) : ∃ f : M ⟶ N, f.toFunctor = F := by
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) M.carrier := M.leftAction
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
  let _ : BimoduleCategory (FGModuleCat.{w} k) A.carrier M.carrier := M.bimodule
  let _ : BimoduleCategory (FGModuleCat.{w} k) A.carrier N.carrier := N.bimodule
  have hT := FiniteModules.map_leftScalar_of_isRightExactLinear M.leftAction_bilinear
    N.leftAction_bilinear hF
  let _ : F.LeftLinear (FGModuleCat.{w} k) := CommModules.leftLinearOfScalar M.leftAction_bilinear
    N.leftAction_bilinear hF hT (isRightExactBilinear_curriedTensor_fgModuleCat k)
  let _ : F.LeftLinear (FinTensorCat.vect k).carrier := ‹F.LeftLinear (FGModuleCat.{w} k)›
  refine ⟨{ toFunctor := F, isRightExactLinear := hF,
            middle := FiniteModules.middle_of_lax F fun c m d => ?_ }, rfl⟩
  refine CommModules.eq_of_natural_of_unit
    (Φ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N.carrier).flip.obj
      (F.obj m ⊙ᵣ d))
    (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M.carrier).flip.obj m ⋙
      (MonoidalRightAction.curriedAction A.carrier M.carrier).obj d ⋙ F)
    (N.leftAction_bilinear.2 (F.obj m ⊙ᵣ d))
    (fun c => (c ⊴ₗ μᵣ F m d) ≫ μₗ F c (m ⊙ᵣ d) ≫
      F.map (BimoduleCategory.middleAssocIso c m d).inv)
    (fun c => (BimoduleCategory.middleAssocIso c (F.obj m) d).inv ≫ (μₗ F c m ⊵ᵣ d) ≫
      μᵣ F (c ⊙ₗ m) d) ?_ ?_ ?_ c
  · intro X X' g
    change g ⊵ₗ (F.obj m ⊙ᵣ d) ≫ (X' ⊴ₗ μᵣ F m d) ≫ μₗ F X' (m ⊙ᵣ d) ≫
        F.map (BimoduleCategory.middleAssocIso X' m d).inv =
      ((X ⊴ₗ μᵣ F m d) ≫ μₗ F X (m ⊙ᵣ d) ≫
        F.map (BimoduleCategory.middleAssocIso X m d).inv) ≫ F.map ((g ⊵ₗ m) ⊵ᵣ d)
    rw [← MonoidalLeftAction.action_exchange_assoc, μₗ_naturality_left_assoc, ← F.map_comp,
      middle_inv_natural, F.map_comp]
    simp only [Category.assoc]
  · intro X X' g
    change g ⊵ₗ (F.obj m ⊙ᵣ d) ≫ (BimoduleCategory.middleAssocIso X' (F.obj m) d).inv ≫
        (μₗ F X' m ⊵ᵣ d) ≫ μᵣ F (X' ⊙ₗ m) d =
      ((BimoduleCategory.middleAssocIso X (F.obj m) d).inv ≫ (μₗ F X m ⊵ᵣ d) ≫
        μᵣ F (X ⊙ₗ m) d) ≫ F.map ((g ⊵ₗ m) ⊵ᵣ d)
    rw [reassoc_of% middle_inv_natural g (F.obj m) d,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, μₗ_naturality_left,
      MonoidalRightAction.comp_actionHomLeft_assoc]
    simp only [Category.assoc]
    rw [μᵣ_naturality_left]
  · have hμ : ∀ n : M.carrier, μₗ F (𝟙_ (FGModuleCat.{w} k)) n =
        (λₗ (F.obj n)).hom ≫ F.map (λₗ n).inv :=
      fun n => CommModules.leftLineatorIso_unit _ _ hF hT n
    have h1 : (λₗ[FGModuleCat.{w} k] (m ⊙ᵣ d)).inv ≫
        (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} k)) m d).inv =
          (λₗ[FGModuleCat.{w} k] m).inv ⊵ᵣ d := by
      rw [Iso.inv_comp_eq, ← cancel_epi (BimoduleCategory.middleAssocIso _ m d).hom,
        Iso.hom_inv_id, ← Category.assoc, BimoduleCategory.triangle_left,
        ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
        MonoidalRightAction.id_actionHomLeft]
    have h2 : (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} k)) (F.obj m) d).inv ≫
        (λₗ[FGModuleCat.{w} k] (F.obj m)).hom ⊵ᵣ d = (λₗ (F.obj m ⊙ᵣ d)).hom := by
      rw [Iso.inv_comp_eq, BimoduleCategory.triangle_left]
    change 𝟙_ (FGModuleCat.{w} k) ⊴ₗ μᵣ F m d ≫ μₗ F (𝟙_ (FGModuleCat.{w} k)) (m ⊙ᵣ d) ≫
        F.map (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} k)) m d).inv =
      (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} k)) (F.obj m) d).inv ≫
        μₗ F (𝟙_ (FGModuleCat.{w} k)) m ⊵ᵣ d ≫ μᵣ F (𝟙_ (FGModuleCat.{w} k) ⊙ₗ m) d
    rw [hμ, hμ, MonoidalRightAction.comp_actionHomLeft_assoc, μᵣ_naturality_left,
      reassoc_of% h2, ← h1, F.map_comp, Category.assoc,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]

variable {C E : FinTensorCat.{w, w, w + 1} k}

/-- The right action of `Cᴹᵒᵖ × C` on a finite tensor category `C`: the left action of `C` on itself
is moved to the right. -/
@[instance_reducible]
def rightAction (C : FinTensorCat.{w, w, w + 1} k) :
    MonoidalRightAction (C.mop.carrier × C.carrier) C.carrier :=
  Published3.flipToRight C.carrier C.carrier C.carrier

attribute [local instance] rightAction

/-- The identity of `C`, with values in the category of the coevaluation. -/
noncomputable def toCoevaluation (T : FinTensorCat.Product C.mop C E) :
    C.carrier ⥤ T.coevaluation.carrier :=
  𝟭 C.carrier

/-- The identity of `C` commutes with the two-sided right action and the action of the product on
the coevaluation. -/
noncomputable def coevaluationLinearOver (T : FinTensorCat.Product C.mop C E) :
    RightLinearOver T.functor (toCoevaluation T) where
  iso m y := (T.coevaluationIso m y).symm
  naturality_left {m m'} g y :=
    comp_inv_eq_inv_comp (T.coevaluationIso m y) (T.coevaluationIso m' y)
      (T.coevaluationIso_naturality_left g y)
  naturality_right m {y y'} f :=
    comp_inv_eq_inv_comp (T.coevaluationIso m y) (T.coevaluationIso m y')
      (T.coevaluationIso_naturality_right m f)
  associativity m y y' :=
    rightComparison_inv_associativity (μ T.functor y y') (δ T.functor y y')
      (Functor.Monoidal.δ_μ _ _ _) _ _ _ _ (T.coevaluationIso_associativity m y y')
  unitality m :=
    rightComparison_inv_unitality (ε T.functor) (η T.functor) (Functor.Monoidal.η_ε _) _ _
      (T.coevaluationIso_unitality m)

/-- The functor `(d, c) ↦ d ⊠ c` of a product of the monoidal opposite of `C` and `C`. -/
abbrev rightBox (T : FinTensorCat.Product C.mop C E) : C.carrierᴹᵒᵖ × C.carrier ⥤ E.carrier :=
  T.functor

instance instMonoidalRightBox (T : FinTensorCat.Product C.mop C E) : (rightBox T).Monoidal :=
  T.monoidal

open FinBimodCat FinTensorCat in
/-- The functor of a flip of the identity bimodule category of `C` to the right is linear. -/
theorem isRightExactLinear_rightFlip {T : FinTensorCat.Product C.mop C E}
    {M : FinBimodCat k (FinTensorCat.vect k) E}
    (F : Published3.RightFlip T (regular C) M) :
    IsRightExactLinear k F.functor := by
  let G : C.carrier ⥤ M.carrier := F.functor
  have : G.IsEquivalence := F.isEquivalence
  suffices hG : IsRightExactLinear k G from hG
  refine isRightExactLinear_of_scalar G fun r m => ?_
  let φ : 𝟙_ (C.carrierᴹᵒᵖ × C.carrier) ⟶ 𝟙_ (C.carrierᴹᵒᵖ × C.carrier) := (𝟙 _, r • 𝟙 _)
  have e₁ : (𝟙 (𝟙_ C.carrier) ▷ m) ⊗ₘ (r • 𝟙 (𝟙_ C.carrier)) = r • 𝟙 _ := by simp
  have e₂ : (rightBox T).map φ = r • 𝟙 _ :=
    ((T.isDeligneTensorProduct.isRightExactBilinear.1 _).2.1.map_smul (𝟙 _) r).trans
      (congrArg (r • ·) (T.functor.map_id _))
  have e₃ : G.obj m ⊴ᵣ (rightBox T).map φ = r • 𝟙 _ :=
    (congrArg (G.obj m ⊴ᵣ ·) e₂).trans
      (((M.rightAction_bilinear.2 _).2.1.map_smul (𝟙 _) r).trans
        (congrArg (r • ·) (MonoidalRightAction.actionHomRight_id _ _)))
  let i : G.obj ((𝟙_ C.carrier ⊗ m) ⊗ 𝟙_ C.carrier) ≅
      G.obj m ⊙ᵣ (rightBox T).obj (𝟙_ (C.carrierᴹᵒᵖ × C.carrier)) := F.iso m (𝟙_ _)
  have h : G.map ((𝟙 (𝟙_ C.carrier) ▷ m) ⊗ₘ (r • 𝟙 (𝟙_ C.carrier))) ≫ i.hom =
      i.hom ≫ G.obj m ⊴ᵣ (rightBox T).map φ := F.naturality_right m φ
  rw [e₃, Linear.comp_smul, Category.comp_id] at h
  rw [← cancel_mono i.hom, Linear.smul_comp, Category.id_comp, ← e₁]
  exact h

open FinBimodCat FinTensorCat in
/-- A finite bimodule category from `Vect` to `Cᴹᵒᵖ ⊠ C` is a flip of the identity bimodule category
of `C`, the left action being moved to the right, exactly if it is equivalent, as a bimodule
category, to `TensorCat.FinTensorCat.Product.coevaluation`. -/
theorem nonempty_rightFlip_iff (T : FinTensorCat.Product C.mop C E)
    (M : FinBimodCat k (FinTensorCat.vect k) E) :
    Nonempty (Published3.RightFlip T (regular C) M) ↔
      Nonempty (Bicategory.Equivalence T.coevaluation M) := by
  constructor
  · rintro ⟨F⟩
    let Φ : T.coevaluation.carrier ⥤ M.carrier := F.functor
    have hΦ : IsRightExactLinear k Φ := (isRightExactLinear_rightFlip F :)
    have hV : IsRexDense k (toCoevaluation T) := isRexDense_id (k := k) (P := C.carrier)
    let r : RightLinearOver T.functor (toCoevaluation T ⋙ Φ) :=
      ⟨F.iso, F.naturality_left, F.naturality_right, F.associativity, F.unitality⟩
    obtain ⟨_⟩ := exists_rightLinear T.isRexDense hV M.isFiniteAbelian.abelian
      T.coevaluation.rightAction_bilinear M.rightAction_bilinear hΦ (coevaluationLinearOver T) r
    obtain ⟨f, hf⟩ := exists_hom_of_rightLinear Φ hΦ
    have hΦe : Φ.IsEquivalence := F.isEquivalence
    obtain ⟨g, ⟨η'⟩, ⟨ε'⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence f (hf ▸ hΦe)
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η'.symm ε'⟩
  · rintro ⟨e⟩
    have he := FinBimodCat.isEquivalence_of_equivalence e
    let r := rightPostcomp (coevaluationLinearOver T) e.hom.toFunctor
    exact ⟨⟨e.hom.toFunctor, he, r.iso, r.naturality_left, r.naturality_right, r.associativity,
      r.unitality⟩⟩

end Coevaluation

end Published.Links.EvaluationBimodule
