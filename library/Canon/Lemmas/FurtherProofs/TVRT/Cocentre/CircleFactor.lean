/-
Right exact functors on the relative product of the coevaluation and the evaluation.
-/
import Canon.Lemmas.FurtherProofs.TVRT.Cocentre.RotationTransformation
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsExtension
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsIso
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.Lemmas.TensorCat.Dual.RelativeComparison
import Canon.TensorCat.TC.Composite

/-!
# The universal rotation

Let `C` be a finite tensor category and `E = C ⊠ Cᴹᵒᵖ`. The coevaluation and the evaluation of the
duality of `C` with `Cᴹᵒᵖ` are `C` as a module category over `E` on the right and on the left. In a
relative Deligne product of the two over `E` the functor `c ↦ 𝟙 ⊠ c` has a rotation
`𝟙 ⊠ (u ⊗ y) ≅ 𝟙 ⊠ (y ⊗ u)`, and it is the universal right exact functor on `C` with a rotation.

* `FurtherProofs.TVRT.circleFunctor`, `FurtherProofs.TVRT.circleRotation`: the functor and its
  rotation.
* `FurtherProofs.TVRT.exists_circleFactor`: functors with a rotation factor through it.
* `FurtherProofs.TVRT.exists_circleNatTrans`: so do their transformations.
-/

namespace FurtherProofs.TVRT

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

section Restrict

universe v u v' u'

variable {k : Type w} [Field k] {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {W : Type u} [Category.{v} W] [MonoidalCategory W] {Y : Type u} [Category.{v} Y]
  [MonoidalRightAction X Y] {Y' : Type u} [Category.{v} Y'] [MonoidalLeftAction X Y']
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {L' : Type u} [Category.{v} L'] [Preadditive L'] [Linear k L']
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

/-- A factorisation of a balanced functor through another one, on generators. -/
def restrictDataIso (r : RightLinearOver U V) (l : LeftLinearOver U V')
    (T : BalancedFunctor k W M N L) (B : BalancedFunctor k W M N L') (G : L ⥤ L')
    (e : ∀ (m : M) (n : N), G.obj ((T.functor.obj m).obj n) ≅ (B.functor.obj m).obj n)
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      G.map ((T.functor.map f).app n) ≫ (e m' n).hom = (e m n).hom ≫ (B.functor.map f).app n)
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      G.map ((T.functor.obj m).map g) ≫ (e m n').hom = (e m n).hom ≫ (B.functor.obj m).map g)
    (h₃ : ∀ (m : M) (c : W) (n : N), G.map (T.balancing m c n).hom ≫ (e m (c ⊙ₗ n)).hom =
      (e (m ⊙ᵣ c) n).hom ≫ (B.balancing m c n).hom) :
    ((T.restrictData r l).postcomp G).Iso (B.restrictData r l) where
  iso y y' := e (V.obj y) (V'.obj y')
  naturality_left f y' := h₁ (V.map f) (V'.obj y')
  naturality_right y _ _ g := h₂ (V.obj y) (V'.map g)
  comm y x y' := by
    change G.map ((T.functor.map (r.iso y x).hom).app (V'.obj y') ≫
      (T.balancing (V.obj y) (U.obj x) (V'.obj y')).hom ≫
        (T.functor.obj (V.obj y)).map (l.iso x y').inv) ≫ (e (V.obj y) (V'.obj (x ⊙ₗ y'))).hom =
      (e (V.obj (y ⊙ᵣ x)) (V'.obj y')).hom ≫ (B.functor.map (r.iso y x).hom).app (V'.obj y') ≫
        (B.balancing (V.obj y) (U.obj x) (V'.obj y')).hom ≫
          (B.functor.obj (V.obj y)).map (l.iso x y').inv
    rw [G.map_comp, G.map_comp, Category.assoc, Category.assoc, h₂, reassoc_of% h₃,
      reassoc_of% h₁]

/-- A natural transformation of balanced functors that commutes with the balancings on dense
generators commutes with them. -/
theorem comm_of_generators [Preadditive W] [Linear k W]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M))
    (hU : IsRexDense k U) (hV : IsRexDense k V) (hV' : IsRexDense k V')
    (r : RightLinearOver U V) (l : LeftLinearOver U V') (G₁ G₂ : BalancedFunctor k W M N L)
    (γ : G₁.functor ⟶ G₂.functor)
    (hγ : ∀ (y : Y) (x : X) (y' : Y'), ((G₁.restrictData r l).balancing y x y').hom ≫
        (γ.app (V.obj y)).app (V'.obj (x ⊙ₗ y')) =
      (γ.app (V.obj (y ⊙ᵣ x))).app (V'.obj y') ≫ ((G₂.restrictData r l).balancing y x y').hom)
    (m : M) (c : W) (n : N) :
    (G₁.balancing m c n).hom ≫ (γ.app m).app (c ⊙ₗ n) =
      (γ.app (m ⊙ᵣ c)).app n ≫ (G₂.balancing m c n).hom := by
  have hM' : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M).flip :=
    ⟨hM.2, hM.1⟩
  have key : G₁.balancingNatTrans ≫
        (bifunctorComp₂₃Functor.map γ).app (MonoidalLeftAction.curriedAction W N) =
      (bifunctorComp₁₂Functor.obj (MonoidalRightAction.curriedAction W M).flip).map γ ≫
        G₂.balancingNatTrans := by
    refine hV.natTrans_ext₃ hU hV' (hM'.bifunctorComp₁₂ G₁.isRightExactBilinear)
      fun y x y' => ?_
    change (G₁.balancing (V.obj y) (U.obj x) (V'.obj y')).hom ≫
        (γ.app (V.obj y)).app (U.obj x ⊙ₗ V'.obj y') =
      (γ.app (V.obj y ⊙ᵣ U.obj x)).app (V'.obj y') ≫
        (G₂.balancing (V.obj y) (U.obj x) (V'.obj y')).hom
    have h : ((G₁.functor.map (r.iso y x).hom).app (V'.obj y') ≫
        (G₁.balancing (V.obj y) (U.obj x) (V'.obj y')).hom ≫
          (G₁.functor.obj (V.obj y)).map (l.iso x y').inv) ≫
            (γ.app (V.obj y)).app (V'.obj (x ⊙ₗ y')) =
        (γ.app (V.obj (y ⊙ᵣ x))).app (V'.obj y') ≫
          (G₂.functor.map (r.iso y x).hom).app (V'.obj y') ≫
            (G₂.balancing (V.obj y) (U.obj x) (V'.obj y')).hom ≫
              (G₂.functor.obj (V.obj y)).map (l.iso x y').inv := hγ y x y'
    rw [Category.assoc, Category.assoc, (γ.app (V.obj y)).naturality (l.iso x y').inv] at h
    have n₂ : (G₁.functor.map (r.iso y x).hom).app (V'.obj y') ≫
          (γ.app (V.obj y ⊙ᵣ U.obj x)).app (V'.obj y') =
        (γ.app (V.obj (y ⊙ᵣ x))).app (V'.obj y') ≫
          (G₂.functor.map (r.iso y x).hom).app (V'.obj y') :=
      congrArg (fun t => t.app (V'.obj y')) (γ.naturality (r.iso y x).hom)
    rw [← cancel_epi ((G₁.functor.mapIso (r.iso y x)).app (V'.obj y')).hom,
      ← cancel_mono ((G₂.functor.obj (V.obj y)).mapIso (l.iso x y').symm).hom]
    simp only [Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
    rw [h, reassoc_of% n₂]
  exact congrArg (fun t => ((t.app m).app c).app n) key

end Restrict

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}
  (P : FinTensorCat.Product C C.mop E)

/-- The left action of `C × Cᴹᵒᵖ` on a finite tensor category. -/
@[reducible]
def leftAct (C : FinTensorCat.{w, w, w + 1} k) :
    MonoidalLeftAction (C.carrier × C.mop.carrier) C.carrier :=
  twoSidedLeftAction C.carrier

/-- The right action of `C × Cᴹᵒᵖ` on a finite tensor category. -/
@[reducible]
def rightAct (C : FinTensorCat.{w, w, w + 1} k) :
    MonoidalRightAction (C.carrier × C.mop.carrier) C.carrier :=
  turnedRightAction C.carrier

attribute [local instance] leftAct rightAct

/-- The identity of `C`, with values in the evaluation. -/
noncomputable def toEvaluation : C.carrier ⥤ P.evaluation.carrier :=
  𝟭 C.carrier

/-- The identity of `C`, with values in the coevaluation. -/
noncomputable def toCoevaluation : C.carrier ⥤ P.swap.coevaluation.carrier :=
  𝟭 C.carrier

/-- The identity of `C`, to the evaluation, commutes with the actions. -/
noncomputable def evaluationLinearOver : LeftLinearOver P.functor (toEvaluation P) where
  iso x m := (P.evaluationIso x m).symm
  naturality_left {x x'} f m :=
    comp_inv_eq_inv_comp (P.evaluationIso x m) (P.evaluationIso x' m)
      (P.evaluationIso_naturality_left f m)
  naturality_right x {m m'} g :=
    comp_inv_eq_inv_comp (P.evaluationIso x m) (P.evaluationIso x m')
      (P.evaluationIso_naturality_right x g)
  associativity x x' m :=
    leftComparison_inv_associativity (μ P.functor x x') (δ P.functor x x')
      (Functor.Monoidal.δ_μ _ _ _) _ _ _ _ (P.evaluationIso_associativity x x' m)
  unitality m :=
    leftComparison_inv_unitality (ε P.functor) (η P.functor) (Functor.Monoidal.η_ε _) _ _
      (P.evaluationIso_unitality m)

/-- The identity of `C`, to the coevaluation, commutes with the actions. -/
noncomputable def coevaluationLinearOver : RightLinearOver P.functor (toCoevaluation P) where
  iso m x := (P.swap.coevaluationIso m (x.2, x.1)).symm
  naturality_left {m m'} g x :=
    comp_inv_eq_inv_comp (P.swap.coevaluationIso m (x.2, x.1))
      (P.swap.coevaluationIso m' (x.2, x.1)) (P.swap.coevaluationIso_naturality_left g (x.2, x.1))
  naturality_right m {x x'} f :=
    comp_inv_eq_inv_comp (P.swap.coevaluationIso m (x.2, x.1))
      (P.swap.coevaluationIso m (x'.2, x'.1))
      (P.swap.coevaluationIso_naturality_right m (Prod.mkHom f.2 f.1))
  associativity m x x' := by
    have h := P.swap.coevaluationIso_associativity m (x.2, x.1) (x'.2, x'.1)
    rw [P.swap_μ] at h
    exact rightComparison_inv_associativity (μ P.functor x x') (δ P.functor x x')
      (Functor.Monoidal.δ_μ _ _ _) _ _ _ _ h
  unitality m := by
    have h := P.swap.coevaluationIso_unitality m
    rw [P.swap_ε] at h
    exact rightComparison_inv_unitality (ε P.functor) (η P.functor) (Functor.Monoidal.η_ε _) _ _ h

section Universal

variable {Q : Type (w + 1)} [Category.{w} Q] [Preadditive Q] [Linear k Q]
  (T : BalancedFunctor k E.carrier P.swap.coevaluation.carrier P.evaluation.carrier Q)

/-- A balanced functor on the coevaluation and the evaluation, restricted to `C × C`. -/
noncomputable def circleData :
    BalancedData (C.carrier × C.mop.carrier) C.carrier C.carrier Q :=
  T.restrictData (coevaluationLinearOver P) (evaluationLinearOver P)

/-- The functor `c ↦ 𝟙 ⊠ c` of a balanced functor on the coevaluation and the evaluation. -/
noncomputable def circleFunctor : C.carrier ⥤ Q :=
  (circleData P T).functor.obj (𝟙_ C.carrier)

/-- The functor `c ↦ 𝟙 ⊠ c` does not see a cyclic change of the tensor factors. -/
noncomputable def circleRotation : Rotation (circleFunctor P T) :=
  rotation (circleData P T)

/-- The functor `c ↦ 𝟙 ⊠ c` is right exact and linear. -/
theorem isRightExactLinear_circleFunctor : IsRightExactLinear k (circleFunctor P T) :=
  T.isRightExactBilinear.1 (𝟙_ C.carrier : C.carrier)

/-- The isomorphism `m ⊠ n ≅ 𝟙 ⊠ (m ⊗ n)`. -/
noncomputable def circleIso (m n : C.carrier) :
    (T.functor.obj ((toCoevaluation P).obj m)).obj ((toEvaluation P).obj n) ≅
      (circleFunctor P T).obj (m ⊗ n) :=
  headIso (circleData P T) m n

/-- The balanced functor of two variables of a rotation on a finite tensor category. -/
def circleBalanced {L : Type*} [Category L] {H : C.carrier ⥤ L} (r : Rotation H) :
    BalancedData (C.carrier × C.mop.carrier) C.carrier C.carrier L :=
  r.balancedData

/-- **The universal rotation.** A right exact linear functor with a rotation factors through the
functor `c ↦ 𝟙 ⊠ c` of a relative Deligne product of the coevaluation and the evaluation,
compatibly with the rotations. -/
theorem exists_circleFactor (hT : IsRelativeDeligneProduct k T) {L : Type (w + 1)} [Category.{w} L]
    [Preadditive L] [Linear k L] (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    {H : C.carrier ⥤ L} (hH : IsRightExactLinear k H) (r : Rotation H) :
    ∃ (G : Q ⥤ L) (_ : IsRightExactLinear k G) (e : circleFunctor P T ⋙ G ≅ H),
      ∀ u y : C.carrier, G.map ((circleRotation P T).iso u y).hom ≫ e.hom.app (y ⊗ u) =
        e.hom.app (u ⊗ y) ≫ (r.iso u y).hom := by
  let Φ := circleBalanced r
  let F : P.swap.coevaluation.carrier ⥤ P.evaluation.carrier ⥤ L := Φ.functor
  have hF : IsRightExactBilinear k F := C.tensor_bilinear.postcomp hH
  have hV : IsRexDense k (toCoevaluation P) := isRexDense_id (k := k) (P := C.carrier)
  have hV' : IsRexDense k (toEvaluation P) := isRexDense_id (k := k) (P := C.carrier)
  obtain ⟨B, ⟨e₁⟩⟩ := BalancedData.exists_balancedFunctor hL
    P.swap.coevaluation.rightAction_bilinear P.evaluation.leftAction_bilinear P.isRexDense hV hV'
    (coevaluationLinearOver P) (evaluationLinearOver P) Φ F hF
    (fun m n => Iso.refl ((Φ.functor.obj m).obj n))
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨G, hG, e, he₁, he₂, he₃⟩ := hT.exists_functor hL B
  let e₂ : ((circleData P T).postcomp G).Iso
      (B.restrictData (coevaluationLinearOver P) (evaluationLinearOver P)) :=
    restrictDataIso _ _ T B G e he₁ he₂ he₃
  obtain ⟨e₃, he₃⟩ := exists_iso_of_postcomp_iso e₂ e₁
  exact ⟨G, hG, e₃, he₃⟩

/-- **Transformations of rotations.** A transformation between right exact linear functors on the
objects `𝟙 ⊠ c` that commutes with the rotations extends to all objects of a relative Deligne
product of the coevaluation and the evaluation. -/
theorem exists_circleNatTrans (hT : IsRelativeDeligneProduct k T) {L : Type (w + 1)}
    [Category.{w} L] [Preadditive L] [Linear k L]
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {G G' : Q ⥤ L}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (t : circleFunctor P T ⋙ G ⟶ circleFunctor P T ⋙ G')
    (ht : ∀ u y : C.carrier, G.map ((circleRotation P T).iso u y).hom ≫ t.app (y ⊗ u) =
      t.app (u ⊗ y) ≫ G'.map ((circleRotation P T).iso u y).hom) :
    ∃ s : G ⟶ G', ∀ c : C.carrier, s.app ((circleFunctor P T).obj c) = t.app c := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have := hT.isEquivalence L
  let D := circleData P T
  let X : (rightExactLinear k Q L).FullSubcategory := ⟨G, hG⟩
  let X' : (rightExactLinear k Q L).FullSubcategory := ⟨G', hG'⟩
  let B := (T.postcompFunctor L).obj X
  let B' := (T.postcompFunctor L).obj X'
  let γ : B.functor ⟶ B'.functor :=
    { app := fun m =>
        { app := fun n => spread D t m n
          naturality := fun _ _ g => spread_natural_right D t m g }
      naturality := fun _ _ f => NatTrans.ext (funext fun n => spread_natural_left D t f n) }
  have hγ : ∀ (m : P.swap.coevaluation.carrier) (c : E.carrier) (n : P.evaluation.carrier),
      (B.balancing m c n).hom ≫ (γ.app m).app (c ⊙ₗ n) =
        (γ.app (m ⊙ᵣ c)).app n ≫ (B'.balancing m c n).hom :=
    by
      have hV : IsRexDense k (toCoevaluation P) := isRexDense_id (k := k) (P := C.carrier)
      have hV' : IsRexDense k (toEvaluation P) := isRexDense_id (k := k) (P := C.carrier)
      refine comm_of_generators (G₁ := B) (G₂ := B') (γ := γ) (r := coevaluationLinearOver P)
        (l := evaluationLinearOver P) (hM := P.swap.coevaluation.rightAction_bilinear)
        (hU := P.isRexDense) (hV := hV) (hV' := hV') fun m x n => ?_
      have e : ∀ Y : (rightExactLinear k Q L).FullSubcategory,
          ((((T.postcompFunctor L).obj Y).restrictData (coevaluationLinearOver P)
            (evaluationLinearOver P)).balancing m x n).hom =
              Y.obj.map (turn D m x.1 x.2.unmop n).hom := fun Y => by
        change Y.obj.map _ ≫ Y.obj.map _ ≫ Y.obj.map _ = Y.obj.map (_ ≫ _ ≫ _)
        rw [Y.obj.map_comp, Y.obj.map_comp]
        rfl
      rw [e X, e X']
      exact spread_turn D t ht m x.1 x.2.unmop n
  let a : B ⟶ B' := ⟨γ, hγ⟩
  refine ⟨((T.postcompFunctor L).preimage a).hom, fun c => ?_⟩
  have h := (T.postcompFunctor L).map_preimage a
  have h' : ((T.postcompFunctor L).preimage a).hom.app ((circleFunctor P T).obj c) =
      spread D t (𝟙_ C.carrier) c :=
    congrArg (fun t : B ⟶ B' => (t.natTrans.app (𝟙_ C.carrier : C.carrier)).app c) h
  exact h'.trans (spread_unit D t c)

end Universal

end FurtherProofs.TVRT
