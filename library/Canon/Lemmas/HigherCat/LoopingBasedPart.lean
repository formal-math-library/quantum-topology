import Canon.HigherCat.LoopGamma
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.BasedPartFibre
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.VertexPower

/-!
# The part of a space at one object, and its loopings

For an (n+1)-uple simplicial space `X` and an object `x`, the part of `X` at `x` is the homotopy
pullback of the point `x` along the map from `X` to the coskeleton of its levels with first index
`0`: a point of it is a point of `X` whose vertices in the first direction are, up to chosen
paths, the object `x`. Its levels with first index `0` are contractible, and it has the same
loopings at `x` as `X`: looping sees only what lies over the base object.

## Main definitions and results

* `HigherCat.basedPart X x`, `HigherCat.basedPartι X x`, `HigherCat.basedPartPt X x`.
* `HigherCat.basedPartGamma A e`, `HigherCat.basedPartGammaι A e`, `HigherCat.basedPartGammaPt`.
* `HigherCat.isWeakEquivalence_loopGammaMap_basedPartGammaι`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SSet.modelCategoryQuillen

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-! ### The part at an object -/

/-- The coskeleton of the levels with first index `0`: at the index `(a, K)` the power of the
level `(0, K)` by the vertices of `⦋a⦌`. -/
abbrev vertexCosk (X : NUpleSimplicialSpace.{u} (n + 1)) : NUpleSimplicialSpace.{u} (n + 1) :=
  (joinFirst n).obj ((vertexPowers n).obj (X.curry _⦋0⦌))

/-- The vertices in the first direction, as a map to the coskeleton of the levels with first
index `0`. -/
def coskVertices (X : NUpleSimplicialSpace.{u} (n + 1)) :
    (joinFirst n).obj ((splitFirst n).obj X) ⟶ vertexCosk X :=
  (joinFirst n).map ((vertexMaps n).app ((splitFirst n).obj X))

/-- The families that are constant at the degenerate images of an object. -/
noncomputable def coskPoint (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ vertexCosk X where
  app k := vertexPower.lift (op (k.unop 0))
    fun _ => (X.objPoint x).app (op fun j => k.unop j.succ)
  naturality k k' φ := by
    refine vertexPower.hom_ext fun v => ?_
    exact (X.objPoint x).naturality
      (Quiver.Hom.op (fun j => φ.unop j.succ : (fun j => k'.unop j.succ) ⟶ fun j => k.unop j.succ))

/-- The part of `X` at the object `x` in the first direction: the levelwise homotopy fibre of
the vertices over `x`. -/
noncomputable def basedPart (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    NUpleSimplicialSpace.{u} (n + 1) :=
  hoPullbackFunctor (coskVertices X) (coskPoint X x)

/-- The projection of the part at an object to the space. -/
noncomputable def basedPartι (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    basedPart X x ⟶ X :=
  hoPullbackFunctor.fst _ _ ≫ (splitJoin n).app X

/-- The object `x` with constant paths, as an object of the part at `x`. -/
noncomputable def basedPartPt (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    (basedPart X x).Obj :=
  SSet.yonedaEquiv (hoPullback.lift (a := (X.objPoint x).app (op (zeroIndex n)))
    (b := 𝟙 Δ[0]) (by
      refine vertexPower.hom_ext fun v => ?_
      have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ v = 𝟙 _ := Subsingleton.elim _ _
      change (X.objPoint x).app (op (zeroIndex n)) ≫
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ v).op).app (op (zeroIndex n)) =
        𝟙 Δ[0] ≫ (X.objPoint x).app (op (zeroIndex n))
      rw [h]
      simp))

/-- The chosen object of the part at `x` lies over `x`. -/
theorem objMap_basedPartι_basedPartPt (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    objMap (basedPartι X x) (basedPartPt X x) = x := by
  unfold basedPartPt
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _)
    ((basedPartι X x).app (op (zeroIndex (n + 1))))).symm.trans ?_
  have h : (hoPullback.fst _ _ : (basedPart X x).obj (op (zeroIndex (n + 1))) ⟶ _) ≫
      X.map (relabelFirst n (zeroIndex (n + 1))).op =
      (basedPartι X x).app (op (zeroIndex (n + 1))) := rfl
  rw [← h]
  erw [hoPullback.lift_fst_assoc]
  change SSet.yonedaEquiv (SSet.const
    ((X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) x) ≫
      X.map (relabelFirst n (zeroIndex (n + 1))).op) = x
  rw [SSet.const_comp]
  refine (SSet.yonedaEquiv_const _).trans ?_
  have h' : relabelFirst n (zeroIndex (n + 1)) ≫
      toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) = 𝟙 _ := hom_zeroIndex_ext _ _
  have key := congrArg (fun t => t.app (op ⦋0⦌) x)
    ((X.map_comp (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op
      (relabelFirst n (zeroIndex (n + 1))).op).symm.trans
      ((congrArg (fun t => X.map t.op) h').trans (X.map_id _)))
  exact key

/-- The vertices are natural in the space. -/
theorem coskVertices_naturality {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) :
    coskVertices X ≫ (joinFirst n).map ((vertexPowers n).map ((curryMap f).app (op ⦋0⦌))) =
      (joinFirst n).map ((splitFirst n).map f) ≫ coskVertices Y :=
  ((joinFirst n).map_comp _ _).symm.trans ((congrArg (joinFirst n).map
    ((vertexMaps n).naturality ((splitFirst n).map f)).symm).trans ((joinFirst n).map_comp _ _))

/-- The constant families are natural in the space and the object. -/
theorem coskPoint_naturality {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) {x : X.Obj}
    {y : Y.Obj} (h : objMap f x = y) :
    coskPoint X x ≫ (joinFirst n).map ((vertexPowers n).map ((curryMap f).app (op ⦋0⦌))) =
      𝟙 _ ≫ coskPoint Y y := by
  subst h
  ext k : 2
  refine vertexPower.hom_ext fun v => ?_
  exact congrArg (fun t => t.app (op fun j => k.unop j.succ)) (objPoint_comp_curryMap f x)

/-- A map of spaces induces a map of the parts at an object and at its image. -/
noncomputable def basedPartMap {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {x : X.Obj} {y : Y.Obj} (h : objMap f x = y) : basedPart X x ⟶ basedPart Y y :=
  hoPullbackFunctor.map ((joinFirst n).map ((splitFirst n).map f)) (𝟙 _)
    ((joinFirst n).map ((vertexPowers n).map ((curryMap f).app (op ⦋0⦌))))
    (coskVertices_naturality f) (coskPoint_naturality f h)

/-- The projections commute with the induced maps. -/
theorem basedPartMap_ι {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {x : X.Obj} {y : Y.Obj} (h : objMap f x = y) :
    basedPartMap f h ≫ basedPartι Y y = basedPartι X x ≫ f := by
  have h₁ : basedPartMap f h ≫ hoPullbackFunctor.fst (coskVertices Y) (coskPoint Y y) =
      hoPullbackFunctor.fst (coskVertices X) (coskPoint X x) ≫
        (joinFirst n).map ((splitFirst n).map f) :=
    NatTrans.ext (funext fun k => by
      dsimp only [basedPartMap, hoPullbackFunctor.map, hoPullbackFunctor.fst]
      refine (NatTrans.comp_app _ _ _).trans ?_
      erw [hoPullback.map_fst]
      · rfl
      · exact congrArg (fun t => t.app k) (coskVertices_naturality f)
      · exact congrArg (fun t => t.app k) (coskPoint_naturality f h))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (splitJoin n).app Y) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (hoPullbackFunctor.fst (coskVertices X)
      (coskPoint X x) ≫ ·) ((splitJoin n).naturality f)).trans (Category.assoc _ _ _).symm)))

/-- The induced map carries the chosen object to the chosen object. -/
theorem objMap_basedPartMap_basedPartPt {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {x : X.Obj} {y : Y.Obj} (h : objMap f x = y) :
    objMap (basedPartMap f h) (basedPartPt X x) = basedPartPt Y y := by
  subst h
  unfold basedPartPt
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _)
    ((basedPartMap f rfl).app (op (zeroIndex (n + 1))))).symm.trans ?_
  congr 1
  dsimp only [basedPartMap, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  refine hoPullback.lift_congr _ ?_ (Category.comp_id _)
  exact congrArg (fun t => t.app (op (zeroIndex n))) (objPoint_comp_curryMap f x)

/-- The levels of the part at an object are Kan complexes. -/
theorem kanComplex_basedPart_obj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (x : X.Obj)
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((basedPart X x).obj k) := by
  have : SSet.KanComplex (((joinFirst n).obj ((splitFirst n).obj X)).obj k) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op fun j => k.unop j.succ)) := kX _
  have : SSet.KanComplex ((vertexCosk X).obj k) :=
    @kanComplex_vertexPower (op (k.unop 0))
      ((X.curry _⦋0⦌).obj (op fun j => k.unop j.succ)) (kX _)
  have : SSet.KanComplex (((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj k) := kanComplex_stdSimplex_zero
  exact kanComplex_hoPullback _ _

/-- The power by the vertices of `⦋0⦌` is the identity. -/
theorem isIso_vertexPower_π_zero (A : SSet.{u}) : IsIso (vertexPower.π (op ⦋0⦌) A 0) :=
  ⟨vertexPower.lift (op ⦋0⦌) (fun _ => 𝟙 A), vertexPower.hom_ext fun v => by
    obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, vertexPower.lift_π, Category.comp_id, Category.id_comp],
    vertexPower.lift_π _ _⟩

/-- A level with first index `0` of the part at an object is weakly contractible: the part has,
up to homotopy, one object. -/
theorem isWeakEquivalence_basedPart_zero_snd {X : NUpleSimplicialSpace.{u} (n + 1)} (x : X.Obj)
    (K : Fin n → SimplexCategory) :
    IsWeakEquivalence (hoPullback.snd
      ((coskVertices X).app (op ((consFunctor n).obj (⦋0⦌, K))))
      ((coskPoint X x).app (op ((consFunctor n).obj (⦋0⦌, K))))) := by
  have hv : (coskVertices X).app (op ((consFunctor n).obj (⦋0⦌, K))) ≫
      vertexPower.π (op ⦋0⦌) _ 0 = 𝟙 _ := by
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    change (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op K) = 𝟙 _
    rw [h, op_id, CategoryTheory.Functor.map_id]
    rfl
  have : IsIso ((coskVertices X).app (op ((consFunctor n).obj (⦋0⦌, K))) ≫
      vertexPower.π (op ⦋0⦌) _ 0) := hv ▸ IsIso.id _
  have : IsIso ((coskVertices X).app (op ((consFunctor n).obj (⦋0⦌, K)))) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ (vertexPower.π (op ⦋0⦌) _ 0)
      (isIso_vertexPower_π_zero ((X.curry _⦋0⦌).obj (op K))) _
  exact isWeakEquivalence_hoPullback_snd_of_isIso _ _

/-! ### Loopings of the part at an object -/

/-- Over a level `(a, K)` the relabelling of the index is the identity. -/
theorem basedPartι_app_cons (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj)
    (a : SimplexCategory) (K : Fin n → SimplexCategory) :
    (basedPartι X x).app (op ((consFunctor n).obj (a, K))) =
      hoPullback.fst ((coskVertices X).app (op ((consFunctor n).obj (a, K))))
        ((coskPoint X x).app (op ((consFunctor n).obj (a, K)))) := by
  have h : relabelFirst n ((consFunctor n).obj (a, K)) = 𝟙 _ :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  have h' : X.map (relabelFirst n ((consFunctor n).obj (a, K))).op = 𝟙 _ :=
    (congrArg (fun t => X.map t.op) h).trans (X.map_id _)
  exact (congrArg (hoPullback.fst _ _ ≫ ·) h').trans (Category.comp_id _)

/-- The projection of the square of `A` to `A ^ {0}` at one of the two vertices. -/
abbrev vertexPower.proj (A : SSet.{u}) (j : Fin 2) :
    (vertexPower.obj (op ⦋1⦌)).obj A ⟶ (vertexPower.obj (op ⦋0⦌)).obj A :=
  vertexPower.lift (op ⦋0⦌) fun _ => vertexPower.π (op ⦋1⦌) A j

/-- The power of `A` by the vertices of `⦋1⦌` is the product of two powers by the vertex of
`⦋0⦌`. -/
theorem isIso_lift_vertexPower_proj (A : SSet.{u}) :
    IsIso (lift (vertexPower.proj A 0) (vertexPower.proj A 1)) := by
  refine ⟨vertexPower.lift (op ⦋1⦌) (fun v : Fin 2 => if v = 0 then
      fst _ _ ≫ vertexPower.π (op ⦋0⦌) A 0 else snd _ _ ≫ vertexPower.π (op ⦋0⦌) A 0),
    vertexPower.hom_ext fun v => ?_, ?_⟩
  · rw [Category.assoc, Category.id_comp]
    erw [vertexPower.lift_π]
    change Fin 2 at v
    fin_cases v
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ vertexPower.π (op ⦋0⦌) A 0) (lift_fst _ _)).trans
          (vertexPower.lift_π _ _))
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ vertexPower.π (op ⦋0⦌) A 0) (lift_snd _ _)).trans
          (vertexPower.lift_π _ _))
  · ext : 1
    · rw [Category.assoc, lift_fst, Category.id_comp]
      refine vertexPower.hom_ext fun v => ?_
      obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · rw [Category.assoc, lift_snd, Category.id_comp]
      refine vertexPower.hom_ext fun v => ?_
      obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl

section Fibre

variable (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ)
  (j : Fin 2)

/-- At `⦋0⦌` the vertex map is the identity, read in the power by one vertex. -/
theorem coskVertices_app_zero_π :
    (coskVertices X).app (op ((consFunctor n).obj (⦋0⦌, K.unop))) ≫
      vertexPower.π (op ⦋0⦌) ((X.curry _⦋0⦌).obj K) 0 = 𝟙 ((X.curry _⦋0⦌).obj K) := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  change (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app K = 𝟙 _
  rw [h, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The vertex maps commute with the faces to `⦋0⦌`. -/
theorem coskVertices_app_one_proj :
    (coskVertices X).app (op ((consFunctor n).obj (⦋1⦌, K.unop))) ≫
        vertexPower.proj ((X.curry _⦋0⦌).obj K) j =
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app K ≫
        (coskVertices X).app (op ((consFunctor n).obj (⦋0⦌, K.unop))) := by
  refine vertexPower.hom_ext fun v => ?_
  obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact (Category.assoc _ _ _).trans (((Category.assoc _ _ _).trans ((congrArg
    ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app K ≫ ·)
      (coskVertices_app_zero_π X K)).trans (Category.comp_id _))).symm)

/-- The constant families commute with the faces to `⦋0⦌`. -/
theorem coskPoint_app_one_proj :
    (coskPoint X x).app (op ((consFunctor n).obj (⦋1⦌, K.unop))) ≫
        vertexPower.proj ((X.curry _⦋0⦌).obj K) j =
      (coskPoint X x).app (op ((consFunctor n).obj (⦋0⦌, K.unop))) :=
  vertexPower.hom_ext fun _ => rfl

/-- The faces of the coskeleton from `⦋1⦌` to `⦋0⦌` are the projections. -/
theorem vertexCosk_map_eq_proj :
    ((vertexCosk X).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app K =
      vertexPower.proj ((X.curry _⦋0⦌).obj K) j := by
  refine vertexPower.hom_ext fun v => ?_
  obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact (congrArg (vertexPower.π (op ⦋1⦌) _ j ≫ ·) ((X.curry _⦋0⦌).map_id K)).trans
    (Category.comp_id _)

/-- The projection commutes with the faces to `⦋0⦌`. -/
theorem basedPart_map_fst :
    ((basedPart X x).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app K ≫
        hoPullback.fst ((coskVertices X).app (op ((consFunctor n).obj (⦋0⦌, K.unop))))
          ((coskPoint X x).app (op ((consFunctor n).obj (⦋0⦌, K.unop)))) =
      hoPullback.fst ((coskVertices X).app (op ((consFunctor n).obj (⦋1⦌, K.unop))))
          ((coskPoint X x).app (op ((consFunctor n).obj (⦋1⦌, K.unop)))) ≫
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app K := by
  rw [← basedPartι_app_cons X x, ← basedPartι_app_cons X x]
  exact congrArg (fun t => t.app K)
    ((curryMap (basedPartι X x)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)

/-- The paths commute with the faces to `⦋0⦌`. -/
theorem basedPart_map_path :
    ((basedPart X x).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app K ≫
        hoPullback.path ((coskVertices X).app (op ((consFunctor n).obj (⦋0⦌, K.unop))))
          ((coskPoint X x).app (op ((consFunctor n).obj (⦋0⦌, K.unop)))) =
      hoPullback.path ((coskVertices X).app (op ((consFunctor n).obj (⦋1⦌, K.unop))))
          ((coskPoint X x).app (op ((consFunctor n).obj (⦋1⦌, K.unop)))) ≫
        (ihom Δ[1]).map (vertexPower.proj ((X.curry _⦋0⦌).obj K) j) := by
  rw [← vertexCosk_map_eq_proj X K j]
  exact hoPullback.map_path _ _ _ ((coskVertices X).naturality _).symm
    ((coskPoint X x).naturality _).symm

/-- The vertex map at `⦋0⦌` is an isomorphism. -/
theorem isIso_coskVertices_app_zero :
    IsIso ((coskVertices X).app (op ((consFunctor n).obj (⦋0⦌, K.unop)))) := by
  refine ⟨vertexPower.π (op ⦋0⦌) ((X.curry _⦋0⦌).obj K) 0, coskVertices_app_zero_π X K, ?_⟩
  refine vertexPower.hom_ext fun v => ?_
  obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact (Category.assoc _ _ _).trans ((congrArg
    (vertexPower.π (op ⦋0⦌) ((X.curry _⦋0⦌).obj K) 0 ≫ ·) (coskVertices_app_zero_π X K)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The projection of the part at `x` induces weak homotopy equivalences of the spaces of arrows
from `x` to itself. -/
theorem isWeakEquivalence_homSpaceMapOfEq_basedPartι
    (kX : ∀ M, SSet.KanComplex (X.obj M)) :
    IsWeakEquivalence ((homSpaceMapOfEq (basedPartι X x) (objMap_basedPartι_basedPartPt X x)
      (objMap_basedPartι_basedPartPt X x)).app K) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex (((basedPart X x).curry _⦋1⦌).obj K) :=
    kanComplex_basedPart_obj kX x _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K) := kanComplex_tensor _ _
  have : SSet.KanComplex ((vertexPower.obj (op ⦋0⦌)).obj ((X.curry _⦋0⦌).obj K)) :=
    kanComplex_vertexPower _ _
  have := isIso_coskVertices_app_zero X K
  have sq := @isPullback_hoPullback_fst_tensor _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (isIso_lift_vertexPower_proj ((X.curry _⦋0⦌).obj K))
    (coskVertices_app_one_proj X K 0) (coskVertices_app_one_proj X K 1)
    (coskPoint_app_one_proj X x K 0) (coskPoint_app_one_proj X x K 1)
    (basedPart_map_fst X x K 0) (basedPart_map_path X x K 0)
    (basedPart_map_fst X x K 1) (basedPart_map_path X x K 1)
  have sq' : IsPullback (lift (((basedPart X x).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app K)
      (((basedPart X x).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app K))
      (((curryMap (basedPartι X x)).app (op ⦋1⦌)).app K)
      (((curryMap (basedPartι X x)).app (op ⦋0⦌)).app K ⊗ₘ
        ((curryMap (basedPartι X x)).app (op ⦋0⦌)).app K)
      (lift ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app K)
        ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app K)) := by
    change IsPullback _ ((basedPartι X x).app (op ((consFunctor n).obj (⦋1⦌, K.unop))))
      ((basedPartι X x).app (op ((consFunctor n).obj (⦋0⦌, K.unop))) ⊗ₘ
        (basedPartι X x).app (op ((consFunctor n).obj (⦋0⦌, K.unop)))) _
    rw [basedPartι_app_cons X x ⦋1⦌ K.unop, basedPartι_app_cons X x ⦋0⦌ K.unop]
    exact sq
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
  obtain ⟨hy, hψ, hP⟩ := @isWeakEquivalence_point_tensor_hoPullback _ _
    ((coskVertices X).app (op ((consFunctor n).obj (⦋0⦌, K.unop))))
    ((coskPoint X x).app (op ((consFunctor n).obj (⦋0⦌, K.unop)))) this (kX _)
    (kanComplex_vertexPower (op ⦋0⦌) ((X.curry _⦋0⦌).obj K))
    ((lift ((basedPart X x).objPoint (basedPartPt X x))
      ((basedPart X x).objPoint (basedPartPt X x))).app K)
  have hψ' : HomotopicalAlgebra.Fibration
      (((curryMap (basedPartι X x)).app (op ⦋0⦌)).app K ⊗ₘ
        ((curryMap (basedPartι X x)).app (op ⦋0⦌)).app K) := by
    change HomotopicalAlgebra.Fibration
      ((basedPartι X x).app (op ((consFunctor n).obj (⦋0⦌, K.unop))) ⊗ₘ
        (basedPartι X x).app (op ((consFunctor n).obj (⦋0⦌, K.unop))))
    rw [basedPartι_app_cons X x ⦋0⦌ K.unop]
    exact hψ
  exact @isWeakEquivalence_hoPullback_map_of_isPullback _ _ _ _ _ _ _ _ hψ' ‹_› ‹_› ‹_› hP sq' _
    hy _ _ _

end Fibre

/-- The looping of the part of `X` at `x`, however often iterated, is the looping of `X` at `x`
(Lemma 3.31 of Calaque and Scheimbauer for the first direction). -/
theorem isWeakEquivalence_iteratedLoopingMap_basedPartι (k : ℕ)
    {X : NUpleSimplicialSpace.{u} (n + (k + 1))} (kX : ∀ M, SSet.KanComplex (X.obj M)) (x : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((iteratedLoopingMap (k + 1) (basedPartι (n := n + k) X x)
      (objMap_basedPartι_basedPartPt (n := n + k) X x)).app K) :=
  isWeakEquivalence_iteratedLoopingMap_app k
    (homSpaceMapOfEq (basedPartι (n := n + k) X x)
      (objMap_basedPartι_basedPartPt (n := n + k) X x)
      (objMap_basedPartι_basedPartPt (n := n + k) X x))
    (objMap_homSpaceMapOfEq_idHom (basedPartι (n := n + k) X x)
      (objMap_basedPartι_basedPartPt (n := n + k) X x))
    (fun M => kanComplex_homSpace_obj (n := n + k)
      (X := basedPart (n := n + k) X x) (kanComplex_basedPart_obj (n := n + k) kX x)
      (basedPartPt (n := n + k) X x) (basedPartPt (n := n + k) X x) M)
    (fun M => kanComplex_homSpace_obj (n := n + k) (X := X) kX x x M)
    (fun M => isWeakEquivalence_homSpaceMapOfEq_basedPartι (n := n + k) X x M kX) K

/-! ### The part at the unit of a `Γ`-object -/

/-- The identity induces the identity of the part at an object. -/
theorem basedPartMap_id (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj)
    (h : objMap (𝟙 X) x = x) : basedPartMap (𝟙 X) h = 𝟙 (basedPart X x) := by
  ext k : 2
  dsimp only [basedPartMap, hoPullbackFunctor.map]
  refine Eq.trans ?_ (hoPullback.map_id (f := (coskVertices X).app k)
    (g := (coskPoint X x).app k))
  congr 1

/-- The induced maps of the parts compose. -/
theorem basedPartMap_comp {X Y W : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (g : Y ⟶ W)
    {x : X.Obj} {y : Y.Obj} {w : W.Obj} (hf : objMap f x = y) (hg : objMap g y = w)
    (hfg : objMap (f ≫ g) x = w) :
    basedPartMap (f ≫ g) hfg = basedPartMap f hf ≫ basedPartMap g hg := by
  ext k : 2
  dsimp only [basedPartMap, hoPullbackFunctor.map, NatTrans.comp_app]
  refine Eq.trans ?_ (hoPullback.map_comp _ _ _ (congrArg (fun t => t.app k)
    (coskVertices_naturality f)) (congrArg (fun t => t.app k) (coskPoint_naturality f hf)) _ _ _
    (congrArg (fun t => t.app k) (coskVertices_naturality g))
    (congrArg (fun t => t.app k) (coskPoint_naturality g hg))).symm
  congr 1

/-- The functor out of `Γ` whose value at `⟨m⟩` is the part of `A⟨m⟩` at the image of `e`. -/
noncomputable def basedPartGamma (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1) where
  obj m := basedPart (A.obj m) (gammaBase A e m)
  map f := basedPartMap (A.map f) (objMap_map_gammaBase A e f)
  map_id m := by
    have : ∀ (g : A.obj m ⟶ A.obj m) (_ : g = 𝟙 _) (h : objMap g (gammaBase A e m) = _),
        basedPartMap g h = 𝟙 _ := fun g hg h => by subst hg; exact basedPartMap_id _ _ h
    exact this _ (A.map_id m) _
  map_comp {m m' m''} f g := by
    have : ∀ (t : A.obj m ⟶ A.obj m'') (_ : t = A.map f ≫ A.map g)
        (h : objMap t (gammaBase A e m) = gammaBase A e m''),
        basedPartMap t h = basedPartMap (A.map f) (objMap_map_gammaBase A e f) ≫
          basedPartMap (A.map g) (objMap_map_gammaBase A e g) := fun t ht h => by
      subst ht
      exact basedPartMap_comp _ _ _ _ h
    exact this _ (A.map_comp f g) _

/-- The projection of the parts at the images of `e` to the values of `A`. -/
noncomputable def basedPartGammaι (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) : basedPartGamma A e ⟶ A where
  app m := basedPartι (A.obj m) (gammaBase A e m)
  naturality _ _ f := basedPartMap_ι (A.map f) (objMap_map_gammaBase A e f)

/-- The object `e` of the part of `A⟨0⟩` at `e`. -/
noncomputable def basedPartGammaPt (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (A.obj (0 : ℕ)).Obj) : ((basedPartGamma A e).obj (0 : ℕ)).Obj :=
  basedPartPt (A.obj (0 : ℕ)) (gammaBase A e (0 : ℕ))

/-- The chosen object lies over `e`. -/
theorem objMap_basedPartGammaι_basedPartGammaPt
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (e : (A.obj (0 : ℕ)).Obj) :
    objMap ((basedPartGammaι A e).app (0 : ℕ)) (basedPartGammaPt A e) = e := by
  refine (objMap_basedPartι_basedPartPt _ _).trans ?_
  have h : SegalGamma.unitHom (0 : ℕ) = 𝟙 _ := SegalGamma.hom_zero_ext _ _
  rw [gammaBase, h, A.map_id]
  rfl

/-- The looping at the unit of the part at the unit is the looping at the unit. -/
theorem isWeakEquivalence_loopGammaMap_basedPartGammaι (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + (k + 1))) (e : (A.obj (0 : ℕ)).Obj)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((loopGammaMap (k + 1) (basedPartGammaι (n := n + k) A e)
      (objMap_basedPartGammaι_basedPartGammaPt (n := n + k) A e)).app m).app K) := by
  have hb : gammaBase (basedPartGamma (n := n + k) A e) (basedPartGammaPt (n := n + k) A e) m =
      basedPartPt (n := n + k) (A.obj m) (gammaBase A e m) :=
    objMap_basedPartMap_basedPartPt (n := n + k) (A.map (SegalGamma.unitHom m))
      (objMap_map_gammaBase (n := n + (k + 1)) A e (SegalGamma.unitHom m))
  have key : ∀ (b : ((basedPartGamma (n := n + k) A e).obj m).Obj)
      (_ : b = basedPartPt (n := n + k) (A.obj m) (gammaBase A e m))
      (h : objMap ((basedPartGammaι (n := n + k) A e).app m) b = gammaBase A e m),
      IsWeakEquivalence ((iteratedLoopingMap (k + 1)
        ((basedPartGammaι (n := n + k) A e).app m) h).app K) := by
    rintro b rfl h
    exact isWeakEquivalence_iteratedLoopingMap_basedPartι k (kA m) (gammaBase A e m) K
  exact key _ hb _

end HigherCat
