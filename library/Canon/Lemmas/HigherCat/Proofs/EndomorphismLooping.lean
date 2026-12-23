import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.LocalisedHom
import Canon.HigherCat.Pointed
import Canon.Lemmas.HigherCat.CellBoundary
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.LoopingPi
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.Links3.Proofs.HigherCategory.CellEndomorphisms

/-!
# Endomorphisms of an object and iterated loopings

The `k`-endomorphisms `HigherCat.kEnd k C x` of an object are the maps out of the `k`-cell that are
constant on its boundary.  The iterated looping `HigherCat.NUpleSimplicialSpace.iteratedLooping`
takes the arrows from the object to itself, then the arrows from its identity to itself, and so on,
`k` times.  Its objects are the `k`-endomorphisms, for spaces with Kan levels.

Both are compared with the cells of an injectively fibrant replacement whose faces are constant.

## Main results

* `HigherCat.EndomorphismLooping.isPullback_loopingCells`: cells with constant faces are maps out of
  the `k`-cell that are constant on its boundary.
* `HigherCat.exists_kEnd_iteratedLooping`: the `k`-endomorphisms are the objects of the iterated
  looping.
-/

universe u

open CategoryTheory Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen
open Published3.Links.StrictLooping Published3.Links.CellEndomorphisms

noncomputable section

namespace HigherCat

open NUpleSimplicialSpace

namespace EndomorphismLooping

variable {N : ℕ}

section Cells

/-- The two forms of the diagram represented by a multi-index. -/
def representableIso (a : Fin N → SimplexCategory) :
    Canon.mapSpace.uliftCorep.{u} (op a) ≅ representable.{u} a :=
  NatIso.ofComponents fun _ => (Functor.const SimplexCategoryᵒᵖ).mapIso (Equiv.toIso
    { toFun := fun f => ULift.up f.down.unop
      invFun := fun f => ULift.up f.down.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

/-- The level at a multi-index is the space of maps out of its representable. -/
def levelIso (a : Fin N → SimplexCategory) (X : NUpleSimplicialSpace.{u} N) :
    X.obj (op a) ≅ Canon.mapSpace (representable.{u} a) X :=
  (Canon.mapSpace.evalUliftCorep (op a) X).symm ≪≫
    { hom := Canon.mapSpace.precomp (representableIso a).inv X
      inv := Canon.mapSpace.precomp (representableIso a).hom X
      hom_inv_id := by
        rw [← Canon.mapSpace.precomp_comp, Iso.hom_inv_id, Canon.mapSpace.precomp_id]
      inv_hom_id := by
        rw [← Canon.mapSpace.precomp_comp, Iso.inv_hom_id, Canon.mapSpace.precomp_id] }

/-- A map out of a representable is constant on the boundary when the restrictions of its cell along
the maps in the boundary are constant. -/
theorem precomp_levelIso_eq_iff {a : Fin N → SimplexCategory} {X : NUpleSimplicialSpace.{u} N}
    {c : X.Obj} {l : SimplexCategoryᵒᵖ} (σ : (X.obj (op a)).obj l)
    (t : (Δ[0] : SSet.{u}).obj l) :
    (Canon.mapSpace.precomp (representableBoundaryι a) X).app l ((levelIso a X).hom.app l σ) =
      (SSet.const (Canon.mapSpace.ofHom ((representableBoundary a).constAt c)) : Δ[0] ⟶ _).app l t ↔
    ∀ (p : Fin N → SimplexCategory) (f : p ⟶ a),
      ULift.up f ∈ (representableBoundaryPresheaf.{u} a).obj (op p) →
        (X.map f.op).app l σ = constCell c p l := by
  have e (p : Fin N → SimplexCategory) (f : p ⟶ a) (l' : SimplexCategoryᵒᵖ)
      (s : (SSet.stdSimplex.obj l.unop : SSet.{u}).obj l') :
      (X.map f.op).app l' ((X.obj (op a)).map (SSet.stdSimplex.objEquiv s).op σ) =
        (X.obj (op p)).map (SSet.stdSimplex.objEquiv s).op ((X.map f.op).app l σ) :=
    NatTrans.naturality_apply (X.map f.op) _ σ
  constructor
  · intro h p f hf
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app h (op p)) l)
      ((⟨ULift.up f, hf⟩, Canon.mapSpace.idSimplex l) :
        ((representableBoundary.{u} a).obj (op p)).obj l × _))
    refine Eq.trans ?_ (e p f l (Canon.mapSpace.idSimplex l)).symm
    exact ((X.obj (op p)).map_id_apply l _).symm
  · intro h
    refine NatTrans.ext (funext fun p => SSet.hom_ext fun l' => ConcreteCategory.hom_ext _ _
      fun ⟨⟨f, hf⟩, s⟩ => ?_)
    refine (e p.unop f.down l' s).trans ?_
    rw [h p.unop f.down hf]
    refine ((X.obj p).map_comp_apply _ _ _).symm.trans ?_
    exact congrArg (fun g : l'.unop ⟶ ⦋0⦌ => (X.obj p).map g.op _) (Subsingleton.elim _ _)

/-- The multi-simplices of the boundary of the `k`-cell are those that are constant in one of the
first `k` directions. -/
theorem mem_cubeBoundary_iff_collapses {k : ℕ} {p : Fin N → SimplexCategory}
    (f : p ⟶ cellIndex N k) :
    ULift.up f ∈ (representableBoundaryPresheaf.{u} (cellIndex N k)).obj (op p) ↔
      Collapses k f := by
  refine (mem_cubeBoundary_iff (ULift.up.{u} f)).trans
    (exists_congr fun i => and_congr_right fun hi => ?_)
  have h : (cellIndex N k i).len = 1 := by simp [cellIndex, hi]
  refine ⟨fun hf => ⟨_, eq_const_of_not_surjective h _ hf⟩, fun ⟨e, he⟩ hs => ?_⟩
  obtain ⟨x, hx⟩ := hs 0
  obtain ⟨y, hy⟩ := hs (Fin.last _)
  change (f i).toOrderHom x = _ at hx
  change (f i).toOrderHom y = _ at hy
  rw [he] at hx hy
  have := congrArg Fin.val (hx.symm.trans hy)
  simp [h] at this

/-- The boundary of a representable is a subdiagram. -/
theorem mono_representableBoundaryι (a : Fin N → SimplexCategory) :
    Mono (representableBoundaryι.{u} a) :=
  have (K : (Fin N → SimplexCategory)ᵒᵖ) : Mono ((representableBoundaryι.{u} a).app K) :=
    have (l : SimplexCategoryᵒᵖ) : Mono (((representableBoundaryι.{u} a).app K).app l) :=
      (mono_iff_injective _).2 fun _ _ e => Subtype.ext e
    NatTrans.mono_of_mono_app _
  NatTrans.mono_of_mono_app _

end Cells

section Pointed

variable {A₀ A C C' : NUpleSimplicialSpace.{u} N}

/-- A map carries constant maps to constant maps. -/
theorem constAt_comp (φ : C ⟶ C') (x : C.Obj) :
    A.constAt x ≫ φ = A.constAt (objMap φ x) := by
  refine NatTrans.ext (funext fun m => (SSet.const_comp _ _).trans (congrArg SSet.const ?_))
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (φ.naturality (toZero m.unop).op) (op ⦋0⦌)) x

/-- The image of an object in the injectively fibrant replacement. -/
abbrev replacementObj (x : C.Obj) :
    NUpleSimplicialSpace.Obj (Canon.InjectiveReplacement.obj C) :=
  objMap (Canon.InjectiveReplacement.unit C) x

variable (j : A₀ ⟶ A) {E : SSet.{u}}
  {p : E ⟶ Canon.mapSpace A (Canon.InjectiveReplacement.obj C)} {q : E ⟶ Δ[0]} {x : C.Obj}

/-- Maps into the replacement that are constant on the base, as pointed maps. -/
def toPointedMapSpace (w : p ≫ Canon.mapSpace.precomp j _ =
      q ≫ SSet.const (Canon.mapSpace.ofHom (A₀.constAt (replacementObj x)))) :
    E ⟶ pointedMapSpace j C x :=
  hoPullback.lift w ≫ hoPullback.map (Bridge.coherentNatIso A C).inv (𝟙 _)
    (Bridge.coherentNatIso A₀ C).inv
    (by rw [Iso.comp_inv_eq, Category.assoc, Bridge.precomp_coherentNatIso,
      Iso.inv_hom_id_assoc])
    (by
      rw [SSet.const_comp, Category.id_comp, replacementObj, ← constAt_comp]
      refine congrArg SSet.const ((congrArg ((Bridge.coherentNatIso A₀ C).inv.app (op ⦋0⦌))
        (CobordismGeneral.Models.coherentNatIso_ofNatTrans (A₀.constAt x)).symm).trans ?_)
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (Bridge.coherentNatIso A₀ C).hom_inv_id _) _)

/-- The transformation under the pointed map of a map into the replacement. -/
theorem toPointedMapSpace_forget (w : p ≫ Canon.mapSpace.precomp j _ =
      q ≫ SSet.const (Canon.mapSpace.ofHom (A₀.constAt (replacementObj x)))) :
    toPointedMapSpace j w ≫ pointedMapSpace.forget j C x =
      p ≫ (Bridge.coherentNatIso A C).inv := by
  rw [toPointedMapSpace, pointedMapSpace.forget, Category.assoc, hoPullback.map_fst,
    hoPullback.lift_fst_assoc]

/-- For a target with Kan levels the pointed maps are the maps into the replacement that are
constant on the base. -/
theorem isWeakEquivalence_toPointedMapSpace [Mono j] (hC : ∀ K, SSet.KanComplex (C.obj K))
    (h : IsPullback p q (Canon.mapSpace.precomp j _)
      (SSet.const (Canon.mapSpace.ofHom (A₀.constAt (replacementObj x))))) :
    IsWeakEquivalence (toPointedMapSpace j h.w) := by
  have hR := Canon.InjectiveReplacement.isInjectivelyFibrant hC
  have := Canon.mapSpace.kanComplex hR (X := A)
  have := Canon.mapSpace.kanComplex hR (X := A₀)
  have := Bridge.kanComplex_coherentNat A hC
  have := Bridge.kanComplex_coherentNat A₀ hC
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := Canon.mapSpace.fibration_precomp j hR
  exact (isWeakEquivalence_hoPullback_lift_of_fibration_fst h).comp
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
      (isWeakEquivalence_id _) (isWeakEquivalence_of_isIso _) _ _)

end Pointed

section Counit

variable (C : NUpleSimplicialSpace.{u} N)

/-- The value of a coherent transformation out of a representable at the identity is the value of
the cell of its map into the replacement. -/
theorem coherentNatIso_levelIso_counit (a : Fin N → SimplexCategory) :
    (Bridge.coherentNatIso (representable.{u} a) C).hom ≫ (levelIso a _).inv ≫
        Canon.InjectiveReplacement.counit C (op a) =
      coherentNat.evalAt (F := representable.{u} a) (op a) (ULift.up (𝟙 a)) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ =>
    congrArg ((φ.1 0 (ComposableArrows.mk₀ (op a))).app l) ?_
  exact Prod.ext (congrArg ULift.up (Category.id_comp (𝟙 a)))
    (Prod.ext (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
      (SSet.stdSimplex.objEquiv.injective (Category.comp_id (𝟙 l.unop))))

/-- The values at equal indices agree. -/
theorem counit_comp_map_eqToHom {a b : Fin N → SimplexCategory} (h : a = b) :
    Canon.InjectiveReplacement.counit C (op b) ≫ C.map (eqToHom h).op =
      (Canon.InjectiveReplacement.obj C).map (eqToHom h).op ≫
        Canon.InjectiveReplacement.counit C (op a) := by
  subst h
  simp

end Counit

variable {k n : ℕ}

/-- The cells under the objects of a strict looping have size one in the looped directions. -/
theorem ones_zeroIndex_apply : ∀ (k : ℕ) {n : ℕ} (l : Fin (n + k)),
    (ones k).obj (zeroIndex n) l = if l.val < k then ⦋1⦌ else ⦋0⦌
  | 0, _, _ => (if_neg (Nat.not_lt_zero _)).symm
  | k + 1, _, l => by
    cases l using Fin.cases with
    | zero => exact (if_pos (Nat.succ_pos k)).symm
    | succ l =>
      exact (ones_zeroIndex_apply k l).trans (if_congr Nat.succ_lt_succ_iff.symm rfl rfl)

variable (k n) in
/-- The cells under the objects of a strict looping are the `k`-cells. -/
theorem ones_zeroIndex : (ones k).obj (zeroIndex n) = cellIndex (n + k) k :=
  funext (ones_zeroIndex_apply k)

variable (k n) in
/-- The cells under the objects of an iterated looping are the `k`-cells. -/
theorem loopIndex_zeroIndex : loopIndex k (zeroIndex n) = cellIndex (n + k) k :=
  funext (loopIndex_zeroIndex_apply k)

section Strict

variable (X : NUpleSimplicialSpace.{u} (n + k)) (c : X.Obj)

/-- The objects of a strict looping are the cells whose restrictions along maps that are constant in
one of the looped directions are constant. -/
theorem exists_inclusion_iff {a : Fin (n + k) → SimplexCategory}
    (h : (ones k).obj (zeroIndex n) = a) {l : SimplexCategoryᵒᵖ} (σ : (X.obj (op a)).obj l) :
    (∃ τ, (X.map (eqToHom h.symm).op).app l
        (((inclusion k X c).app (op (zeroIndex n))).app l τ) = σ) ↔
      ∀ (p : Fin (n + k) → SimplexCategory) (f : p ⟶ a), Collapses k f →
        (X.map f.op).app l σ = constCell c p l := by
  subst h
  refine Iff.trans ?_ (mem_range_inclusion_iff k X c (op (zeroIndex n)) l σ)
  simp

/-- The objects of a strict looping, as maps out of the `k`-cell. -/
def loopingCells : (strictLooping k X c).obj (op (zeroIndex n)) ⟶
    Canon.mapSpace (representable.{u} (cellIndex (n + k) k)) X :=
  (inclusion k X c).app (op (zeroIndex n)) ≫ X.map (eqToHom (ones_zeroIndex k n).symm).op ≫
    (levelIso _ X).hom

/-- The objects of a strict looping are the maps out of the `k`-cell that are constant on its
boundary. -/
theorem isPullback_loopingCells : IsPullback (loopingCells X c)
    (SSet.stdSimplex.isTerminalObj₀.from _)
    (Canon.mapSpace.precomp (representableBoundaryι (cellIndex (n + k) k)) X)
    (SSet.const (Canon.mapSpace.ofHom ((representableBoundary _).constAt c))) := by
  have h {l : SimplexCategoryᵒᵖ} (σ : (X.obj (op (cellIndex (n + k) k))).obj l)
      (t : (Δ[0] : SSet.{u}).obj l) :=
    (precomp_levelIso_eq_iff (c := c) σ t).trans ((forall₂_congr fun _ f => imp_congr_left
      (mem_cubeBoundary_iff_collapses.{u} f)).trans
        (exists_inclusion_iff X c (ones_zeroIndex k n) σ).symm)
  have hL (l : SimplexCategoryᵒᵖ) :
      Function.Bijective ((levelIso (cellIndex (n + k) k) X).hom.app l) :=
    (isIso_iff_bijective _).1 inferInstance
  refine isPullback_of_forall_app ?_ ?_ ?_
  · refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun τ => ?_
    exact (h _ ((SSet.stdSimplex.isTerminalObj₀.from _).app l τ)).2 ⟨τ, rfl⟩
  · intro l τ τ' hτ _
    have hE : Function.Injective ((X.map (eqToHom (ones_zeroIndex k n).symm).op).app l) :=
      ((isIso_iff_bijective _).1 inferInstance).1
    exact inclusion_injective k X c (op (zeroIndex n)) l (hE ((hL l).1 hτ))
  · intro l ψ t hψ
    obtain ⟨σ, rfl⟩ := (hL l).2 ψ
    obtain ⟨τ, rfl⟩ := (h σ t).1 hψ
    exact ⟨τ, rfl, SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩

end Strict

variable {C : NUpleSimplicialSpace.{u} (n + k)} (x : C.Obj)

/-- The objects of the strict looping of the replacement, as endomorphisms. -/
def strictToEnd : (strictLooping k (Canon.InjectiveReplacement.obj C) (replacementObj x)).obj
    (op (zeroIndex n)) ⟶ kEnd k C x :=
  toPointedMapSpace _ (isPullback_loopingCells _ _).w

/-- The cell under the endomorphism of an object of the strict looping of the replacement. -/
theorem strictToEnd_toCell : strictToEnd x ≫ kEnd.toCell k C x =
    (inclusion k (Canon.InjectiveReplacement.obj C) (replacementObj x)).app (op (zeroIndex n)) ≫
      (Canon.InjectiveReplacement.obj C).map (eqToHom (ones_zeroIndex k n).symm).op ≫
        Canon.InjectiveReplacement.counit C (op (cellIndex (n + k) k)) := by
  rw [kEnd.toCell, ← coherentNatIso_levelIso_counit, strictToEnd, ← Category.assoc,
    toPointedMapSpace_forget, Category.assoc, Iso.inv_hom_id_assoc]
  simp only [loopingCells, Category.assoc, Iso.hom_inv_id_assoc]

/-- The endomorphism and the object of the iterated looping that come from an object of the strict
looping of the replacement have the same cell. -/
theorem toLooping_toCell_counit :
    (toLooping k (𝟙 (Canon.InjectiveReplacement.obj C)) (c := replacementObj x)
        (y := replacementObj x) rfl).app (op (zeroIndex n)) ≫
          iteratedLooping.toCell k _ _ (zeroIndex n) ≫
            Canon.InjectiveReplacement.counit C (op (loopIndex k (zeroIndex n))) =
      strictToEnd x ≫ kEnd.toCell k C x ≫ C.map (eqToHom (loopIndex_zeroIndex k n)).op := by
  have := isIso_onesTo k (zeroIndex n)
  have h := toLooping_app_comp_toCell k (𝟙 (Canon.InjectiveReplacement.obj C))
    (c := replacementObj x) (y := replacementObj x) rfl (zeroIndex n)
  rw [← Category.assoc, h, ← Category.assoc (strictToEnd x), strictToEnd_toCell]
  simp only [Category.assoc]
  rw [counit_comp_map_eqToHom, eq_eqToHom_of_isIso (onesTo k (zeroIndex n))
    ((loopIndex_zeroIndex k n).trans (ones_zeroIndex k n).symm), ← Functor.map_comp_assoc,
    ← op_comp, eqToHom_trans]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

end EndomorphismLooping

open EndomorphismLooping

variable {k n : ℕ} {C : NUpleSimplicialSpace.{u} (n + k)}

/-- **The `k`-endomorphisms of an object are the objects of the `k`-fold looping at it.**  For a
multi-simplicial space with Kan levels the two spaces are weakly equivalent, and the equivalence
keeps the `k`-morphism under an endomorphism up to homotopy. -/
theorem exists_kEnd_iteratedLooping (hC : ∀ K, SSet.KanComplex (C.obj K)) (x : C.Obj) :
    ∃ f : kEnd k C x ⟶ (iteratedLooping k C x).obj (op (zeroIndex n)), IsWeakEquivalence f ∧
      HomotopyClass.mk (f ≫ iteratedLooping.toCell k C x (zeroIndex n)) =
        HomotopyClass.mk (kEnd.toCell k C x ≫ C.map (eqToHom (loopIndex_zeroIndex k n)).op) := by
  let R : NUpleSimplicialSpace.{u} (n + k) := Canon.InjectiveReplacement.obj C
  have hR : Canon.IsInjectivelyFibrant R := Canon.InjectiveReplacement.isInjectivelyFibrant hC
  let y : R.Obj := replacementObj x
  let a := strictToEnd x
  let b := (toLooping k (𝟙 R) (c := y) (y := y) rfl).app (op (zeroIndex n))
  let c := (iteratedLoopingMap k (Canon.InjectiveReplacement.unit C) (x := x) (y := y) rfl).app
    (op (zeroIndex n))
  have := mono_representableBoundaryι.{u} (cellIndex (n + k) k)
  have ha : IsWeakEquivalence a :=
    isWeakEquivalence_toPointedMapSpace _ hC (isPullback_loopingCells _ _)
  have hb : IsWeakEquivalence b := isWeakEquivalence_toLooping k (𝟙 R) rfl hR hR.kanComplex_obj
    (fun _ => isWeakEquivalence_id _) _
  have hc : IsWeakEquivalence c := isWeakEquivalence_iteratedLoopingMap_app k _ rfl hC
    hR.kanComplex_obj (CobordismGeneral.Models.isWeakEquivalence_unit C) _
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex ((strictLooping k R y).obj (op (zeroIndex n))) :=
    have := Canon.mapSpace.fibration_precomp (representableBoundaryι.{u} (cellIndex (n + k) k)) hR
    have := fibration_of_isPullback (isPullback_loopingCells R y)
    isFibrant_of_fibration (SSet.stdSimplex.isTerminalObj₀.from _)
  have : SSet.KanComplex (kEnd k C x) :=
    have := Bridge.kanComplex_coherentNat (representable.{u} (cellIndex (n + k) k)) hC
    have := Bridge.kanComplex_coherentNat (representableBoundary.{u} (cellIndex (n + k) k)) hC
    kanComplex_hoPullback _ _
  have := kanComplex_iteratedLooping_obj k hC x (op (zeroIndex n))
  have := kanComplex_iteratedLooping_obj k hR.kanComplex_obj y (op (zeroIndex n))
  obtain ⟨a', haa', ha'a⟩ := ha.exists_homotopyInverse
  obtain ⟨c', hcc', hc'c⟩ := hc.exists_homotopyInverse
  have ha' : IsWeakEquivalence a' := isWeakEquivalence_of_homotopyInverse a' a ha'a haa'
  have hc' : IsWeakEquivalence c' := isWeakEquivalence_of_homotopyInverse c' c hc'c hcc'
  refine ⟨a' ≫ b ≫ c', ha'.comp (hb.comp hc'), ?_⟩
  let ρ := Canon.InjectiveReplacement.counit C (op (loopIndex k (zeroIndex n)))
  have hT : c ≫ iteratedLooping.toCell k R y (zeroIndex n) ≫ ρ =
      iteratedLooping.toCell k C x (zeroIndex n) := by
    rw [← Category.assoc, iteratedLoopingMap_app_comp_toCell, Category.assoc,
      Canon.InjectiveReplacement.unit_counit, Category.comp_id]
  have h₁ := HomotopyClass.mk_comp_congr_right (a' ≫ b) (HomotopyClass.mk_comp_congr_left hc'c
    (iteratedLooping.toCell k R y (zeroIndex n) ≫ ρ))
  have h₂ := HomotopyClass.mk_comp_congr_left ha'a
    (kEnd.toCell k C x ≫ C.map (eqToHom (loopIndex_zeroIndex k n)).op)
  rw [← hT]
  simp only [Category.assoc, Category.id_comp] at h₁ h₂ ⊢
  exact h₁.trans ((congrArg (fun t => HomotopyClass.mk (a' ≫ t))
    (toLooping_toCell_counit x)).trans h₂)

end HigherCat
