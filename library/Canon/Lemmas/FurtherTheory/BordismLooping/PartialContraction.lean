import Canon.Lemmas.FurtherTheory.BordismLooping.MovedFibre

/-!
# Loopings of partially contracted diagrams

If the levels of a multisimplicial space with a `⦋0⦌` in one of the first `k` directions contract
naturally to the degenerate images of an object, then a point of its `k`-fold looping at this object
is, up to homotopy, the cell under it: the remaining data, paths from the ends of this cell to the
object, are a contractible choice.

## Main definitions

* `FurtherTheory.PartialContraction k U e`: such a contraction.

## Main results

* `FurtherTheory.PartialContraction.isWeakEquivalence_toCell`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherTheory

/-- A contraction of the levels of an (n+k)-uple simplicial space `U` with a `⦋0⦌` in one of the
first `k` directions: homotopies of all levels, natural in the level, that end at the degenerate
images of an object `e` and stay there, and start at the identity on the levels in question. -/
structure PartialContraction (k : ℕ) {n : ℕ} (U : NUpleSimplicialSpace.{u} (n + k))
    (e : U.Obj) where
  /-- The homotopy at a level. -/
  homotopy (M : (Fin (n + k) → SimplexCategory)ᵒᵖ) : Δ[1] ⊗ U.obj M ⟶ U.obj M
  /-- The homotopies commute with the structure maps. -/
  naturality {M M' : (Fin (n + k) → SimplexCategory)ᵒᵖ} (φ : M ⟶ M') :
    (Δ[1] ◁ U.map φ) ≫ homotopy M' = homotopy M ≫ U.map φ
  /-- The homotopy starts at the identity on a level with a `⦋0⦌`. -/
  incl_zero (M : (Fin (n + k) → SimplexCategory)ᵒᵖ) (i : Fin (n + k)) (hi : (i : ℕ) < k)
    (hM : M.unop i = ⦋0⦌) : pathSpace.incl (U.obj M) 0 ≫ homotopy M = 𝟙 _
  /-- Each homotopy ends at the degenerate image of the object. -/
  incl_one (M : (Fin (n + k) → SimplexCategory)ᵒᵖ) :
    pathSpace.incl (U.obj M) 1 ≫ homotopy M = SSet.const (degenerate U e M)
  /-- Each homotopy is constant at the degenerate image of the object. -/
  base (M : (Fin (n + k) → SimplexCategory)ᵒᵖ) :
    (Δ[1] ◁ (SSet.const (degenerate U e M) : Δ[0] ⟶ U.obj M)) ≫ homotopy M =
      snd _ _ ≫ SSet.const (degenerate U e M)

section Pair

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj)

/-- The degenerate image of the identity of an object, as a point of the homotopy fibre. -/
theorem const_degenerate_idHom (L : (Fin n → SimplexCategory)ᵒᵖ)
    (w : (SSet.const (degenerate X x (op ((consFunctor n).obj (⦋1⦌, L.unop)))) : Δ[0] ⟶
        (X.curry _⦋1⦌).obj L) ≫ X.ends.app L =
      𝟙 _ ≫ (lift (X.objPoint x) (X.objPoint x)).app L) :
    (SSet.const (degenerate (X.homSpace x x) (X.idHom x) L) : Δ[0] ⟶ (X.homSpace x x).obj L) =
      hoPullback.lift w := by
  have h : ∀ {Y : SSet.{u}} (v : Δ[0] ⟶ Y), SSet.const (SSet.yonedaEquiv v) = v := fun v =>
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  refine (SSet.const_comp (X.idHom x) ((X.homSpace x x).map (toZero L.unop).op)).symm.trans ?_
  refine (congrArg (· ≫ _) (h _)).trans ?_
  have e : ((X.objPoint x).app (op (zeroIndex n)) ≫ (X.curry.σ 0).app (op (zeroIndex n))) ≫
      (X.curry _⦋1⦌).map (toZero L.unop).op =
      SSet.const (degenerate X x (op ((consFunctor n).obj (⦋1⦌, L.unop)))) :=
    (congrArg (· ≫ (X.curry _⦋1⦌).map (toZero L.unop).op) (h _).symm).trans
      ((SSet.const_comp (X.idArrow x) _).trans (congrArg SSet.const (degenerate_idArrow X x L)))
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (homSpace_map_fst x x _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.lift_fst _)).trans ?_)
    exact e.trans (hoPullback.lift_fst _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (homSpace_map_path x x _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.lift_path _)).trans ?_)
    refine Eq.trans ?_ (hoPullback.lift_path _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pathSpace.const_map _)))).trans ?_)
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (X.ends.naturality (toZero L.unop).op).symm).trans (Category.assoc _ _ _)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)

end Pair

variable {n k : ℕ} {U : NUpleSimplicialSpace.{u} (n + k + 1)} {e : U.Obj}
  (P : PartialContraction (k + 1) U e)

namespace PartialContraction

/-- The homotopy of the pairs of ends. -/
def pair (L : (Fin (n + k) → SimplexCategory)ᵒᵖ) :
    Δ[1] ⊗ (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj L ⟶ (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj L :=
  lift ((Δ[1] ◁ fst _ _) ≫ P.homotopy (op ((consFunctor (n + k)).obj (⦋0⦌, L.unop))))
    ((Δ[1] ◁ snd _ _) ≫ P.homotopy (op ((consFunctor (n + k)).obj (⦋0⦌, L.unop))))

/-- The homotopy of the pairs, at a pair of maps. -/
theorem whiskerLeft_lift_pair {W : SSet.{u}} (L : (Fin (n + k) → SimplexCategory)ᵒᵖ)
    (a b : W ⟶ (U.curry _⦋0⦌).obj L) :
    (Δ[1] ◁ lift a b) ≫ P.pair L =
      lift ((Δ[1] ◁ a) ≫ P.homotopy (op ((consFunctor (n + k)).obj (⦋0⦌, L.unop))))
        ((Δ[1] ◁ b) ≫ P.homotopy (op ((consFunctor (n + k)).obj (⦋0⦌, L.unop)))) := by
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
  · exact (whiskerLeft_comp_assoc _ _ _ _).symm.trans
      (congrArg (fun t => (Δ[1] ◁ t) ≫ _) (lift_fst _ _))
  · exact (whiskerLeft_comp_assoc _ _ _ _).symm.trans
      (congrArg (fun t => (Δ[1] ◁ t) ≫ _) (lift_snd _ _))

/-- The ends of a moved arrow are the moved ends. -/
theorem ends_pair (L : (Fin (n + k) → SimplexCategory)ᵒᵖ) :
    (Δ[1] ◁ U.ends.app L) ≫ P.pair L =
      P.homotopy (op ((consFunctor (n + k)).obj (⦋1⦌, L.unop))) ≫ U.ends.app L := by
  have h (j : Fin 2) :
      (Δ[1] ◁ (U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app L) ≫
        P.homotopy (op ((consFunctor (n + k)).obj (⦋0⦌, L.unop))) =
      P.homotopy (op ((consFunctor (n + k)).obj (⦋1⦌, L.unop))) ≫
        (U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app L := P.naturality _
  refine (P.whiskerLeft_lift_pair L ((U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app L)
    ((U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app L)).trans ?_
  exact (congrArg₂ lift (h 0) (h 1)).trans (comp_lift _ _ _).symm

/-- The pair of copies of the object is not moved. -/
theorem point_pair (L : (Fin (n + k) → SimplexCategory)ᵒᵖ) :
    (Δ[1] ◁ (lift (U.objPoint e) (U.objPoint e)).app L) ≫ P.pair L =
      snd _ _ ≫ (lift (U.objPoint e) (U.objPoint e)).app L := by
  have h : (Δ[1] ◁ (U.objPoint e).app L) ≫
      P.homotopy (op ((consFunctor (n + k)).obj (⦋0⦌, L.unop))) =
      snd _ _ ≫ (U.objPoint e).app L := P.base _
  refine (P.whiskerLeft_lift_pair L ((U.objPoint e).app L) ((U.objPoint e).app L)).trans ?_
  refine Eq.trans ?_ (comp_lift _ _ _).symm
  exact congrArg₂ lift h h

/-- The homotopy of the pairs at one of its ends. -/
theorem incl_pair (L : (Fin (n + k) → SimplexCategory)ᵒᵖ) (i : Fin 2) :
    pathSpace.incl _ i ≫ P.pair L =
      lift (fst _ _ ≫ pathSpace.incl _ i ≫
          P.homotopy (op ((consFunctor (n + k)).obj (⦋0⦌, L.unop))))
        (snd _ _ ≫ pathSpace.incl _ i ≫
          P.homotopy (op ((consFunctor (n + k)).obj (⦋0⦌, L.unop)))) := by
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (incl_comp_whiskerLeft (fst _ _) i)).trans (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (incl_comp_whiskerLeft (snd _ _) i)).trans (Category.assoc _ _ _))

/-- The homotopy of the pairs starts at the identity. -/
theorem incl_zero_pair (L : (Fin (n + k) → SimplexCategory)ᵒᵖ) :
    pathSpace.incl _ 0 ≫ P.pair L = 𝟙 _ := by
  have h := P.incl_zero (op ((consFunctor (n + k)).obj (⦋0⦌, L.unop))) 0 (Nat.succ_pos k) rfl
  refine (P.incl_pair L 0).trans ?_
  refine (congrArg₂ lift ((congrArg (fst _ _ ≫ ·) h).trans (Category.comp_id _))
    ((congrArg (snd _ _ ≫ ·) h).trans (Category.comp_id _))).trans ?_
  exact lift_fst_snd

/-- The homotopy of the pairs ends at the pair of copies of the object. -/
theorem incl_one_pair (L : (Fin (n + k) → SimplexCategory)ᵒᵖ) :
    pathSpace.incl _ 1 ≫ P.pair L = SSet.stdSimplex.isTerminalObj₀.from _ ≫
      (lift (U.objPoint e) (U.objPoint e)).app L := by
  have h := P.incl_one (op ((consFunctor (n + k)).obj (⦋0⦌, L.unop)))
  refine (P.incl_pair L 1).trans ?_
  refine Eq.trans ?_ (comp_lift _ _ _).symm
  refine congrArg₂ lift ((congrArg (fst _ _ ≫ ·) h).trans ?_)
    ((congrArg (snd _ _ ≫ ·) h).trans ?_)
  · exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
  · exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm

include P in
/-- The arrow under a point of the space of arrows is its only datum up to homotopy. -/
theorem isWeakEquivalence_homSpace_fst (L : (Fin (n + k) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (hoPullback.fst (U.ends.app L)
      ((lift (U.objPoint e) (U.objPoint e)).app L)) :=
  isWeakEquivalence_hoPullback_fst (P.incl_zero_pair L) (P.incl_one_pair L) (P.point_pair L)

/-- The homotopy of the pairs is natural in the level. -/
theorem pair_naturality {L L' : (Fin (n + k) → SimplexCategory)ᵒᵖ} (φ : L ⟶ L') :
    (Δ[1] ◁ (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).map φ) ≫ P.pair L' =
      P.pair L ≫ (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).map φ := by
  have h : (Δ[1] ◁ (U.curry _⦋0⦌).map φ) ≫
      P.homotopy (op ((consFunctor (n + k)).obj (⦋0⦌, L'.unop))) =
      P.homotopy (op ((consFunctor (n + k)).obj (⦋0⦌, L.unop))) ≫ (U.curry _⦋0⦌).map φ :=
    P.naturality _
  have e : (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).map φ =
      lift (fst _ _ ≫ (U.curry _⦋0⦌).map φ) (snd _ _ ≫ (U.curry _⦋0⦌).map φ) := rfl
  refine (congrArg (fun t => (Δ[1] ◁ t) ≫ P.pair L') e).trans ?_
  refine (P.whiskerLeft_lift_pair L' _ _).trans ?_
  refine Eq.trans (congrArg₂ lift ?_ ?_) (lift_map _ _ _ _).symm
  · exact (whiskerLeft_comp_assoc _ _ _ _).trans ((congrArg (_ ≫ ·) h).trans
      (Category.assoc _ _ _).symm)
  · exact (whiskerLeft_comp_assoc _ _ _ _).trans ((congrArg (_ ≫ ·) h).trans
      (Category.assoc _ _ _).symm)

omit P in
/-- The ends of the degenerate image of the object. -/
theorem const_degenerate_comp_ends (L : (Fin (n + k) → SimplexCategory)ᵒᵖ) :
    (SSet.const (degenerate U e (op ((consFunctor (n + k)).obj (⦋1⦌, L.unop)))) : Δ[0] ⟶
        (U.curry _⦋1⦌).obj L) ≫ U.ends.app L =
      𝟙 _ ≫ (lift (U.objPoint e) (U.objPoint e)).app L := by
  have h (j : Fin 2) : (SSet.const (degenerate U e (op ((consFunctor (n + k)).obj
      (⦋1⦌, L.unop)))) : Δ[0] ⟶ (U.curry _⦋1⦌).obj L) ≫
        (U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app L = (U.objPoint e).app L := by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    let d : ((⦋0⦌, L.unop) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶ (⦋1⦌, L.unop) :=
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 L.unop)
    have hd : (consFunctor (n + k)).map d ≫ toZero ((consFunctor (n + k)).obj (⦋1⦌, L.unop)) =
        toZero ((consFunctor (n + k)).obj (⦋0⦌, L.unop)) := hom_zeroIndex_ext _ _
    refine Eq.trans ?_ (congrArg (fun t => (U.map t.op).app (op ⦋0⦌) e) hd)
    rw [op_comp, U.map_comp]
    rfl
  refine (comp_lift _ _ _).trans ((congrArg₂ lift (h 0) (h 1)).trans ?_)
  exact (Category.id_comp _).symm

/-- A partial contraction passes to the space of arrows. -/
def homSpace : PartialContraction k (U.homSpace e e) (U.idHom e) where
  homotopy L := pushFibre (P.ends_pair L) (P.point_pair L)
  naturality {L L'} φ := whiskerLeft_map_pushFibre (P.point_pair L) (P.ends_pair L)
    (P.ends_pair L') (P.point_pair L') _ _ _ (NatTrans.naturality _ φ).symm
    (NatTrans.naturality _ φ).symm (P.naturality _) (P.pair_naturality φ)
  incl_zero L i hi hL := incl_zero_pushFibre _ _
    (P.incl_zero (op ((consFunctor (n + k)).obj (⦋1⦌, L.unop))) i.succ (Nat.succ_lt_succ hi) hL)
    (P.incl_zero_pair L)
  incl_one L := by
    have h := P.incl_one (op ((consFunctor (n + k)).obj (⦋1⦌, L.unop)))
    refine (incl_one_pushFibre _ _ (h.trans (SSet.comp_const _ _).symm) (P.incl_one_pair L)
      (const_degenerate_comp_ends L)).trans ?_
    refine (congrArg (_ ≫ ·) (const_degenerate_idHom U e L _).symm).trans ?_
    exact SSet.comp_const _ _
  base L := by
    have h := whiskerLeft_lift_pushFibre (P.ends_pair L) (P.point_pair L)
      (P.base (op ((consFunctor (n + k)).obj (⦋1⦌, L.unop)))) (const_degenerate_comp_ends L)
    rw [const_degenerate_idHom U e L (const_degenerate_comp_ends L)]
    exact h

end PartialContraction

/-- For a partially contracted diagram the point of an iterated looping is its underlying cell
up to homotopy. -/
theorem PartialContraction.isWeakEquivalence_toCell :
    ∀ (k : ℕ) {n : ℕ} {U : NUpleSimplicialSpace.{u} (n + k)} {e : U.Obj}
      (_ : PartialContraction k U e) (K : Fin n → SimplexCategory),
      IsWeakEquivalence (iteratedLooping.toCell k U e K)
  | 0, _, _, _, _, _ => isWeakEquivalence_id _
  | k + 1, _, _, _, P, K =>
      (isWeakEquivalence_toCell k P.homSpace K).comp
        (P.isWeakEquivalence_homSpace_fst (op (loopIndex k K)))

end FurtherTheory
