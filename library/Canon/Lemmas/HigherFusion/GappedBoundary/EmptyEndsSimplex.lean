import Canon.Lemmas.HigherCat.LoopingEmptyBoundary
import Canon.Lemmas.HigherFusion.GappedBoundary.CirclePair
import Canon.Lemmas.HigherFusion.GappedBoundary.EmptyEndsLevel

/-!
# Simplices with empty ends in the bordisms of dimensions one to three

An `l`-simplex of the level `(1, k₀, k₁)` of the `m`-tuples of 3-framed bordisms whose two ends in
the first direction contain no points is an `l`-simplex of multi-index `(k₀, k₁)` of
`HigherFusion.framedBordLoop` over `⟨m⟩`: the intervals of its ends move to the unit intervals by
a smooth transition.  This is natural in the simplex, in the cuts and in the maps of `Γ`.

## Main definitions

* `HigherFusion.HasEmptySimplexEnds p`: the simplex `p` has empty ends in the first direction.
* `HigherFusion.emptyContraction`: the contraction of the empty bordisms to the unit intervals.
* `HigherFusion.emptyEndsLoop`: the map from the simplices with empty ends to the looping.
* `HigherFusion.loopSimplexOfEmptyEnds p h`: its value at a simplex.

## Main results

* `HigherFusion.map_loopSimplexOfEmptyEnds`, `HigherFusion.cuts_loopSimplexOfEmptyEnds`,
  `HigherFusion.gamma_loopSimplexOfEmptyEnds`: naturality.
* `HigherFusion.toCell_loopSimplexOfEmptyEnds`: the cell under it is the simplex.
-/

open CategoryTheory Simplicial Opposite Bundle MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

universe u

namespace HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + 1)} (v : U ⟶ X) {e : U.Obj}
  (P : Contraction U e) {x : X.Obj} (hx : objMap v e = x) {S : NUpleSimplicialSpace.{u} n}
  (g : S ⟶ loopSlice 1 X) (ε : S ⟶ loopSlice 1 U) (h : SameFaces 1 v g ε)
  (K : Fin n → SimplexCategory)

/-- A lifted vertex, written out. -/
theorem loopLift_one_app_vertex (q : (S.obj (op K)) _⦋0⦌)
    (a : Δ[0] ⟶ (X.curry _⦋1⦌).obj (op K)) (ha : a = SSet.const ((g.app (op K)).app (op ⦋0⦌) q))
    (γ : Δ[1] ⟶ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op K))
    (hγ : (SSet.const ((ε.app (op K)).app (op ⦋0⦌) q) : Δ[0] ⟶ (U.curry _⦋1⦌).obj (op K)) ≫
      endsPath v P (op K) = pathSpace.ofHom γ)
    (h₀) (h₁) :
    ((loopLift 1 v P hx g ε h).app (op K)).app (op ⦋0⦌) q = SSet.yonedaEquiv
      (hoPullback.mk (f := X.ends.app (op K)) (g := (lift (X.objPoint x) (X.objPoint x)).app (op K))
        a (𝟙 Δ[0]) (pathSpace.ofHom γ) h₀ h₁) := by
  refine ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (SSet.yonedaEquiv_const q))).symm.trans
    (congrArg SSet.yonedaEquiv ?_)
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (SSet.const q ≫ ·)
      (liftPoint_fst v P hx _ _ (h.ends K _ rfl _ rfl))).trans ?_)
    exact (SSet.const_comp _ _).trans (ha.symm.trans (hoPullback.mk_fst _ _ _ h₀ h₁).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (SSet.const q ≫ ·)
      (liftPoint_path v P hx _ _ (h.ends K _ rfl _ rfl))).trans ?_)
    refine Eq.trans ?_ (hoPullback.mk_path _ _ _ h₀ h₁).symm
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ endsPath v P (op K)) (SSet.const_comp q _)).trans hγ)

end HigherCat.NUpleSimplicialSpace

namespace HigherFusion

variable {m : ℕ} {k : Fin 2 → SimplexCategory} {L : SimplexCategoryᵒᵖ}

/-- The end `j` in the first direction of a simplex of the level `(1, k₀, k₁)`. -/
abbrev simplexEnd (j : Fin 2)
    (p : (((PBordFrGamma 3 3).obj m).obj (op ((consFunctor 2).obj (⦋1⦌, k)))).obj L) :
    (((PBordFrGamma 3 3).obj m).obj (op ((consFunctor 2).obj (⦋0⦌, k)))).obj L :=
  (((PBordFrGamma 3 3).obj m).map ((consFunctor 2).map
    ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 k) : (⦋0⦌, k) ⟶ (⦋1⦌, k))).op).app L p

/-- A simplex of the level `(1, k₀, k₁)` has empty ends in the first direction: its two ends there
contain no point of it. -/
def HasEmptySimplexEnds
    (p : (((PBordFrGamma 3 3).obj m).obj (op ((consFunctor 2).obj (⦋1⦌, k)))).obj L) : Prop :=
  ∀ j : Fin 2, (simplexEnd j p).1.2 = fun _ => ∅

/-- A simplex with empty ends in the first direction has empty boundary there. -/
theorem HasEmptySimplexEnds.hasEmptyBoundary
    {p : (((PBordFrGamma 3 3).obj m).obj (op ((consFunctor 2).obj (⦋1⦌, k)))).obj L}
    (h : HasEmptySimplexEnds p) :
    HasEmptyBoundary 1 framedBordThree.{u} m (op (loopIndex 1 k)) L (ULift.up p) := by
  intro M' φ i hi hφ
  obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
  refine ULift.ext _ _ (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
  refine Eq.trans (Set.iUnion_eq_empty.2 fun b : Fin 0 => b.elim0) ?_
  refine (Set.eq_empty_iff_forall_notMem.2 ?_).symm
  rintro z ⟨hz, hbox⟩
  refine Set.notMem_empty z ((congrFun (h ((φ.unop 0).toOrderHom 0)) β).subset ⟨hz, fun a => ?_⟩)
  obtain rfl | ⟨b, rfl⟩ : a = 0 ∨ ∃ b : Fin 2, a = b.succ := Fin.eq_zero_or_eq_succ a
  · exact ⟨(hbox 0).1, (hbox 0).2.trans_eq
      (congrArg (fun c => (p.1.1 0).b c z.1.1.2.2) (hφ (Fin.last _) 0))⟩
  · obtain ⟨r, hr⟩ := p.2.1
    obtain ⟨σ, hI, hG⟩ := hr β
    obtain ⟨q, rfl⟩ := hG.symm.subset hz
    have hs := σ.subset_box q.1.1 q.2.1 b.succ
    rw [hI] at hs
    exact hs

/-- A simplex with empty boundary in the first direction has empty ends there. -/
theorem hasEmptySimplexEnds_of_hasEmptyBoundary
    {p : (((PBordFrGamma 3 3).obj m).obj (op ((consFunctor 2).obj (⦋1⦌, k)))).obj L}
    (h : HasEmptyBoundary 1 framedBordThree.{u} m (op (loopIndex 1 k)) L (ULift.up p)) :
    HasEmptySimplexEnds p := fun j =>
  (congrArg (fun q => (ULift.down q).1.2) (h (op ((consFunctor 2).obj (⦋0⦌, k)))
    ((consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 k) : (⦋0⦌, k) ⟶ (⦋1⦌, k))).op 0
    Nat.one_pos fun _ _ => rfl)).symm.trans
    (funext fun _ => Set.iUnion_eq_empty.2 fun b : Fin 0 => b.elim0)

/-- A contraction keeps the unit interval. -/
theorem contract_const_unit (K l : ℕ) (c : Fin (l + 1) → ℝ) :
    (IntSimplex.const K l 0 1 zero_lt_one).contract c = IntSimplex.const K l 0 1 zero_lt_one := by
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · exact mul_zero _
  · show (1 - Real.smoothTransition (ExtSimplex.affine c s)) * 1 +
      Real.smoothTransition (ExtSimplex.affine c s) = 1
    ring

/-- The contraction of the empty bordisms to the empty manifold with unit intervals. -/
def emptyContraction : Contraction ((framedBordThree.{u}).obj (0 : ℕ)) emptyBordBase where
  homotopy M :=
    { app := fun L => TypeCat.ofHom fun p => ULift.up
        ⟨(fun b => (p.2.down.1.1 b).contract
            fun j => (((SSet.stdSimplex.objEquiv p.1).toOrderHom j : ℕ) : ℝ),
          fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩
      naturality := fun L L' f => by
        ext p : 3
        refine ULift.ext _ _ (Subtype.ext (Prod.ext (funext fun b => ?_)
          (funext fun β : Fin 0 => β.elim0)))
        exact (IntSimplex.contract_spatial f.unop.toOrderHom
          (fun j => (((SSet.stdSimplex.objEquiv p.1).toOrderHom j : ℕ) : ℝ))
          (p.2.down.1.1 b)).symm }
  naturality φ := by
    ext L p
    exact ULift.ext _ _ (Subtype.ext (Prod.ext rfl (funext fun β : Fin 0 => β.elim0)))
  incl_zero M := by
    ext L p
    refine ULift.ext _ _ (Subtype.ext (Prod.ext
      (funext fun b => IntSimplex.contract_eq_self ?_ _)
      (funext fun β : Fin 0 => β.elim0)))
    exact fun _ => Nat.cast_zero
  incl_one M := by
    ext L p
    refine ULift.ext _ _ (Subtype.ext (Prod.ext
      (funext fun b => (IntSimplex.contract_eq_unit ?_ _).trans ?_)
      (funext fun β : Fin 0 => β.elim0)))
    · exact fun _ => Nat.cast_one
    · rfl
  base M := by
    ext L p
    exact ULift.ext _ _ (Subtype.ext (Prod.ext (funext fun b => contract_const_unit _ _ _)
      (funext fun β : Fin 0 => β.elim0)))

/-- **Simplices with empty ends are simplices of the looping**, naturally: the intervals of their
ends move to the unit intervals. -/
def emptyEndsLoop :
    emptyBoundary 1 framedBordThree.{u} ⋙
        (Functor.whiskeringLeft _ _ _).obj (loopIndexFunctor 1).op ⟶ framedBordLoop.{u} :=
  cellLift 1 framedBordThree.{u} emptyContraction ≫
    loopGammaMap 1 (emptyBoundaryIncl 1 framedBordThree.{u}) rfl

/-- The simplex of the looping on a simplex with empty ends. -/
def loopSimplexOfEmptyEnds
    (p : (((PBordFrGamma 3 3).obj m).obj (op ((consFunctor 2).obj (⦋1⦌, k)))).obj L)
    (h : HasEmptySimplexEnds p) : (((framedBordLoop.{u}).obj m).obj (op k)).obj L :=
  (((emptyEndsLoop.{u}).app m).app (op k)).app L ⟨ULift.up p, h.hasEmptyBoundary⟩

section Naturality

variable {p : (((PBordFrGamma 3 3).obj m).obj (op ((consFunctor 2).obj (⦋1⦌, k)))).obj L}
  (h : HasEmptySimplexEnds p)

include h

/-- Faces and degeneracies of a simplex with empty ends have empty ends. -/
theorem HasEmptySimplexEnds.spatial {L' : SimplexCategoryᵒᵖ} (σ : L ⟶ L') :
    HasEmptySimplexEnds ((((PBordFrGamma 3 3).obj m).obj _).map σ p) :=
  hasEmptySimplexEnds_of_hasEmptyBoundary.{0} (h.hasEmptyBoundary.spatial σ)

/-- Selecting cuts keeps the ends empty. -/
theorem HasEmptySimplexEnds.cuts {k' : Fin 2 → SimplexCategory} (φ : k' ⟶ k) :
    HasEmptySimplexEnds ((((PBordFrGamma 3 3).obj m).map ((consFunctor 2).map
      ((𝟙 ⦋1⦌, φ) : (⦋1⦌, k') ⟶ (⦋1⦌, k))).op).app L p) :=
  hasEmptySimplexEnds_of_hasEmptyBoundary.{0} (h.hasEmptyBoundary.map _)

/-- The maps of `Γ`, unions and selections of entries, keep the ends empty. -/
theorem HasEmptySimplexEnds.gamma {m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m') :
    HasEmptySimplexEnds ((((PBordFrGamma 3 3).map f).app _).app L p) :=
  hasEmptySimplexEnds_of_hasEmptyBoundary.{0} (h.hasEmptyBoundary.gamma f)

/-- **Natural in the simplex.** -/
theorem map_loopSimplexOfEmptyEnds {L' : SimplexCategoryᵒᵖ} (σ : L ⟶ L') :
    (((framedBordLoop.{u}).obj m).obj (op k)).map σ (loopSimplexOfEmptyEnds p h) =
      loopSimplexOfEmptyEnds _ (h.spatial σ) :=
  (NatTrans.naturality_apply (((emptyEndsLoop.{u}).app m).app (op k)) σ _).symm

/-- **Natural in the cuts.** -/
theorem cuts_loopSimplexOfEmptyEnds {k' : Fin 2 → SimplexCategory} (φ : k' ⟶ k) :
    (((framedBordLoop.{u}).obj m).map φ.op).app L (loopSimplexOfEmptyEnds p h) =
      loopSimplexOfEmptyEnds _ (h.cuts φ) :=
  (congrArg (fun t => t.app L ⟨ULift.up p, h.hasEmptyBoundary⟩)
    (((emptyEndsLoop.{u}).app m).naturality φ.op)).symm

/-- **Natural in the maps of `Γ`.** -/
theorem gamma_loopSimplexOfEmptyEnds {m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m') :
    (((framedBordLoop.{u}).map f).app (op k)).app L (loopSimplexOfEmptyEnds p h) =
      loopSimplexOfEmptyEnds _ (h.gamma f) :=
  (congrArg (fun t => (t.app (op k)).app L ⟨ULift.up p, h.hasEmptyBoundary⟩)
    ((emptyEndsLoop.{u}).naturality f)).symm

/-- **The cell under the simplex of the looping is the simplex.** -/
theorem toCell_loopSimplexOfEmptyEnds :
    (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj m)
        (gammaBase framedBordThree.{u} emptyBordBase m) k).app L (loopSimplexOfEmptyEnds p h) =
      ULift.up p := by
  let A := framedBordThree.{u}
  let q : (((emptyBoundary 1 A).obj m).obj (op (loopIndex 1 k))).obj L :=
    ⟨ULift.up p, h.hasEmptyBoundary⟩
  have h₁ := congrArg (fun t => (t.app (op k)).app L q)
    (cellLift_comp_cells 1 A emptyContraction m)
  have h₂ := congrArg
    (fun t => t.app L ((((cellLift 1 A emptyContraction).app m).app (op k)).app L q))
    (iteratedLoopingMap_app_comp_toCell 1 ((emptyBoundaryIncl 1 A).app m)
      (x := gammaBase (emptyBoundary 1 A) (emptyBoundaryObj 1 A emptyBordBase) m)
      (y := gammaBase A emptyBordBase m) rfl k)
  exact h₂.trans (congrArg ((((emptyBoundaryIncl 1 A).app m).app (op (loopIndex 1 k))).app L) h₁)

end Naturality

/-- The unit map followed by the inclusion is the unit map. -/
theorem emptyBoundaryUnit_comp_incl (m : ℕ) :
    emptyBoundaryUnit 1 framedBordThree.{u} m ≫ (emptyBoundaryIncl 1 framedBordThree.{u}).app m =
      (framedBordThree.{u}).map (SegalGamma.unitHom m) :=
  rfl

/-- The map to the looping is the lift with the paths along the contraction. -/
theorem emptyEndsLoop_app (m : ℕ) (h) :
    (emptyEndsLoop.{u}).app m =
      loopLift 1 ((framedBordThree.{u}).map (SegalGamma.unitHom m)) emptyContraction rfl
        (𝟙 _ ≫ loopSliceMap 1 ((emptyBoundaryIncl 1 framedBordThree.{u}).app m))
        (emptyBoundaryForget 1 framedBordThree.{u} m) h :=
  loopLift_comp_iteratedLoopingMap 1 (emptyBoundaryUnit 1 framedBordThree.{u} m) emptyContraction
    (objMap_emptyBoundaryUnit 1 framedBordThree.{u} emptyBordBase m)
    ((emptyBoundaryIncl 1 framedBordThree.{u}).app m) (emptyBoundaryUnit_comp_incl m) rfl rfl _ _
    (sameFaces_emptyBoundaryForget 1 framedBordThree.{u} m)

/-- The path of tuples of empty bordisms from the intervals `I` to the unit intervals. -/
def emptyPath (m : ℕ) (I : ∀ i : Fin 3, IntSimplex (((consFunctor 2).obj (⦋0⦌, k)) i).len 0) :
    Δ[1] ⟶ (((framedBordThree.{u}).obj m).curry _⦋0⦌).obj (op k) :=
  SSet.yonedaEquiv.symm (ULift.up (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 m (K := op ((consFunctor 2).obj (⦋0⦌, k)))
    (L := op ⦋1⦌) fun i => ((I i).spatial fun _ => (0 : Fin 1)).contract ![0, 1]))

/-- The path of an end along the contraction is the path from its intervals. -/
theorem const_comp_endPath (m : ℕ) (j : Fin 2)
    (x : ((((framedBordThree.{u}).obj (0 : ℕ)).curry _⦋1⦌).obj (op k)) _⦋0⦌) :
    (Δ[1] ◁ SSet.const x) ≫ endPath ((framedBordThree.{u}).map (SegalGamma.unitHom m))
        emptyContraction j (op k) =
      fst Δ[1] Δ[0] ≫ emptyPath m (ULift.down
        (((((framedBordThree.{u}).obj (0 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app
          (op k)).app (op ⦋0⦌) x)).1.1 := by
  ext L s
  refine ULift.ext _ _ (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
  · refine Eq.trans ?_ (IntSimplex.contract_spatial
      (SSet.stdSimplex.objEquiv s.1).toOrderHom ![0, 1] _).symm
    refine congrArg₂ IntSimplex.contract (funext fun v => ?_) ?_
    · show (((SSet.stdSimplex.objEquiv s.1).toOrderHom v : ℕ) : ℝ) =
        ![0, 1] ((SSet.stdSimplex.objEquiv s.1).toOrderHom v)
      generalize (SSet.stdSimplex.objEquiv s.1).toOrderHom v = w
      revert w
      exact Fin.forall_fin_two.2 ⟨Nat.cast_zero, Nat.cast_one⟩
    · exact IntSimplex.spatial_comp (SSet.stdSimplex.objEquiv s.1).toOrderHom
        (fun _ => (0 : Fin 1)) ((ULift.down
          (((((framedBordThree.{u}).obj (0 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app
            (op k)).app (op ⦋0⦌) x)).1.1 i)
  · exact (Set.iUnion_eq_empty.2 fun b : Fin 0 => b.elim0).trans Set.preimage_empty.symm

/-- The path of an end of a vertex with empty boundary. -/
theorem const_comp_endPath_forget (j : Fin 2)
    (q : (((emptyBoundary 1 framedBordThree.{u}).obj m).obj (op (loopIndex 1 k))) _⦋0⦌) :
    (Δ[1] ◁ SSet.const
        (((emptyBoundaryForget 1 framedBordThree.{u} m).app (op k)).app (op ⦋0⦌) q)) ≫
        endPath ((framedBordThree.{u}).map (SegalGamma.unitHom m)) emptyContraction j (op k) =
      fst Δ[1] Δ[0] ≫ emptyPath m (simplexEnd (k := k) j q.1.down).1.1 :=
  const_comp_endPath m j _

/-- The paths of the ends of a vertex with empty boundary. -/
theorem const_comp_endsPath_forget
    (q : (((emptyBoundary 1 framedBordThree.{u}).obj m).obj (op (loopIndex 1 k))) _⦋0⦌) :
    SSet.const (((emptyBoundaryForget 1 framedBordThree.{u} m).app (op k)).app (op ⦋0⦌) q) ≫
        endsPath ((framedBordThree.{u}).map (SegalGamma.unitHom m)) emptyContraction (op k) =
      pathSpace.ofHom (lift (emptyPath.{u} m (simplexEnd (k := k) 0 q.1.down).1.1)
        (emptyPath.{u} m (simplexEnd (k := k) 1 q.1.down).1.1)) :=
  (comp_curry_lift _ _ _).trans (congrArg MonoidalClosed.curry
    ((congrArg₂ lift (const_comp_endPath_forget 0 q) (const_comp_endPath_forget 1 q)).trans
      (comp_lift _ _ _).symm))

/-- **The vertex of the looping on a vertex with empty ends**, written out: the vertex, with the
paths of empty bordisms from its ends. -/
theorem loopSimplexOfEmptyEnds_eq_mk
    (p : (((PBordFrGamma 3 3).obj m).obj (op ((consFunctor 2).obj (⦋1⦌, k)))) _⦋0⦌)
    (h : HasEmptySimplexEnds p) (h₀) (h₁) :
    loopSimplexOfEmptyEnds.{u} p h = SSet.yonedaEquiv
      (hoPullback.mk (f := ((framedBordThree.{u}).obj m).ends.app (op k))
        (SSet.const (ULift.up p)) (𝟙 Δ[0])
        (pathSpace.ofHom (lift (emptyPath.{u} m (simplexEnd 0 p).1.1)
          (emptyPath.{u} m (simplexEnd 1 p).1.1))) h₀ h₁) := by
  have hs := (sameFaces_emptyBoundaryForget 1 framedBordThree.{u} m).comp_map
    ((emptyBoundaryIncl 1 framedBordThree.{u}).app m) (emptyBoundaryUnit_comp_incl m)
  refine (congrArg (fun t => (t.app (op k)).app (op ⦋0⦌) ⟨ULift.up p, h.hasEmptyBoundary⟩)
    (emptyEndsLoop_app.{u} m hs)).trans ?_
  exact loopLift_one_app_vertex _ emptyContraction rfl _ _ hs k
    ⟨ULift.up p, h.hasEmptyBoundary⟩ _ rfl _ (const_comp_endsPath_forget _) h₀ h₁

/-- **For one bordism and vertices** the simplex is `HigherFusion.loopCellOfEmptyEnds`. -/
theorem loopSimplexOfEmptyEnds_eq_loopCellOfEmptyEnds
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋1⦌, k)))) _⦋0⦌)
    (h : HasEmptyEndsAt p) : loopSimplexOfEmptyEnds.{u} p h = loopCellOfEmptyEnds p h :=
  loopSimplexOfEmptyEnds_eq_mk p h _ _

/-- **For vertices without cuts** the simplex is `HigherFusion.tupleLoopOfEmptyEnds`. -/
theorem loopSimplexOfEmptyEnds_eq_tupleLoopOfEmptyEnds
    (p : (((PBordFrGamma 3 3).obj m).obj (op arrowLevel)) _⦋0⦌) (h : HasEmptyTupleEnds p) :
    loopSimplexOfEmptyEnds.{u} p h = tupleLoopOfEmptyEnds p h :=
  loopSimplexOfEmptyEnds_eq_mk (k := zeroIndex 2) p h _ _

end HigherFusion

end
