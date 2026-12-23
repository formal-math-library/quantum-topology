import Canon.CobordismSingularities.Structured.LoopTheories

/-!
# The target of the value at the half-interval

A theory with free boundary and values in a looping has an arrow out of the unit as its value at the
half-interval.  The target of this arrow is the value that its restriction to empty free boundary
takes at the end of the half-interval, the framed point with the frame `∂₁, …, ∂_d, ∂₀`.

## Main definitions and results

* `FurtherNotions.BoundaryLoopTheories.framedEnd`: the end of the half-interval.
* `FurtherNotions.BoundaryLoopTheories.evalFramed`: the values of framed theories.
* `FurtherNotions.BoundaryLoopTheories.evalLoopHalfInterval_comp_loopTarget`: the target.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord CobordismSingularities

namespace FurtherNotions.BoundaryLoopTheories

variable {n m : ℕ}

/-- Morphisms into a multi-index with only zeros are equal. -/
theorem hom_ext_of_zero {l c : Fin n → SimplexCategory} (hc : ∀ d, c d = ⦋0⦌) (f g : l ⟶ c) :
    f = g := by
  funext d
  have key : ∀ {x y : SimplexCategory}, y = ⦋0⦌ → ∀ a b : x ⟶ y, a = b := by
    rintro x y rfl a b
    exact SimplexCategory.isTerminalZero.hom_ext a b
  exact key (hc d) _ _

/-- An equality of multi-indices keeps the vertices. -/
theorem eqToHom_val {a b : Fin n → SimplexCategory} (q : a = b) (j : Fin n)
    (z : Fin ((a j).len + 1)) : (((eqToHom q : a ⟶ b) j).toOrderHom z).val = z.val := by
  subst q
  rfl

/-- The last vertices of the multi-index of the 1-morphisms. -/
def lastVertex (m : ℕ) : zeroIndex (m + 1) ⟶ morphismIndex (m + 1) 1 :=
  fun _ => SimplexCategory.const _ _ (Fin.last _)

/-- Followed by the inclusion of the `k`-morphisms as targets, the map of the looped directions is
the identity. -/
theorem targetHom_comp_toLooped {k : ℕ} (hk : k < n) :
    targetHom (⟨k, hk⟩ : Fin n) ≫ toLooped n k = 𝟙 _ := by
  funext d
  by_cases hd : d.val < k
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    have kb : ∀ {x y : SimplexCategory} (p : x = y) (z : Fin (x.len + 1)),
        ((eqToHom p).toOrderHom z).val = z.val := by
      rintro x y rfl z
      rfl
    show ((toLooped n k d).toOrderHom _).val = x.val
    simp only [toLooped, dif_pos hd]
    exact (kb _ _).trans (targetHom_ne_val (fun h => hd.ne (congrArg Fin.val h)) x)
  · have hz : morphismIndex n k d = ⦋0⦌ := morphismIndex_of_le (Nat.le_of_not_lt hd)
    have : Subsingleton (morphismIndex n k d ⟶ morphismIndex n k d) := by
      rw [hz]
      exact ⟨SimplexCategory.isTerminalZero.hom_ext⟩
    exact Subsingleton.elim _ _

/-- In the last directions the inclusion of the targets is that of the last vertices. -/
theorem map_targetHom {k : ℕ} (hk : k < n) (e : k + (m + 1) = n) :
    (lastDirections e).map (targetHom (⟨k, hk⟩ : Fin n)) ≫
        eqToHom (lastDirections_morphismIndex e) =
      toZero ((lastDirections e).obj (morphismIndex n k)) ≫ lastVertex m := by
  funext i
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
  refine (eqToHom_val _ _ _).trans ?_
  cases i using Fin.cases with
  | zero =>
    have h0 : ∀ d : Fin n, d = ⟨k, hk⟩ → ∀ y,
        ((targetHom (⟨k, hk⟩ : Fin n) d).toOrderHom y).val = 1 := by
      rintro d rfl y
      exact targetHom_self_val _ y
    exact h0 _ (Fin.ext (Nat.add_zero _)) x
  | succ i =>
    have hl : morphismIndex (m + 1) 1 i.succ = ⦋0⦌ :=
      morphismIndex_of_le (Nat.succ_le_succ (Nat.zero_le _))
    have hz : ∀ {a : SimplexCategory}, a = ⦋0⦌ → ∀ z : Fin (a.len + 1), z.val = 0 := by
      rintro a rfl z
      exact Nat.lt_one_iff.1 z.isLt
    refine (hz ?_ _).trans (hz hl _).symm
    exact morphismIndex_of_le (show k + 1 ≤ k + (i.succ : ℕ) by simp)

section Cells

variable {G : SSet.{0}} [GrpObj G] (k : ℕ)

/-- The target of a suspended arrow is the suspended target. -/
theorem target_cubeProductUnitCell (e : k + (m + 1) = n)
    (A : SegalGamma × (Fin (m + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G)
    (p : (A.obj (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
    (hp : (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (A ⋙ Mod.forget _)) p) :
    Functor.whiskerRight (pointedCellMap (targetHom ⟨k, by omega⟩)
        (outOfUnit_comp_targetHom ⟨k, by omega⟩))
        (uliftFunctor.{0, 0} ⋙ SimplicialObject.const (Type 0)) ≫
      cubeProductUnitCell G k e A p hp =
    cubeProductCell G k e A ((A.map (Prod.mkHom (𝟙 _) (lastVertex m).op :
      (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _) ⟶
        ((1 : ℕ), op (zeroIndex (m + 1))))).hom.app _ p) := by
  have hk : k < n := by omega
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (Prod.ext ?_ ?_)
  · show (s.down.1.1 ≫ targetHom _) ≫ toLooped n k = s.down.1.1 ≫ 𝟙 _
    rw [Category.assoc, targetHom_comp_toLooped hk]
  · refine congrArg ((A.obj _).X.map _) ?_
    show (A.map _).hom.app _ ((A.map _).hom.app _ p) =
      (A.map _).hom.app _ ((A.map _).hom.app _ ((A.map _).hom.app _ p))
    erw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
      ← Mod.comp_hom', ← Mod.comp_hom', ← Mod.comp_hom', ← A.map_comp, ← A.map_comp, ← A.map_comp]
    refine congrArg (fun t => (A.map t).hom.app _ p) (Prod.ext rfl ?_)
    refine Quiver.Hom.unop_inj ?_
    show (lastDirections e).map (s.down.1.1 ≫ targetHom _) ≫
        eqToHom (lastDirections_morphismIndex e) =
      ((lastDirections e).map s.down.1.1 ≫ toZero _) ≫ lastVertex m
    rw [Functor.map_comp, Category.assoc, map_targetHom hk e, Category.assoc]

/-- A map of diagrams moves a suspended cell by the map. -/
theorem cubeProductCell_map (e : k + m = n)
    {A A' : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G}
    (t : A ⟶ A') (p : (A.obj (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).X _⦋0⦌) :
    cubeProductCell G k e A p ≫ Functor.whiskerRight (cubeProductModMap G k e t) (Mod.forget _) =
      cubeProductCell G k e A' ((t.app _).hom.app _ p) := by
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine Subtype.ext (Prod.ext rfl ?_)
  have nat : ∀ {Y Z} (f : Y ⟶ Z) (D : SimplexCategoryᵒᵖ) a,
      (t.app Z).hom.app D ((A.map f).hom.app D a) = (A'.map f).hom.app D ((t.app Y).hom.app D a) :=
    fun f D a => ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg Mod.Hom.hom (t.naturality f)) D) a
  exact ((NatTrans.naturality_apply _ _ _).trans (congrArg _ ((nat _ _ _).trans
    (congrArg _ (nat _ _ _)))) :)

end Cells

/-- A restricted and moved cell. -/
theorem map_uncurry {N : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) {X : SegalGamma}
    (g : @Quiver.Hom SegalGamma _ (1 : ℕ) X) {c c' : Fin N → SimplexCategory} (φ : c' ⟶ c)
    (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌) :
    ((A.map g).app (op c')).app _ (((A.obj (1 : ℕ)).map φ.op).app _ p) =
      ((Functor.uncurry.obj A).map (Prod.mkHom g φ.op :
        (((1 : ℕ), op c) : SegalGamma × _) ⟶ (X, op c'))).app _ p :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((A.map g).naturality φ.op) (op ⦋0⦌)) p

variable (k d : ℕ) (e : k + (d + 1) = n)

/-- The end of the half-interval, a framed point. -/
noncomputable def framedEnd (d : ℕ) :
    ((Functor.uncurry.obj (framedBlockMod d)).obj
      (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).X _⦋0⦌ :=
  (((PBordFrGamma (d + 1) (d + 1)).obj (1 : ℕ)).map (Quiver.Hom.op
    (X := zeroIndex (d + 1)) (Y := morphismIndex (d + 1) (0 : Fin (d + 1)).val)
    fun _ => SimplexCategory.const _ _ 0)).app _ (halfIntervalEnd d).object

/-- The inclusion takes the framed end to the target of the half-interval. -/
theorem inclusion_framedEnd :
    (((Functor.uncurry.map (halfIntervalEndModInclusion d)).app
      (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).hom.app _ (framedEnd d)) =
      ((Functor.uncurry.obj (halfIntervalEndMod d)).map (Prod.mkHom (𝟙 _) (lastVertex d).op :
        (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _) ⟶
          ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app _
            ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel) := by
  let z : zeroIndex (d + 1) ⟶ morphismIndex (d + 1) (0 : Fin (d + 1)).val :=
    fun _ => SimplexCategory.const _ _ 0
  have hz : z ≫ targetHom (0 : Fin (d + 1)) = lastVertex d := by
    funext j
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    show ((targetHom (0 : Fin (d + 1)) j).toOrderHom ((z j).toOrderHom x)).val =
      (morphismIndex (d + 1) 1 j).len
    by_cases hj : j = 0
    · subst hj
      exact targetHom_self_val _ _
    · have h1 : morphismIndex (d + 1) 1 j = ⦋0⦌ :=
        morphismIndex_of_le (Nat.one_le_iff_ne_zero.2 fun h => hj (Fin.ext h))
      refine (targetHom_ne_val hj _).trans ?_
      show (0 : ℕ) = _
      rw [h1]
  have hn := ConcreteCategory.congr_hom (NatTrans.congr_app
    (((halfIntervalEnd d).frInclusion.app (1 : ℕ)).naturality z.op) (op ⦋0⦌))
    (halfIntervalEnd d).object
  refine Eq.trans hn ((congrArg (fun t =>
    (((halfIntervalEnd d).datum.bord.obj (1 : ℕ)).map z.op).app (op ⦋0⦌) t)
      (halfIntervalEnd d).target_cone.symm).trans ?_)
  refine Eq.trans ?_ (map_uncurry (halfIntervalEnd d).datum.bord (𝟙 _) (lastVertex d)
    ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel))
  rw [← hz, CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (((halfIntervalEnd d).datum.bord.obj (1 : ℕ)).map_comp (targetHom (0 : Fin (d + 1))).op z.op)
    (op ⦋0⦌)) _).symm

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The value of a framed theory at a framed bordism `p` without looped directions, an object of the
looping. -/
noncomputable def evalFramed (p : ((Functor.uncurry.obj (framedBlockMod d)).obj
      (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).X _⦋0⦌) :
    (framedLoopTheories k d e C).X ⟶ loopObjects ⟨k, by omega⟩ C :=
  coherentNat.precomp (cubeProductCell (orthogonalSing d) k e
    (Functor.uncurry.obj (framedBlockMod d)) p) _

/-- **The target.**  The target of the value at the half-interval is the value of the restriction
at the end of the half-interval. -/
theorem evalLoopHalfInterval_comp_loopTarget :
    evalLoopHalfInterval k d e C ≫ loopTarget ⟨k, by omega⟩ C =
      loopTheoriesRestriction k d e C ≫ evalFramed k d e C (framedEnd d) := by
  refine (coherentNat.precomp_comp _ _ _).symm.trans (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
  refine congrArg (fun t => coherentNat.precomp t _) ?_
  refine (target_cubeProductUnitCell k e (Functor.uncurry.obj (halfIntervalEndMod d)) _
    (isTrivialOn_halfInterval d)).trans (Eq.trans ?_
      (cubeProductCell_map k e (Functor.uncurry.map (halfIntervalEndModInclusion d))
        (framedEnd d)).symm)
  exact congrArg (cubeProductCell (orthogonalSing d) k e
    (Functor.uncurry.obj (halfIntervalEndMod d))) (inclusion_framedEnd d).symm

end FurtherNotions.BoundaryLoopTheories
