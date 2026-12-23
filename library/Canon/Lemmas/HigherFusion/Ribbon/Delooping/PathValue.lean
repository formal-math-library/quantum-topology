import Canon.HigherCat.LoopAction
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Truncation
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Paths of objects in the truncation of the grid delooping

A path in the space of objects of a classification diagram is an isomorphism, and its morphism of
the homotopy category is that isomorphism: it is the image of the path of the walking
isomorphism, whose homotopy category has one morphism between its two objects.  So the morphism
of a path of objects of the truncation of the grid delooping is read in `E` as the isomorphism of
the values.

## Main results

* `HigherFusion.exists_map_homOfPath`: maps carry morphisms of paths to those of the images.
* `HigherFusion.isoNerveHoInv_map_homOfPath`
* `HigherFusion.gridValue_map_homOfPath`
* `HigherFusion.exists_gridValue_map_homOfPath_eq`
* `HigherFusion.value_restrict_id_heq`, `HigherFusion.value_restrict_id_obj`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

/-- A map of simplicial spaces carries the degenerate arrow with a path at its target to that
with the image path. -/
theorem pathPoint_map {S T : SimplicialObject SSet.{0}} (φ : S ⟶ T) {x y : (S _⦋0⦌) _⦋0⦌}
    {x' y' : (T _⦋0⦌) _⦋0⦌} (hx : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x')
    (hy : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y = y') (q : Δ[1] ⟶ S _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const x) (h₁ : intervalVertex 1 ≫ q = SSet.const y)
    (hf hg) :
    mapSpace.pathPoint S ((S.σ 0).app (op ⦋0⦌) x) (SSet.const x) q
        (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
        (by rw [h₀, mapSpace.edgeTarget_σ]) h₁ ≫
        hoPullback.map (f' := lift (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
          (g' := lift (SSet.const x') (SSet.const y'))
          (φ.app (op ⦋1⦌)) (𝟙 Δ[0]) (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) hf hg =
      mapSpace.pathPoint T ((T.σ 0).app (op ⦋0⦌) x') (SSet.const x') (q ≫ φ.app (op ⦋0⦌))
        (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
        (by rw [mapSpace.edgeTarget_σ, ← Category.assoc, h₀, SSet.const_comp, hx])
        (by rw [← Category.assoc, h₁, SSet.const_comp, hy]) := by
  subst hx hy
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.mk_congr _ _ ?_ (Category.comp_id _) ?_)
  · rw [SSet.const_comp, ← NatTrans.comp_app_apply, SimplicialObject.σ, φ.naturality,
      NatTrans.comp_app_apply]
    rfl
  · rw [pathSpace.ofHom_map, lift_map, SSet.const_comp]

/-- A map of simplicial spaces carries the morphism of a path to that of the image path. -/
theorem exists_map_homOfPath {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)} {x y : X.Obj}
    (f : X ⟶ Y) (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    ∃ (g₀ : intervalVertex 0 ≫ q ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n)) =
        SSet.const (Y.objZero (objMap f x)))
      (g₁ : intervalVertex 1 ≫ q ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n)) =
        SSet.const (Y.objZero (objMap f y))),
      (hoCat.map f).map (hoCat.homOfPath q h₀ h₁) =
        hoCat.homOfPath (q ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n))) g₀ g₁ := by
  let φ : X.zeroSlice ⟶ Y.zeroSlice :=
    Functor.whiskerRight (curryMap f) ((evaluation _ SSet.{0}).obj (op (zeroIndex n)))
  have image : ∀ w : X.Obj, (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero w) =
      Y.objZero (objMap f w) := fun w => congrArg (fun t => t.app (op ⦋0⦌) w)
    (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)
  refine ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (image x)))),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (image y)))), ?_⟩
  exact (hoCat.map_map_homMk f _).trans (congrArg hoCat.homMk
    ((SSet.yonedaEquiv_comp _ ((homSpaceMap f x y).app (op (zeroIndex n)))).symm.trans
      (congrArg SSet.yonedaEquiv (pathPoint_map φ (image x) (image y) q h₀ h₁
        (by ext : 1 <;> simp)
        (by rw [lift_map, SSet.const_comp, SSet.const_comp, image, image, Category.id_comp])))))

/-- The path under an edge of a nerve ends at the ends of the edge. -/
theorem yonedaEquiv_ends {K : Type} [SmallCategory K] {q : Δ[1] ⟶ nerve K}
    {x y : (nerve K) _⦋0⦌} (h₀ : intervalVertex 0 ≫ q = SSet.const x)
    (h₁ : intervalVertex 1 ≫ q = SSet.const y) :
    x.obj 0 = (SSet.yonedaEquiv q).obj 0 ∧ y.obj 0 = (SSet.yonedaEquiv q).obj 1 := by
  rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const] at h₀
  rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const] at h₁
  have e₀ := congrArg SSet.yonedaEquiv h₀
  have e₁ := congrArg SSet.yonedaEquiv h₁
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at e₀ e₁
  exact ⟨(congrArg (fun F : ComposableArrows K 0 => F.obj 0) e₀).symm,
    (congrArg (fun F : ComposableArrows K 0 => F.obj 0) e₁).symm⟩

/-- Isomorphisms of one object chains are their values, up to equalities. -/
theorem core_hom_eq {C : Type} [SmallCategory C] {a b a' b' : Core (Fin 1 ⥤ C)} {f : a ⟶ b}
    {f' : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : HEq (f.iso.hom.app 0) (f'.iso.hom.app 0)) :
    f = eqToHom ha ≫ f' ≫ eqToHom hb.symm := by
  subst ha hb
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Core.hom_ext (NatTrans.ext (funext fun j => ?_))
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact eq_of_heq h

/-- Images of the morphisms of equal paths between equal objects agree. -/
theorem map_homOfPath_heq {Z : NUpleSimplicialSpace.{0} (0 + 1)} {D : Type} [SmallCategory D]
    (F : hoCat Z ⥤ D) {x x' y y' : Z.Obj} {p p' : Δ[1] ⟶ Z.zeroSlice _⦋0⦌} (hx : x = x')
    (hy : y = y') (hp : p = p') (a₀ : intervalVertex 0 ≫ p = SSet.const (Z.objZero x))
    (a₁ : intervalVertex 1 ≫ p = SSet.const (Z.objZero y))
    (b₀ : intervalVertex 0 ≫ p' = SSet.const (Z.objZero x'))
    (b₁ : intervalVertex 1 ≫ p' = SSet.const (Z.objZero y')) :
    HEq (F.map (hoCat.homOfPath p a₀ a₁)) (F.map (hoCat.homOfPath p' b₀ b₁)) := by
  subst hx hy hp
  rfl

/-- **The morphism of a path of objects of a classification diagram is its isomorphism.** -/
theorem isoNerveHoInv_map_homOfPath {C : Type} [SmallCategory C]
    (q : Δ[1] ⟶ (ofSimplicial.obj (isoNerve C)).zeroSlice _⦋0⦌)
    {x y : (ofSimplicial.obj (isoNerve C)).Obj}
    (h₀ : intervalVertex 0 ≫ q = SSet.const ((ofSimplicial.obj (isoNerve C)).objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const ((ofSimplicial.obj (isoNerve C)).objZero y))
    (e : (ComposableArrows.left (C := Core (Fin 1 ⥤ C)) (SSet.yonedaEquiv q)) ⟶
      ComposableArrows.right (C := Core (Fin 1 ⥤ C)) (SSet.yonedaEquiv q))
    (he : ComposableArrows.hom (C := Core (Fin 1 ⥤ C)) (SSet.yonedaEquiv q) = e) :
    HEq ((isoNerveHoInv C).map (hoCat.homOfPath q h₀ h₁)) (e.iso.hom.app 0) := by
  let W := ofSimplicial.obj (isoNerve WalkingIso.{0})
  let P := WalkingIso.fromIso (e.iso.app 0)
  let c : ComposableArrows (Core (Fin 1 ⥤ WalkingIso.{0})) 1 :=
    ComposableArrows.mk₁ (X₀ := Core.mk (ComposableArrows.mk₀ WalkingIso.zero))
      (X₁ := Core.mk (ComposableArrows.mk₀ WalkingIso.one))
      ⟨NatIso.ofComponents (fun _ => WalkingIso.iso) fun _ => Subsingleton.elim _ _⟩
  let w : Δ[1] ⟶ W.zeroSlice _⦋0⦌ := SSet.yonedaEquiv.symm c
  have hw : w ≫ ((curryMap (ofSimplicial.map (isoNerveMap P))).app (op ⦋0⦌)).app
      (op (zeroIndex 0)) = q := by
    apply SSet.yonedaEquiv.injective
    refine ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))).trans ?_
    refine Eq.trans ?_ (ComposableArrows.mk₁_hom (SSet.yonedaEquiv q))
    rw [he]
    refine ComposableArrows.ext₁ (congrArg Core.mk (ComposableArrows.ext₀ rfl))
      (congrArg Core.mk (ComposableArrows.ext₀ rfl)) ?_
    refine core_hom_eq ?_ ?_ HEq.rfl
    exact congrArg Core.mk (ComposableArrows.ext₀ rfl)
  have w₀ : intervalVertex 0 ≫ w = SSet.const (W.objZero (isoNervePoint WalkingIso.zero)) := by
    rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const, ofSimplicial_objZero]
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
    refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    exact ComposableArrows.ext₀ rfl
  have w₁ : intervalVertex 1 ≫ w = SSet.const (W.objZero (isoNervePoint WalkingIso.one)) := by
    rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const, ofSimplicial_objZero]
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
    refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    exact ComposableArrows.ext₀ rfl
  obtain ⟨g₀, g₁, hg⟩ := exists_map_homOfPath
    (X := W) (x := isoNervePoint WalkingIso.zero) (y := isoNervePoint WalkingIso.one)
    (ofSimplicial.map (isoNerveMap P)) w w₀ w₁
  have hin : (isoNerveHoInv WalkingIso.{0}).map (hoCat.homOfPath (X := W)
      (x := isoNervePoint WalkingIso.zero) (y := isoNervePoint WalkingIso.one) w w₀ w₁) =
        WalkingIso.iso.{0}.hom :=
    Subsingleton.elim (α := (WalkingIso.zero : WalkingIso.{0}) ⟶ WalkingIso.one) _ _
  obtain ⟨e₀, e₁⟩ := yonedaEquiv_ends (K := Core (Fin 1 ⥤ C)) h₀ h₁
  let Q : ComposableArrows (Core (Fin 1 ⥤ C)) 1 := SSet.yonedaEquiv q
  refine (map_homOfPath_heq (isoNerveHoInv C) (ComposableArrows.ext₀ ?_)
    (ComposableArrows.ext₀ ?_) hw g₀ g₁ h₀ h₁).symm.trans ?_
  · exact ((congrArg Core.mk (ComposableArrows.ext₀
      (F := ((isoNervePoint WalkingIso.zero).obj 0).of ⋙ P)
      (G := (Q.obj' 0).of) rfl)).trans (e₀.symm.trans
      (congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ C)) 0 => F.obj 0)
        (ofSimplicial_objZero (isoNerve C) x))))
  · exact ((congrArg Core.mk (ComposableArrows.ext₀
      (F := ((isoNervePoint WalkingIso.one).obj 0).of ⋙ P)
      (G := (Q.obj' 1).of) rfl)).trans (e₁.symm.trans
      (congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ C)) 0 => F.obj 0)
        (ofSimplicial_objZero (isoNerve C) y))))
  refine (heq_of_eq (congrArg (isoNerveHoInv C).map hg.symm)).trans ?_
  refine (Functor.hcongr_hom (hoCat_map_comp_isoNerveHoInv P) _).trans ?_
  exact heq_of_eq (congrArg P.map hin)

variable (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

/-- **The morphism of a path of objects of the truncation is the isomorphism of the values.** -/
theorem gridValue_map_homOfPath
    (q : Δ[1] ⟶ ((firstDirection (gridDelooping E) ⦋1⦌).obj (op ⦋1⦌)).zeroSlice _⦋0⦌)
    {x y : ((firstDirection (gridDelooping E) ⦋1⦌).obj (op ⦋1⦌)).Obj}
    (h₀ : intervalVertex 0 ≫ q = SSet.const
      (((firstDirection (gridDelooping E) ⦋1⦌).obj (op ⦋1⦌)).objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const
      (((firstDirection (gridDelooping E) ⦋1⦌).obj (op ⦋1⦌)).objZero y))
    (e : (ComposableArrows.left (C := Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) (SSet.yonedaEquiv q)) ⟶
      ComposableArrows.right (C := Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) (SSet.yonedaEquiv q))
    (he : ComposableArrows.hom (C := Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) (SSet.yonedaEquiv q) = e) :
    HEq ((gridValue E).map (hoCat.homOfPath q h₀ h₁))
      ((Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).map
        (e.iso.hom.app 0)) := by
  obtain ⟨g₀, g₁, hg⟩ := exists_map_homOfPath
    (gridLevelIso E ⦋1⦌ ⦋1⦌).inv q h₀ h₁
  have key : ∀ {u v u' v' : Grid E ⦋1⦌ ⦋1⦌} {f : u ⟶ v} {f' : u' ⟶ v'},
      u = u' → v = v' → HEq f f' → ∀ (G : Grid E ⦋1⦌ ⦋1⦌ ⥤ E), HEq (G.map f) (G.map f') := by
    rintro u v u' v' f f' rfl rfl h G
    rw [eq_of_heq h]
  obtain ⟨e₀, e₁⟩ := yonedaEquiv_ends (K := Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) h₀ h₁
  refine key (f := (gridReading E ⦋1⦌ ⦋1⦌).map (hoCat.homOfPath q h₀ h₁))
    (congrArg (fun c : Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌) => c.of.obj 0)
      ((congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) 0 => F.obj 0)
        (ofSimplicial_objZero (isoNerve (Grid E ⦋1⦌ ⦋1⦌)) x).symm).trans e₀))
    (congrArg (fun c : Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌) => c.of.obj 0)
      ((congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) 0 => F.obj 0)
        (ofSimplicial_objZero (isoNerve (Grid E ⦋1⦌ ⦋1⦌)) y).symm).trans e₁)) ?_
    (Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2)))
  refine (heq_of_eq (congrArg (isoNerveHoInv _).map hg)).trans ?_
  exact isoNerveHoInv_map_homOfPath q g₀ g₁ e he

/-- Along the edge of an isomorphism of grids the morphism is its value, between the values of
its ends. -/
theorem exists_gridValue_map_homOfPath_eq
    (q : Δ[1] ⟶ ((firstDirection (gridDelooping E) ⦋1⦌).obj (op ⦋1⦌)).zeroSlice _⦋0⦌)
    {x y : ((firstDirection (gridDelooping E) ⦋1⦌).obj (op ⦋1⦌)).Obj}
    (h₀ : intervalVertex 0 ≫ q = SSet.const
      (((firstDirection (gridDelooping E) ⦋1⦌).obj (op ⦋1⦌)).objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const
      (((firstDirection (gridDelooping E) ⦋1⦌).obj (op ⦋1⦌)).objZero y))
    {a b : Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)} (u : a ⟶ b)
    (hq : SSet.yonedaEquiv q = ComposableArrows.mk₁ u) :
    ∃ (p : (gridValue E).obj (hoCat.mk x) =
        (Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj (a.of.obj 0))
      (r : (gridValue E).obj (hoCat.mk y) =
        (Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj (b.of.obj 0)),
      (gridValue E).map (hoCat.homOfPath q h₀ h₁) = eqToHom p ≫
        (Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).map
          (u.iso.hom.app 0) ≫ eqToHom r.symm := by
  obtain ⟨e₀, e₁⟩ := yonedaEquiv_ends (K := Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) h₀ h₁
  have hx : x.obj 0 = a :=
    ((congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) 0 => F.obj 0)
      (ofSimplicial_objZero (isoNerve (Grid E ⦋1⦌ ⦋1⦌)) x).symm).trans e₀).trans
        (congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) 1 => F.obj 0) hq)
  have hy : y.obj 0 = b :=
    ((congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) 0 => F.obj 0)
      (ofSimplicial_objZero (isoNerve (Grid E ⦋1⦌ ⦋1⦌)) y).symm).trans e₁).trans
        (congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) 1 => F.obj 1) hq)
  have hp : (gridValue E).obj (hoCat.mk x) =
      (Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj (a.of.obj 0) :=
    congrArg (fun c : Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌) =>
      (Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj (c.of.obj 0)) hx
  have hr : (gridValue E).obj (hoCat.mk y) =
      (Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj (b.of.obj 0) :=
    congrArg (fun c : Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌) =>
      (Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj (c.of.obj 0)) hy
  refine ⟨hp, hr, (conj_eqToHom_iff_heq _ _ hp hr).2 ?_⟩
  refine (gridValue_map_homOfPath E q h₀ h₁ _ rfl).trans ?_
  have key : ∀ (Q : ComposableArrows (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) 1),
      Q = ComposableArrows.mk₁ u →
      HEq ((Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).map
          (Q.hom.iso.hom.app 0))
        ((Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).map
          (u.iso.hom.app 0)) := by
    rintro Q rfl
    rfl
  exact key _ hq

/-! ### Operators that do nothing -/

variable {E}

/-- An identity of multi-indices is an identity in every place. -/
theorem eqToHom_place_heq {A B : Fin 3 → SimplexCategory} (h : A = B) (i : Fin 3) :
    HEq ((eqToHom h : A ⟶ B) i) (𝟙 (A i)) := by
  subst h
  rfl

/-- An operator that does nothing in the first two directions keeps the values at the cell of
isomorphisms of single grids. -/
theorem value_restrict_id_heq {f g : ⦋1⦌ ⟶ ⦋1⦌} (hf : f = 𝟙 _) (hg : g = 𝟙 _)
    {X Y : Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌} (w : X ⟶ Y) (j : Fin 1) :
    HEq ((Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).map
        ((Grid.restrict f g).map (w.app j)))
      ((Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).map (w.app 0)) := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  subst hf hg
  rfl

/-- An operator that does nothing in the first two directions keeps the value at the cell of a
single grid. -/
theorem value_restrict_id_obj {f g : ⦋1⦌ ⟶ ⦋1⦌} (hf : f = 𝟙 _) (hg : g = 𝟙 _)
    (X : Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌) (j : Fin 1) :
    (Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj
        ((Grid.restrict f g).obj (X.obj j)) =
      (Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj (X.obj 0) := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  subst hf hg
  rfl

end HigherFusion

end
