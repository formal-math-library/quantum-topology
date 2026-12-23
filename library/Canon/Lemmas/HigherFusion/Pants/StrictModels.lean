import Canon.Lemmas.FurtherTheory.BordismLooping.StrictModels
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.TargetInvariance
import Canon.Lemmas.HigherFusion.Pants.CobarFibrant
import Canon.Lemmas.HigherFusion.Pants.PointedRetract

/-!
# Strict models of symmetric monoidal functors

After an equivalence of targets every homotopy coherent symmetric monoidal functor is a strict one,
with values in an injectively fibrant diagram whose value at `⟨0⟩` is a point.

## Main result

* `HigherFusion.exists_strictModel`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open CartesianMonoidalCategory (toUnit toUnit_unique)
open SSet.modelCategoryQuillen
open scoped Prod
open FurtherTheory (toCobar toCobar_comp toCobar_ofNatTrans)

namespace HigherFusion

variable {n : ℕ}

/-- Followed by the unit of the cobar resolution of its target, a symmetric monoidal functor lies in
the path component of the map that represents it. -/
theorem π₀_mk_postcompObj_cobarUnit {A D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K)) (T : (symmMonoidalFun A D).Obj) :
    SSet.π₀.mk (X := (symmMonoidalFun A (symmMonoidalFun.cobarGamma D)).core)
        (symmMonoidalFun.postcompObj (curryHom (cobar.unit (Functor.uncurry.obj D))) T) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans (toCobar T)) := by
  let η : D ⟶ symmMonoidalFun.cobarGamma D := curryHom (cobar.unit (Functor.uncurry.obj D))
  let q := symmMonoidalFun.cobarToResolution D
  have hη : η ≫ q = symmMonoidalFun.resolutionUnit D := by
    have h := toCobar_comp (symmMonoidalFun.ofNatTrans (𝟙 D))
    rwa [toCobar_ofNatTrans, symmMonoidalFun.strictify_ofNatTrans, Category.id_comp,
      Category.id_comp] at h
  have hq : ∀ m K, IsWeakEquivalence ((q.app m).app K) := fun m K => by
    refine (cobar.isWeakEquivalence_unit_app (Functor.uncurry.obj D) (m, K)).of_comp_left ?_
    have h := symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app D m K
    rw [← hη] at h
    exact h
  have kC : ∀ m K, SSet.KanComplex (((symmMonoidalFun.cobarGamma D).obj m).obj K) := fun m K =>
    HigherCat.coherentNat.kanComplex_of_kanComplex fun d => kD d.1 d.2
  refine (HigherCat.coherentNat.isWeakEquivalence_postcomp _ (Functor.uncurry.map q)
    (fun d => hq d.1 d.2) (fun d => kC d.1 d.2) fun d => (inferInstance : SSet.KanComplex
      (((symmMonoidalFun.resolution D).obj d.1).obj d.2))).bijective_mapπ₀.1 ?_
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  have h := FurtherTheory.π₀_mk_postcompObj_resolutionUnit T
  rw [← toCobar_comp, ← hη] at h
  refine Eq.trans (congrArg SSet.π₀.mk ?_)
    (h.trans (congrArg SSet.π₀.mk (FurtherTheory.postcompObj_ofNatTrans _ _).symm))
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  exact Category.assoc _ _ _

/-- The cobar resolution of a functor from Segal's category with contractible value at `⟨0⟩`
retracts, by weak equivalences, onto the simplices that lie over a point `g` at `⟨0⟩`. -/
theorem exists_pointed_retract {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K))
    (hD : ∀ K, IsWeakEquivalence (toUnit ((D.obj (0 : ℕ)).obj K)))
    (g : (Δ[0] : SSet.{u}) ⟶
      (cobar (Functor.uncurry.obj D)).obj ((0 : ℕ), op (zeroIndex n))) :
    ∃ (P : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
      (s : P ⟶ cobar (Functor.uncurry.obj D)) (r : cobar (Functor.uncurry.obj D) ⟶ P),
      s ≫ r = 𝟙 P ∧ (∀ j, IsWeakEquivalence (r.app j)) ∧
      (∀ K L, Nonempty (Unique ((P.obj ((0 : ℕ), K)).obj L))) ∧
      ∀ j, (SSet.Subcomplex.range (g ≫ (cobar (Functor.uncurry.obj D)).map
          (SegalGamma.unitHom (0 : ℕ) ×ₘ (toZero j.2.unop).op))).preimage
            ((cobar (Functor.uncurry.obj D)).map (SegalGamma.zeroHom j.1 ×ₘ 𝟙 j.2)) ≤
        SSet.Subcomplex.range (s.app j) := by
  let K := (Fin n → SimplexCategory)ᵒᵖ
  let o : SegalGamma := (0 : ℕ)
  let k : K := op (zeroIndex n)
  have ho {m : SegalGamma} (f g : m ⟶ o) : f = g :=
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
  let z : SegalGamma × K ⥤ SegalGamma × K := ((Functor.const SegalGamma).obj o).prod (𝟭 _)
  let p : 𝟭 _ ⟶ z :=
    { app := fun j => SegalGamma.zeroHom j.1 ×ₘ 𝟙 j.2
      naturality := fun _ _ _ =>
        Prod.ext (ho _ _) ((Category.comp_id _).trans (Category.id_comp _).symm) }
  let i : z ⟶ 𝟭 _ :=
    { app := fun j => SegalGamma.unitHom j.1 ×ₘ 𝟙 j.2
      naturality := fun _ _ _ => Prod.ext (SegalGamma.hom_zero_ext _ _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) }
  have hip : i ≫ p = 𝟙 z := by
    ext j : 2
    exact Prod.ext (ho _ _) (Category.comp_id _)
  let X := cobar (Functor.uncurry.obj D)
  have kX : ∀ j, SSet.KanComplex (X.obj j) := fun j =>
    HigherCat.coherentNat.kanComplex_of_kanComplex fun d => kD d.1 d.2
  have hp : ∀ j, Fibration (X.map (p.app j)) := fun j => by
    have : ∀ d, Mono ((Functor.whiskerRight (corepresented.map.{u} (p.app j)) discrete).app d) :=
      fun d => by
        have e : (Functor.whiskerRight (corepresented.map.{u} (p.app j)) discrete).app d ≫
            (Functor.whiskerRight (corepresented.map.{u} (i.app j)) discrete).app d = 𝟙 _ := by
          rw [← NatTrans.comp_app, ← Functor.whiskerRight_comp, ← corepresented.map_comp,
            show i.app j ≫ p.app j = 𝟙 _ from congrArg (fun t => t.app j) hip,
            corepresented.map_id, Functor.whiskerRight_id', NatTrans.id_app]
        exact mono_of_mono_fac e
    exact HigherCat.coherentNat.fibration_precomp_of_mono _ fun d => kD d.1 d.2
  have hX₀ : ∀ l, IsWeakEquivalence (toUnit (X.obj (o, l))) := fun l =>
    (cobar.isWeakEquivalence_unit_app (Functor.uncurry.obj D) (o, l)).of_comp_left (hD l)
  let e (j : SegalGamma × K) : (o, k) ⟶ j :=
    SegalGamma.unitHom j.1 ×ₘ (toZero j.2.unop).op
  have he {j : SegalGamma × K} (f g : (o, k) ⟶ j) : f = g :=
    Prod.ext (SegalGamma.hom_zero_ext _ _) (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
  obtain ⟨P, s, r, hsr, hr, hP, hs⟩ := exists_retract_over_point
    (isInjectivelyFibrant_cobar fun d => kD d.1 d.2) hip (fun j =>
      ⟨i.app (z.obj j), Prod.ext (SegalGamma.hom_zero_ext _ _) (Category.comp_id _),
        Prod.ext (SegalGamma.hom_zero_ext _ _) (Category.comp_id _)⟩) hp
    (b := fun j => g ≫ X.map (e j))
    (fun j j' a => by rw [Category.assoc, ← X.map_comp, he (e j ≫ a) (e j')]) fun j =>
      (hX₀ j.2).of_comp_right <| by
        have : IsIso (toUnit (Δ[0] : SSet.{u})) := ⟨SSet.stdSimplex.isTerminalObj₀.from _,
          SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, toUnit_unique _ _⟩
        exact (congrArg IsWeakEquivalence (toUnit_unique _ (toUnit _))).mpr
          (isWeakEquivalence_of_isIso (toUnit (Δ[0] : SSet.{u})))
  exact ⟨P, s, r, hsr, hr, fun l => hP (o, l), hs⟩

/-- A homotopy coherent symmetric monoidal functor is, after an equivalence of targets, a strict one
with values in an injectively fibrant diagram whose value at `⟨0⟩` is a point. -/
theorem exists_strictModel {A D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hD : IsSymmetricMonoidal D) (T : (symmMonoidalFun A D).Obj) :
    ∃ (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (j : D ⟶ R) (f : A ⟶ R),
      Published3.IsInjectivelyFibrant (Functor.uncurry.obj R) ∧
      (∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) ∧
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧
      SSet.π₀.mk ((symmMonoidalFun.postcomp A j).app _ T) =
        SSet.π₀.mk (symmMonoidalFun.ofNatTrans f) := by
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m K =>
    (hD.1 m).1.kanComplex_obj 0 K.unop
  let X₀ := (cobar (Functor.uncurry.obj D)).obj ((0 : ℕ), op (zeroIndex (n + 1)))
  have : SSet.KanComplex X₀ := HigherCat.coherentNat.kanComplex_of_kanComplex fun d => kD d.1 d.2
  have hX₀ : IsWeakEquivalence (toUnit X₀) :=
    (cobar.isWeakEquivalence_unit_app (Functor.uncurry.obj D) _).of_comp_left
      (hD.isWeakEquivalence_toUnit_obj_zero _)
  obtain ⟨c, -⟩ := (hX₀ X₀).2 (HomotopyClass.mk (𝟙 _))
  obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
  obtain ⟨P, s, r, hsr, hr, hP, -⟩ := exists_pointed_retract kD
    (fun K => hD.isWeakEquivalence_toUnit_obj_zero K) (toUnit _ ≫ g)
  refine ⟨Functor.curry.obj P, curryHom (cobar.unit (Functor.uncurry.obj D)) ≫ Functor.curry.map r,
    toCobar T ≫ Functor.curry.map r, ?_, hP, fun m l =>
      (cobar.isWeakEquivalence_unit_app _ (m, l)).comp (hr (m, l)), ?_⟩
  · exact isInjectivelyFibrant_of_retract (isInjectivelyFibrant_of_retract
      (isInjectivelyFibrant_cobar fun d => kD d.1 d.2) hsr)
      (Functor.currying.counitIso.app P).hom_inv_id
  · have h := congrArg (SSet.mapπ₀ (symmMonoidalFun.postcomp A (Functor.curry.map r)))
      (π₀_mk_postcompObj_cobarUnit kD T)
    exact (SSet.mapπ₀_mk _ _).symm.trans (h.trans (SSet.mapπ₀_mk _ _))

end HigherFusion
