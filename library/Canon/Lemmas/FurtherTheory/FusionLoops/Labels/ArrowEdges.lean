import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.ArrowClasses
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.HoPoint
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeTransport
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Components of edges of a complete fold Segal space

* `arrowClass`: the component of edges of a morphism.
* `arrowClass_map`: the component of edges of an image is the image of the component.
* `arrowClass_end`: the ends of the component of edges of a morphism are the components of its
  objects.
* `exists_iso_of_arrowClass_eq`: two morphisms with one component of edges differ by isomorphisms
  of their ends.
* `exists_arrowClass_eq`: every component of edges between two objects is that of a morphism.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

open MonoidalCategory CartesianMonoidalCategory

open HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen

open _root_.TensorCat.TCPresentation (homSpaceArrow)

namespace FusionFieldTheory.Dualizable

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsCompleteNFoldSegal X)

/-- The functor to the homotopy category of the simplicial space of the levels in the first
direction. -/
noncomputable def toHoPoint : hoCat X ⥤ HoPoint (isCompleteSegalSpace_zeroSlice hX).1 :=
  hoCat.lift (fun x => ⟨X.objZero x⟩) (fun _ _ => arrowClassComponent hX)
    (fun x => congrArg SSet.π₀.mk (X.idHom_eq_idPoint x))
    (fun x y z t => HoPoint.composite_eq (isCompleteSegalSpace_zeroSlice hX).1
      (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) ⟨t, rfl, rfl, rfl⟩)

/-- The component of edges of a morphism. -/
noncomputable def arrowClass {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) :
    SSet.π₀ (X.zeroSlice _⦋1⦌) :=
  (HoPoint.arrow ((toHoPoint hX).map f)).edgeClass

/-- The component of edges of the class of an arrow is that of its edge. -/
theorem arrowClass_homMk {x y : X.Obj} (a : (X.homSpace x y).Obj) :
    arrowClass hX (hoCat.homMk a) =
      SSet.π₀.mk (objMap (homSpaceArrow X x y) a) :=
  (congrArg (fun u => (HoPoint.arrow u).edgeClass) (hoCat.lift_map_homMk _ _ _ _ a)).trans
    (SSet.mapπ₀_mk _ _)

/-- The component of edges of an identity is that of the degenerate edge. -/
theorem arrowClass_id (x : X.Obj) :
    arrowClass hX (𝟙 (hoCat.mk x)) =
      SSet.π₀.mk ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x)) := by
  rw [arrowClass, (toHoPoint hX).map_id]
  exact (congrArg HoArrow.edgeClass (HoArrow.id_eq_ofEdge (X.objZero x))).trans
    (HoArrow.edgeClass_ofEdge _)

/-- The component of edges of an image is the image of the component. -/
theorem arrowClass_map {Y : NUpleSimplicialSpace.{u} (n + 1)} (hY : IsCompleteNFoldSegal Y)
    (F : X ⟶ Y) {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) :
    arrowClass hY ((hoCat.map F).map f) =
      SSet.mapπ₀ ((Functor.whiskerRight (curryMap F)
        ((evaluation _ _).obj (op (zeroIndex n)))).app (op ⦋1⦌)) (arrowClass hX f) := by
  obtain ⟨a, rfl⟩ := exists_homMk_eq hX f
  refine (congrArg (arrowClass hY) (hoCat.map_map_homMk F a)).trans
    ((arrowClass_homMk hY _).trans ?_)
  rw [arrowClass_homMk]
  exact (congrArg SSet.π₀.mk (congrArg (fun k => k.app (op ⦋0⦌) a)
    (homSpaceMap_app_comp_fst F x y (op (zeroIndex n))))).trans (SSet.mapπ₀_mk _ _).symm

/-- The ends of the component of edges of a morphism are the components of its objects. -/
theorem arrowClass_end {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) (i : Fin 2) :
    SSet.mapπ₀ (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) (arrowClass hX f) =
      SSet.π₀.mk (X.objZero (![x, y] i)) := by
  obtain ⟨a, rfl⟩ := exists_homMk_eq hX f
  obtain ⟨e, p, q, hp₀, hp₁, hq₀, hq₁, he⟩ := mapSpace.exists_eq_pathPoint X.zeroSlice
    (SSet.yonedaEquiv.symm (a : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌))
  have ha : objMap (homSpaceArrow X x y) a = e :=
    (congrArg ((hoPullback.fst _ _).app (op ⦋0⦌))
      ((SSet.yonedaEquiv.apply_symm_apply a).symm.trans (congrArg SSet.yonedaEquiv he))).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst ..)).trans (SSet.yonedaEquiv_const e)))
  rw [arrowClass_homMk, ha]
  refine (SSet.mapπ₀_mk _ _).trans ?_
  have joined : ∀ {v w : (X.zeroSlice _⦋0⦌) _⦋0⦌} (γ : Δ[1] ⟶ X.zeroSlice _⦋0⦌),
      intervalVertex 0 ≫ γ = SSet.const v → intervalVertex 1 ≫ γ = SSet.const w →
        SSet.π₀.mk v = SSet.π₀.mk w := fun γ h₀ h₁ => by
    have e := SSet.π₀.sound (edgeOfEndpoints γ h₀ h₁)
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
  fin_cases i
  · exact joined p hp₀ hp₁
  · exact joined q hq₀ hq₁

/-- The arrow of a point of the space of arrows of the levels in the first direction. -/
noncomputable def pointArrow {x y : X.Obj}
    (φ : Δ[0] ⟶ mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) : (X.homSpace x y).Obj :=
  SSet.yonedaEquiv φ

/-- Every morphism has an arrow over any edge in its component. -/
theorem exists_pathPoint_eq {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y)
    {e : (X.zeroSlice _⦋1⦌) _⦋0⦌} (he : arrowClass hX f = SSet.π₀.mk e) :
    ∃ (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
      (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice e))
      (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
      (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X.zeroSlice e))
      (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)),
      hoCat.homMk (x := x) (y := y) (pointArrow
        (mapSpace.pathPoint X.zeroSlice e p q hp₀ hp₁ hq₀ hq₁)) = f := by
  have hS := (isCompleteSegalSpace_zeroSlice hX).1
  have := hS.1 0
  have := hS.1 1
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_tensor (X.zeroSlice _⦋0⦌) (X.zeroSlice _⦋0⦌)
  obtain ⟨a, rfl⟩ := exists_homMk_eq hX f
  rw [arrowClass_homMk] at he
  let π : mapSpace X.zeroSlice (X.objZero x) (X.objZero y) ⟶ X.zeroSlice _⦋1⦌ := hoPullback.fst _ _
  have : Fibration π := fibration_hoPullback_fst _ _
  let a' : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌ := a
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (X.zeroSlice _⦋1⦌) he
  obtain ⟨l, hl, hlγ⟩ := FusionFieldTheory.exists_edge_lift π γ.edge a' γ.src_eq.symm
  let b := (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)).δ 0 l
  have hb : π.app (op ⦋0⦌) b = e :=
    (SSet.δ_naturality_apply _ 0 l).trans ((congrArg _ hlγ).trans γ.tgt_eq)
  obtain ⟨e', p, q, hp₀, hp₁, hq₀, hq₁, hφ⟩ :=
    mapSpace.exists_eq_pathPoint X.zeroSlice (SSet.yonedaEquiv.symm b)
  obtain rfl : e' = e := by
    rw [← hb, ← SSet.yonedaEquiv.apply_symm_apply b, hφ, ← SSet.yonedaEquiv_comp]
    exact ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst ..)).trans
      (SSet.yonedaEquiv_const e')).symm
  refine ⟨p, q, hp₀, hp₁, hq₀, hq₁, ?_⟩
  refine (congrArg (hoCat.homMk (x := x) (y := y))
    ((congrArg SSet.yonedaEquiv hφ).symm.trans (SSet.yonedaEquiv.apply_symm_apply b))).trans ?_
  exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq
    (SSet.π₀.sound (SSet.Edge.mk (X := mapSpace X.zeroSlice _ _) l hl rfl)).symm)

/-- The arrows of a point of the space of witnesses compose. -/
theorem homMk_pointWitness {x y z : X.Obj}
    (φ : Δ[0] ⟶ compSpace X.zeroSlice (X.objZero x) (X.objZero y) (X.objZero z)) :
    hoCat.homMk (pointArrow (φ ≫ compSpace.first X.zeroSlice _ _ _)) ≫
      hoCat.homMk (pointArrow (φ ≫ compSpace.second X.zeroSlice _ _ _)) =
      hoCat.homMk (pointArrow (φ ≫ compSpace.composite X.zeroSlice _ _ _)) := by
  simp only [pointArrow]
  exact hoCat.homMk_comp (x := x) (y := y) (z := z) (SSet.yonedaEquiv φ : _)

/-- The arrows of a triangle with paths compose. -/
theorem homMk_pathPoint_comp {x y z : X.Obj} (t : (X.zeroSlice _⦋2⦌) _⦋0⦌)
    {e₂ e₀ e₁ : (X.zeroSlice _⦋1⦌) _⦋0⦌} (h₂ : (X.zeroSlice.δ 2).app (op ⦋0⦌) t = e₂)
    (h₀ : (X.zeroSlice.δ 0).app (op ⦋0⦌) t = e₀) (h₁ : (X.zeroSlice.δ 1).app (op ⦋0⦌) t = e₁)
    (p q r : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice e₂))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq : intervalVertex 0 ≫ q = SSet.const (edgeTarget X.zeroSlice e₂))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    (hr : intervalVertex 0 ≫ r = SSet.const (edgeTarget X.zeroSlice e₀))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero z))
    (hq' : intervalVertex 0 ≫ q = SSet.const (edgeSource X.zeroSlice e₀))
    (hp' : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice e₁))
    (hr' : intervalVertex 0 ≫ r = SSet.const (edgeTarget X.zeroSlice e₁)) :
    hoCat.homMk (x := x) (y := y)
        (pointArrow (mapSpace.pathPoint X.zeroSlice e₂ p q hp hp₁ hq hq₁)) ≫
      hoCat.homMk (x := y) (y := z)
        (pointArrow (mapSpace.pathPoint X.zeroSlice e₀ q r hq' hq₁ hr hr₁)) =
      hoCat.homMk (x := x) (y := z)
        (pointArrow (mapSpace.pathPoint X.zeroSlice e₁ p r hp' hp₁ hr' hr₁)) := by
  subst h₂ h₀ h₁
  have v₀ := hp.trans (congrArg SSet.const (edgeSource_δ X.zeroSlice t 2))
  have v₁ := hq.trans (congrArg SSet.const (edgeTarget_δ X.zeroSlice t 2))
  have v₂ := hr.trans (congrArg SSet.const (edgeTarget_δ X.zeroSlice t 0))
  let φ := compSpace.pathPoint X.zeroSlice t p q r v₀ hp₁ v₁ hq₁ v₂ hr₁
  exact (congrArg₂ (fun a b => hoCat.homMk (x := x) (y := y) (pointArrow a) ≫
      hoCat.homMk (x := y) (y := z) (pointArrow b))
        (compSpace.pathPoint_first X.zeroSlice t p q r v₀ hp₁ v₁ hq₁ v₂ hr₁).symm
        (compSpace.pathPoint_second X.zeroSlice t p q r v₀ hp₁ v₁ hq₁ v₂ hr₁).symm).trans
    ((homMk_pointWitness φ).trans (congrArg (fun a => hoCat.homMk (pointArrow a))
      (compSpace.pathPoint_composite X.zeroSlice t p q r v₀ hp₁ v₁ hq₁ v₂ hr₁)))

/-- The arrows over a degenerate edge are isomorphisms. -/
theorem isIso_homMk_pathPoint_σ {x y : X.Obj} (v : (X.zeroSlice _⦋0⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p =
      SSet.const (edgeSource X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) v)))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq₀ : intervalVertex 0 ≫ q =
      SSet.const (edgeTarget X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) v)))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    IsIso (hoCat.homMk (x := x) (y := y) (pointArrow
      (mapSpace.pathPoint X.zeroSlice _ p q hp₀ hp₁ hq₀ hq₁))) := by
  have hp := hp₀.trans (congrArg SSet.const (mapSpace.edgeSource_σ X.zeroSlice v))
  have hq := hq₀.trans (congrArg SSet.const (mapSpace.edgeTarget_σ X.zeroSlice v))
  have hs : ∀ {γ : Δ[1] ⟶ X.zeroSlice _⦋0⦌}, intervalVertex 0 ≫ γ = SSet.const v →
      intervalVertex 0 ≫ γ =
        SSet.const (edgeSource X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) v)) :=
    fun h => h.trans (congrArg SSet.const (mapSpace.edgeSource_σ X.zeroSlice v).symm)
  have ht : ∀ {γ : Δ[1] ⟶ X.zeroSlice _⦋0⦌}, intervalVertex 0 ≫ γ = SSet.const v →
      intervalVertex 0 ≫ γ =
        SSet.const (edgeTarget X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) v)) :=
    fun h => h.trans (congrArg SSet.const (mapSpace.edgeTarget_σ X.zeroSlice v).symm)
  have key : ∀ {z : X.Obj} (γ : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h : intervalVertex 0 ≫ γ = SSet.const v)
      (h₁ : intervalVertex 1 ≫ γ = SSet.const (X.objZero z)),
      hoCat.homMk (x := z) (y := z) (pointArrow
        (mapSpace.pathPoint X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) v) γ γ (hs h) h₁ (ht h)
          h₁)) = 𝟙 (hoCat.mk z) := fun {z} γ h h₁ => by
    refine (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ?_)).trans (hoCat.homMk_idHom z)
    refine (SSet.π₀.sound (edgeOfEndpoints (mapSpace.pathEdge X.zeroSlice γ h₁)
      (mapSpace.vertex_zero_comp_pathEdge X.zeroSlice γ h h₁)
      (mapSpace.vertex_one_comp_pathEdge X.zeroSlice γ h₁))).trans ?_
    exact congrArg SSet.π₀.mk (X.idHom_eq_idPoint z).symm
  let t := (X.zeroSlice.σ 0).app (op ⦋0⦌) ((X.zeroSlice.σ 0).app (op ⦋0⦌) v)
  exact ⟨hoCat.homMk (x := y) (y := x) (pointArrow
      (mapSpace.pathPoint X.zeroSlice _ q p (hs hq) hq₁ (ht hp) hp₁)),
    (homMk_pathPoint_comp t (δ_σ_σ v 2) (δ_σ_σ v 0) (δ_σ_σ v 1) p q p hp₀ hp₁ hq₀ hq₁
      (ht hp) hp₁ (hs hq) (hs hp) (ht hp)).trans (key p hp hp₁),
    (homMk_pathPoint_comp t (δ_σ_σ v 2) (δ_σ_σ v 0) (δ_σ_σ v 1) q p q (hs hq) hq₁ (ht hp) hp₁
      hq₀ hq₁ (hs hp) (hs hq) hq₀).trans (key q hq hq₁)⟩

end FusionFieldTheory.Dualizable

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

open _root_.HigherCat HigherCat HigherCat.Bridge NUpleSimplicialSpace

namespace FusionFieldTheory.Dualizable

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsCompleteNFoldSegal X)

/-- Two morphisms with one component of edges differ by isomorphisms of their ends. -/
theorem exists_iso_of_arrowClass_eq {x y x' y' : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y)
    (f' : hoCat.mk x' ⟶ hoCat.mk y') (h : arrowClass hX f = arrowClass hX f') :
    ∃ (u : hoCat.mk x' ≅ hoCat.mk x) (v : hoCat.mk y ≅ hoCat.mk y'),
      f' = u.hom ≫ f ≫ v.hom := by
  obtain ⟨e, he⟩ := SSet.π₀.mk_surjective (arrowClass hX f)
  obtain ⟨p, q, hp₀, hp₁, hq₀, hq₁, rfl⟩ := exists_pathPoint_eq hX f he.symm
  obtain ⟨p', q', hp'₀, hp'₁, hq'₀, hq'₁, rfl⟩ := exists_pathPoint_eq hX f' (h.symm.trans he.symm)
  let Z := X.zeroSlice
  let s := (Z.σ 0).app (op ⦋0⦌) (edgeSource Z e)
  let t := (Z.σ 0).app (op ⦋0⦌) (edgeTarget Z e)
  have app : ∀ {a b c : ℕ} (α : ⦋a⦌ ⟶ ⦋b⦌) (β : ⦋b⦌ ⟶ ⦋c⦌) (w : (Z _⦋c⦌) _⦋0⦌),
      (Z.map α.op).app (op ⦋0⦌) ((Z.map β.op).app (op ⦋0⦌) w) =
        (Z.map (α ≫ β).op).app (op ⦋0⦌) w := fun α β w => by
    rw [op_comp, Z.map_comp]
    rfl
  have keep : ∀ {j : Fin 3} {l : Fin 2},
      SimplexCategory.δ (n := 1) j ≫ SimplexCategory.σ l = 𝟙 _ →
        (Z.δ j).app (op ⦋0⦌) ((Z.σ l).app (op ⦋0⦌) e) = e := fun hjl => by
    refine (app _ _ e).trans ?_
    rw [hjl, op_id, Z.map_id]
    rfl
  have hs : (Z.δ 2).app (op ⦋0⦌) ((Z.σ (0 : Fin 2)).app (op ⦋0⦌) e) = s := by
    refine (app _ _ e).trans (Eq.trans ?_ (app _ _ e).symm)
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ => (Z.map θ.op).app (op ⦋0⦌) e) (by decide)
  have ht : (Z.δ 0).app (op ⦋0⦌) ((Z.σ (1 : Fin 2)).app (op ⦋0⦌) e) = t := by
    refine (app _ _ e).trans (Eq.trans ?_ (app _ _ e).symm)
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ => (Z.map θ.op).app (op ⦋0⦌) e) (by decide)
  have src : ∀ {a : (Z _⦋0⦌) _⦋0⦌} {γ : Δ[1] ⟶ Z _⦋0⦌}, intervalVertex 0 ≫ γ = SSet.const a →
      intervalVertex 0 ≫ γ = SSet.const (edgeSource Z ((Z.σ 0).app (op ⦋0⦌) a)) :=
    fun w => w.trans (congrArg SSet.const (mapSpace.edgeSource_σ Z _).symm)
  have tgt : ∀ {a : (Z _⦋0⦌) _⦋0⦌} {γ : Δ[1] ⟶ Z _⦋0⦌}, intervalVertex 0 ≫ γ = SSet.const a →
      intervalVertex 0 ≫ γ = SSet.const (edgeTarget Z ((Z.σ 0).app (op ⦋0⦌) a)) :=
    fun w => w.trans (congrArg SSet.const (mapSpace.edgeTarget_σ Z _).symm)
  have hu := isIso_homMk_pathPoint_σ (x := x') (y := x) (edgeSource Z e) p' p
    (src hp'₀) hp'₁ (tgt hp₀) hp₁
  have hv := isIso_homMk_pathPoint_σ (x := y) (y := y') (edgeTarget Z e) q q'
    (src hq₀) hq₁ (tgt hq'₀) hq'₁
  refine ⟨@asIso _ _ _ _ _ hu, @asIso _ _ _ _ _ hv, ?_⟩
  rw [asIso_hom, asIso_hom, homMk_pathPoint_comp _ (keep (by decide)) ht (keep (by decide))
      p q q' hp₀ hp₁ hq₀ hq₁ (tgt hq'₀) hq'₁ (src hq₀) hp₀ hq'₀,
    homMk_pathPoint_comp _ hs (keep (by decide)) (keep (by decide)) p' p q'
      (src hp'₀) hp'₁ (tgt hp₀) hp₁ hq'₀ hq'₁ hp₀ hp'₀ hq'₀]

end FusionFieldTheory.Dualizable

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

open HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.Dualizable

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsCompleteNFoldSegal X)

/-- Every component of edges between two objects is that of a morphism. -/
theorem exists_arrowClass_eq {x y : X.Obj} (c : SSet.π₀ (X.zeroSlice _⦋1⦌))
    (hs : SSet.mapπ₀ (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) c =
      SSet.π₀.mk (X.objZero x))
    (ht : SSet.mapπ₀ (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) c =
      SSet.π₀.mk (X.objZero y)) :
    ∃ f : hoCat.mk x ⟶ hoCat.mk y, arrowClass hX f = c := by
  obtain ⟨e, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hs ht
  have := (isCompleteSegalSpace_zeroSlice hX).1.1 0
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (X.zeroSlice _⦋0⦌) hs
  obtain ⟨δ⟩ := nonempty_edge_of_π₀_mk_eq (X.zeroSlice _⦋0⦌) ht
  refine ⟨hoCat.homMk (x := x) (y := y) (pointArrow (mapSpace.pathPoint X.zeroSlice e
    (SSet.yonedaEquiv.symm γ.edge) (SSet.yonedaEquiv.symm δ.edge)
    (intervalVertex_zero_comp_edge γ) (intervalVertex_one_comp_edge γ)
    (intervalVertex_zero_comp_edge δ) (intervalVertex_one_comp_edge δ))), ?_⟩
  rw [arrowClass_homMk]
  refine congrArg SSet.π₀.mk ?_
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst ..)).trans (SSet.yonedaEquiv_const _))

end FusionFieldTheory.Dualizable

end

end FurtherTheory.FusionLoops
