import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.CellMonodromy
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Closed cells over one cell

A closed cell of `X` relative to `u : U ⟶ X` is a cell of `X` with paths from its faces to cells of
`U`.  When `u` is an isomorphism on the levels of the faces, the paths can be shrunk: at the time
`t` each is followed up to `t` only.  So two closed cells over one cell of `X` lie in one path
component.  No fibrancy is needed.

Shrinking is a homotopy, natural in all levels, so it passes to the closed cells of every dimension:
the cylinder of the arrows with ends in `U` maps to those of the cylinders.

## Main results

* `FurtherNotions.PathData.exists_homotopy_relLoopingMap`: homotopic maps of squares induce homotopic
  maps of closed cells.
* `FurtherNotions.PathData.exists_shrink`: the paths in the first direction can be shrunk.
* `FurtherNotions.PathData.π₀_mk_eq_of_toCell_eq`: **closed cells over one cell** lie in one path
  component.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherNotions.PathData

/-! ### Cylinders -/

/-- The cylinder of a simplicial set. -/
abbrev cylinder : SSet.{u} ⥤ SSet.{u} := tensorRight Δ[1]

/-- The inclusion of the end `i` of the cylinder. -/
def cylinderIncl (i : Fin 2) (X : SSet.{u}) : X ⟶ X ⊗ Δ[1] :=
  lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))

/-- The inclusion of an end is natural. -/
theorem comp_cylinderIncl (i : Fin 2) {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ cylinderIncl i Y = cylinderIncl i X ≫ f ▷ Δ[1] := rfl

/-- The inclusion of the end `i` of the cylinder, as a natural transformation. -/
def cylinderEnd (i : Fin 2) : 𝟭 SSet.{u} ⟶ cylinder where
  app := cylinderIncl i

/-- The images of a vertex at the two ends of the cylinder are joined by an edge. -/
theorem π₀_mk_cylinderIncl {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.π₀.mk ((cylinderIncl 0 X).app (op ⦋0⦌) x) =
      SSet.π₀.mk ((cylinderIncl 1 X).app (op ⦋0⦌) x) := by
  have h (i : Fin 2) : intervalVertex i ≫ lift (SSet.const x) (𝟙 Δ[1]) =
      SSet.const x ≫ cylinderIncl i X := by
    rw [cylinderIncl, comp_lift, comp_lift, SSet.comp_const, SSet.comp_const, Category.comp_id,
      Category.comp_id]
  have e (i : Fin 2) : SSet.yonedaEquiv (SSet.const x ≫ cylinderIncl i X) =
      (cylinderIncl i X).app (op ⦋0⦌) x :=
    (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (SSet.yonedaEquiv_const x))
  rw [← e 0, ← e 1]
  exact SSet.π₀.sound (edgeOfEndpoints _ (h 0) (h 1))

/-- A path and a point of the interval, as a path in the cylinder. -/
def pathCylinder (Z : SSet.{u}) : pathSpace Z ⊗ Δ[1] ⟶ pathSpace (Z ⊗ Δ[1]) :=
  MonoidalClosed.curry ((α_ _ _ _).inv ≫ (ihom.ev Δ[1]).app Z ▷ Δ[1])

/-- A family of paths and a point of the interval. -/
theorem whiskerRight_pathCylinder {K Z : SSet.{u}} (p : K ⟶ pathSpace Z) :
    p ▷ Δ[1] ≫ pathCylinder Z =
      MonoidalClosed.curry ((α_ _ _ _).inv ≫ MonoidalClosed.uncurry p ▷ Δ[1]) := by
  rw [pathCylinder, ← MonoidalClosed.curry_natural_left, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, MonoidalClosed.uncurry_eq]

/-- Paths in the cylinder are natural. -/
theorem map_pathCylinder {Z Z' : SSet.{u}} (γ : Z ⟶ Z') :
    (ihom Δ[1]).map γ ▷ Δ[1] ≫ pathCylinder Z' =
      pathCylinder Z ≫ (ihom Δ[1]).map (γ ▷ Δ[1]) := by
  rw [whiskerRight_pathCylinder, pathCylinder, ← MonoidalClosed.curry_natural_right,
    Category.assoc, ← comp_whiskerRight, MonoidalClosed.uncurry_eq, ihom.ev_naturality]

/-- The ends of a path in the cylinder. -/
theorem pathCylinder_ev (Z : SSet.{u}) (i : Fin 2) :
    pathCylinder Z ≫ pathSpace.ev (Z ⊗ Δ[1]) i = pathSpace.ev Z i ▷ Δ[1] := by
  rw [pathSpace.comp_ev, pathCylinder, MonoidalClosed.uncurry_curry, pathSpace.ev,
    comp_whiskerRight, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext : 2 <;> simp [pathSpace.incl, SSet.comp_const]

/-- Constant paths in the cylinder. -/
theorem const_pathCylinder (Z : SSet.{u}) :
    pathSpace.const Z ▷ Δ[1] ≫ pathCylinder Z = pathSpace.const (Z ⊗ Δ[1]) := by
  rw [whiskerRight_pathCylinder, pathSpace.const, MonoidalClosed.uncurry_curry]
  refine congrArg _ ?_
  ext : 1 <;> simp

/-- Paths at an end of the cylinder. -/
theorem cylinderIncl_pathCylinder (Z : SSet.{u}) (i : Fin 2) :
    cylinderIncl i (pathSpace Z) ≫ pathCylinder Z = (ihom Δ[1]).map (cylinderIncl i Z) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, pathCylinder, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_eq, ihom.ev_naturality]
  rfl

section HoPullback

variable {X Y Z X' Y' Z' W : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

variable (f g) in
/-- The cylinder of a homotopy fibre product, in the homotopy fibre product of the cylinders. -/
def hoPullbackToCylinder : hoPullback f g ⊗ Δ[1] ⟶ hoPullback (f ▷ Δ[1]) (g ▷ Δ[1]) :=
  hoPullback.mk (hoPullback.fst f g ▷ Δ[1]) (hoPullback.snd f g ▷ Δ[1])
    (hoPullback.path f g ▷ Δ[1] ≫ pathCylinder Z)
    (by rw [Category.assoc, pathCylinder_ev, ← comp_whiskerRight, ← comp_whiskerRight,
      hoPullback.condition₀])
    (by rw [Category.assoc, pathCylinder_ev, ← comp_whiskerRight, ← comp_whiskerRight,
      hoPullback.condition₁])

/-- It is natural. -/
theorem map_hoPullbackToCylinder (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (h₁ : f ≫ c = a ≫ f')
    (h₂ : g ≫ c = b ≫ g') :
    hoPullback.map a b c h₁ h₂ ▷ Δ[1] ≫ hoPullbackToCylinder f' g' = hoPullbackToCylinder f g ≫
      hoPullback.map (a ▷ Δ[1]) (b ▷ Δ[1]) (c ▷ Δ[1])
        (by rw [← comp_whiskerRight, h₁, comp_whiskerRight])
        (by rw [← comp_whiskerRight, h₂, comp_whiskerRight]) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [Category.assoc, hoPullbackToCylinder, hoPullback.mk_fst, hoPullback.map_fst,
      hoPullback.mk_fst_assoc, ← comp_whiskerRight]
  · simp only [Category.assoc, hoPullbackToCylinder, hoPullback.mk_snd, hoPullback.map_snd,
      hoPullback.mk_snd_assoc, ← comp_whiskerRight]
  · simp only [Category.assoc, hoPullbackToCylinder, hoPullback.mk_path, hoPullback.map_path,
      hoPullback.mk_path_assoc, ← map_pathCylinder]
    rw [← comp_whiskerRight_assoc, hoPullback.map_path, comp_whiskerRight_assoc]

/-- On strict points it is strict. -/
theorem lift_hoPullbackToCylinder {a : W ⟶ X} {b : W ⟶ Y} (w : a ≫ f = b ≫ g) :
    hoPullback.lift w ▷ Δ[1] ≫ hoPullbackToCylinder f g =
      hoPullback.lift (a := a ▷ Δ[1]) (b := b ▷ Δ[1])
        (by rw [← comp_whiskerRight, w, comp_whiskerRight]) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, hoPullbackToCylinder, hoPullback.mk_fst, hoPullback.lift_fst,
      ← comp_whiskerRight, hoPullback.lift_fst]
  · rw [Category.assoc, hoPullbackToCylinder, hoPullback.mk_snd, hoPullback.lift_snd,
      ← comp_whiskerRight, hoPullback.lift_snd]
  · rw [Category.assoc, hoPullbackToCylinder, hoPullback.mk_path, hoPullback.lift_path,
      ← comp_whiskerRight_assoc, hoPullback.lift_path, comp_whiskerRight, comp_whiskerRight,
      Category.assoc, Category.assoc, const_pathCylinder]

/-- At an end it is induced by the inclusions of the end. -/
theorem cylinderIncl_hoPullbackToCylinder (i : Fin 2) :
    cylinderIncl i (hoPullback f g) ≫ hoPullbackToCylinder f g =
      hoPullback.map (cylinderIncl i X) (cylinderIncl i Y) (cylinderIncl i Z)
        (comp_cylinderIncl i f) (comp_cylinderIncl i g) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [hoPullback.map_fst, Category.assoc, hoPullbackToCylinder, hoPullback.mk_fst,
      comp_cylinderIncl]
  · rw [hoPullback.map_snd, Category.assoc, hoPullbackToCylinder, hoPullback.mk_snd,
      comp_cylinderIncl]
  · rw [hoPullback.map_path, Category.assoc, hoPullbackToCylinder, hoPullback.mk_path,
      ← cylinderIncl_pathCylinder, ← Category.assoc, ← Category.assoc, comp_cylinderIncl]

end HoPullback

/-! ### Closed cells of a cylinder -/

section Levelwise

variable {J : Type*} [Category J] {F G H : J ⥤ SSet.{u}}

/-- The cylinder of a levelwise homotopy fibre product, in that of the cylinders. -/
def hoPullbackFunctorToCylinder (f : F ⟶ H) (g : G ⟶ H) : hoPullbackFunctor f g ⋙ cylinder ⟶
    hoPullbackFunctor (Functor.whiskerRight f cylinder) (Functor.whiskerRight g cylinder) where
  app j := hoPullbackToCylinder (f.app j) (g.app j)
  naturality _ _ φ :=
    map_hoPullbackToCylinder _ _ _ (f.naturality φ).symm (g.naturality φ).symm

/-- The cylinder of a product, in the product of the cylinders. -/
def cylinderSplit (F G : J ⥤ SSet.{u}) : (F ⊗ G) ⋙ cylinder ⟶ (F ⋙ cylinder) ⊗ (G ⋙ cylinder) :=
  lift (Functor.whiskerRight (fst F G) cylinder) (Functor.whiskerRight (snd F G) cylinder)

end Levelwise

section RelHom

variable {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The ends of the arrows of a cylinder. -/
theorem ends_cylinderSplit (X : NUpleSimplicialSpace.{u} (n + 1)) :
    Functor.whiskerRight X.ends cylinder ≫ cylinderSplit (X.curry _⦋0⦌) (X.curry _⦋0⦌) =
      𝟙 _ ≫ ends (n := n) (X ⋙ cylinder) := rfl

/-- Pairs of objects of a cylinder. -/
theorem tensorHom_cylinderSplit (u : U ⟶ X) :
    Functor.whiskerRight ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)) cylinder ≫
        cylinderSplit (X.curry _⦋0⦌) (X.curry _⦋0⦌) =
      cylinderSplit (U.curry _⦋0⦌) (U.curry _⦋0⦌) ≫
        ((curryMap (n := n) (Functor.whiskerRight u cylinder)).app (op ⦋0⦌) ⊗ₘ
          (curryMap (n := n) (Functor.whiskerRight u cylinder)).app (op ⦋0⦌)) := rfl

/-- The cylinder of the arrows with ends in the source, in those of the cylinders. -/
def relHomToCylinder (u : U ⟶ X) :
    relHom u ⋙ cylinder ⟶ relHom (n := n) (Functor.whiskerRight u cylinder) :=
  hoPullbackFunctorToCylinder _ _ ≫ hoPullbackFunctor.map (𝟙 _) (cylinderSplit _ _)
    (cylinderSplit _ _) (ends_cylinderSplit X) (tensorHom_cylinderSplit u)

/-- It is the identity on the arrows of the source. -/
theorem relUnit_relHomToCylinder (u : U ⟶ X) :
    Functor.whiskerRight (relUnit u) cylinder ≫ relHomToCylinder u =
      relUnit (n := n) (Functor.whiskerRight u cylinder) := by
  refine NatTrans.ext (funext fun L => ?_)
  have h₁ : (Functor.whiskerRight (relUnit u) cylinder).app L ≫ (hoPullbackFunctorToCylinder X.ends
      ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌))).app L = _ :=
    lift_hoPullbackToCylinder (congrArg (NatTrans.app · L) (ends_comp_tensorHom u).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  exact hoPullback.lift_map _ _ _ _ (congrArg (NatTrans.app · L) (ends_cylinderSplit X))
    (congrArg (NatTrans.app · L) (tensorHom_cylinderSplit u))

/-- At an end it is induced by the inclusions of the end. -/
theorem cylinderEnd_relHomToCylinder (i : Fin 2) (u : U ⟶ X) :
    Functor.whiskerLeft (relHom u) (cylinderEnd i) ≫ relHomToCylinder u =
      relHomMap (n := n) (Functor.whiskerLeft U (cylinderEnd i))
        (Functor.whiskerLeft X (cylinderEnd i)) rfl := by
  refine NatTrans.ext (funext fun L => ?_)
  have h₁ : (Functor.whiskerLeft (relHom u) (cylinderEnd i)).app L ≫
      (hoPullbackFunctorToCylinder X.ends
        ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌))).app L = _ :=
    cylinderIncl_hoPullbackToCylinder i
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  exact hoPullback.map_comp _ _ _ _ _ _ _ _ (congrArg (NatTrans.app · L) (ends_cylinderSplit X))
    (congrArg (NatTrans.app · L) (tensorHom_cylinderSplit u))

end RelHom

/-- The cylinder of the closed cells maps to the closed cells of the cylinders, naturally in the
level. -/
theorem exists_relLooping_cylinder : ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)}
    (u : U ⟶ X), ∃ Φ : relLooping k u ⋙ cylinder ⟶
      relLooping k (n := n) (Functor.whiskerRight u cylinder),
        ∀ i : Fin 2, Functor.whiskerLeft (relLooping k u) (cylinderEnd i) ≫ Φ =
          relLoopingMap k (u' := Functor.whiskerRight u cylinder)
            (Functor.whiskerLeft U (cylinderEnd i)) (Functor.whiskerLeft X (cylinderEnd i)) rfl
  | 0, _, _, _, _ => ⟨𝟙 _, fun _ => Category.comp_id _⟩
  | k + 1, n, U, X, u => by
    obtain ⟨Φ, hΦ⟩ := exists_relLooping_cylinder k (relUnit u)
    have hu : Functor.whiskerRight (relUnit u) cylinder ≫ relHomToCylinder u =
      𝟙 _ ≫ relUnit (n := n + k) (Functor.whiskerRight u cylinder) :=
        (relUnit_relHomToCylinder u).trans (Category.id_comp _).symm
    refine ⟨Φ ≫ relLoopingMap k (𝟙 _) (relHomToCylinder u) hu, fun i => ?_⟩
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hΦ i)).trans ?_)
    exact (relLoopingMap_comp k (Functor.whiskerLeft _ (cylinderEnd i))
      (Functor.whiskerLeft _ (cylinderEnd i)) rfl (𝟙 _) (relHomToCylinder u) hu
        (((Category.assoc _ _ _).trans
          (congrArg (Functor.whiskerLeft _ (cylinderEnd i) ≫ ·) hu)).trans
            (Category.assoc _ _ _).symm)).symm.trans
      (relLoopingMap_congr k _ (Category.comp_id _) (cylinderEnd_relHomToCylinder i u))

/-- **Homotopic maps of squares** induce homotopic maps of closed cells, naturally in the level. -/
theorem exists_homotopy_relLoopingMap (k : ℕ) {n : ℕ}
    {U X U' X' : NUpleSimplicialSpace.{u} (n + k)} {u : U ⟶ X} {u' : U' ⟶ X'}
    (G : U ⋙ cylinder ⟶ U') (H : X ⋙ cylinder ⟶ X')
    (h : Functor.whiskerRight u cylinder ≫ H = G ≫ u') {a a' : U ⟶ U'} {b b' : X ⟶ X'}
    (hab : u ≫ b = a ≫ u') (hab' : u ≫ b' = a' ≫ u')
    (ha : Functor.whiskerLeft U (cylinderEnd 0) ≫ G = a)
    (ha' : Functor.whiskerLeft U (cylinderEnd 1) ≫ G = a')
    (hb : Functor.whiskerLeft X (cylinderEnd 0) ≫ H = b)
    (hb' : Functor.whiskerLeft X (cylinderEnd 1) ≫ H = b') :
    ∃ T : relLooping k u ⋙ cylinder ⟶ relLooping k u',
      Functor.whiskerLeft (relLooping k u) (cylinderEnd 0) ≫ T = relLoopingMap k a b hab ∧
        Functor.whiskerLeft (relLooping k u) (cylinderEnd 1) ≫ T = relLoopingMap k a' b' hab' := by
  subst ha ha' hb hb'
  obtain ⟨Φ, hΦ⟩ := exists_relLooping_cylinder k u
  have e (i : Fin 2) (hi) : Functor.whiskerLeft (relLooping k u) (cylinderEnd i) ≫
      Φ ≫ relLoopingMap k G H h = relLoopingMap k (Functor.whiskerLeft U (cylinderEnd i) ≫ G)
        (Functor.whiskerLeft X (cylinderEnd i) ≫ H) hi :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hΦ i)).trans
      (relLoopingMap_comp k _ _ _ _ _ _ _).symm)
  exact ⟨Φ ≫ relLoopingMap k G H h, e 0 _, e 1 _⟩

/-! ### Shrinking paths -/

/-- The contraction of the path space is natural. -/
theorem map_contraction {Z Z' : SSet.{u}} (γ : Z ⟶ Z') :
    (ihom Δ[1]).map γ ▷ Δ[1] ≫ pathSpace.contraction Z' =
      pathSpace.contraction Z ≫ (ihom Δ[1]).map γ := by
  rw [pathSpace.contraction, ← MonoidalClosed.curry_natural_left, pathSpace.contraction,
    ← MonoidalClosed.curry_natural_right, Category.assoc, ← ihom.ev_naturality]
  rfl

/-- The contraction of the path space fixes constant paths. -/
theorem const_contraction (Z : SSet.{u}) :
    pathSpace.const Z ▷ Δ[1] ≫ pathSpace.contraction Z = fst _ _ ≫ pathSpace.const Z := by
  rw [pathSpace.contraction, pathSpace.const, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_left]
  refine congrArg _ ?_
  have h : Δ[1] ◁ MonoidalClosed.curry (snd Δ[1] Z) ▷ Δ[1] ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin) (snd _ _ ≫ fst _ _) =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin) (snd _ _ ≫ fst _ _) ≫
        Δ[1] ◁ MonoidalClosed.curry (snd Δ[1] Z) := rfl
  rw [reassoc_of% h, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, lift_snd,
    whiskerLeft_snd]

section HoPullback

variable {X Y Z X' Y' Z' W : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

variable (f g) in
/-- Over an isomorphism `g` the homotopy fibre product deforms onto its strict points: at the time
`t` a path is followed up to `t` only. -/
def shrink [IsIso g] : hoPullback f g ⊗ Δ[1] ⟶ hoPullback f g :=
  hoPullback.mk (fst _ _ ≫ hoPullback.fst f g)
    (hoPullback.path f g ▷ Δ[1] ≫ pathSpace.contraction Z ≫ pathSpace.ev Z 1 ≫ inv g)
    (hoPullback.path f g ▷ Δ[1] ≫ pathSpace.contraction Z)
    (by rw [Category.assoc, Category.assoc, pathSpace.contraction_ev_zero, whiskerRight_fst_assoc,
      hoPullback.condition₀])
    (by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id])

/-- The deformation is natural. -/
theorem map_shrink [IsIso g] [IsIso g'] (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') :
    hoPullback.map a b c h₁ h₂ ▷ Δ[1] ≫ shrink f' g' =
      shrink f g ≫ hoPullback.map a b c h₁ h₂ := by
  have h : inv g ≫ b = c ≫ inv g' := by rw [IsIso.inv_comp_eq, ← Category.assoc, h₂,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have e : hoPullback.map a b c h₁ h₂ ▷ Δ[1] ≫ hoPullback.path f' g' ▷ Δ[1] =
      hoPullback.path f g ▷ Δ[1] ≫ (ihom Δ[1]).map c ▷ Δ[1] := by
    rw [← comp_whiskerRight, hoPullback.map_path, comp_whiskerRight]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, shrink, hoPullback.mk_fst, whiskerRight_fst_assoc, hoPullback.map_fst,
      Category.assoc, hoPullback.map_fst, shrink, hoPullback.mk_fst_assoc, Category.assoc]
  · rw [Category.assoc, shrink, hoPullback.mk_snd, reassoc_of% e, Category.assoc,
      hoPullback.map_snd, shrink, hoPullback.mk_snd_assoc, reassoc_of% (map_contraction c),
      pathSpace.map_ev_assoc]
    simp only [Category.assoc, h]
  · rw [Category.assoc, shrink, hoPullback.mk_path, reassoc_of% e, Category.assoc,
      hoPullback.map_path, shrink, hoPullback.mk_path_assoc, map_contraction]
    simp only [Category.assoc]

/-- Strict points stay fixed. -/
theorem lift_shrink [IsIso g] {a : W ⟶ X} {b : W ⟶ Y} (w : a ≫ f = b ≫ g) :
    hoPullback.lift w ▷ Δ[1] ≫ shrink f g = fst _ _ ≫ hoPullback.lift w := by
  have e : hoPullback.lift w ▷ Δ[1] ≫ hoPullback.path f g ▷ Δ[1] =
      (a ≫ f) ▷ Δ[1] ≫ pathSpace.const Z ▷ Δ[1] := by
    rw [← comp_whiskerRight, hoPullback.lift_path, ← Category.assoc, comp_whiskerRight]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, shrink, hoPullback.mk_fst, whiskerRight_fst_assoc, hoPullback.lift_fst,
      Category.assoc, hoPullback.lift_fst]
  · rw [Category.assoc, shrink, hoPullback.mk_snd, reassoc_of% e, reassoc_of% const_contraction,
      reassoc_of% pathSpace.const_ev, whiskerRight_fst_assoc, Category.assoc, Category.assoc,
      hoPullback.lift_snd, reassoc_of% w, IsIso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, shrink, hoPullback.mk_path, reassoc_of% e, const_contraction,
      whiskerRight_fst_assoc, Category.assoc, Category.assoc, hoPullback.lift_path]

/-- At the time `1` nothing has moved. -/
theorem ι₁_shrink [IsIso g] : SSet.ι₁ ≫ shrink f g = 𝟙 _ := by
  have e : SSet.ι₁ ≫ hoPullback.path f g ▷ Δ[1] = hoPullback.path f g ≫ SSet.ι₁ := rfl
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, shrink, hoPullback.mk_fst, SSet.ι₁_fst_assoc, Category.id_comp]
  · rw [Category.assoc, shrink, hoPullback.mk_snd, reassoc_of% e,
      reassoc_of% pathSpace.ι₁_contraction, ← hoPullback.condition₁_assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, shrink, hoPullback.mk_path, reassoc_of% e, pathSpace.ι₁_contraction,
      Category.comp_id, Category.id_comp]

/-- At the time `0` the first component is left, with a constant path. -/
theorem ι₀_shrink [IsIso g] : SSet.ι₀ ≫ shrink f g =
    hoPullback.fst f g ≫ hoPullback.lift (a := 𝟙 X) (b := f ≫ inv g) (by simp) := by
  have e : SSet.ι₀ ≫ hoPullback.path f g ▷ Δ[1] = hoPullback.path f g ≫ SSet.ι₀ := rfl
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, shrink, hoPullback.mk_fst, SSet.ι₀_fst_assoc, Category.assoc,
      hoPullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, shrink, hoPullback.mk_snd, reassoc_of% e,
      reassoc_of% pathSpace.ι₀_contraction, reassoc_of% pathSpace.const_ev,
      ← hoPullback.condition₀_assoc, Category.assoc, hoPullback.lift_snd]
  · rw [Category.assoc, shrink, hoPullback.mk_path, reassoc_of% e, pathSpace.ι₀_contraction,
      ← hoPullback.condition₀_assoc, Category.assoc, hoPullback.lift_path, Category.id_comp]

end HoPullback

section Faces

variable {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + 1)} (u : U ⟶ X)

/-- The arrow under an arrow with ends in the source. -/
def relHomCell : relHom u ⟶ X.curry _⦋1⦌ := hoPullbackFunctor.fst _ _

/-- The arrow under an arrow of the source is its image. -/
theorem relUnit_relHomCell : relUnit u ≫ relHomCell u = (curryMap u).app (op ⦋1⦌) :=
  NatTrans.ext (funext fun L => hoPullback.lift_fst
    (congrArg (NatTrans.app · L) (ends_comp_tensorHom u).symm))

variable [IsIso ((curryMap u).app (op ⦋0⦌))]

/-- When the source has all objects, the arrows with ends in it deform onto those with constant
paths. -/
def relHomShrink : relHom u ⋙ cylinder ⟶ relHom u where
  app L := shrink (X.ends.app L)
    (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app L)
  naturality _ _ φ := map_shrink _ _ _ (X.ends.naturality φ).symm
    (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).naturality φ).symm

/-- The ends of an arrow come from the source. -/
theorem ends_comp_inv : 𝟙 (X.curry _⦋1⦌) ≫ X.ends =
    (X.ends ≫ inv ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌))) ≫
      ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)) := by
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- An arrow, with constant paths. -/
def relHomConst : X.curry _⦋1⦌ ⟶ relHom u :=
  hoPullbackFunctor.lift (ends_comp_inv u)

/-- Arrows of the source stay fixed. -/
theorem relUnit_relHomShrink : Functor.whiskerRight (relUnit u) cylinder ≫ relHomShrink u =
    ({ app := fun _ => fst _ _ } : U.curry _⦋1⦌ ⋙ cylinder ⟶ U.curry _⦋1⦌) ≫ relUnit u :=
  NatTrans.ext (funext fun L =>
    lift_shrink (congrArg (NatTrans.app · L) (ends_comp_tensorHom u).symm))

/-- At the time `1` nothing has moved. -/
theorem cylinderEnd_one_relHomShrink :
    Functor.whiskerLeft (relHom u) (cylinderEnd 1) ≫ relHomShrink u = 𝟙 (relHom u) :=
  NatTrans.ext (funext fun _ => ι₁_shrink)

/-- At the time `0` the paths are constant. -/
theorem cylinderEnd_zero_relHomShrink :
    Functor.whiskerLeft (relHom u) (cylinderEnd 0) ≫ relHomShrink u =
      relHomCell u ≫ relHomConst u := by
  refine NatTrans.ext (funext fun L => ι₀_shrink.trans ?_)
  refine congrArg (hoPullback.fst _ _ ≫ ·) (hoPullback.lift_congr _ rfl ?_)
  exact congrArg (X.ends.app L ≫ ·) (NatIso.isIso_inv_app _ L).symm

/-- The arrows of the source have constant paths. -/
theorem comp_relHomConst : (curryMap u).app (op ⦋1⦌) ≫ relHomConst u = relUnit u := by
  have h : (curryMap u).app (op ⦋1⦌) ≫ X.ends ≫
      inv ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)) = U.ends := by
    rw [← Category.assoc, IsIso.comp_inv_eq, ends_comp_tensorHom]
  refine NatTrans.ext (funext fun L => ?_)
  have h' := congrArg (NatTrans.app · L) (ends_comp_inv u)
  exact (hoPullback.comp_lift h' _).trans (hoPullback.lift_congr
    ((congrArg (((curryMap u).app (op ⦋1⦌)).app L ≫ ·) h').trans (Category.assoc _ _ _).symm)
    rfl (congrArg (NatTrans.app · L) h))

end Faces

/-- **Shrinking the paths in the first direction.**  When the source has all objects, the closed
cells of dimension `k + 1` deform, naturally in the level, onto closed cells of dimension `k` in the
arrows of the target. -/
theorem exists_shrink (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + (k + 1))} (u : U ⟶ X)
    (hu : ∀ L : Fin (n + (k + 1)) → SimplexCategory, L 0 = ⦋0⦌ → IsIso (u.app (op L))) :
    ∃ (P : relLooping (k + 1) (n := n) u ⟶
        relLooping k (n := n) ((curryMap (n := n + k) u).app (op ⦋1⦌)))
      (S : relLooping k (n := n) ((curryMap (n := n + k) u).app (op ⦋1⦌)) ⟶
        relLooping (k + 1) (n := n) u)
      (T : relLooping (k + 1) (n := n) u ⋙ cylinder ⟶ relLooping (k + 1) (n := n) u),
      Functor.whiskerLeft _ (cylinderEnd 0) ≫ T = P ≫ S ∧
      Functor.whiskerLeft _ (cylinderEnd 1) ≫ T = 𝟙 _ ∧
      ∀ K : Fin n → SimplexCategory, P.app (op K) ≫ relLooping.toCell k _ K =
        relLooping.toCell (k + 1) u K := by
  have : IsIso ((curryMap (n := n + k) u).app (op ⦋0⦌)) := by
    have : ∀ L, IsIso (((curryMap (n := n + k) u).app (op ⦋0⦌)).app L) := fun L => hu _ rfl
    exact NatIso.isIso_of_isIso_app _
  have hp : relUnit u ≫ relHomCell u = 𝟙 _ ≫ (curryMap u).app (op ⦋1⦌) :=
    (relUnit_relHomCell u).trans (Category.id_comp _).symm
  have hs : (curryMap u).app (op ⦋1⦌) ≫ relHomConst u = 𝟙 _ ≫ relUnit u :=
    (comp_relHomConst u).trans (Category.id_comp _).symm
  have hps : relUnit u ≫ relHomCell u ≫ relHomConst u = (𝟙 _ ≫ 𝟙 _) ≫ relUnit u := by
    rw [← Category.assoc, hp, Category.assoc, hs, Category.assoc]
  obtain ⟨T, h₀, h₁⟩ := exists_homotopy_relLoopingMap k _ (relHomShrink u) (relUnit_relHomShrink u)
    (a := 𝟙 _ ≫ 𝟙 _) (a' := 𝟙 _) hps ((Category.comp_id _).trans (Category.id_comp _).symm)
    rfl rfl (cylinderEnd_zero_relHomShrink u) (cylinderEnd_one_relHomShrink u)
  exact ⟨relLoopingMap k (𝟙 _) (relHomCell u) hp, relLoopingMap k (𝟙 _) (relHomConst u) hs, T,
    h₀.trans (relLoopingMap_comp k _ _ hp _ _ hs _), h₁.trans (relLoopingMap_id k _ _),
    BraidedDualizability.FFT.relLoopingMap_app_comp_toCell k _ _ hp⟩

/-- **Closed cells over one cell.**  Let `u : U ⟶ X` be an isomorphism on the levels with an entry
`⦋0⦌` in one of the first `k` directions.  Two closed cells of dimension `k` over one cell of `X`
lie in one path component. -/
theorem π₀_mk_eq_of_toCell_eq : ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)}
    (u : U ⟶ X) (_ : ∀ (L : Fin (n + k) → SimplexCategory) (i : Fin (n + k)), (i : ℕ) < k →
      L i = ⦋0⦌ → IsIso (u.app (op L))) (K : Fin n → SimplexCategory)
    {c c' : ((relLooping k u).obj (op K)) _⦋0⦌}, (relLooping.toCell k u K).app (op ⦋0⦌) c =
      (relLooping.toCell k u K).app (op ⦋0⦌) c' → SSet.π₀.mk c = SSet.π₀.mk c'
  | 0, _, _, _, _, _, _, _, _, h => congrArg SSet.π₀.mk h
  | k + 1, n, U, X, u, hu, K, c, c', h => by
    obtain ⟨P, S, T, h₀, h₁, hP⟩ := exists_shrink k u fun L => hu L 0 (Nat.succ_pos k)
    -- every closed cell is joined to one with constant paths in the first direction
    have key (c : ((relLooping (k + 1) u).obj (op K)) _⦋0⦌) :
        SSet.mapπ₀ (S.app (op K)) (SSet.π₀.mk ((P.app (op K)).app (op ⦋0⦌) c)) =
          SSet.π₀.mk c := by
      have e := congrArg (SSet.mapπ₀ (T.app (op K))) (π₀_mk_cylinderIncl c)
      have e₀ := congrArg (fun t => SSet.π₀.mk ((t.app (op K)).app (op ⦋0⦌) c)) h₀
      have e₁ := congrArg (fun t => SSet.π₀.mk ((t.app (op K)).app (op ⦋0⦌) c)) h₁
      exact e₀.symm.trans (e.trans e₁)
    have hP' (c) := congrArg (fun t => t.app (op ⦋0⦌) c) (hP K)
    have ih := π₀_mk_eq_of_toCell_eq k _ (fun L i hi hL => hu _ i.succ (Nat.succ_lt_succ hi) hL) K
      ((hP' c).trans (h.trans (hP' c').symm))
    exact (key c).symm.trans ((congrArg _ ih).trans (key c'))

end FurtherNotions.PathData
