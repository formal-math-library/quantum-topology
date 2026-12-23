import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Restrict
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Squares
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Turn
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.OverMaps
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Restrict

/-!
# Coherent sections over the orbits of the parity

Let `D` be a functor from a free model of the fibre functors of `E` to multifusion 2-categories over
super vector spaces, on which the parity acts as it does on super vector spaces. Its coherent
sections over the orbits of the parity are central over `E`. We compare them with the coherent
sections of `D` over the model.

## Main definitions

* `orbitSections`, `superSections`: the coherent sections over the orbits and over the model;
* `upstairs`, `upstairsHom`: their restriction to the model;
* `orbitTurn`: the action of the parity on a 1-morphism over the model.

## Main results

* `cell_overSquare_orbitAct`, `cell_orbitCarry`: the squares of multiples over the orbits and over
  the model differ by the isomorphisms of the fibre functors;
* `orbitTurn_act`: the parity acts on the action of a super vector space by its parity.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open CoherentSections Cells TwoDiagram
open GrayCategories (arr arr_comp)

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] (P : FreeModel k E) (D : P.Obj ⥤ SuperMultifusion k)
    (hD : ∀ p, D.map (P.parity.app p) = SuperMultifusion.parityAction.app (D.obj p))

/-- The underlying family. -/
def superFamily : P.Obj ⥤ CentralCat.{u, u} k (Fin 1) (SuperVec k).1 where
  obj p := (D.obj p).toCentralCat
  map f := (D.map f).1
  map_id p := congrArg Subtype.val (D.map_id p)
  map_comp f g := congrArg Subtype.val (D.map_comp f g)

theorem faithful_superFamily {p q : P.Obj} (u : p ⟶ q) (i j : Fin 1)
    (x y : ((superFamily P D).obj p).toGrayCat.hom i j) :
    ((((superFamily P D).map u).functor.fn i j).map x y).Faithful :=
  ((D.map u).2.isEquivalence i j x y).faithful

theorem faithful_orbitFamily {p q : Orbits P.parity} (u : p ⟶ q) (i j : Fin 1)
    (x y : ((orbitFamily P D hD).obj p).toGrayCat.hom i j) :
    ((((orbitFamily P D hD).map u).functor.fn i j).map x y).Faithful := by
  obtain ⟨u, rfl⟩ := (Orbits.proj P.parity).map_surjective u
  exact ((D.map u).2.isEquivalence i j x y).faithful

/-- The isomorphisms of the maps of the restricted family. -/
theorem cell_compatIso_restrictFamily {p q : P.Obj} (u : p ⟶ q) (e : E) :
    cell (compatIso ((restrictFamily P D).map u) 0 e).hom =
      cell (compatIso (D.map u).1 0 ((P.fiber.obj p).functor.obj e)).hom *
        cell (((D.obj q).toCentralCat.central.fn 0).map ((P.fiber.map u).iso.hom.app e)) := by
  refine (Cells.cell_compatIso_comp _ _ 0 e).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact congrArg cell (restrictIso_app (P.fiber.obj p).functor (D.map u).1 0 e)
  · exact congrArg cell (changeIso_app (P.fiber.map u).iso (D.obj q).toCentralCat 0 e)

variable [Finite (ConnectedComponents P.Obj)] [Finite (ConnectedComponents (Orbits P.parity))]

/-- The coherent sections over the orbits. -/
abbrev orbitSections : CentralCat.{u, u} k (Fin 1) E :=
  sectionsOver (orbitFamily P D hD) (faithful_orbitFamily P D hD)

/-- The coherent sections over the model. -/
abbrev superSections : CentralCat.{u, u} k (Fin 1) (SuperVec k).1 :=
  sectionsOver (superFamily P D) (faithful_superFamily P D)

/-- The restriction of a coherent section to the model. -/
def upstairs (x : (orbitSections P D hD).toGrayCat.hom 0 0) :
    (superSections P D).toGrayCat.hom 0 0 :=
  (((centralDiagram (orbitFamily P D hD) (faithful_orbitFamily P D hD)).hom 0 0).pull
    (Orbits.proj P.parity)).push x

section

variable {x y : (orbitSections P D hD).toGrayCat.hom 0 0} {p q : P.Obj} (u : p ⟶ q)

/-- The restriction of a 1-morphism to the model. -/
def upstairsHom (f : x ⟶ y) : upstairs P D hD x ⟶ upstairs P D hD y :=
  (((centralDiagram (orbitFamily P D hD) (faithful_orbitFamily P D hD)).hom 0 0).pull
    (Orbits.proj P.parity)).pushHom f

theorem cell_overSquare_upstairsHom (f : x ⟶ y) :
    cell (overSquare (F := superFamily P D) (faithful_superFamily P D)
        (upstairsHom P D hD f) u).hom =
      cell (overSquare (F := orbitFamily P D hD) (faithful_orbitFamily P D hD) f
        ((Orbits.proj P.parity).map u)).hom :=
  (((centralDiagram (orbitFamily P D hD) (faithful_orbitFamily P D hD)).hom 0 0).pull
    (Orbits.proj P.parity)).cell_pushSquare f u

theorem overStep_upstairs (x : (orbitSections P D hD).toGrayCat.hom 0 0) :
    overStep (F := superFamily P D) (faithful_superFamily P D) u (upstairs P D hD x) =
      overStep (F := orbitFamily P D hD) (faithful_orbitFamily P D hD)
        ((Orbits.proj P.parity).map u) x :=
  Category.id_comp _

/-- The squares of the actions over the orbits and over the model. -/
theorem cell_overSquare_orbitAct (x : (orbitSections P D hD).toGrayCat.hom 0 0) (e : E) :
    cell (overSquare (F := orbitFamily P D hD) (faithful_orbitFamily P D hD)
        ((centralAct (orbitSections P D hD) x).obj e) ((Orbits.proj P.parity).map u)).hom =
      cell (overSquare (F := superFamily P D) (faithful_superFamily P D)
          ((centralAct (superSections P D) (upstairs P D hD x)).obj
            ((P.fiber.obj p).functor.obj e)) u).hom *
        left (overStep (F := superFamily P D) (faithful_superFamily P D) u (upstairs P D hD x))
          (cell ((centralAct ((superFamily P D).obj q) (overObj (F := superFamily P D)
            (faithful_superFamily P D) (upstairs P D hD x) q)).map
              ((P.fiber.map u).iso.hom.app e))) := by
  have h₁ := cell_overSquare_centralAct (F := superFamily P D) (faithful_superFamily P D)
    (x := upstairs P D hD x) u ((P.fiber.obj p).functor.obj e)
  have h₂ : cell ((centralAct ((superFamily P D).obj q) (overObj (F := superFamily P D)
      (faithful_superFamily P D) (upstairs P D hD x) q)).map ((P.fiber.map u).iso.hom.app e)) = _ :=
    cell_actRight _ _ _
  rw [h₁, h₂]
  have h₃ := right_mul_cross ((superFamily P D).obj q).toGrayCat
    (cell (compatIso ((superFamily P D).map u) 0 ((P.fiber.obj p).functor.obj e)).hom)
    ((((superFamily P D).obj q).central.fn 0).map ((P.fiber.map u).iso.hom.app e))
    (overStep (F := superFamily P D) (faithful_superFamily P D) u (upstairs P D hD x))
  refine Eq.trans ?_ h₃
  refine (cell_overSquare_centralAct (F := orbitFamily P D hD) _ _ e).trans ?_
  exact congrArg₂ (fun c m => right m (tensorRight ((superFamily P D).obj q).toGrayCat
      (((superFamily P D).map u).functor.obj 0 0 (overObj (F := superFamily P D)
        (faithful_superFamily P D) (upstairs P D hD x) p)) c) *
      cross ((superFamily P D).obj q).toGrayCat
        ((((superFamily P D).obj q).central.fn 0).obj ((P.fiber.obj q).functor.obj e)) m)
    (cell_compatIso_restrictFamily P D u e) (overStep_upstairs P D hD u x).symm

/-- The squares of multiples over the orbits and over the model. -/
theorem cell_overSquare_orbitMultiple (g : x ⟶ y) (e : E) :
    cell (overSquare (F := orbitFamily P D hD) (faithful_orbitFamily P D hD)
        (g ≫ (centralAct (orbitSections P D hD) y).obj e) ((Orbits.proj P.parity).map u)).hom =
      cell (overSquare (F := superFamily P D) (faithful_superFamily P D)
          (upstairsHom P D hD g ≫ (centralAct (superSections P D) (upstairs P D hD y)).obj
            ((P.fiber.obj p).functor.obj e)) u).hom *
        left (overStep (F := superFamily P D) (faithful_superFamily P D) u (upstairs P D hD x))
          (left (overApp (F := superFamily P D) (faithful_superFamily P D) (upstairsHom P D hD g) q)
            (cell ((centralAct ((superFamily P D).obj q) (overObj (F := superFamily P D)
              (faithful_superFamily P D) (upstairs P D hD y) q)).map
                ((P.fiber.map u).iso.hom.app e)))) := by
  let κ := (centralAct ((superFamily P D).obj q) (overObj (F := superFamily P D)
    (faithful_superFamily P D) (upstairs P D hD y) q)).map ((P.fiber.map u).iso.hom.app e)
  let γ := (overSquare (F := superFamily P D) (faithful_superFamily P D) (upstairsHom P D hD g) u)
  let A := (((((superFamily P D).map u).functor.fn 0 0).map _ _).obj
    (overApp (F := superFamily P D) (faithful_superFamily P D) (upstairsHom P D hD g) p))
  let C := Cells (((superFamily P D).obj q).toGrayCat.hom 0 0)
  have h₁ := congrArg (fun f => right f (cell γ.hom)) (overApp_centralAct (F := superFamily P D)
    (faithful_superFamily P D) (x := upstairs P D hD y) ((P.fiber.obj p).functor.obj e) q)
  have h₂ := congrArg right (overApp_centralAct (F := orbitFamily P D hD)
    (faithful_orbitFamily P D hD) (x := y) e ((Orbits.proj P.parity).obj q))
  refine (cell_overSquare_comp (F := orbitFamily P D hD) _ g _ _).trans ?_
  refine (congrArg₂ (fun a b : C => a * b)
    (congrArg (left A) (cell_overSquare_orbitAct P D hD u y e))
    (congrArg₂ (fun (a : C →* C) b => a b) h₂
      (cell_overSquare_upstairsHom P D hD u g).symm)).trans ?_
  refine (left_mul_right γ.hom κ _).trans (congrArg (· * _) ?_)
  refine Eq.trans (congrArg (_ * ·) h₁.symm) ?_
  exact (cell_overSquare_comp (F := superFamily P D) (faithful_superFamily P D)
    (upstairsHom P D hD g) ((centralAct (superSections P D) (upstairs P D hD y)).obj
      ((P.fiber.obj p).functor.obj e)) u).symm

/-- The 2-morphisms to a multiple are carried over the orbits as over the model. -/
theorem cell_orbitCarry (f g : x ⟶ y) (e : E)
    {η : overApp (F := orbitFamily P D hD) (faithful_orbitFamily P D hD) f
        ((Orbits.proj P.parity).obj p) ⟶ overApp (F := orbitFamily P D hD)
          (faithful_orbitFamily P D hD) (g ≫ (centralAct (orbitSections P D hD) y).obj e)
            ((Orbits.proj P.parity).obj p)}
    {η' : overApp (F := superFamily P D) (faithful_superFamily P D) (upstairsHom P D hD f) p ⟶
      overApp (F := superFamily P D) (faithful_superFamily P D) (upstairsHom P D hD g ≫
        (centralAct (superSections P D) (upstairs P D hD y)).obj ((P.fiber.obj p).functor.obj e)) p}
    (h : cell η = cell η') :
    cell (overCarry (F := orbitFamily P D hD) (faithful_orbitFamily P D hD)
        ((Orbits.proj P.parity).map u) f (g ≫ (centralAct (orbitSections P D hD) y).obj e) η) =
      cell (overCarry (F := superFamily P D) (faithful_superFamily P D) u
          (upstairsHom P D hD f) (upstairsHom P D hD g ≫
            (centralAct (superSections P D) (upstairs P D hD y)).obj
              ((P.fiber.obj p).functor.obj e)) η') *
        left (overApp (F := superFamily P D) (faithful_superFamily P D) (upstairsHom P D hD g) q)
          (cell ((centralAct ((superFamily P D).obj q) (overObj (F := superFamily P D)
            (faithful_superFamily P D) (upstairs P D hD y) q)).map
              ((P.fiber.map u).iso.hom.app e))) := by
  let K := centralAct ((superFamily P D).obj q) (overObj (F := superFamily P D)
    (faithful_superFamily P D) (upstairs P D hD y) q)
  let κ := K.map ((P.fiber.map u).iso.hom.app e)
  let c := overCarry (F := superFamily P D) (faithful_superFamily P D) u
    (upstairsHom P D hD f) (upstairsHom P D hD g ≫
      (centralAct (superSections P D) (upstairs P D hD y)).obj
        ((P.fiber.obj p).functor.obj e)) η'
  let G := overApp (F := superFamily P D) (faithful_superFamily P D) (upstairsHom P D hD g) q
  let θ : overApp (F := orbitFamily P D hD) (faithful_orbitFamily P D hD) f
      ((Orbits.proj P.parity).obj q) ⟶ overApp (F := orbitFamily P D hD)
        (faithful_orbitFamily P D hD) (g ≫ (centralAct (orbitSections P D hD) y).obj e)
          ((Orbits.proj P.parity).obj q) :=
    c ≫ eqToHom (overApp_multiple (F := superFamily P D) (faithful_superFamily P D)
      (upstairsHom P D hD g) _ q) ≫ Bicategory.whiskerLeft G κ ≫
        eqToHom (overApp_multiple (F := orbitFamily P D hD) (faithful_orbitFamily P D hD)
          g e ((Orbits.proj P.parity).obj q)).symm
  have hθ : cell θ = cell c * left G (cell κ) := by
    refine (cell_comp _ _).trans (congrArg _ ((cell_comp _ _).trans ?_))
    refine (congrArg₂ (· * ·) (cell_eqToHom _) (cell_comp _ _)).trans ((one_mul _).trans ?_)
    exact (congrArg₂ (· * ·) (left_cell _ _).symm (cell_eqToHom _)).trans (mul_one _)
  refine Eq.trans (congrArg cell ?_) hθ
  refine eq_overCarry (F := orbitFamily P D hD) (faithful_orbitFamily P D hD) _ ?_
  let C := Cells (((superFamily P D).obj q).toGrayCat.hom 0 0)
  let M : C := cell (overSquare (F := superFamily P D) (faithful_superFamily P D)
    (upstairsHom P D hD g ≫ (centralAct (superSections P D) (upstairs P D hD y)).obj
      ((P.fiber.obj p).functor.obj e)) u).hom
  let L : C →* C := left (overStep (F := superFamily P D) (faithful_superFamily P D) u
    (upstairs P D hD x))
  let R : C →* C := right (overStep (F := superFamily P D) (faithful_superFamily P D) u
    (upstairs P D hD y))
  let N : C := cell (overSquare (F := superFamily P D) (faithful_superFamily P D)
    (upstairsHom P D hD f) u).hom
  have h₁ : R (mapFun (((superFamily P D).map u).functor.fn 0 0) (cell η')) * M = N * L (cell c) :=
    cell_overCarry (F := superFamily P D) (faithful_superFamily P D) u _ _ η'
  refine Eq.trans (b := R (mapFun (((superFamily P D).map u).functor.fn 0 0) (cell η')) *
    (M * L (left G (cell κ)))) ?_ (Eq.trans (b := N * L (cell c * left G (cell κ))) ?_ ?_)
  · refine congrArg₂ (fun a b : C => a * b) ?_ (cell_overSquare_orbitMultiple P D hD u g e)
    exact congrArg₂ (fun (r : C →* C) (a : C) => r a)
      (congrArg right (overStep_upstairs P D hD u y)).symm
      (congrArg (mapFun (((superFamily P D).map u).functor.fn 0 0)) h)
  · rw [← mul_assoc, h₁, mul_assoc, ← map_mul]
  · exact congrArg₂ (fun a b : C => a * b) (cell_overSquare_upstairsHom P D hD u f)
      (congrArg₂ (fun (r : C →* C) (a : C) => r a)
        (congrArg left (overStep_upstairs P D hD u x)) hθ.symm)

end

/-- The parity acts on the squares of the actions. -/
theorem cross_parity {X : CentralCat.{u, u} k (Fin 1) (SuperVec k).1} {Φ Ψ : X ⟶ X}
    (hΦ : Φ = (CentralCat.twist (parity k)).app X) (hΨ : Ψ = 𝟙 X) {x y : X.toGrayCat.hom 0 0}
    {m : Φ.functor.obj 0 0 x ⟶ y} {n : Ψ.functor.obj 0 0 x ⟶ y} (h : arr m = arr n)
    (s : (SuperVec k).1) :
    right m (tensorRight X.toGrayCat (Φ.functor.obj 0 0 x) (cell (compatIso Φ 0 s).hom)) *
        cross X.toGrayCat ((X.central.fn 0).obj s) m =
      right n (tensorRight X.toGrayCat (Ψ.functor.obj 0 0 x) (cell (compatIso Ψ 0 s).hom)) *
        cross X.toGrayCat ((X.central.fn 0).obj s) n *
          left n (cell ((centralAct X y).map ((parity k).toIdInvolution.app s))) := by
  subst hΦ hΨ
  obtain rfl : m = n := GrayCategories.dom_eq h
  let η := (X.central.fn 0).map ((parity k).toIdInvolution.app s)
  have h₁ : cell (compatIso ((CentralCat.twist (parity k)).app X) 0 s).hom =
      cell (compatIso (𝟙 X) 0 s).hom * cell η :=
    (congrArg cell (CentralCat.Hom.twist_app _ X 0 s)).trans
      ((one_mul _).symm.trans (congrArg (· * _) (cell_compatIso_id X 0 s).symm))
  have h₂ : cell ((centralAct X y).map ((parity k).toIdInvolution.app s)) =
    tensorRight X.toGrayCat y (cell η) := cell_actRight _ _ _
  rw [h₂]
  exact (congrArg (fun c => right m (tensorRight X.toGrayCat x c) * _) h₁).trans
    (right_mul_cross X.toGrayCat _ η m)

section

variable {x y : (orbitSections P D hD).toGrayCat.hom 0 0}

/-- The action of the parity on a 1-morphism over the model. -/
noncomputable def orbitTurn (N : upstairs P D hD x ⟶ upstairs P D hD y) : N ⟶ N :=
  turn (D := (centralDiagram (orbitFamily P D hD) (faithful_orbitFamily P D hD)).hom 0 0)
    (r := Orbits.proj P.parity) (x := x) (y := y) N proj_map_parity

theorem orbitTurn_act (s : (SuperVec k).1) :
    orbitTurn P D hD ((centralAct (superSections P D) (upstairs P D hD y)).obj s) =
      (centralAct (superSections P D) (upstairs P D hD y)).map ((parity k).toIdInvolution.app s) :=
  over_map_injective (F := superFamily P D) (faithful_superFamily P D) fun p => by
    let N := (centralAct (superSections P D) (upstairs P D hD y)).obj s
    have h := cell_turn (D := (centralDiagram (orbitFamily P D hD)
      (faithful_orbitFamily P D hD)).hom 0 0) (r := Orbits.proj P.parity) (x := y) (y := y) N
        proj_map_parity (𝟙 p)
    refine turn_unique (D := (centralDiagram (orbitFamily P D hD)
      (faithful_orbitFamily P D hD)).hom 0 0) (r := Orbits.proj P.parity) (x := y) (y := y)
        (u := 𝟙 p) N (h.symm.trans ?_)
    rw [Category.id_comp]
    have h₁ (u : p ⟶ p) := cell_overSquare_centralAct (F := superFamily P D)
      (faithful_superFamily P D) (x := upstairs P D hD y) u s
    have h₂ := cell_map_centralAct (F := superFamily P D) (faithful_superFamily P D)
      (upstairs P D hD y) ((parity k).toIdInvolution.app s) p
    have h₃ : arr (overStep (F := superFamily P D) (faithful_superFamily P D) (P.parity.app p)
        (upstairs P D hD y)) = arr (overStep (F := superFamily P D) (faithful_superFamily P D)
          (𝟙 p) (upstairs P D hD y)) :=
      (congrArg arr (overStep_upstairs P D hD _ y)).trans ((Section.arr_map_congr (D :=
        (centralDiagram (orbitFamily P D hD) (faithful_orbitFamily P D hD)).hom 0 0) y
          (proj_map_parity p)).trans (congrArg arr (overStep_upstairs P D hD _ y).symm))
    have h₄ := cross_parity (congrArg Subtype.val (hD p)) (congrArg Subtype.val (D.map_id p)) h₃ s
    refine (h₁ (P.parity.app p)).trans (h₄.trans ?_)
    let C := Cells (((superFamily P D).obj p).toGrayCat.hom 0 0)
    exact congrArg₂ (fun a b : C => a * b) (h₁ (𝟙 p)).symm
      (congrArg₂ (fun (r : C →* C) (a : C) => r a)
        (congrArg left (overStep_upstairs P D hD (𝟙 p) y)) h₂.symm)

end

end FurtherProofs.MultifusionClassification
