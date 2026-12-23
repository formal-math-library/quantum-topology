import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.CommaInitial
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromColimit
import Canon.Lemmas.InfinityCat.PrLLimits.InitialOver
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackSmall
import Canon.Lemmas.InfinityCat.SectionsSmall.FunctorCategory
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.InfinityCat.Colimit

/-!
# Arrows out of values: invertible edges, size and free objects

An edge of a pullback along an inner fibration, or of the arrows out of the values of a functor,
is invertible when its images in the factors are.  The arrows out of values of a functor between
quasicategories with small fillers have small fillers, and over every target there is an arrow
out of the value at an initial object, which is initial over the targets.

## Main results

* `InfinityCat.IsInvertibleEdge.of_isPullback`
* `InfinityCat.arrowsFrom.isInvertibleEdge_of_base_π`
* `InfinityCat.arrowsFrom.hasSmallFillers`
* `InfinityCat.arrowsFrom.exists_isInitialOver_π`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

/-- An edge of a pullback along an inner fibration of quasicategories is invertible when both its
images are. -/
theorem IsInvertibleEdge.of_isPullback {P C E X : SSet.{u}} [Quasicategory C] [Quasicategory X]
    {a : P ⟶ C} {b : P ⟶ E} {f : C ⟶ X} {g : E ⟶ X} (hg : InnerFibration g)
    (sq : IsPullback a b f g) {x y : P _⦋0⦌} (e : Edge x y)
    (ha : IsInvertibleEdge (e.map a)) (hb : IsInvertibleEdge (e.map b)) : IsInvertibleEdge e := by
  have hia : InnerFibration a := Straightening.innerFibration_of_isPullback sq.flip hg
  have : Quasicategory P := SSet.quasicategory_of_innerFibration a
  have : Quasicategory E := SSet.quasicategory_of_innerFibration g
  have he : IsCoCartesianEdge g (b.app _ e.edge) := by
    obtain ⟨I⟩ := hb.nonempty_invStruct
    exact isCoCartesianEdge_of_isInvertibleEdge hg (e.map b) ⟨I.ofEq rfl⟩
  obtain ⟨J⟩ := IsCoCartesianEdge.invStruct_of_invStruct_map e
    (IsCoCartesianEdge.of_isPullback sq.flip he) ha.nonempty_invStruct
  exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩

namespace arrowsFrom

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {F : C ⟶ D}

/-- The arrows out of values of a functor of quasicategories form a quasicategory. -/
theorem quasicategory_arrowsFrom : Quasicategory (arrowsFrom F) :=
  (isIsofibration_baseπ F).1

/-- An edge between arrows out of values is invertible when its objects and targets are. -/
theorem isInvertibleEdge_of_base_π {v v' : (arrowsFrom F) _⦋0⦌} (e : Edge v v')
    (hb : IsInvertibleEdge (e.map (base F))) (hp : IsInvertibleEdge (e.map (π F))) :
    IsInvertibleEdge e := by
  refine IsInvertibleEdge.of_isPullback (isIsofibration_arrowEnd_zero D).2.2.1
    (IsPullback.of_hasPullback F (arrowEnd D 0)) e hb ?_
  have key : ∀ {Z : SSet.{u}} [Quasicategory Z] {x y : Z _⦋0⦌} (a : Edge x y),
      Z.IsInvertibleEdge a.edge → IsInvertibleEdge a := fun {Z} _ x y a ⟨I⟩ => by
    let J : a.InvStruct := I.ofEq rfl
    exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩
  refine key _ (isInvertibleEdge_of_components _ fun k => ?_)
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
  rw [← arrowEnd_eq_evalAt]
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  · obtain ⟨I⟩ := (hb.map F).nonempty_invStruct
    exact ⟨I.ofEq (congrArg (fun φ : arrowsFrom F ⟶ D => φ.app (op ⦋1⦌) e.edge)
      (pullback.condition (f := F) (g := arrowEnd D 0)))⟩
  · obtain ⟨I⟩ := hp.nonempty_invStruct
    exact ⟨I.ofEq rfl⟩

/-- The arrows out of values of a functor between quasicategories with small fillers have small
fillers. -/
theorem hasSmallFillers (hC : HasSmallFillers.{w} C) (hD : HasSmallFillers.{w} D) :
    HasSmallFillers.{w} (arrowsFrom F) := by
  have := (isIsofibration_arrowEnd_zero D).2.2.1
  exact HasSmallFillers.of_isPullback (IsPullback.of_hasPullback F (arrowEnd D 0)) hC
    (hD.functors fun d => by obtain ⟨⟨m⟩⟩ := d; exact Countable.toSmall _) hD

omit [Quasicategory C] [Quasicategory D] in
/-- Over every target there is an arrow out of the value at an initial object, initial over the
targets, if the functor preserves the initial object. -/
theorem exists_isInitialOver_π {c : C _⦋0⦌} (hc : IsStronglyInitial c)
    (hFc : IsStronglyInitial (F.app _ c)) (x : D _⦋0⦌) :
    ∃ v : (arrowsFrom F) _⦋0⦌, (base F).app _ v = c ∧ (π F).app _ v = x ∧
      IsInitialOver (π F) v := by
  obtain ⟨e⟩ := hFc.nonempty_edge x
  let f : Δ[0] ⟶ arrowsFrom F := mk (SSet.const c) (constEdge (Δ[0] : SSet.{u}) e)
    ((ι₀_constEdge e).trans (SSet.const_comp _ _).symm)
  have hb : (base F).app _ (SSet.yonedaEquiv f) = c := by
    rw [← SSet.yonedaEquiv_comp, mk_base]
    exact SSet.yonedaEquiv_const c
  refine ⟨SSet.yonedaEquiv f, hb, ?_,
    isInitialOver_π_of_isStronglyInitial (hb ▸ hc) (hb ▸ hFc)⟩
  rw [← SSet.yonedaEquiv_comp, ← ι₁_homotopy, homotopy_mk, ι₁_constEdge]
  exact SSet.yonedaEquiv_const x

end arrowsFrom

/-- A functor of quasicategories that preserves colimits of the empty shape carries some initial
object to an initial one. -/
theorem exists_isStronglyInitial_map {C D : SSet.{u}} {F : C ⟶ D}
    (hC : HasColimitsOfShape ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) C)
    (hF : PreservesColimitsOfShape ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) F) :
    ∃ c : C _⦋0⦌, IsStronglyInitial c ∧ IsStronglyInitial (F.app _ c) := by
  have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun z => z.2.elim⟩
  obtain ⟨h, c, -, hh⟩ := hC (Subcomplex.isInitialBot.to C)
  exact ⟨c, (isColimitCocone_iff_isStronglyInitial_of_isEmpty h c).1 hh,
    (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1 (hF h c hh)⟩

end InfinityCat
