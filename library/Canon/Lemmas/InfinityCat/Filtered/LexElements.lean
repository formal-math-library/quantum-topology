import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.Lemmas.InfinityCat.Filtered.CommaCocone
import Canon.Lemmas.InfinityCat.Filtered.CommaOp
import Canon.Lemmas.InfinityCat.Filtered.CommaQuasicategory
import Canon.Lemmas.Quasicategory.LeftExactCone
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# The elements of a left exact presheaf are filtered

Let `C` be a quasicategory with finite colimits and `X` a presheaf of spaces on it that preserves
finite limits. A finite diagram in the elements of `X` has a cone: a colimit in `C` of its image
is carried by `X` to a limit, which gives the point over the colimit. So the opposite of the
quasicategory of elements, which lies over `C`, is filtered, and in particular nonempty
(Lurie, Higher Topos Theory, 5.3.5.4).

## Main results

* `SSet.isCardinalFiltered_comma_const`: the comma object of a right exact map over a vertex.
* `SSet.isCardinalFiltered_comma_const_op`: the dual form, for a left exact map.
* `SSet.presheaves.isCardinalFiltered_elements_op`: the elements of a left exact presheaf.
* `SSet.nonempty_vertex_of_isCardinalFiltered`: filtered quasicategories are nonempty.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

/-- A simplicial set with finitely many nondegenerate simplices, in the counting used by
`SSet.IsCardinalFiltered`, is finite. -/
theorem finite_of_lift_mk_lt {A : SSet.{u}}
    (h : Cardinal.lift.{w} (Cardinal.mk (Σ n : ℕ, A.nonDegenerate n)) <
      Cardinal.lift.{u} Cardinal.aleph0.{w}) : A.Finite := by
  rw [Cardinal.lift_aleph0, Cardinal.lift_lt_aleph0, Cardinal.lt_aleph0_iff_finite] at h
  exact ⟨Finite.of_surjective (fun t : Σ n : ℕ, A.nonDegenerate n => SSet.N.mk t.2.1 t.2.2)
    fun n => ⟨⟨n.dim, n.simplex, n.nonDegenerate⟩, rfl⟩⟩

/-- If `D` has finite colimits and `G : D ⟶ Y` preserves them, the comma object of `G` over a
vertex of `Y` is filtered. -/
theorem isCardinalFiltered_comma_const {D Y : SSet.{u}} [Quasicategory D] [Quasicategory Y]
    (hD : HasFiniteColimits D) {G : D ⟶ Y} (hG : IsRightExact G) (x : Y _⦋0⦌) :
    IsCardinalFiltered.{w} Cardinal.aleph0 (comma G (const (X := (Δ[0] : SSet.{u})) x)) := by
  refine ⟨quasicategory_comma_const G x, fun A p hA => ?_⟩
  have := finite_of_lift_mk_lt hA
  obtain ⟨c, hc⟩ := hD A (p ≫ comma.toProd _ _ ≫ fst _ _)
  exact nonempty_coconeSpace_comma G x p (hG A _ c hc)

/-- Filteredness passes along an isomorphism. -/
theorem IsCardinalFiltered.of_iso {κ : Cardinal.{w}} {K L : SSet.{u}} (e : K ≅ L)
    (h : IsCardinalFiltered κ K) : IsCardinalFiltered κ L := by
  have : Quasicategory K := h.1
  refine ⟨?_, fun A p hA => ?_⟩
  · have : InnerFibration e.inv :=
      ⟨MorphismProperty.of_isIso innerFibrations.{u} e.inv⟩
    exact quasicategory_of_innerFibration e.inv
  · obtain ⟨c⟩ := h.2 A (p ≫ e.inv) hA
    have c' := (coconeSpaceMap e.hom (p ≫ e.inv)).app _ c
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at c'
    exact ⟨c'⟩

/-- If `Bᵒᵖ` has finite colimits and `F : B ⟶ Y` is left exact, the opposite of the comma object
under a vertex of `Y` is filtered. -/
theorem isCardinalFiltered_comma_const_op {B Y : SSet.{u}} [Quasicategory B] [Quasicategory Y]
    (hB : HasFiniteColimits B.op) {F : B ⟶ Y} (hF : IsLeftExact F) (x : Y _⦋0⦌) :
    IsCardinalFiltered.{w} Cardinal.aleph0 (comma (const (X := (Δ[0] : SSet.{u})) x) F).op := by
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := JoyalHorn.quasicategory_op
  obtain ⟨e⟩ := nonempty_comma_const_op_iso x F
  exact (isCardinalFiltered_comma_const hB hF (opObjEquiv.symm x)).of_iso e.symm

/-- If `C` has finite colimits and the presheaf `X` preserves finite limits, the opposite of the
quasicategory of elements of `X` is filtered. -/
theorem presheaves.isCardinalFiltered_elements_op {C : SSet.{u + 1}} [Quasicategory C]
    (hC : HasFiniteColimits C) {X : (presheaves.{u} C) _⦋0⦌} (hX : IsLeftExact (homOfVertex X)) :
    IsCardinalFiltered.{w} Cardinal.aleph0 (presheaves.elements X).op := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{u} := kanComplexNerve_isQuasicategory
  exact isCardinalFiltered_comma_const_op (by rwa [LeftExactCone.op_op]) hX _

/-- A filtered quasicategory has a vertex. -/
theorem nonempty_vertex_of_isCardinalFiltered {κ : Cardinal.{w}} (hκ : κ ≠ 0) {K : SSet.{u}}
    (h : IsCardinalFiltered κ K) : Nonempty (K _⦋0⦌) := by
  have hempty : IsEmpty (Σ n : ℕ, ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).nonDegenerate n) :=
    ⟨fun t => t.2.1.2⟩
  obtain ⟨c⟩ := h.2 _ (Subcomplex.isInitialBot.to K) (by
    rw [@Cardinal.mk_eq_zero _ hempty, Cardinal.lift_zero]
    exact bot_lt_iff_ne_bot.2 (by simpa using hκ))
  exact ⟨coconeApex c⟩

end SSet
