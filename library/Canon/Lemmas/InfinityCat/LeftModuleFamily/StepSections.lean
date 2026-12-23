import Canon.InfinityCat.LeftModuleFamily
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.Operators.PointwiseFibre

/-!
# Families over sets with added steps

For a coCartesian fibration `s` over marked sets the families `[k] ↦ G k` of `s` over sets with
added steps, together with an object of `q` over the set, form a fibration over marked sets: an
edge is coCartesian as soon as the values of the family and the object of `q` give coCartesian
edges, and such edges lift.

## Main results

* `InfinityCat.stepSections.isCoCartesianEdge_set`, `InfinityCat.stepSections.exists_lift`
* `InfinityCat.stepSections.innerFibration_toProduct`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}

/-- The set of a family with added steps is a coCartesian fibration. -/
theorem stepFamilies.isCoCartesianFibration_set (hs : IsCoCartesianFibration s) :
    IsCoCartesianFibration (stepFamilies.set s) :=
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  (hs.ihom_map (NDelta.{u} 1)).of_isPullback (IsPullback.of_hasPullback _ _)

namespace stepSections

/-- An edge of families with an object of `q` is coCartesian over marked sets if the values of
its family and its object are coCartesian edges. -/
theorem isCoCartesianEdge_set [InnerFibration s] (e : (stepSections q s) _⦋1⦌)
    (hG : ∀ k : (NDelta.{u} 1) _⦋0⦌, IsCoCartesianEdge s
      (((ihom.ev (NDelta.{u} 1)).app M).app _
        ((NDelta.{u} 1).σ 0 k, (sections q s).app _ e)))
    (hc : IsCoCartesianEdge q ((coefficient q s).app _ e)) :
    IsCoCartesianEdge (set q s) e :=
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  (hc.of_isPullback (IsPullback.of_hasPullback _ _).flip).comp_of_app
    ((isCoCartesianEdge_ihom_map inferInstance _ hG).of_isPullback (IsPullback.of_hasPullback _ _))

/-- An edge of marked sets and an edge of `q` over it lift to families, with a given start and
with coCartesian values. -/
theorem exists_lift (hs : IsCoCartesianFibration s) (x : (stepSections q s) _⦋0⦌)
    (f : (NMarked.{u} Unit) _⦋1⦌) (hf : (NMarked.{u} Unit).δ 1 f = (set q s).app _ x)
    (c : V _⦋1⦌) (hc : V.δ 1 c = (coefficient q s).app _ x)
    (hcq : q.app _ c = NMarked.collapse.app _ f) :
    ∃ e : (stepSections q s) _⦋1⦌, (stepSections q s).δ 1 e = x ∧ (set q s).app _ e = f ∧
      (coefficient q s).app _ e = c ∧ ∀ k : (NDelta.{u} 1) _⦋0⦌, IsCoCartesianEdge s
        (((ihom.ev (NDelta.{u} 1)).app M).app _
          ((NDelta.{u} 1).σ 0 k, (sections q s).app _ e)) := by
  have sq₁ := IsPullback.of_hasPullback ((ihom (NDelta.{u} 1)).map s) (NMarked.addSteps ())
  have sq₂ := IsPullback.of_hasPullback (stepFamilies.set s ≫ NMarked.collapse) q
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := hs.exists_ihom_lift (NDelta.{u} 1) ((sections q s).app _ x)
    ((NMarked.addSteps ()).app _ f) (by
      rw [← δ_naturality_apply, hf]
      exact (congrArg (fun φ => φ.app _ ((pullback.fst _ q).app _ x)) sq₁.w).symm)
  obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback sq₁ G f hG₂
  obtain ⟨e, he₁, he₂⟩ := exists_app_of_isPullback sq₂ a c
    (by rw [hcq]; exact congrArg (fun y => NMarked.collapse.app _ y) ha₂)
  refine ⟨e, app_ext_of_isPullback sq₂ (app_ext_of_isPullback sq₁ ?_ ?_) ?_, ?_, he₂, ?_⟩
  · rw [δ_naturality_apply, he₁, δ_naturality_apply, ha₁, hG₁]
    rfl
  · rw [δ_naturality_apply, he₁, δ_naturality_apply, ha₂, hf]
    rfl
  · rw [δ_naturality_apply, he₂, hc]
    rfl
  · exact (congrArg (fun y => (stepFamilies.set s).app _ y) he₁).trans ha₂
  · intro k
    rw [show (sections q s).app _ e = G from
      (congrArg (fun y => (pullback.fst ((ihom (NDelta.{u} 1)).map s) _).app _ y) he₁).trans ha₁]
    exact hG₃ k

/-- The object of `q` and the set of a family, as a point of the fibre product of the bases. -/
noncomputable abbrev toProduct (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) :
    stepSections q s ⟶ pullback q (NMarked.collapse : NMarked.{u} Unit ⟶ _) :=
  pullback.lift (coefficient q s) (set q s)
    (by simp only [coefficient, set, Category.assoc, pullback.condition])

/-- The families with an object of `q` are inner fibred over the fibre product of the bases. -/
theorem innerFibration_toProduct (hs : IsCoCartesianFibration s) :
    InnerFibration (toProduct q s) :=
  have sq : IsPullback (toProduct q s) (pullback.fst (stepFamilies.set s ≫ NMarked.collapse) q)
      (pullback.snd q NMarked.collapse) (stepFamilies.set s) :=
    IsPullback.of_right (by
        erw [pullback.lift_fst]
        exact (IsPullback.of_hasPullback _ _).flip)
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  ⟨MorphismProperty.of_isPullback sq.flip (stepFamilies.isCoCartesianFibration_set hs).1.mem⟩

end stepSections

end InfinityCat
