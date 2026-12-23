import Canon.LanglandsStatement.HalfTwist
import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.EmptyQCohTensor
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# The line on the prestack in groupoids without points

Its gerbe of square roots has no points, so there is one tuple of sheaves of each length and every
sheaf is half-twisted.

## Main definitions

* `LanglandsStatement.emptyPrestack k`, `LanglandsStatement.emptyLine k`,
  `LanglandsStatement.emptyGerbe k`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

variable (k) in
/-- The prestack in groupoids without points. -/
def emptyPrestack : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor
    (inducedFunctor (PEmpty.elim : PEmpty.{u + 2} → CommAlgCat.{u} k))
  exists_lift a := a.elim
  isStronglyCocartesian {a} := a.elim

variable (k) in
/-- The trivial line on the prestack without points. -/
abbrev emptyLine : StackLine (emptyPrestack k) := StackLine.trivial _

variable (k) in
/-- The de Rham prestack of the gerbe of square roots of that line. -/
abbrev emptyGerbe : Prestack k :=
  (squareRootGerbe (emptyLine k)).deRham

omit [Algebra ℚ k] in
/-- The gerbe of roots of the line on no points has no points. -/
theorem isEmpty_points (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((squareRootGerbe (emptyLine k)).deRham.points.obj d) :=
  ⟨fun x => PEmpty.elim (x.1.1.obj 0).point⟩

/-- Without points every D-module is half-twisted. -/
theorem mem_halfTwisted_empty (F : (Prestack.QCoh (emptyGerbe k) : SSet.{u + 1}) _⦋0⦌) :
    F ∈ (halfTwisted (emptyLine k)).obj (op ⦋0⦌) :=
  (vertex_mem_fullSubcomplex_iff _).2 fun e _ => (isEmpty_points _).elim e.1.1

/-- Without points a fibre of the sheaves has one simplex in each degree at most. -/
theorem subsingleton_fibre_empty (t : NFin.{u + 1} _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) :
    Subsingleton ((fibre (Prestack.qcohProj (emptyGerbe k)) t : SSet.{u + 1}).obj Δ) := by
  have : IsIso (Prestack.qcohProj (emptyGerbe k)) :=
    Prestack.isIso_qcohProj_of_isEmpty isEmpty_points
  refine ⟨fun a b => Subtype.ext (((isIso_iff_bijective _).1
    (inferInstance : IsIso ((Prestack.qcohProj (emptyGerbe k)).app Δ))).1 ?_)⟩
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 a.2
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 b.2
  exact hφ.symm.trans ((congrArg (fun r : Δ.unop ⟶ ⦋0⦌ => NFin.map r.op t)
    (Subsingleton.elim φ ψ)).trans hψ)

/-- Without points there is one map to the half-twisted D-modules. -/
theorem hom_halfTwisted_ext {A : SSet.{u + 1}}
    (f g : A ⟶ (halfTwisted (emptyLine k) : SSet.{u + 1})) : f = g := by
  ext Δ a
  exact Subtype.ext ((subsingleton_fibre_empty _ Δ).elim (f.app Δ a).1 (g.app Δ a).1)

/-- Without points every functor is the tensor product of every functor with every sheaf. -/
theorem isTensorWith_empty {A : SSet.{u + 1}}
    (x : (Prestack.QCoh (emptyGerbe k) : SSet.{u + 1}) _⦋0⦌) 
    (Q T : A ⟶ Prestack.QCoh (emptyGerbe k)) :
    IsTensorWith x Q T := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (Prestack.qcohProj (emptyGerbe k)) :=
    (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) (emptyGerbe k)
      ).isCoCartesianFibration
  have : IsIso (Prestack.qcohProj (emptyGerbe k)) :=
    Prestack.isIso_qcohProj_of_isEmpty isEmpty_points
  obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor (NFin.fold.{u + 1} 2)
  obtain ⟨G₀, h₀⟩ := hq.exists_isAssociatedFunctor (NFin.rho.{u + 1} 2 0)
  obtain ⟨G₁, h₁⟩ := hq.exists_isAssociatedFunctor (NFin.rho.{u + 1} 2 1)
  let w : (fibre (Prestack.qcohProj (emptyGerbe k)) (NFin.pt.{u + 1} 2) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(inv (Prestack.qcohProj (emptyGerbe k))).app _ (NFin.pt 2), (vertex_mem_fibre_iff _ _ _).2
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (IsIso.inv_hom_id (Prestack.qcohProj (emptyGerbe k))) (op ⦋0⦌)) (NFin.pt 2))⟩
  have := hq.1
  have : Quasicategory (Prestack.QCoh (emptyGerbe k) : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj (emptyGerbe k)) (NFin.pt 1)
  have he : ∀ {B : SSet.{u + 1}} (a b : B ⟶ (Prestack.QCoh (emptyGerbe k) : SSet.{u + 1})),
      AreNaturallyEquivalent a b := fun a b => by
    obtain rfl : a = b := by
      ext Δ x
      exact (subsingleton_fibre_empty _ Δ).elim (a.app Δ x) (b.app Δ x)
    exact areNaturallyEquivalent_refl _
  exact ⟨SSet.const w, F, G₀, G₁, hF, h₀, h₁, he _ _, he _ _, he _ _⟩

end LanglandsStatement

end
