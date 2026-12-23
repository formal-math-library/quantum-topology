import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.FurtherTheory.SetCentres.IntervalTimesPoint
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# The algebra part at a point

The algebra part of a functor of two variables, a family of colours of left modules and a family of
unions of `0`-cubes, is read on the little intervals; at one `0`-cube it is an algebra over them.

## Main definitions and results

* `FurtherTheory.SetCentres.intervalsAtPoint`: the little intervals as algebra colours, at a point.
* `FurtherTheory.SetCentres.algebraPartAtPoint`: the algebra part at a point.
* `FurtherTheory.SetCentres.exists_algebraPart_at_point`: the algebra parts of a family of functors
  of two variables that depends on a space.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology ChainFactorization
  MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FurtherTheory.SetCentres

/-- Unions of intervals as families of algebra colours, in the first of two variables; the second
one is held at one `0`-cube. -/
abbrev intervalsAtPoint :
    (cubeFamilies.{u} 1 : SSet.{u}) ⟶ nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} 0 : SSet.{u}) :=
  lift intervalModules (SSet.const (cubesVertex fun _ : Fin 1 => 1))

/-- The smash product with the one point of the second variable changes nothing. -/
theorem intervalsAtPoint_comp_smashProj :
    intervalsAtPoint.{u} ≫ smashProj moduleEnvelope (cubeFamilies.proj 0) =
      cubeFamilies.proj 1 := by
  have h : smashProj (cubeFamilies.proj.{u} 1) (cubeFamilies.proj 0) =
      (intervalModules ▷ (cubeFamilies.{u} 0 : SSet.{u})) ≫
        smashProj moduleEnvelope (cubeFamilies.proj 0) := by
    rw [smashProj, smashProj, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      intervalModules_comp_moduleEnvelope, Category.id_comp]
  rw [← cubesProduct_comp_proj (Nat.add_comm 1 0), ← intervalModules_comp_moduleEnvelope] at h
  have h' := congrArg (lift (𝟙 _) (SSet.const (cubesVertex fun _ : Fin 1 => 1)) ≫ ·) h
  have e := congrArg (· ≫ moduleEnvelope) (cubesProduct_point_comp intervalModules.{u})
  simp only [Category.assoc] at e
  rw [← intervalModules_comp_moduleEnvelope, ← e]
  simpa using h'.symm

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- **The algebra part at a point** of a functor of two variables: an algebra over the little
intervals. -/
def algebraPartAtPoint :
    (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} 0) q : SSet.{u}) ⟶
      FunTensor (cubeFamilies.proj.{u} 1) q :=
  SectionKan.restrict (q := q) intervalsAtPoint intervalsAtPoint_comp_smashProj fun s hs hsv => by
    refine ⟨?_, fun e he => ?_⟩
    · have h : (homVertexEquiv _ V).symm s ≫ q =
          smashProj moduleEnvelope (cubeFamilies.proj.{u} 0) :=
        (congrArg (homVertexEquiv (nerve ModuleFamily.{u} ⊗ _) NFin.{u}).symm
          ((vertex_mem_fibre_iff _ _ _).1 hsv)).trans (Equiv.symm_apply_apply _ _)
      rw [homVertexEquiv_symm_pre_app, Category.assoc, h, intervalsAtPoint_comp_smashProj]
    · rw [homVertexEquiv_symm_pre_app, NatTrans.comp_app_apply]
      refine hs _ _ (isCoCartesianEdge_intervalModules e he) ?_
      refine (congrArg (IsCoCartesianEdge (cubeFamilies.proj.{u} 0))
        (const_app_one (cubesVertex fun _ : Fin 1 => 1) e)).mpr ?_
      have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
      exact isCoCartesianEdge_σ (isCoCartesianFibration_cubeFamilies 0).1 _

/-- The algebra part at a point is restriction along the intervals. -/
theorem algebraPartAtPoint_ι :
    algebraPartAtPoint q ≫ (FunTensor (cubeFamilies.proj.{u} 1) q).ι =
      (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} 0) q).ι ≫
        (MonoidalClosed.pre intervalsAtPoint).app V :=
  SectionKan.restrict_ι (q := q) intervalsAtPoint _ _

/-- **The algebra parts at a point of a family** of functors of two variables that depends on a
space form a family of algebras over the little intervals that depends on it. -/
theorem exists_algebraPart_at_point {V C : SSet.{u}} (q : V ⟶ NFin.{u}) [InnerFibration q]
    [KanComplex C]
    {S : C ⟶ (ihom (nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} 0 : SSet.{u}))).obj V}
    (hS : Subcomplex.range S ≤ FunBitensor moduleEnvelope (cubeFamilies.proj.{u} 0) q) :
    ∃ HC : C ⟶ (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} 1) q : SSet.{u}) : SSet.{u}),
      HC ≫ (InfinityCat.core _).ι ≫ (FunTensor (cubeFamilies.proj.{u} 1) q).ι =
        S ≫ (MonoidalClosed.pre (lift FurtherTheory.intervalModules
          (SSet.const (cubesVertex fun _ : Fin 1 => 1)))).app V := by
  let T := Subcomplex.lift S hS ≫ algebraPartAtPoint q
  refine ⟨Subcomplex.lift T (range_le_core_of_kanComplex T), ?_⟩
  rw [Subcomplex.lift_ι_assoc, Category.assoc, algebraPartAtPoint_ι, Subcomplex.lift_ι_assoc]

end FurtherTheory.SetCentres

end
