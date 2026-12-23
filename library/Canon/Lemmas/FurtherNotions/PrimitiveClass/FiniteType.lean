import Canon.Lemmas.SatakeTheory.ClosedCohomology.Grassmannian
import Canon.Lemmas.SatakeTheory.GrassmannianBetti.Limit

/-!
# The cohomology of the affine Grassmannian of a semisimple group has finite type

In degree `a` the affine Grassmannian has one class for each translation `t^l` whose Iwahori orbit
has dimension `a / 2`.  This dimension bounds the value of `l` at every positive root, so there are
finitely many such translations when the positive roots separate the cocharacters.

## Main statements

* `FurtherNotions.PrimitiveClass.finite_grassmannianCohomology`
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation HopfAlgebra SatakeTheory

namespace FurtherNotions.PrimitiveClass

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- Only finitely many translations have an Iwahori orbit of a given dimension when the positive
roots separate the cocharacters. -/
theorem finite_setOf_iwahoriDim [Algebra.FiniteType k H] (P : BorelTorus k H X)
    (hss : ∀ l : X →+ ℤ, (∀ α ∈ P.positiveRoots, l α = 0) → l = 0) (a : ℤ) :
    {l : X →+ ℤ | a = 2 * iwahoriDim P l}.Finite := by
  have hP := P.finite_positiveRoots
  have := hP.to_subtype
  refine Set.Finite.of_injOn (f := fun (l : X →+ ℤ) (α : P.positiveRoots) => l α)
    (t := Set.univ.pi fun _ => Set.Icc (-|a| - 1) |a|) (fun l hl α _ => ?_)
    (fun l _ m _ h => sub_eq_zero.1 (hss _ fun α hα => ?_))
    (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have hpos : ∀ β : X, 0 ≤ if l β < 0 then -l β - 1 else l β := fun β => by split_ifs <;> omega
    have hle : (if l α < 0 then -l α - 1 else l α) ≤ iwahoriDim P l := by
      rw [iwahoriDim, finsum_mem_eq_finite_toFinset_sum _ hP]
      exact Finset.single_le_sum (f := fun β => if l β < 0 then -l β - 1 else l β)
        (fun β _ => hpos β) (hP.mem_toFinset.2 α.2)
    have ha : a = 2 * iwahoriDim P l := hl
    have := le_abs_self a
    have := hpos α
    refine Set.mem_Icc.2 (show -|a| - 1 ≤ l α ∧ l α ≤ |a| from ?_)
    split_ifs at * <;> omega
  · rw [AddMonoidHom.sub_apply, sub_eq_zero]
    exact congrFun h ⟨α, hα⟩

variable [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

/-- **Finite type.** When only the zero cocharacter is orthogonal to the positive roots, as for a
semisimple group, the affine Grassmannian has finitely many classes in each degree. -/
theorem finite_grassmannianCohomology (hG : IsReductive k H) (P : BorelTorus k H X)
    (hγ : ∀ n, IsFundamentalClass (γ n))
    (hss : ∀ l : X →+ ℤ, (∀ α ∈ P.positiveRoots, l α = 0) → l = 0) (a : ℕ) :
    Module.Finite k (SatakeTheory.grassmannianCohomology ρ γ a) := by
  have := hG.1
  choose N hN using fun l => ρ.exists_isBounded (P.loopPoint l)
  obtain ⟨n, hn⟩ := ((finite_setOf_iwahoriDim P hss a).image N).bddAbove
  have hb := bijective_levelEval (a := a) hG P hγ n fun l hl => (hN l).mono (hn ⟨l, hl, rfl⟩)
  have := (finrank_closedCohomology_grassmannianPart hG P ρ n a).1
  have := Module.Finite.equiv (LinearEquiv.ofBijective _ hb).symm
  have h : SatakeTheory.grassmannianCohomology ρ γ a =
      (Paired.grassmannianCohomology ρ γ a).comap (pairedLevels ρ a).toLinearMap :=
    Submodule.ext fun _ => mem_grassmannianCohomology_iff hG P hγ
  rw [h]
  exact Module.Finite.equiv ((pairedLevels ρ a).ofSubmodule' _).symm

end FurtherNotions.PrimitiveClass
