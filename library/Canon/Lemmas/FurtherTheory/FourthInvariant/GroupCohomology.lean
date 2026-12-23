/-
The cohomology of a group as the singular cohomology of its classifying space.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SingularCohomology
import Canon.TensorCat.Picard.KInvariantPullback

/-!
# Group cohomology and the classifying space

The cohomology of a group `G` is the cohomology of its classifying space `BG`.  The isomorphism
sends the class of a cocycle of `BG` to that of the inhomogeneous cocycle of its values at the
simplices `[g₁ | … | gₙ]`, with vertices `1, g₁, g₁ g₂, …`, and it is the only map that does so.

## Main results

* `FurtherTheory.FourthInvariant.eq_discreteCohomologyEquiv_iff`: the isomorphism.
* `FurtherTheory.FourthInvariant.exists_singularCohomology_trans_discreteCohomologyEquiv`: on
  singular cocycles of the space `|BG|`.
-/

open CategoryTheory Opposite Simplicial groupCohomology

noncomputable section

universe w t

namespace FurtherTheory.FourthInvariant

variable {A : Type w} [AddCommGroup A] {G : Type (max w t)} [Group G] {n : ℕ}

/-- The class of a cocycle of `BG` goes to that of the inhomogeneous cocycle of its values. -/
theorem discreteCohomologyEquiv_mk (c : (coboundary (Discrete G) A n).ker)
    (z : cocycles (trivialModule.{w, t} A G) n)
    (h : ∀ g : Fin n → G,
      iCocycles _ n z g = ULift.up (c.1 (discreteSimplex (Fin.partialProd g)))) :
    discreteCohomologyEquiv.{w, t} A G n (classifyingCohomology.mk c) = π _ n z :=
  congrArg (π (trivialModule.{w, t} A G) n)
    ((ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance
      ((iCocycles_mk _ _).trans (funext h).symm))

/-- **The isomorphism of the cohomology of `BG` with that of `G`** is the only map that sends the
class of each cocycle of `BG` to that of the inhomogeneous cocycle whose value at `(g₁, …, gₙ)` is
its value at the simplex with vertices `1, g₁, g₁ g₂, …`. -/
theorem eq_discreteCohomologyEquiv_iff
    (e : classifyingCohomology (Discrete G) A n → groupCohomology (trivialModule.{w, t} A G) n) :
    e = discreteCohomologyEquiv.{w, t} A G n ↔
      ∀ (c : (coboundary (Discrete G) A n).ker) (z : cocycles (trivialModule.{w, t} A G) n),
        (∀ g : Fin n → G,
          iCocycles _ n z g = ULift.up (c.1 (discreteSimplex (Fin.partialProd g)))) →
        e (classifyingCohomology.mk c) = π _ n z := by
  refine ⟨fun h c z hz => h ▸ discreteCohomologyEquiv_mk c z hz, fun h => funext fun x => ?_⟩
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  have hc : inhomogeneousCochains.d (trivialModule.{w, t} A G) n (barCochain.{w, t} c.1) = 0 := by
    rw [d_barCochain, AddMonoidHom.mem_ker.1 c.2]
    rfl
  have hz := congrFun (iCocycles_mk _ hc)
  exact (h c _ hz).trans (discreteCohomologyEquiv_mk c _ hz).symm

variable (A G n) in
/-- **Group cohomology is the singular cohomology of the classifying space.**  Some isomorphism of
the singular cohomology of the space `|BG|` with the cohomology of `BG`, followed by that with the
cohomology of `G`, sends the class of each singular cocycle to that of the inhomogeneous cocycle
whose value at `(g₁, …, gₙ)` is its value at the simplex with vertices `1, g₁, g₁ g₂, …`. -/
theorem exists_singularCohomology_trans_discreteCohomologyEquiv :
    ∃ e : (SSet.toTop.obj (classifyingSSet (Discrete G))).singularCohomology A n ≃+
        classifyingCohomology (Discrete G) A n,
      ∀ (c : (SSet.toTop.obj (classifyingSSet (Discrete G))).singularCocycles A n)
        (z : cocycles (trivialModule.{w, t} A G) n),
        (∀ g : Fin n → G, iCocycles _ n z g =
          ULift.up (c.1 ((sSetTopAdj.unit.app (classifyingSSet (Discrete G))).app (op ⦋n⦌)
            (discreteSimplex (Fin.partialProd g))))) →
        e.trans (discreteCohomologyEquiv.{w, t} A G n) (QuotientAddGroup.mk c) = π _ n z := by
  obtain ⟨e, he⟩ := exists_singularCohomology_addEquiv (K := Discrete G) (A := A) n
  refine ⟨e, fun c z hz => ?_⟩
  let η := sSetTopAdj.unit.app (classifyingSSet (Discrete G))
  let d : (coboundary (Discrete G) A n).ker := ⟨fun x => c.1 (η.app _ x), funext fun x =>
    (SSet.sum_comp_app η c.1 x).trans (congrFun c.2 _)⟩
  exact (congrArg _ (he c d fun _ => rfl)).trans (discreteCohomologyEquiv_mk d z hz)

end FurtherTheory.FourthInvariant

end
