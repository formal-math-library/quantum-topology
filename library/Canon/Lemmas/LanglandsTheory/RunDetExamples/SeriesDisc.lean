import Canon.Lemmas.LanglandsTheory.PuncturedDiscLaurent

/-!
# The ideal of the graph of one point in the power series

For a disc with one point and no puncture over a field `R` of values the functions are `R⟦X⟧`, the
ideal of the graph is that of `X`, and restriction to the punctured disc is the inclusion in the
Laurent series, whatever the names of the finite sets of points.

## Main results

* `LanglandsTheory.RunDetExamples.exists_series_graph`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped PowerSeries LaurentSeries

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.RunDetExamples

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {R : Type u} [Field R] [Algebra k R]
  (P : Finset (testScheme (CommAlgCat.of k R) ⟶ X)) [Subsingleton {q // q ∈ P}]

/-- **The disc of one point is the power series, its graph is cut out by the variable, and the
punctured disc is the Laurent series.** -/
theorem exists_series_graph (hP : P.Nonempty)
    {Q : Finset (testScheme (CommAlgCat.of k R) ⟶ X)} (hQP : Q ⊆ P) (hQ : Q = ∅) :
    ∃ (φ : (PuncturedDiscData.functionsFunctor.obj
        (⟨CommAlgCat.of k R, P, Q, hQP⟩ : PuncturedDiscData X) : Type u) ≃+* R⟦X⟧)
      (ψ : (PuncturedDiscData.functionsFunctor.obj
        (⟨CommAlgCat.of k R, P, P, Finset.Subset.refl _⟩ : PuncturedDiscData X) : Type u) ≃+* R⸨X⸩),
      (∀ r, φ (PuncturedDiscData.baseHom (⟨CommAlgCat.of k R, P, Q, hQP⟩ : PuncturedDiscData X) r) =
        PowerSeries.C r) ∧
      (RingHom.ker (discRestrict (PuncturedDiscData.tuple
          (⟨CommAlgCat.of k R, P, Q, hQP⟩ : PuncturedDiscData X)) 0)).map
        (toPuncturedAt (PuncturedDiscData.tuple
            (⟨CommAlgCat.of k R, P, Q, hQP⟩ : PuncturedDiscData X))
          (PuncturedDiscData.puncturedLabels
            (⟨CommAlgCat.of k R, P, Q, hQP⟩ : PuncturedDiscData X))).hom =
          Ideal.span {φ.symm PowerSeries.X} ∧
      ∀ f : (⟨CommAlgCat.of k R, P, Q, hQP⟩ : PuncturedDiscData X) ⟶
          ⟨CommAlgCat.of k R, P, P, Finset.Subset.refl _⟩,
        f.map = 𝟙 _ → ∀ s, ψ ((PuncturedDiscData.functionsFunctor.map f).hom s) =
          HahnSeries.ofPowerSeries ℤ R (φ s) := by
  classical
  subst hQ
  let D : PuncturedDiscData X := ⟨CommAlgCat.of k R, P, ∅, hQP⟩
  let D' : PuncturedDiscData X := ⟨CommAlgCat.of k R, P, P, Finset.Subset.refl _⟩
  let x : {q // q ∈ P} → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X) := fun q => q.1
  obtain ⟨p, hp⟩ := hP
  let i : {q // q ∈ P} := ⟨p, hp⟩
  obtain ⟨ϖ, e, hϖ, he⟩ := exists_algEquiv_powerSeries_discRing x i
  obtain ⟨ψ, hψ⟩ := exists_ringEquiv_laurentSeries x i
    (P := PuncturedDiscData.puncturedLabels D') hp e hϖ he
  have hbij := LanglandsSpectral.bijective_toPuncturedAt (D := D) rfl
  let θ : (discRing x : Type u) ≃+* (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
    RingEquiv.ofBijective (toPuncturedAt D.tuple D.puncturedLabels).hom hbij
  refine ⟨θ.symm.trans e.toRingEquiv, ψ, fun r => ?_, ?_, fun f hf s => ?_⟩
  · rw [LanglandsSpectral.baseHom_eq (D := D) (i := ClassicalLanglands.discInclusion x)
      (ClassicalLanglands.isDiscInclusion_discInclusion x)]
    exact (congrArg e (θ.symm_apply_apply _)).trans (e.commutes r)
  · change (discKer x 0).map θ.toRingHom = _
    rw [← pointDiscIdeal_eq_discKer_of_subsingleton x i, hϖ, Ideal.map_span, Set.image_singleton]
    refine congrArg (fun z => Ideal.span {z}) ?_
    exact congrArg θ ((e.symm_apply_apply ϖ).symm.trans (congrArg e.symm he))
  · obtain ⟨s, rfl⟩ := θ.surjective s
    have h₁ : toPuncturedAt D.tuple D.puncturedLabels ≫ PuncturedDiscData.functionsMap f =
        (PuncturedDiscData.isSubtuple f).discMap ≫
          toPuncturedAt D'.tuple D'.puncturedLabels :=
      ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap
        (PuncturedDiscData.puncturedAt_le f)
    have h₂ : (PuncturedDiscData.isSubtuple f).discMap.hom s = s := by
      rw [(PuncturedDiscData.isSubtuple f).discMap_id
        (by rw [hf]; exact PuncturedDiscData.testHom_id _)]
      rfl
    refine Eq.trans (congrArg ψ ((congrArg (fun φ => φ.hom s) h₁).trans
      (congrArg (toPuncturedAt _ _).hom h₂))) ((hψ s).trans ?_)
    exact congrArg (HahnSeries.ofPowerSeries ℤ R) (congrArg e (θ.symm_apply_apply s).symm)

end LanglandsTheory.RunDetExamples
