/-
Bordered operators on marked half planes as continuous linear maps.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Bordered
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Evaluation

/-!
# Bordered operators as linear maps

The added right-hand sides of a bordered operator and its added equations are continuous linear
maps, and the bordered operator is invertible if and only if the linear map that they make with it
is bijective.

## Main results

* `ScaledHalfPlane.sections_ext`: linear functions on sections are determined by test maps.
* `ScaledHalfPlane.BorderedOperator.exists_border`: the linear maps and the criterion.
-/

open MeasureTheory Set
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {C : ℝ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- Two continuous linear functions on the sections are equal if they are so on test maps. -/
theorem sections_ext {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : sections X w F →L[ℝ] Y} (h : ∀ v, IsTest X F v → ∀ ξ : sections X w F,
      ξ =ᵐ[area X w] jet X v → f ξ = g ξ) : f = g := by
  have hs : IsClosed (sections X w F : Set (Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4
    (area X w))) := Submodule.isClosed_topologicalClosure _
  have h1 : IsClosed {ξ | ∃ hξ : ξ ∈ sections X w F, f ⟨ξ, hξ⟩ = g ⟨ξ, hξ⟩} := by
    have h2 := hs.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq f.continuous g.continuous)
    convert h2 using 1
    ext ξ
    simp
  ext ξ
  obtain ⟨hξ, h2⟩ := forall_mem_sections (F := F) h1 (fun ξ v hv hξ =>
    have hξ' : ξ ∈ sections X w F :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, hv, hξ⟩)
    ⟨hξ', h v hv ⟨ξ, hξ'⟩ hξ⟩) ξ.1 ξ.2
  exact h2

namespace BorderedOperator

variable {U Q : Type*} [Fintype U] [Fintype Q]

/-- **The border.**  The added right-hand sides and equations are continuous linear maps, and the
operator is invertible if it is bijective together with them. -/
theorem exists_border (P : BorderedOperator d U Q) (hX : IsMarking P.marks)
    (hw : IsWeight P.marks C P.weight)
    (hv : ∀ j, MemLp (fun z => scale P.marks z • P.vector j z) 4 (area P.marks P.weight))
    (hf : ∀ i, ∀ z ∈ (P.form i).support, z ∈ upperHalf \ P.marks) :
    ∃ (Ψ : (U → ℝ) →L[ℝ] Lp (Fin d → ℂ) 4 (area P.marks P.weight))
      (E : sections P.marks P.weight P.boundary →L[ℝ] (Q → ℝ)),
      (∀ y, Ψ y =ᵐ[area P.marks P.weight] fun z => scale P.marks z • ∑ j, y j • P.vector j z) ∧
      (∀ (ξ : sections P.marks P.weight P.boundary) (v : ℂ → Fin d → ℂ),
        ContinuousOn v (upperHalf \ P.marks) → (fun z => (ξ.1 z).1) =ᵐ[area P.marks P.weight] v →
          ∀ i, E ξ i = (P.form i).sum fun z ℓ => ℓ (v z)) ∧
      ((∃ M, P.IsInvertible M) ↔
        Function.Bijective fun x : sections P.marks P.weight P.boundary × (U → ℝ) =>
          (operator P.marks P.weight P.boundary P.term x.1 + Ψ x.2, E x.1)) := by
  have hev (z : ℂ) : ∃ E : sections P.marks P.weight P.boundary →L[ℝ] Fin d → ℂ,
      z ∈ upperHalf \ P.marks → ∀ (ξ : sections P.marks P.weight P.boundary) (v : ℂ → Fin d → ℂ),
        ContinuousOn v (upperHalf \ P.marks) →
          (fun z => (ξ.1 z).1) =ᵐ[area P.marks P.weight] v → E ξ = v z := by
    by_cases hz : z ∈ upperHalf \ P.marks
    · obtain ⟨c, -, hc⟩ := exists_evaluation d P.marks.card C
      obtain ⟨E, -, hE⟩ := hc _ _ hX le_rfl hw P.boundary z hz
      exact ⟨E, fun _ => hE⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose e he using hev
  let E : sections P.marks P.weight P.boundary →L[ℝ] (Q → ℝ) :=
    .pi fun i => (P.form i).sum fun z ℓ => ℓ.comp (e z)
  have hE (ξ : sections P.marks P.weight P.boundary) (v : ℂ → Fin d → ℂ)
      (hv : ContinuousOn v (upperHalf \ P.marks))
      (hξ : (fun z => (ξ.1 z).1) =ᵐ[area P.marks P.weight] v) (i : Q) :
      E ξ i = (P.form i).sum fun z ℓ => ℓ (v z) := by
    simp only [E, ContinuousLinearMap.pi_apply, Finsupp.sum, sum_apply]
    exact Finset.sum_congr rfl fun z hz => by
      rw [ContinuousLinearMap.comp_apply, he z (hf i z hz) ξ v hv hξ]
  have hsum (y : U → ℝ) : MemLp (fun z => scale P.marks z • ∑ j, y j • P.vector j z) 4
      (area P.marks P.weight) := by
    simp only [Finset.smul_sum, smul_comm (scale P.marks _)]
    exact memLp_finsetSum _ fun j _ => (hv j).const_smul (y j)
  let Ψ₀ : (U → ℝ) →ₗ[ℝ] Lp (Fin d → ℂ) 4 (area P.marks P.weight) :=
    { toFun y := (hsum y).toLp
      map_add' y y' := by
        rw [← MemLp.toLp_add]
        congr 1
        ext1 z
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' c y := by
        rw [← MemLp.toLp_const_smul]
        congr 1
        ext1 z
        simp [mul_smul, Finset.smul_sum, smul_comm c] }
  let Ψ := Ψ₀.toContinuousLinearMap
  have hΨ (y) : Ψ y =ᵐ[area P.marks P.weight] fun z => scale P.marks z • ∑ j, y j • P.vector j z :=
    (hsum y).coeFn_toLp
  refine ⟨Ψ, E, hΨ, hE, ?_, fun h => ?_⟩
  · rintro ⟨M, e, -, he₁, he₂⟩
    have h1 : ((ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap).comp
        (.inl ℝ _ _) = E := by
      refine sections_ext fun v hv ξ hξ => funext fun i => ?_
      rw [hE ξ v (hv.contDiffOn.continuousOn.mono sdiff_subset) (hξ.mono fun z hz =>
        congrArg Prod.fst hz)]
      exact he₂ v hv ξ hξ 0 i
    have h2 (y : U → ℝ) : (e (0, y)).2 = 0 := funext fun i =>
      (he₂ 0 isTest_zero 0 ((Lp.coeFn_zero _ _ _).trans (.of_forall fun z => by
        simp [jet, Prod.zero_eq_mk])) y i).trans (by simp)
    convert e.bijective using 1
    ext1 x
    refine Prod.ext (Lp.ext ?_) ?_
    · filter_upwards [Lp.coeFn_add (operator P.marks P.weight P.boundary P.term x.1) (Ψ x.2),
        hΨ x.2, he₁ x] with z h₁ h₂ h₃
      rw [h₁, Pi.add_apply, h₂, h₃]
    · have h3 : (e x).2 = (e (x.1, 0)).2 + (e (0, x.2)).2 := by
        rw [← Prod.snd_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
      rw [h3, h2, add_zero]
      exact (DFunLike.congr_fun h1 x.1).symm
  · have : CompleteSpace (sections P.marks P.weight P.boundary) :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let T : sections P.marks P.weight P.boundary × (U → ℝ) →L[ℝ]
        Lp (Fin d → ℂ) 4 (area P.marks P.weight) × (Q → ℝ) :=
      ((operator P.marks P.weight P.boundary P.term).coprod Ψ).prod (E.comp (.fst ℝ _ _))
    refine ⟨_, .ofBijective T (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2), le_rfl,
      fun x => ?_, fun v hv ξ hξ y i => ?_⟩
    · filter_upwards [Lp.coeFn_add (operator P.marks P.weight P.boundary P.term x.1) (Ψ x.2),
        hΨ x.2] with z h₁ h₂
      exact h₁.trans (by rw [Pi.add_apply, h₂])
    · exact hE ξ v (hv.contDiffOn.continuousOn.mono sdiff_subset) (hξ.mono fun z hz =>
        congrArg Prod.fst hz) i

end BorderedOperator

end ScaledHalfPlane

end
