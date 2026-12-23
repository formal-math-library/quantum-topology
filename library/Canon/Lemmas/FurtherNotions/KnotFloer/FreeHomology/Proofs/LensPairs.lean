/-
Lemmas only: waves about all but one circle of a system.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.SystemChain
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FloerAnalysis.ISO.BandPair
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FurtherNotions.KnotFloer.FreeHomology.CrossedSystems

/-!
# Waves about the circles of crossed systems

Where two systems agree but for the last circles, the second is isotopic to one that is made of
waves about the other circles of the first.  In each band the circle and its wave bound two lenses.

## Main results

* `FurtherNotions.KnotFloer.CrossesOnceAt.exists_waves`: the waves.
-/

open Set Function FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy
open HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {n : ℕ} {avoid : Set X} {γ γ' : Fin (n + 1) → Circle → X}

/-- **Waves.**  Two systems that agree but for the last circles, which cross once: the second is
isotopic to a system of waves about the other circles of the first. -/
theorem CrossesOnceAt.exists_waves (hav : IsClosed avoid) (hγ : IsSystem avoid γ)
    (hγ' : IsSystem avoid γ') (h : CrossesOnceAt (Fin.last n) γ γ') :
    ∃ (b : Fin (n + 1) → Circle → X) (G : Fin n → ℝ × ℝ → X),
      b (Fin.last n) = γ' (Fin.last n) ∧ IsSystem avoid b ∧ IsSmoothCircleIsotopy avoid γ' b ∧
      Crosses γ b ∧
      IsBandFamily (avoid ∪ (range (γ (Fin.last n)) ∪ range (b (Fin.last n)))) G ∧
      (∀ i, IsPositiveAt (G i) 0) ∧
      (∀ i : Fin n, range (γ i.castSucc) = range fun u => G i (u, 0)) ∧
      ∀ i : Fin n, range (b i.castSucc) = range fun u => G i (u, lensHeight u) := by
  have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i => (Fin.castSucc_lt_last i).ne
  set K : Set X := avoid ∪ (range (γ (Fin.last n)) ∪ range (γ' (Fin.last n))) with hKdef
  have hcl : ∀ {β : Fin (n + 1) → Circle → X}, IsSystem avoid β → ∀ i, IsClosed (range (β i)) :=
    fun hβ i => (isCompact_range (hβ.isSmoothEmbedding i).isEmbedding.continuous).isClosed
  have hK : IsClosed K := hav.union ((hcl hγ _).union (hcl hγ' _))
  have hdis : ∀ i : Fin n, Disjoint (range (γ i.castSucc)) K := fun i =>
    disjoint_union_right.2 ⟨hγ.disjoint_avoid _, disjoint_union_right.2 ⟨hγ.disjoint (hne i),
      h.eq_of_ne _ (hne i) ▸ hγ'.disjoint (hne i)⟩⟩
  have hsys := isCircleSystem_comp_exp (c := fun i : Fin n => γ i.castSucc)
    (fun i => hγ.isSmoothEmbedding _)
    (fun i j hij => hγ.disjoint fun h => hij (Fin.castSucc_injective n h)) hdis
  obtain ⟨G₀, hG, hG0, hGK, hGd⟩ := exists_isBand hsys.contMDiff hsys.periodic
    hsys.velocity_ne_zero hsys.injective hsys.disjoint hK fun i =>
      disjoint_left.2 fun x ⟨t, ht⟩ hx => hsys.notMem i t (ht.symm ▸ hx)
  have hB : IsBandFamily K G₀ := ⟨hG, hGd, hGK⟩
  set v : ℝ × ℝ := (1 / 4, 0) with hvdef
  have h0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hv : |v.1| + |v.2| < 1 := by norm_num [hvdef]
  have hv0 : (0 : ℝ × ℝ) ≠ v := fun h => by norm_num [hvdef, Prod.ext_iff] at h
  have hcore : ∀ i : Fin n, bandCurve G₀ 0 i = γ i.castSucc := fun i => by
    funext u
    simp [bandCurve, waveGraph, Manifold.circleDescent, wave, hG0, Circle.exp_arg]
  -- the waves lie in the bands
  have hw0 := hB.isCircleSystem_waveGraph h0
  have hwv := hB.isCircleSystem_waveGraph hv
  have hwave : ∀ i, Disjoint (range (bandCurve G₀ v i)) K := fun i => by
    rw [bandCurve, Manifold.range_circleDescent (hwv.periodic i)]
    exact disjoint_left.2 fun x ⟨t, ht⟩ hx => hwv.notMem i t (ht.symm ▸ hx)
  set b : Fin (n + 1) → Circle → X := Fin.snoc (bandCurve G₀ v) (γ' (Fin.last n)) with hb
  have hbl : b (Fin.last n) = γ' (Fin.last n) := Fin.snoc_last _ _
  have hbc : ∀ i : Fin n, b i.castSucc = bandCurve G₀ v i := fun i => Fin.snoc_castSucc _ _ _
  have hiso : IsSmoothCircleIsotopy avoid γ' b := by
    obtain ⟨T, -, hTK, -, hT⟩ :=
      BP.exists_cons_of_isSmoothCircleIsotopy (hB.isSmoothCircleIsotopy_bandCurve h0 hv)
    obtain ⟨F, hF, e0, e1, ht⟩ := hT (γ' (Fin.last n)) avoid (hγ'.isSmoothEmbedding _)
      (hTK.symm.mono_left (subset_union_right.trans subset_union_right)) (hγ'.disjoint_avoid _)
      (hTK.symm.mono_left subset_union_left)
    have hr : ∀ β : Fin (n + 1) → Circle → X, β (Fin.last n) = γ' (Fin.last n) →
        range (range ∘ β) = insert (range (γ' (Fin.last n)))
          (range fun i : Fin n => range (β i.castSucc)) := fun β hβ => by
      rw [← hβ]
      ext A
      simp [Fin.exists_fin_succ', or_comm, eq_comm]
    refine ⟨F, hF, ?_, ?_, ht⟩
    · rw [e0, BP.range_range_cons, hr γ' rfl]
      congr 2
      funext i
      rw [comp_apply, hcore, h.eq_of_ne _ (hne i)]
    · rw [e1, BP.range_range_cons, hr b hbl]
      congr 2
      funext i
      rw [comp_apply, hbc]
  obtain ⟨δ, hδ, hδs⟩ := FurtherTheory.FloerNaturality.exists_isSystem_of_isotopy hav hγ' hiso
  obtain ⟨G, hG', hpos, hG0', hG1, -, -⟩ := hB.exists_waveBands h0 hv hv0
  refine ⟨b, G, hbl, ⟨?_, ?_, ?_, ?_⟩, hiso, ?_, ?_, hpos, fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases (hbl ▸ hγ'.isSmoothEmbedding _) fun i => ?_
    exact hbc i ▸ hwv.isSmoothEmbedding_circleDescent i
  · have hmix : ∀ i : Fin n, Disjoint (range (b i.castSucc)) (range (b (Fin.last n))) := fun i => by
      rw [hbl, hbc]
      exact (hwave i).mono_right (subset_union_right.trans subset_union_right)
    intro i j hij
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => exact (hmix j).symm
    | cast i => induction j using Fin.lastCases with
      | last => exact hmix i
      | cast j =>
        rw [hbc, hbc, bandCurve, bandCurve, Manifold.range_circleDescent (hwv.periodic i),
          Manifold.range_circleDescent (hwv.periodic j)]
        exact hwv.disjoint fun h => hij (congrArg _ h)
  · refine Fin.lastCases (hbl ▸ hγ'.disjoint_avoid _) fun i => ?_
    exact hbc i ▸ (hwave i).mono_right subset_union_left
  · have hu : ∀ β : Fin (n + 1) → Circle → X, ⋃ i, range (β i) = ⋃₀ range (range ∘ β) :=
      fun β => (sUnion_range _).symm
    rw [hu, ← hδ, ← hu]
    exact hδs.isPreconnected_compl
  · intro i j s t hst
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last =>
        rw [hbl] at hst ⊢
        exact h.transverse s t hst
      | cast j =>
        rw [hbc] at hst
        exact absurd (Or.inr (Or.inl ⟨s, hst⟩)) (disjoint_left.1 (hwave j) (mem_range_self t))
    | cast i => induction j using Fin.lastCases with
      | last =>
        rw [hbl] at hst
        exact absurd (Or.inr (Or.inr ⟨t, hst.symm⟩)) (disjoint_left.1 (hdis i) (mem_range_self s))
      | cast j =>
        rw [hbc, ← hcore] at hst ⊢
        exact (hB.isTransverse_waveGraph h0 hv hv0).velocity_circleDescent hw0 hwv i j s t hst
  · rw [hbl]
    exact hG'
  · rw [hG0', hcore]
  · rw [hG1, hbc]

end FurtherNotions.KnotFloer

end
