/-
No domain of the triple of the bump lies outside the triangles of the falling longitude.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Admissible
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.FallOdd

/-!
# Counts in admissible diagrams

When the lower circles and the cores are admissible for a basepoint between two turns of the
returning longitude, no domain of the triple lies outside the triangles that the falling longitude
cuts off.  So there is one for each generator.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.isFallRigid`: no domain outside.
* `FloerAnalysis.Surgery.WindingFrame.exists_nhds_hasOneFall_bump`: the counts.
* `FloerAnalysis.Surgery.WindingFrame.exists_nhds_hasOddFall_bump`: they are odd.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {n j : ℕ}
  {hw : F.bumpPoint n j ∉
    circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
  (hj : 0 < j) (hjn : j + 1 < n) (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n j})
include hj hjn hadm

/-- **No domain outside the triangles.** -/
theorem isFallRigid : F.IsFallRigid hw := by
  intro σ k hσ hk φ hφ _ hpos
  have hP := F.isCutPosition_fall hσ hk
  refine F.eq_zero_of_nonneg_bump hj hjn hadm (Z := F.cutRegion σ (fallLevel F.s₀ n)
    (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k) (fallHeight n (F.turnsAt (σ F.μ) k)))
    (fun i p hp => hP.abs_snd_le hp) (fun i hi => ?_) hφ
    fun p hp hout => hpos p (fun h => ?_) hp
  · refine ⟨_, (hP.level_mem_of_ne hi).1, fun p hp => ?_⟩
    rw [cutRegion, if_neg hi] at hp
    rw [uIcc_comm]
    exact hp.1
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hout i hi

/-- **The counts.**  Near the complex structure every generic set has a family with one triangle at
the falling longitude. -/
theorem exists_nhds_hasOneFall_bump (Δ : MultiAnalyticData (F.bumpTriple n hw)) :
    ∃ O ∈ 𝓝 (complexStructurePath
        (SymmetricProductSpace (F.bumpTriple n hw).Surface (F.bumpTriple n hw).d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ (F.bumpTriple n hw).curve 0)
        (range ∘ (F.bumpTriple n hw).curve 1) (range ∘ (F.bumpTriple n hw).curve 2) Δ.marked
        Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P → ∃ K, P K ∧ F.HasOneFall hw K := by
  refine F.exists_nhds_hasOneFall hw (fun i r hr he => ?_) (F.isFallRigid hj hjn hadm) Δ
  obtain ⟨ht, -⟩ := bumpPoint_height (n := n) (j := j) (by omega)
  have ht1 : |returnHeight n (j + 1 / 2)| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hr1 := hr.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  obtain rfl := F.band_disjoint i F.μ r _ hr1 ht1 he
  rw [((F.isBand F.μ).injective r _ hr1 ht1 he).1, abs_of_pos (by linarith [ht.1])] at hr
  linarith [ht.1]

/-- **The odd counts.**  Near the complex structure every generic set has a family with odd
triangles at the falling longitude. -/
theorem exists_nhds_hasOddFall_bump (Δ : MultiAnalyticData (F.bumpTriple n hw)) :
    ∃ O ∈ 𝓝 (complexStructurePath
        (SymmetricProductSpace (F.bumpTriple n hw).Surface (F.bumpTriple n hw).d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ (F.bumpTriple n hw).curve 0)
        (range ∘ (F.bumpTriple n hw).curve 1) (range ∘ (F.bumpTriple n hw).curve 2) Δ.marked
        Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P → ∃ K, P K ∧ F.HasOddFall hw K :=
  (F.exists_nhds_hasOneFall_bump hj hjn hadm Δ).imp fun _ ⟨hO, h⟩ => ⟨hO,
    fun _ h₁ _ h₂ _ h₃ g₁ g₂ g₃ _ hP => (h _ h₁ _ h₂ _ h₃ g₁ g₂ g₃ _ hP).imp fun _ hK =>
      ⟨hK.1, hK.2.hasOddFall⟩⟩

end FloerAnalysis.Surgery.WindingFrame

end
