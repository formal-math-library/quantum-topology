/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.SplitClass
import Canon.Lemmas.KTheory.PointRank
import Canon.Lemmas.KTheory.ProjectiveSections
import Canon.Lemmas.KTheory.UnitalSections
import Canon.Lemmas.KTheory.UnitClass

/-!
# The classes of representations at a point, for the twisting by the scalars

Every continuous representation has a class for the twisting of a point by `ℂ`, and a class of a
representation of positive dimension has that dimension as rank, so is not zero.

## Main results

* `KTheory.exists_isSplitRepresentationClass_trivialTwisting`.
* `KTheory.CompactOperatorBundle.rankAt_isSplitRepresentationClass`.
-/

noncomputable section

namespace KTheory

open Matrix CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable (G : Type*) [Group G] [TopologicalSpace G] (Y : Type*) [TopologicalSpace Y] [Unique Y]
  [CompactSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- For the twisting by `ℂ` of a point, every continuous representation has a class. -/
theorem exists_isSplitRepresentationClass_trivialTwisting {k : ℕ}
    (V : G →* Matrix (Fin k) (Fin k) ℂ) (hV : Continuous V) :
    ∃ c, (trivialTwisting G Y ℂ).IsSplitRepresentationClass V c := by
  let σ := trivialTwisting G Y ℂ
  let one : σ.sectionAlgebra := ⟨1, σ.isSection_one⟩
  have hone : one * one = one := Subtype.ext (funext fun _ => mul_one _)
  have hfix : ∀ g, σ.action g (one : Unitization ℂ σ.sectionAlgebra) =
      (one : Unitization ℂ σ.sectionAlgebra) := fun g => by
    rw [σ.action_inr]
    rfl
  let e : EquivariantIdempotent σ.action :=
    { rank := k
      rep := V
      continuous_rep := hV
      matrix := Matrix.diagonal fun _ => (one : Unitization ℂ σ.sectionAlgebra)
      isIdempotentElem := by
        rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal, ← Unitization.inr_mul, hone]
      equivariant := fun g => by
        rw [Matrix.diagonal_map (map_zero (σ.action g))]
        ext1 i j
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, hfix]
        exact Algebra.commutes _ _ }
  refine ⟨equivariantK0.of e, ((default, Frame.one) : (trivialProjectiveRep G ℂ).Frames Y), 1, e, LinearMap.id, fun v => ?_, fun g => ?_,
    fun i j => ?_, rfl, fun _ _ h => h, ?_, fun g w i => ?_⟩
  · exact continuous_const
  · exact (smul_trivialTwisting g _).trans
      (Prod.ext (Subsingleton.elim _ _) (Frame.act_one _).symm)
  · by_cases hij : i = j <;> simp [e, hij]
  · refine (Set.range_id).trans (Set.range_eq_univ.2 fun x => ⟨x, funext fun i => ?_⟩).symm
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [e, Ne.symm hj]; rfl)
      (fun h => absurd (Finset.mem_univ i) h)]
    simp only [e, Matrix.diagonal_apply_eq, Unitization.snd_inr]
    rfl
  · simp [Matrix.mulVec, dotProduct, e]

omit [CompactSpace Y] in
variable {G Y} in
/-- For a twisting of a point by `ℂ` the rank of the class of a representation is its dimension. -/
theorem CompactOperatorBundle.rankAt_isSplitRepresentationClass {Q : Type*} [TopologicalSpace Q]
    [MulAction G Q] {σ : CompactOperatorBundle G Y ℂ Q} {k : ℕ}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} {c : equivariantK0 σ.action}
    (hc : σ.IsSplitRepresentationClass V c) (q : Q) : σ.rankAt q c = k := by
  obtain ⟨p, π, e, T, -, -, hfst, rfl, hT, hr, -⟩ := hc
  exact σ.rankAt_of_range e hfst T hT hr q

end KTheory

end
