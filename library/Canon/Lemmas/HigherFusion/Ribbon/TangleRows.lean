import Canon.HigherFusion.Ribbon.OrientedTangle
import Canon.Lemmas.HigherFusion.Ribbon.NormalRows

/-!
# The rows of the trivialisation of a tangle

The trivialisation of the normal bundle of a family of oriented framed tangles is a pair of
covectors at each point of the curves: its two rows.  They trivialise the normal planes, so the
family can be read along paths as framed oriented curves.

## Main definitions

* `HigherFusion.Ribbon.tangleRows σ`: the rows.

## Main results

* `HigherFusion.Ribbon.isNormalRows_tangleRows`, `HigherFusion.Ribbon.tangleRows_spatial`,
  `HigherFusion.Ribbon.tangleRows_reindex`.
-/

open HigherBord
open scoped Matrix

noncomputable section

namespace HigherFusion.Ribbon

variable {k k' : Fin 3 → ℕ} {l m : ℕ}

/-- The rows of the trivialisation of a family of tangles at a point. -/
def tangleRows (σ : OrientedTangSimplex k l) (x : Total 0 3 l) (j : Fin 2) (i : Fin 3) : ℝ :=
  σ.normal x (Pi.single i 1) j

/-- The rows give the values of the trivialisation. -/
theorem tangleRows_dotProduct (σ : OrientedTangSimplex k l) (x : Total 0 3 l) (w : Fin 3 → ℝ)
    (j : Fin 2) : tangleRows σ x j ⬝ᵥ w = σ.normal x w j := by
  conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
  simp [tangleRows, dotProduct, Finset.sum_apply, mul_comm]

/-- The rows trivialise the normal planes. -/
theorem isNormalRows_tangleRows (σ : OrientedTangSimplex k l) :
    IsNormalRows σ.toPBordSimplex (tangleRows σ) where
  continuousOn := by
    refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun i => ?_
    exact (continuous_apply j).comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single i 1 : Fin 3 → ℝ)).continuous
        |>.comp_continuousOn σ.continuousOn_normal)
  independent x hx h := by
    obtain ⟨u, hu⟩ := σ.surjective_normal x hx ![1, 0]
    obtain ⟨w, hw⟩ := σ.surjective_normal x hx ![0, 1]
    have h1 : ∀ s t : ℝ, s • tangleRows σ x 0 + t • tangleRows σ x 1 = 0 → s = 0 ∧ t = 0 := by
      intro s t e
      have eu := congrArg (fun r => r ⬝ᵥ u) e
      have ew := congrArg (fun r => r ⬝ᵥ w) e
      simp only [add_dotProduct, smul_dotProduct, tangleRows_dotProduct, hu, hw,
        zero_dotProduct, smul_eq_mul] at eu ew
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
        zero_add] at eu ew
      exact ⟨eu, ew⟩
    have hli : LinearIndependent ℝ ![tangleRows σ x 0, tangleRows σ x 1] :=
      LinearIndependent.pair_iff.2 h1
    exact (crossProduct_ne_zero_iff_linearIndependent.2 hli) h
  vanish x hx w hw j := by
    have h : ((0, w, 0) : Ambient 0 3 l) ∈
        tangentSpace (Total.toAmbient '' σ.M) x.toAmbient :=
      mem_tangentSpace_iff.2 fun c F hF => hw c F hF
    rw [tangleRows_dotProduct, (σ.normal_eq_zero_iff x hx w).2 h]
    rfl

/-- The rows of a pullback are those at the image point. -/
theorem tangleRows_spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : OrientedTangSimplex k l)
    {x : Total 0 3 m} (hx : Total.map f x ∈ σ.M) :
    tangleRows (σ.spatial f) x = tangleRows σ (Total.map f x) := by
  funext j i
  simp only [tangleRows, OrientedTangSimplex.spatial_normal f σ hx]

/-- The rows of a restriction are those of the family. -/
theorem tangleRows_reindex (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : OrientedTangSimplex k l) {x : Total 0 3 l} (hx : x ∈ (σ.reindex g).M) :
    tangleRows (σ.reindex g) x = tangleRows σ x := by
  funext j i
  simp only [tangleRows, OrientedTangSimplex.reindex_normal g σ hx]

end HigherFusion.Ribbon
