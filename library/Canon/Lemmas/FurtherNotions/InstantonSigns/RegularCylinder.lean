/-
The cylinder over the orbifold of tame auxiliary data is regular.
-/
import Canon.Lemmas.FurtherNotions.InstantonSigns.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylinderFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OntoAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Regular

/-!
# Regular cylinders

The trajectories of auxiliary data of a link with an arc are regular.  So the solutions of the
instanton equation over the cylinder of their orbifold are regular.

## Main result

* `FurtherNotions.InstantonSigns.IsRead.isRegularUpTo`: **regular cylinders.**
-/

open scoped Manifold Quaternion
open SingularInstanton FurtherProofs.Orbifold

noncomputable section

namespace FurtherNotions.InstantonSigns

variable {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ}
  {N : SliceDatum (𝓡 3)} {r : N.Slice → ℍ[ℝ]} {v : N.UnitForm}

/-- **The cylinder over the orbifold** of data with regular trajectories is regular. -/
theorem IsRead.isRegularUpTo (h : IsRead V G A₀ f w N R r v)
    (hf : ∀ α ∈ criticalSet V G A₀ f, ∀ β ∈ criticalSet V G A₀ f, ∀ A,
      IsFlowLine V G A₀ f α β A → IsRegularPath V G A₀ f A) :
    N.cylinder.IsRegularUpTo N.perturbation 2 := by
  have := h.compactSpace
  have := h.connectedSpace
  have : SecondCountableTopology N.Slice :=
    OrbifoldSpace.secondCountableTopology_quotient (𝓡 3) N.Slice
  have hE := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  have h1 (x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass) :
      N.perturbation.problem.IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} 2 :=
    SliceDatum.isRegularTo hE h.isRegular (fun {X Y a} ha _ hb _ hC _ =>
      (ha.isOntoAlong_iff_surjective hE h.isRegular hb hC).1
        (h.isSphere.isOntoAlong h.isTermOf hf ha.isFlowLine (ha.exists_orderSize_left_le hE).1
          (ha.exists_orderSize_right_le hE).1 (ha.exists_orderSize_left_le hE).2
          (ha.exists_orderSize_right_le hE).2)) x
  have h2 : N.IsMorse :=
    { connectedSpace := h.connectedSpace
      finite := N.term.finite_criticalClass h.isRegular
      isRegular := h.isRegular
      isRegularTo := fun s t z hz L hL hF hk => h1 _ z hz L hL hF (hk.trans (by norm_num)) }
  exact
    { isMorse := fun k => by rcases k with k | k <;> exact h2
      isCylindrical := N.isCylindrical_family Unit
      isRegularTo := h1
      isRegularTo_perturbation := fun k s t => by rcases k with k | k <;> exact h1 _ }

end FurtherNotions.InstantonSigns
