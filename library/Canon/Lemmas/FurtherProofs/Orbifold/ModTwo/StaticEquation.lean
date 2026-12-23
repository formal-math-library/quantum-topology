/-
The equation which is the same at all times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylinderFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylinderData
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.KeptComparison

/-!
# The equation which is the same at all times

On the cylinder over a slice there is the equation which is the same at all times.  The symmetries
of the slice keep it.  Its solutions are constant, so their numbers are the unit matrix.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.parity_family`: the numbers of constant solutions.
* `FurtherProofs.Orbifold.ModTwoSlice.isKeptDatum_family`: the symmetries.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism ModTwoSlice SliceType
open FurtherProofs.InstantonKnot (formMap_one_apply headForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

/-- **The equation which is the same at all times** commutes with symmetries of the slice. -/
theorem SliceDatum.Symmetries.keeps_family {N : SliceDatum (𝓡 3)} {Γ : Type*} (u : N.Symmetries Γ)
    (g : Γ) : (u.isTurn g).cylinder.Keeps ((N.family Unit).term ()) := fun A hA p => by
  have h1 (A : ℝ × N.Slice → FormSpace) : (N.family Unit).term () A p =
      headForm 3 ℍ[ℝ] (N.term.toFun (timeSlice A p.1) p.2) :=
    (congrFun (congrFun (N.perturbation.family_term ()) A) p).trans (one_smul ℝ _)
  rw [h1, h1, (u.isTurn g).timeSlice_carry,
    (u.isFreeSymmetry g).keeps _ (hA.isConnectionPath_timeSlice.isConnection _)]
  refine PiLp.ext fun i => .trans ?_ (formMap_one_apply (u.turn g p.2).symm _ i).symm
  exact Fin.cases (map_zero (u.turn g p.2).symm).symm (fun i => formMap_one_apply _ _ i) i

namespace ModTwoSlice

variable {N : ModTwoSlice}

/-- **The numbers of constant solutions** are the unit matrix. -/
theorem parity_family (s t : N.Generator) :
    ((N.datum.family Unit).problem fun _ _ => ()).parity
      {z | z.2 ∈ N.datum.cylinder.withLimits (SliceDatum.limits s t)} =
        (1 : Matrix N.Generator N.Generator (ZMod 2)) s t := by
  rcases eq_or_ne s t with rfl | h
  · induction s using Quotient.inductionOn with | h b =>
    rw [Matrix.one_apply_eq]
    exact (congrArg Int.cast (SliceDatum.count_eq b (fun v => N.isRegular b.1 b.2 v) ()
      (σ := fun _ => 1) fun _ _ _ _ _ _ => rfl)).trans Int.cast_one
  · rw [Matrix.one_apply_ne h]
    exact (congrArg Int.cast (SliceDatum.count_eq_zero h _)).trans Int.cast_zero

variable {Γ : Type*} (u : N.datum.Symmetries Γ)

/-- The ends of the cylinder move in time. -/
private theorem endAt_eq (k : Fin 1 ⊕ Fin 1) :
    (∀ p, ((N.datum.cylinder.endAt k).map p).1 =
        p.1 + Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) k) ∧
      ∀ x, 0 < Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) k *
          (x.1 - Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) k) →
        x ∈ (N.datum.cylinder.endAt k).map.target := by
  rcases k with k | k
  · exact ⟨fun _ => rfl, fun _ hx => ⟨mem_univ _, hx⟩⟩
  · exact ⟨fun _ => rfl, fun _ hx => ⟨mem_univ _, hx⟩⟩

/-- **The equation which is the same at all times** on the cylinder, with symmetries of the
slice. -/
theorem isKeptDatum_family {κ : Type} {N' : κ → ModTwoSlice} {ε : κ → ℝ}
    {W : N.datum.bundle.cylinder.Ends (fun k => (N' k).datum) ε} {e : κ ≃ Fin 1 ⊕ Fin 1}
    (hW : W.IsReindexed N.datum.cylinder e) :
    IsKeptDatum (N.datum.family Unit) W fun g => (u.isTurn g).cylinder where
  isCylindrical := hW.isCylindrical (N.datum.isCylindrical_family Unit)
  exists_mem := by
    refine ⟨1, hW.elim (motive := fun {N' ε'} W' => (_, _) ∈ W'.continuationData 1)
      (QuaternionBundle.Ends.mem_continuationData_of_dependsOn (e.symm (.inr 0))
        (fun k => endAt_eq (e k)) le_rfl one_pos (fun _ _ => rfl) fun A B x _ _ hAB => ?_)⟩
    have h1 (A : ℝ × N.datum.Slice → FormSpace) : (N.datum.family Unit).term () A x =
        headForm 3 ℍ[ℝ] (N.datum.term.toFun (timeSlice A x.1) x.2) :=
      (congrFun (congrFun (N.datum.perturbation.family_term ()) A) x).trans (one_smul ℝ _)
    have h2 : timeSlice A x.1 = timeSlice B x.1 := funext fun y => by
      rw [timeSlice, timeSlice, hAB (x.1, y) rfl]
    exact (h1 A).trans ((congrArg (fun b => headForm 3 ℍ[ℝ] (N.datum.term.toFun b x.2)) h2).trans
      (h1 B).symm)
  keeps := u.keeps_family
  isRegularTo x z hz L hL hF hk := N.isRegularTo _ z
    ⟨hz.1, (hW.withLimits_eq (hW.heq_limits x)).subset hz.2⟩ L hL hF (hk.trans (by norm_num))

end ModTwoSlice

end FurtherProofs.Orbifold
