/-
Regular data in the symplectisation and in the cotangent bundle of the sphere.
-/
import Canon.Lemmas.KnotContact.SphereDisc.Cone
import Canon.Lemmas.KnotContact.SphereDisc.Extensions
import Canon.Lemmas.KnotContact.SphereDisc.LineStructure
import Canon.Lemmas.KnotContact.SphereDisc.Projection
import Canon.Lemmas.KnotContact.SphereDisc.Regular

/-!
# Regular structures

For an almost complex structure that is lifted from the cotangent bundle of the sphere, the data are
regular exactly if the chords are nondegenerate and every disc there is regular.

## Main results

* `KnotContact.isRegularStructure_iff_sphereDisc`: regular data.
* `KnotContact.isRegularStructure_lineLift_iff`: regular data for a given almost complex structure
  of the cotangent bundle of the sphere.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {j J : Phase → Phase →L[ℝ] Phase}

/-- **The lines along a disc are regular** exactly if the disc is. -/
theorem IsConicalDisc.isRegular_iff_unitCovector {B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase}
    {Λ : Set Phase} {k : ℕ} {x : Fin k → ℝ} {U u : ℂ → Phase} {lift : ℝ → Phase}
    {b : Option (Fin k) → Phase} {ℓ : Option (Fin k) → ℝ} (D : IsConicalDisc J B x U b ℓ)
    (hΛ : IsConormalFrame B Λ) (hl : IsLifted J)
    (hu : ∀ z ∈ puncturedHalf x, u z = orientedLine (U z))
    (hL : ∀ s : ℝ, (∀ i, s ≠ x i) → lift s ∈ Λ ∧ ∃ c > 0, U s = scaleFibre c (lift s)) :
    ((conicalTarget J B).problem x U
        ((complexFrame J (b none)).inverse (0, (b none).2))).IsRegular ↔
      IsSphereRegular (fun s => sheetTangent B (lift s)) (sphereStructure J) x u :=
  D.isRegular_iff_isSphereRegular hl hu fun s hs => by
    obtain ⟨h1, c, hc, h2⟩ := hL s hs
    rw [h2, hΛ.sheetTangent_scaleFibre h1 hc]

namespace ConeDisc

variable (D : ConeDisc K J)

/-- The chord at an end; `none` is infinity. -/
def chord (e : Option (Fin D.arity)) : ReebChord K :=
  e.elim D.positive D.negative

theorem isConicalDisc : IsConicalDisc J (coneFrame K) D.puncture D.toFun
    (fun e => (D.chord e).start) fun e => (D.chord e).length where
  cylindrical := D.cylindrical
  isDisc := { D.isDisc with boundary := fun s hs => (D.boundary s hs).1 }
  boundary s hs := ⟨K, rfl, (eventually_all.2 fun i => isOpen_ne.mem_nhds (hs i)).mono D.boundary⟩
  norm_start e := by
    obtain ⟨-, -, h, -⟩ := (D.chord e).start_mem
    exact h
  length_pos e := (D.chord e).length_pos

end ConeDisc

theorem unitCovector_mem_unitConormal {y : Phase} (hy : y ∈ conormalCone K) :
    unitCovector y ∈ unitConormal K := by
  obtain ⟨h0, t, ht, h⟩ := hy
  exact ⟨t, ht, norm_smul_inv_norm h0, (real_inner_smul_left _ _ _).trans
    (mul_eq_zero_of_right _ h)⟩

theorem scaleFibre_unitCovector {y : Phase} (hy : y.2 ≠ 0) :
    scaleFibre ‖y.2‖ (unitCovector y) = y :=
  Prod.ext rfl (smul_inv_smul₀ (norm_ne_zero_iff.2 hy) _)

/-- **Regular data**, by the discs in the cotangent bundle of the sphere. -/
theorem isRegularStructure_iff_sphereDisc (hJ : IsCylindrical J) (hl : IsLifted J)
    (hs : IsStandardFar J {x | ⟪x.1, x.2⟫ = 0}) :
    IsRegularStructure K J ↔
      HasNondegenerateChords K ∧ ∀ D : SphereDisc K (sphereStructure J), D.IsRegular := by
  have hK := isConormalFrame_coneFrame K
  refine ⟨fun h => ⟨h.transverse.1, fun D => ?_⟩,
    fun h => ⟨⟨h.1, fun D => ?_⟩, hJ, .inr ⟨hl, hs⟩⟩⟩
  · obtain ⟨U, hU, hu, hL⟩ := D.isSphereDisc.exists_isConicalDisc hK hJ hl
    refine (hU.isRegular_iff_unitCovector hK hl hu fun s hs => ⟨D.lift_mem s hs, hL s hs⟩).1 ?_
    exact h.transverse.2
      { D with
        toFun := U
        contDiffOn := hU.isDisc.contDiffOn
        fibre_ne_zero := hU.isDisc.fibre_ne_zero
        holomorphic := hU.isDisc.holomorphic
        boundary := fun s hs => by
          obtain ⟨c, hc, h1⟩ := hL s hs
          rw [h1]
          exact scaleFibre_mem_conormalCone (D.lift_mem s hs) hc
        asymptotic_positive := isAsymptoticToCylinder_chordCylinder_iff.1 hU.isDisc.asymptotic_top
        asymptotic_negative := fun i =>
          isAsymptoticToCylinder_chordCylinder_iff.1 (hU.isDisc.asymptotic i)
        cylindrical := hJ }
  · have hb (s : ℝ) (hs : ∀ i, s ≠ D.puncture i) := unitCovector_mem_unitConormal (D.boundary s hs)
    have hD := D.isConicalDisc.isSphereDisc hl hb (fun e => (D.chord e).start_mem)
      fun e => (D.chord e).finish_mem
    refine (D.isConicalDisc.isRegular_iff_unitCovector hK hl (fun _ _ => rfl) fun s hs =>
      ⟨hb s hs, _, norm_pos_iff.2 (D.boundary s hs).1,
        (scaleFibre_unitCovector (D.boundary s hs).1).symm⟩).2 (h.2
      { D with
        toFun := fun z => orientedLine (D.toFun z)
        lift := fun s => unitCovector (D.toFun s)
        contDiffOn := hD.contDiffOn
        mem := hD.mem
        holomorphic := hD.holomorphic
        lift_mem := hb
        orientedLine_lift := hD.orientedLine_lift
        continuousAt_lift := hD.continuousAt_lift
        lift_atTop := hD.lift_right none
        lift_atBot := hD.lift_left none
        lift_right := fun i => hD.lift_right (some i)
        lift_left := fun i => hD.lift_left (some i)
        decay_positive := by
          have h1 := hD.decay none
          rwa [endPoint_none] at h1
        decay_negative := fun i => hD.decay (some i) })

/-- **Regular data** for an almost complex structure of the cotangent bundle of the sphere that is
compatible with the symplectic form, and that of the round sphere far away. -/
theorem isRegularStructure_lineLift_iff (hj : IsSphereStructure j) (hr : IsRoundFar j) :
    IsRegularStructure K (lineLift j) ↔
      HasNondegenerateChords K ∧ ∀ D : SphereDisc K j, D.IsRegular := by
  have hJ := contDiffOn_sphereStructure hj.isCylindrical_lineLift
  have h1 (l) (hl : l ∈ cotangentSphere) (v) (hv : v ∈ lineTangent l) :=
    hj.sphereStructure_lineLift hl hv
  rw [isRegularStructure_iff_sphereDisc hj.isCylindrical_lineLift (isLifted_lineLift j)
    hr.isStandardFar]
  refine and_congr_right fun _ => ⟨fun h D => ?_, fun h D => ?_⟩
  · exact (isSphereRegular_congr hJ hj.contDiffOn h1 D.contDiffOn D.mem).1 (h { D with
      holomorphic := (D.isSphereDisc.congr fun l hl v hv => (h1 l hl v hv).symm).holomorphic })
  · exact (isSphereRegular_congr hJ hj.contDiffOn h1 D.contDiffOn D.mem).2 (h { D with
      holomorphic := (D.isSphereDisc.congr h1).holomorphic })

end KnotContact

end
