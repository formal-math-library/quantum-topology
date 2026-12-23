/-
The value of the standard handle over the round unknot.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.MeridianTwist
import Canon.Lemmas.Lasagna.Twist.Handle.NeckCut
import Canon.Lemmas.FurtherNotions.Models.Twist.Handle.CappedValue
import Canon.Lemmas.FurtherNotions.Models.Twist.Latitudes
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.Insert

/-!
# The value of the standard handle

In `KhR₂` every diagram on the standard handle in the ball over the round unknot has twice the value
of the dot, whatever its framing and orientation: the windings of the framing are removed with the
meridian ball, the neck of the inner wall is cut and the capped handle is a disc.

## Main results

* `Lasagna.Theory.of_evaluate_standardHandle`: the value.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Function

noncomputable section

namespace Lasagna

open StandardHandle (carrier cappedSet DiscDiagram)

variable {k : Type} [Field k] {A : Theory.{0} k 2}

/-- Dots are numbered as the only ball. -/
local instance : LinearOrder (Option Empty) := optionOrder Empty

/-- The framings of the two circles that bound the band of the standard handle are ignored. -/
private theorem ignoresFraming_band (hA : A.HasUnlinkValues) {K : SphereLink}
    (hK : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      q ∈ K.carrier ↔ (q : EuclideanSpace ℝ (Fin 4)) ∈ StandardHandle.bandShell) :
    A.IgnoresFraming K := by
  refine hA.ignoresFraming_of_latitudes (u := EuclideanSpace.single 0 1)
    (v := EuclideanSpace.single 3 1) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left])
    (S := {4 / 5, -(4 / 5)}) (by simp [abs_of_pos]; norm_num) ?_
  ext q
  have hq := Knot.norm_sq_eq_sum_four (q : EuclideanSpace ℝ (Fin 4))
  rw [norm_eq_of_mem_sphere] at hq
  rw [hK]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, Finset.mem_insert,
    Finset.mem_singleton, mem_ofPred_eq, StandardHandle.bandShell, norm_eq_of_mem_sphere]
  constructor
  · rintro ⟨h3, h, -⟩
    refine ⟨h3, sq_eq_sq_iff_eq_or_eq_neg.1 ?_⟩
    rw [h3] at hq
    linarith
  · rintro ⟨h3, h⟩
    have := sq_eq_sq_iff_eq_or_eq_neg.2 h
    rw [h3] at hq
    exact ⟨h3, by linarith, by norm_num, le_rfl⟩

/-- **The standard handle is twice the dot.** -/
theorem Theory.of_evaluate_standardHandle (hA : A.HasUnlinkValues)
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) (U : DiscDiagram)
    (hU : U.surface.carrier = carrier) :
    DirectSum.of (fun q => A.space roundUnknot q)
        (U.surface.degree 2 fun e : Empty => e.elim)
        (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) =
      (2 : k) • DirectSum.of (fun q => A.space roundUnknot q) (0, ((2 : ℕ) : ℤ) - 1) x := by
  obtain ⟨v, hvc, hv, hvt⟩ := U.surface.exists_framingField
  obtain ⟨m, hms, hm⟩ := U.surface.exists_partner (hU.symm ▸ StandardHandle.continuousOn_sliceField)
    fun q hq => StandardHandle.sliceField_notMem hU hq
  obtain ⟨a, b, hcl⟩ :=
    StandardHandle.exists_hasClass U hU hm hms.continuous.continuousOn hv hvc hvt
  obtain ⟨U₁, v₁, hU₁, hf₁, hcl₁, hval⟩ :=
    StandardHandle.exists_windingFree A (fun _ => ignoresFraming_band hA) U hU hm
      hms.continuous.continuousOn hcl
  obtain ⟨U', W, S, O, D₀, hiso, hW, hS, hins, hins₀, hD₀, htips⟩ :=
    StandardHandle.exists_neckCut U₁ hU₁ (fun q hq => hm q (hf₁ ▸ hq))
      hms.continuous.continuousOn hcl₁
  have hbd : ∀ z ∈ D₀.surface.boundary, ‖z‖ = 1 := fun z hz =>
    ((StandardHandle.mem_boundary_iff D₀).1 hz).1
  have htip : ∀ e : Bool, (O.ball none).toFun (TubeNeck.tipPoint e) ∈ cappedSet \ {z | ‖z‖ = 1} :=
    fun e => ⟨(htips _ (TubeNeck.tipPoint_mem e)).1, (htips _ (TubeNeck.tipPoint_mem e)).2.ne⟩
  obtain ⟨G, hG, -, hG0, -⟩ := D₀.exists_isDottedOn (hD₀.symm ▸ (htip true).1)
    (fun h => (htip true).2 (hbd _ h)) isOpen_univ (mem_univ _)
  have hin : (G.ball none).toFun 0 ∈ cappedSet \ {z | ‖z‖ = 1} := hG0 ▸ htip true
  rw [← hval, ← A.evaluate_isotopic' U₁ U' hiso,
    TubeNeck.of_evaluate_tube_of_isPreconnected hA hx hW hS hins hins₀ hG
      StandardHandle.isPreconnected_cappedSet_interior
      (fun z hz => ⟨hD₀.symm ▸ hz.1, fun h => hz.2 (hbd z h)⟩) hin htip]
  congr 1
  refine Eq.trans ?_
    (StandardHandle.of_evaluate_dotted_capped A A.ignoresFraming_roundUnknot hD₀ hG x)
  congr 2
  funext b
  rcases b with _ | e
  · rfl
  · exact e.elim

end Lasagna

end
