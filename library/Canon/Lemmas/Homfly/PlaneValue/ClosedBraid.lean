/-
The value in the plane of a closed braid of the annulus.
-/
import Canon.Lemmas.Homfly.ClosureTrace
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.PlaneValue.Map
import Canon.Lemmas.Homfly.SkeinHeckeValue
import Canon.Lemmas.Homfly.Writhe.ClosedBraid
import Canon.Lemmas.LinkPoly.HomflyExistence

/-!
# The value in the plane of a closed braid of the annulus

Over a field, with `z = s - s⁻¹` and `v² ≠ 1`, the link of a closed braid on `n` strands with
exponent sum `e` has the value `δ ^ n v ^ e tr`, for `tr` the Ocneanu trace of the braid, and the
writhe `e`.  So the value of the framed link is `δ ^ n x ^ e tr`, which is the value
`Homfly.skeinTrace` of the braid.

## Main results

* `Homfly.linkValue_eq_of_isClosure`: the value of the link of a closure of a braid.
* `Homfly.planeInvariant_of_mk_eq_braidClass`: the value of a closed braid of the annulus.
-/

noncomputable section

namespace Homfly

open AnnulusLoop
open Braid (BraidGroup)
open scoped Manifold

variable {K : Type*} [Field K] (x v s : Kˣ) (hz : IsUnit ((s : K) - (s : K)⁻¹))

/-- **The value of the link of a closed braid**: `δ ^ n v ^ e` times the Ocneanu trace. -/
theorem linkValue_eq_of_isClosure [Invertible (1 : K)] (hv : (v : K) ^ 2 ≠ 1)
    {tr : ∀ n, HeckeAlgebraB K ((s : K) - (s : K)⁻¹) 1 n →ₗ[K] K}
    (htr : HeckeAlgebraB.IsOcneanuTrace ((s : K) - (s : K)⁻¹) 1
      (((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2)) tr)
    {n m : ℕ} {β : BraidGroup n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : Braid.IsClosure β L) :
    linkValue v hz L = circleValue v s ^ n *
      (v : K) ^ Multiplicative.toAdd (BraidGroup.exponentSum n β) *
        tr n (HeckeAlgebraB.braidHom ((s : K) - (s : K)⁻¹) 1 n β) := by
  obtain ⟨w₀, L₀, rfl, ⟨f, hf⟩, hiso⟩ := id hL
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos fun h => (f ⟨0, h⟩).elim0
    obtain rfl : w₀ = [] := List.eq_nil_iff_forall_not_mem.2 fun q _ => q.1.elim0
    have he : L = Knot.unlink 0 := Knot.Link.ext fun i => i.elim0
    rw [he, linkValue_unlink_zero, ← FreeGroup.one_eq_mk]
    simp only [map_one, toAdd_one, zpow_zero, pow_zero, one_mul]
    exact (htr.map_one 0).symm
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_add_of_le'
      ((hf.1 ⟨0, hn⟩).exists.choose.pos)
    obtain ⟨w, hw, hd⟩ := hL.exists_isDiagramOfSphere
    have hτ : ((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2) * (1 - (v : K) ^ 2) =
        (s : K) - (s : K)⁻¹ := div_mul_cancel₀ _ (sub_ne_zero.2 hv.symm)
    obtain ⟨G, hG⟩ := LinkPoly.exists_isHomflyPT v⁻¹ ((s : K) - (s : K)⁻¹) (circleValue v s) (by
      rw [circleValue, mul_div_cancel₀ _ hz.ne_zero, inv_inv, Units.val_inv_eq_inv_val])
    obtain ⟨P, hP, hPG⟩ := exists_isHomflyPolynomial_of_isHomflyPT
      (IsRegular.of_ne_zero hz.ne_zero).left hG
    rw [linkValue_eq_mul_homfly v hz hP k L,
      hPG k L.toSphere ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ hd,
      hG.apply_closureDiagram_pow hz.ne_zero hτ htr hn w, hw,
      show (((v : K)⁻¹ - (v : K)) / ((s : K) - (s : K)⁻¹)) = circleValue v s from rfl,
      show (((v⁻¹ : Kˣ) : K) - (v : K)) * ((hz.unit⁻¹ : Kˣ) : K) = circleValue v s by
        rw [circleValue, div_eq_mul_inv, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
          hz.unit_spec]]
    rw [← pow_sub_one_mul hn.ne' (circleValue v s)]
    ring

/-- The value in the plane of the closed braid of a word in the annulus. -/
theorem planeInvariant_curves_strandPos (hv : (v : K) ^ 2 ≠ 1) {F : Set ℂ} {n : ℕ}
    (w : List (Fin (n - 1) × Bool))
    (hT : IsSurfaceTangle F ∅ ∅ (AnnulusLoop.curves (Braid.strandPerm w)
      (fun k θ => (Braid.ClosedBraid.strandPos w k θ).1)
      (fun k θ => (Braid.ClosedBraid.strandPos w k θ).2)
      (Braid.ClosedBraid.cycleMin (Braid.strandPerm w)))) :
    planeInvariant x v hz (⟨_, hT⟩ : ClosedLink F) =
      skeinTrace x v s n (SkeinAlgebra.ofBraid _ _ (BraidGroup.mk n (FreeGroup.mk w))) := by
  let _ : Invertible (1 : K) := invertibleOne
  have htr := Classical.choose_spec (HeckeAlgebraB.exists_isOcneanuTrace
    ((s : K) - (s : K)⁻¹) 1 (((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2)))
  obtain ⟨L, hL, he⟩ := AnnulusLoop.exists_isClosure_link w hT
  rw [planeInvariant, skeinTrace_ofBraid x v s htr, AnnulusLoop.writhe_curves_strandPos,
    (linkValue_eq_of_equivalent v hz rfl he).trans (linkValue_eq_of_isClosure v s hz hv htr hL)]
  set e := Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_inv_eq_inv_val, mul_zpow,
    inv_zpow]
  field_simp

/-- **The value in the plane of a closed braid of the annulus** is the value of its braid. -/
theorem planeInvariant_of_mk_eq_braidClass (hv : (v : K) ^ 2 ≠ 1) {F : Set ℂ}
    (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F) {n : ℕ} (β : BraidGroup n)
    {L : ClosedLink F}
    (h : Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) L =
      AnnulusLoop.braidClass hF β) :
    planeInvariant x v hz L = skeinTrace x v s n (SkeinAlgebra.ofBraid _ _ β) := by
  obtain ⟨w, rfl⟩ := AnnulusLoop.exists_word β
  rw [AnnulusLoop.braidClass_mk] at h
  exact (congrArg (Quot.lift (planeInvariant x v hz)
    fun _ _ => planeInvariant_eq_of_isotopic x v hz) h).trans
      (planeInvariant_curves_strandPos x v s hz hv w _)

end Homfly
