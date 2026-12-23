/-
Coordinates for the zeros of a map near a regular one.
-/
import Canon.Lemmas.FloerAnalysis.SS.Straightening

/-!
# Zeros near a regular one

Near a zero at which the derivative of a map is onto, with complemented kernel, the zeros are the
values of a map from the kernel, and a map to the kernel gives their coordinates.

## Main results

* `FurtherProofs.PropertyP.exists_zeroCoordinates`: the coordinates.
-/

open Set Filter Topology Function

namespace FurtherProofs.PropertyP

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **The zeros near a regular one** are the points `f k` for small `k` in the kernel of the
derivative, and `κ` gives their coordinates. -/
theorem exists_zeroCoordinates {n : ℕ} (hn : n ≠ 0) {g : X → Y} {L : X →L[ℝ] Y} {a : X}
    (hg : ContDiffAt ℝ n g a) (h0 : g a = 0) (hL : HasFDerivAt g L a) (hsurj : Surjective L)
    (hker : L.ker.ClosedComplemented) :
    ∃ (f : L.ker → X) (κ : X → L.ker), ContDiffAt ℝ n f 0 ∧ ContDiffAt ℝ n κ a ∧ κ a = 0 ∧
      (∀ᶠ k in 𝓝 0, g (f k) = 0) ∧ (∀ᶠ x in 𝓝 a, g x = 0 → f (κ x) = x) ∧
      ∀ v, L v = 0 → fderiv ℝ f 0 (fderiv ℝ κ a v) = v := by
  obtain rfl := hL.fderiv
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have h1 : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ n g x := hg.eventually (by simp)
  obtain ⟨U, hU, hUo, haU⟩ := mem_nhds_iff.1 h1
  obtain ⟨Φ, ha, -, hΦ, hΦs, hfst, hΦa, -⟩ := FloerAnalysis.exists_straightening hn' hUo
    (fun x hx => ContDiffAt.contDiffWithinAt (hU hx)) haU (LinearMap.range_eq_top.2 hsurj) hker
  rw [h0] at hΦa
  have h0t : ((0 : Y), (0 : (fderiv ℝ g a).ker)) ∈ Φ.target := hΦa ▸ Φ.map_source ha
  have hc : ContDiffAt ℝ n Φ a := hΦ.contDiffAt (Φ.open_source.mem_nhds ha)
  have hcs : ContDiffAt ℝ n Φ.symm (0, 0) := hΦs.contDiffAt (Φ.open_target.mem_nhds h0t)
  have hi : ContDiffAt ℝ n (fun k : (fderiv ℝ g a).ker => ((0 : Y), k)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  refine ⟨fun k => Φ.symm (0, k), fun x => (Φ x).2, hcs.comp 0 hi, hc.snd,
    congrArg Prod.snd hΦa, ?_, ?_, fun v hv => ?_⟩
  · filter_upwards [hi.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds h0t)] with k hk
    rw [← hfst _ (Φ.map_target hk), Φ.right_inv hk]
  · filter_upwards [Φ.open_source.mem_nhds ha] with x hx h
    have h2 : (Φ x).1 = 0 := (hfst x hx).trans h
    rw [← h2, Prod.mk.eta, Φ.left_inv hx]
  · have hd := (hc.differentiableAt hn').hasFDerivAt
    have hds := (hcs.differentiableAt hn').hasFDerivAt
    have h2 : fderiv ℝ Φ.symm (0, 0) (fderiv ℝ Φ a v) = v := by
      rw [← hΦa] at hds ⊢
      refine DFunLike.congr_fun ((hds.comp a hd).unique
        ((hasFDerivAt_id a).congr_of_eventuallyEq ?_)) v
      filter_upwards [Φ.open_source.mem_nhds ha] with x hx using Φ.left_inv hx
    have h3 : (fderiv ℝ Φ a v).1 = 0 := by
      refine Eq.trans ?_ hv
      refine DFunLike.congr_fun (hd.fst.unique
        ((hg.differentiableAt hn').hasFDerivAt.congr_of_eventuallyEq ?_)) v
      filter_upwards [Φ.open_source.mem_nhds ha] with x hx using hfst x hx
    have h4 : fderiv ℝ (fun x => (Φ x).2) a v = (fderiv ℝ Φ a v).2 :=
      DFunLike.congr_fun hd.snd.fderiv v
    have h5 : ∀ k, fderiv ℝ (fun k : (fderiv ℝ g a).ker => Φ.symm (0, k)) 0 k =
        fderiv ℝ Φ.symm (0, 0) (0, k) := fun k =>
      DFunLike.congr_fun (hds.comp (0 : (fderiv ℝ g a).ker)
        (hasFDerivAt_prodMk_right (0 : Y) _)).fderiv k
    have h6 : ((0 : Y), (fderiv ℝ Φ a v).2) = fderiv ℝ Φ a v := Prod.ext h3.symm rfl
    rw [h4, h5, h6, h2]

end FurtherProofs.PropertyP
