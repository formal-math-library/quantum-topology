/-
The winding of the difference of two disks of a symmetric product about the divisor of a point.
-/
import Canon.Lemmas.FurtherTheory.TriangleClass.DifferenceDisk
import Canon.Lemmas.FloerAnalysis.HS.EdgeGluing
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# The winding of the difference of two disks

The difference of two disks of a symmetric product with the same boundary winds about the divisor
of a point as often as the first disk more than the second.

## Main results

* `FurtherTheory.hasWindingAt_differenceDisk`: the winding of the difference.
-/

noncomputable section

open Complex Set Metric HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open HeegaardFloer.DivisorLift hiding exists_lift

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {d : ℕ} {w : S}
  {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **The winding of the difference** of two disks with the same boundary is the difference of
their windings. -/
theorem hasWindingAt_differenceDisk
    {h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z = v z}
    (hw : w ∉ SymmetricProductSpace.points (v centre)) {n m : ℤ} (hn : HasWindingAt w u n)
    (hm : HasWindingAt w v m) : HasWindingAt w (differenceDisk u v h) (n - m) := by
  have hsurj := SymmetricProductSpace.mk_surjective (S := S) (d := d)
  have hoff : ∀ p, SymmetricProductSpace.mk p = v centre → ∀ k, p k ≠ w := fun p hp k hk =>
    hw (hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩)
  obtain ⟨N, G, hG, hGl, hGw⟩ := exists_hasWindingAt (w := w) (u := differenceDisk u v h)
    fun z hz p hp => hoff p (by
      rw [hp, diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.le)]
      exact differenceDisk_of_norm_eq_one hz)
  obtain ⟨Gv, hGv, hGvl, hGvw⟩ := id hm
  -- the point of the second disk over a point of the ring
  let ρ : ℂ → ℂ := fun z => ((2 + -2 * ‖z‖) / ‖z‖) • z
  let R : Set ℂ := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hR : ∀ z ∈ R, z ≠ 0 ∧ ρ z ∈ closedBall (0 : ℂ) 1 ∧
      diskExtension (differenceDisk u v h) z = diskExtension v (ρ z) := by
    rintro z ⟨h1, h2⟩
    have h0 : 0 < ‖z‖ := by linarith
    have hz : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 h2
    have e : (radialMap one_half_pos 2 (-2) ⟨z, hz⟩ : ℂ) = ρ z :=
      coe_radialMap h1 (by dsimp only; linarith) (by dsimp only; linarith)
    have hρ : ρ z ∈ closedBall (0 : ℂ) 1 := e ▸ Subtype.coe_prop _
    refine ⟨norm_pos_iff.1 h0, hρ, ?_⟩
    rw [diskExtension, dif_pos hz, diskExtension, dif_pos hρ, differenceDisk_of_half_le h1]
    exact congrArg v (Subtype.ext e)
  have hρc : ContinuousOn ρ R := by
    have h1 : ContinuousOn (fun z : ℂ => (2 + -2 * ‖z‖) / ‖z‖) R :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => norm_ne_zero_iff.2 (hR z hz).1
    exact h1.smul continuousOn_id
  -- the scalar between the sections
  let a : ℂ → ℂ := fun z => pairing (Gv (ρ z)) (G z) / pairing (Gv (ρ z)) (Gv (ρ z))
  have key : ∀ z ∈ R, a z ≠ 0 ∧ G z = a z • Gv (ρ z) ∧ Gv (ρ z) ≠ 0 := by
    intro z hz
    obtain ⟨-, hρ, e⟩ := hR z hz
    obtain ⟨p, hp⟩ := hsurj (diskExtension v (ρ z))
    obtain ⟨α, hα, hGα⟩ := hGvl _ hρ p hp
    obtain ⟨β, hβ, hGβ⟩ := hGl z (mem_closedBall_zero_iff.2 hz.2) p (hp.trans e.symm)
    have hne : Gv (ρ z) ≠ 0 := by
      rw [hGα]
      exact smul_ne_zero hα (coordVec_ne_zero w p)
    have hrel : G z = (β / α) • Gv (ρ z) := by rw [hGα, hGβ, smul_smul, div_mul_cancel₀ β hα]
    have haz : a z = β / α := by
      simp only [a]
      rw [hrel, pairing_smul_div hne]
    rw [haz]
    exact ⟨div_ne_zero hβ hα, hrel, hne⟩
  have hac : ContinuousOn a R := by
    have hi : ∀ F : ℂ → Fin (d + 1) → ℂ, ContinuousOn F R → ∀ i, ContinuousOn (fun z => F z i) R :=
      fun F hF i => (continuous_apply i).comp_continuousOn hF
    have h1 : ContinuousOn (fun z => Gv (ρ z)) R := hGv.comp hρc fun z hz => (hR z hz).2.1
    have h2 : ContinuousOn G R := hG.mono fun z hz => mem_closedBall_zero_iff.2 hz.2
    refine ContinuousOn.div ?_ ?_ fun z hz => pairing_self_ne_zero (key z hz).2.2
    · exact continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (hi _ h1 i)).mul (hi G h2 i)
    · exact continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (hi _ h1 i)).mul (hi _ h1 i)
  -- its turns on the inner and on the outer circle agree
  let F : ℝ → ℂ → ℂ := fun s z => a (((1 + s) / 2 : ℝ) • z)
  have hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → ((1 + s) / 2 : ℝ) • z ∈ R := by
    rintro s ⟨h1, h2⟩ z hz
    have : ‖((1 + s) / 2 : ℝ) • z‖ = (1 + s) / 2 := by
      rw [norm_smul, hz, mul_one, Real.norm_of_nonneg (by linarith)]
    constructor <;> rw [this] <;> linarith
  have hFc : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) :=
    hac.comp (by fun_prop) fun p hp => hF p.1 hp.1 p.2 (mem_sphere_zero_iff_norm.1 hp.2)
  have hFne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → F s z ≠ 0 := fun s hs z hz =>
    (key _ (hF s hs z hz)).1
  obtain ⟨k, hk⟩ := exists_hasWinding (g := F 0)
    (hFc.comp (f := fun z : ℂ => ((0 : ℝ), z)) (by fun_prop) fun z hz =>
      ⟨left_mem_Icc.2 zero_le_one, hz⟩) (hFne 0 (left_mem_Icc.2 zero_le_one))
  have hk1 := MultiplicityUnique.hasWinding_of_homotopy hFc hFne hk
  have h1 : HasWinding (fun z => G ((1 / 2 : ℝ) • z) 0) n :=
    HS.hasWinding_section_comp hG hGl (g := fun z => (1 / 2 : ℝ) • z) (by fun_prop)
      (fun z hz => by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg one_half_pos.le]
        linarith [mem_closedBall_zero_iff.1 hz])
      (fun z hz => by
        have hz' : (1 / 2 : ℝ) • z ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg one_half_pos.le]
          linarith [mem_closedBall_zero_iff.1 hz]
        rw [diskExtension, dif_pos hz', diskExtension, dif_pos hz]
        exact differenceDisk_half rfl) hn
  have h2 : HasWinding (fun z => G ((1 / 2 : ℝ) • z) 0) (k + m) :=
    (hk.mul hGvw).congr fun z hz => by
      have e := hF 0 (left_mem_Icc.2 zero_le_one) z hz
      have e1 : ρ (((1 + 0) / 2 : ℝ) • z) = z := by
        simp only [ρ, norm_smul, hz, smul_smul]
        norm_num
      have e2 := congrFun (key _ e).2.1 0
      rw [e1] at e2
      simp only [F]
      rw [add_zero] at e2 ⊢
      exact e2.symm
  have h3 : HasWinding (fun z => G z 0) (k + 0) :=
    (hk1.mul (hasWinding_zero_of_forall_ne_zero (g := fun _ => Gv 0 0) continuousOn_const
      fun _ _ h0 => by
        obtain ⟨p, hp, i, hi⟩ := (apply_zero_eq_zero_iff w hsurj (hGvl 0
          (mem_closedBall_self zero_le_one))).1 h0
        rw [diskExtension, dif_pos (mem_closedBall_self zero_le_one)] at hp
        exact hoff p hp i hi)).congr fun z hz => by
      have e := hF 1 (right_mem_Icc.2 zero_le_one) z hz
      have e0 : ((1 + 1) / 2 : ℝ) • z = z := by norm_num
      have e1 : ρ z = 0 := by simp [ρ, hz]
      simp only [F]
      rw [e0] at e ⊢
      have e2 := congrFun (key _ e).2.1 0
      rw [e1] at e2
      exact e2.symm
  have hN : N = n - m := by
    have := h1.unique h2
    have := hGw.unique h3
    omega
  exact ⟨G, hG, hGl, hN ▸ hGw⟩

end FurtherTheory
