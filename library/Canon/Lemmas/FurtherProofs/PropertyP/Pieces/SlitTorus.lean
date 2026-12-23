/-
The torus end of a slit sum.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.FieldPath
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SlitPath
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TorusEndPath

/-!
# The torus end of a slit sum

If a piece is cut along a slit whose edge consists of two tori and glued again so that the tori are
exchanged, the new piece has one torus end, after a change of the frame near this end.  The constant
complex structure `unitI` stays constant in the coordinates of the end.

## Main results

* `FurtherProofs.PropertyP.Piece.IsSlitSum.exists_torusEnd`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function on space with three periods. -/
private theorem apply_add_of_periodic {V : Type*} {f : (Fin 3 → ℝ) → V} {c : Fin 3 → ℝ}
    (h : ∀ x i, f (x + Pi.single i (c i)) = f x) (x : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    f (fun i => x i + m i * c i) = f x := by
  have h1 (i : Fin 3) (x) (m : ℤ) : f (x + Pi.single i (m * c i)) = f x := by
    have h2 : Function.Periodic (fun s : ℝ => f (x + Pi.single i s)) (c i) := fun s => by
      simp only [Pi.single_add, ← add_assoc, h]
    have h3 := h2.int_mul m 0
    simpa using h3
  have h2 : (fun i => x i + m i * c i) = x + Pi.single 0 (m 0 * c 0) + Pi.single 1 (m 1 * c 1) +
      Pi.single 2 (m 2 * c 2) := by
    ext i
    fin_cases i <;> simp
  rw [h2, h1, h1, h1]

theorem quaternionTurn_mul_planeTurn (C : Matrix (Fin 4) (Fin 4) ℝ) (θ : ℝ) :
    quaternionTurn (C * planeTurn θ) unitI = quaternionTurn C unitI := by
  have h1 := norm_halfTurn θ
  have h2 : halfTurn θ * unitI = unitI * halfTurn θ := by
    have h3 : unitI.re = 0 ∧ unitI.imI = 1 ∧ unitI.imJ = 0 ∧ unitI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    ext <;> simp [h3]
  rw [← pairTurn_halfTurn, quaternionTurn_mul_left C (pairTurn_mem h1 h1) rfl,
    quaternionTurn_pairTurn h1 h1, h2, mul_assoc, self_mul_star_of_norm_eq_one h1, mul_one]

namespace Piece.IsSlitSum

variable {q : (Fin 2 → ℤˣ) → ℍ[ℝ]} {X W : Piece (Fin 2 → ℤˣ) q}
  {κ : (Fin 2 → ℤˣ) → Fin 2 → ℤˣ} {T : X → X} {h : X → ℂ} {χ : X → ℝ} {V : Set X} {l r : X → W}
  {δ : ℝ}
  {A : (Fin 2 → ℝ) × ℂ → Matrix (Fin 4) (Fin 4) ℝ} {Ψ : Bool → (Fin 2 → ℝ) × ℂ → X}

/-- **The torus end of a slit sum**, after a change of the frame around the end. -/
theorem exists_torusEnd (hW : IsSlitSum unitI T h χ V l r) (hδ : 0 < δ)
    (hΨ : IsZeroTube κ T h V δ A Ψ) (hTV : ∀ x ∈ V, T x ∈ V ∧ h (T x) = h x)
    (hχ : ∀ x ∈ V, χ x = 1) (hV : ∀ x, ‖h x‖ < δ → x ∈ V) :
    ∃ (e : Fin 4 → (x : W) → TangentSpace (𝓡 4) x)
      (he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ) (_ : IsTwist e q)
      (Φ : TorusEnd e (Fin 2 → ℤˣ)) (t : W → ℝ), IsTorusTime t (fun _ : Fin 1 => Φ) ∧
      (∀ p, Φ.toFun p = slitTube l r Ψ δ (p.1 + 2, p.2)) ∧ (Φ.length = fun _ => 1) ∧
      (∀ x, 0 < t x → leftCommutator he (fun _ => unitI) x = 0) ∧
      (∀ x, -h x ∈ slitPlane → δ ≤ ‖h x‖ → t (l x) ≤ 0 ∧ ∀ i, e i (l x) = W.frame i (l x)) ∧
      (∀ x ∈ V, h x ∈ slitPlane → δ ≤ ‖h x‖ →
        t (r x) ≤ 0 ∧ ∀ i, e i (r x) = W.frame i (r x)) ∧
      ∀ a, ∃ b > 0, ∀ x, ‖h x‖ < b →
        (-h x ∈ slitPlane → a < t (l x)) ∧ (h x ∈ slitPlane → a < t (r x)) := by
  have htube := hW.isTorusTube_slitTube hδ hΨ hTV fun x hx _ => hχ x hx
  obtain ⟨γ, C, hC, θ, hγ, hdet, hper, h0, h1⟩ := exists_slitPath hδ hΨ.contDiffOn_matrix
    (fun p hp => hΨ.det_pos hp) fun i u z hz => hΨ.matrix_add i hz
  have hper' (s t x) (ht : 0 < t) (m : Fin 3 → ℤ) :
      γ (s, t, fun i => x i + m i * ![1 / 2, 1 / 2, 1] i) = γ (s, t, x) :=
    apply_add_of_periodic (f := fun x => γ (s, t, x)) (fun x i => hper s t x i ht) x m
  obtain ⟨e, he, ht, hee, Φ, t, hΦ, hlen, hturn, -, htime⟩ := htube.exists_torusEnd_of_path
    W.isLocalFrameOn W.isTwist hγ hdet
    (fun s t x n ht => by
      rw [← hper' s t x ht ![2 * n 0, 2 * n 1, n 2]]
      congr 3
      ext i
      fin_cases i <;> simp <;> ring)
    (fun s t x g ht => by
      rw [← hper' s t x ht ![if κ g 0 = 1 then 0 else 1, if κ g 1 = 1 then 0 else 1, 0]]
      congr 3
      ext i
      fin_cases i <;> simp [halfShift])
    (fun p hp i => by
      rw [h0 p hp]
      exact (hW.mfderiv_slitTube hδ hΨ (fun x hx _ => hχ x hx) hp).2 i)
    (R := fun x => C * planeTurn (θ x)) (fun x => mul_mem hC
      (pairTurn_halfTurn (θ x) ▸ pairTurn_mem (norm_halfTurn _) (norm_halfTurn _))) h1
  -- off the end
  have hend (z) (hz : ¬∃ x ∈ V, ‖h x‖ < δ ∧
      (-h x ∈ slitPlane ∧ l x = z ∨ h x ∈ slitPlane ∧ r x = z)) :
      t z ≤ 0 ∧ ∀ i, e i z = W.frame i z := by
    have h2 : z ∉ slitTube l r Ψ δ '' {p | 1 ≤ p.1} := by
      rintro ⟨p, hp, rfl⟩
      have h3 : 0 < p.1 := one_pos.trans_le hp
      exact hz ((hW.slitTube_image hδ hΨ (B := {w | ‖w‖ < δ}) fun w hw => hw).subset
        ⟨p, (norm_slitSquare hδ h3 :), rfl⟩)
    refine ⟨not_lt.1 fun h3 => h2 ?_, hee z h2⟩
    obtain ⟨-, y, hy⟩ := htime.exists_eq z h3
    rw [hΦ] at hy
    exact ⟨_, show 1 ≤ t z + 2 by linarith, hy⟩
  refine ⟨e, he, ht, Φ, t, htime, hΦ, hlen, fun x hx => ?_, fun x hx hxδ => ?_,
    fun x hxV hx hxδ => ?_, fun a => ?_⟩
  · obtain ⟨-, y, hy⟩ := htime.exists_eq x hx
    rw [← hy]
    refine Φ.leftCommutator_eq_zero he (w := quaternionTurn C unitI) (fun x => ?_) hx y
    rw [hturn]
    exact quaternionTurn_mul_planeTurn C _
  · refine hend _ fun ⟨y, hy, hyδ, hz⟩ => hxδ.not_gt ?_
    rcases hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rwa [hW.isPartOn_left.injOn hx h2 h3.symm]
    · rwa [(hW.of_left_eq_right hTV hx hy h2 h3.symm).2]
  · refine hend _ fun ⟨y, hy, hyδ, hz⟩ => hxδ.not_gt ?_
    rcases hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rwa [← (hW.of_left_eq_right hTV h2 hxV hx h3).2]
    · rwa [hW.isPartOn_right.injOn ⟨hxV, hx⟩ ⟨hy, h2⟩ h3.symm]
  · -- late times
    have ha : 0 ≤ max a 0 := le_max_right _ _
    refine ⟨δ * Real.exp (-2 * (max a 0 + 2)), by positivity, fun x hx => ?_⟩
    have h2 : δ * Real.exp (-2 * (max a 0 + 2)) < δ :=
      mul_lt_of_lt_one_right hδ (Real.exp_lt_one_iff.2 (by linarith))
    have h3 (z) (hz : -h x ∈ slitPlane ∧ l x = z ∨ h x ∈ slitPlane ∧ r x = z) : a < t z := by
      obtain ⟨p, hp, rfl⟩ := (hW.slitTube_image hδ hΨ
        (B := {w | ‖w‖ < δ * Real.exp (-2 * (max a 0 + 2))}) fun w hw => hw.trans h2).superset
          ⟨x, hV x (hx.trans h2), hx, hz⟩
      rw [mem_ofPred_eq, mem_ofPred_eq, norm_slitRoot_sq hδ] at hp
      have h4 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left hp hδ.le)
      have h5 := htime.height 0 (p.1 - 2) p.2 (by linarith)
      rw [hΦ] at h5
      simp only [sub_add_cancel] at h5
      rw [h5]
      linarith [le_max_left a 0]
    exact ⟨fun h => h3 _ (.inl ⟨h, rfl⟩), fun h => h3 _ (.inr ⟨h, rfl⟩)⟩

end Piece.IsSlitSum

end FurtherProofs.PropertyP
