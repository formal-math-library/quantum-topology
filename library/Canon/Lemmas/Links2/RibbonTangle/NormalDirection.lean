/-
Framed tangles with the same image and the same normal directions are isotopic.
-/
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Tangle.Category

/-!
# Framed tangles with the same normal directions

Of a framing only the directions normal to the tangle matter: two framed tangles in the same box
with the same oriented image, whose framing vectors at every point differ by a positive factor and
a multiple of the velocity, are isotopic with fixed end points.
-/

open Set
open scoped ContDiff

namespace Published2.RibbonTangle

/-- Framed tangles with the same oriented image and the same normal directions are isotopic. -/
theorem fixedEndIsotopic_of_normalDirection {a c : ℕ} {T T' : FramedTangleB a c}
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hoc : T.orientedCarrier = T'.orientedCarrier)
    (hfr : ∀ p ν ν', (p, ν) ∈ T.framing → (p, ν') ∈ T'.framing →
      ∃ l r : ℝ, ∃ v, 0 < l ∧ (p, v) ∈ T'.orientedCarrier ∧ ν' = l • ν + r • v) :
    T.FixedEndIsotopic T' := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := TangleB.isReparam_of_orientedCarrier_eq hw hh hoc
  have H : T.IsReparamOf T'.width T'.height T'.arc T'.circle
      (fun i t => T.arcFrame (σ.symm i) (φ (σ.symm i) t))
      (fun j t => T.circleFrame (τ.symm j) (ψ (τ.symm j) t)) :=
    ⟨σ, τ, φ, ψ, h.width_eq, h.height_eq,
      fun i => ⟨h.arc_diffeo i, h.arc_zero i, h.arc_one i, fun t ht => ⟨h.arc_eq i ht, by simp⟩⟩,
      fun j => ⟨h.circle_diffeo j, h.circle_add_one j, fun t => ⟨h.circle_eq j t, by simp⟩⟩⟩
  refine (FramedTangleB.isReparam_mkOfReparam T'.arc_contDiff (fun i =>
    (T.arcFrame_contDiff _).comp (h.arc_diffeo _).contDiff) ⟨T, H⟩ H).fixedEndIsotopic.trans
    (FramedTangleB.fixedEndIsotopic_of_eq_smul_add rfl (fun i t ht => ?_) fun j t => ?_)
  · have h0 : T.arc (σ.symm i) (φ (σ.symm i) t) = T'.arc i t := by
      rw [← h.arc_eq _ ht, Equiv.apply_symm_apply]
    obtain ⟨l, r, v, hl, hv, e⟩ := hfr (T'.arc i t) _ _ (Or.inl ⟨σ.symm i, φ (σ.symm i) t,
      (h.arc_diffeo _).mem_Icc (h.arc_zero _) (h.arc_one _) ht, Prod.ext h0.symm rfl⟩)
      (Or.inl ⟨i, t, ht, rfl⟩)
    obtain ⟨k, -, rfl⟩ := T'.exists_pos_smul_eq_of_mem_orientedCarrier
      (T'.mem_orientedCarrier_arc i ht one_pos) hv
    exact ⟨l, r * k, hl, e.trans (by rw [one_smul, smul_smul]; rfl)⟩
  · have h0 : T.circle (τ.symm j) (ψ (τ.symm j) t) = T'.circle j t := by
      rw [← h.circle_eq, Equiv.apply_symm_apply]
    obtain ⟨l, r, v, hl, hv, e⟩ := hfr (T'.circle j t) _ _
      (Or.inr ⟨τ.symm j, ψ (τ.symm j) t, Prod.ext h0.symm rfl⟩) (Or.inr ⟨j, t, rfl⟩)
    obtain ⟨k, -, rfl⟩ := T'.exists_pos_smul_eq_of_mem_orientedCarrier
      (T'.mem_orientedCarrier_circle j t one_pos) hv
    exact ⟨l, r * k, hl, e.trans (by rw [one_smul, smul_smul]; rfl)⟩

end Published2.RibbonTangle
