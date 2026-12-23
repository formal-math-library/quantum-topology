/-
The strings of a string link over the disc form a smooth string link.
-/
import Canon.Knot.DiscStringLink.Milnor
import Canon.Lemmas.Knot.DiscStringLink.LinkHomotopy

/-!
# String links over the disc as smooth string links

The curves of a string link in vertical position are a smooth string link in the sense of
`DiscStringLink.IsSmoothStringLink`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace DiscStringLink

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- The curves of a string link over the disc are smooth. -/
theorem contDiff_curve (γ : DiscStringLink p) (i : Fin n) : ContDiff ℝ ∞ (γ.curve i) :=
  ((contMDiff_subtype_val.comp (γ.contMDiff_strand i)).contDiff).prodMk (γ.contDiff_height i)

/-- The strings of a string link over the disc are immersed: their velocity does not vanish. -/
theorem deriv_curve_ne_zero (γ : DiscStringLink p) (i : Fin n) (s : ℝ) :
    deriv (γ.curve i) s ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ (γ.curve i) s := (γ.contDiff_curve i).differentiable (by simp) s
  have hf : DifferentiableAt ℝ (fun t => (γ.strand i t : ℂ)) s := hd.fst
  have hg : DifferentiableAt ℝ (γ.height i) s := hd.snd
  have hp : deriv (γ.curve i) s = (deriv (fun t => (γ.strand i t : ℂ)) s, deriv (γ.height i) s) :=
    ((hf.hasDerivAt.hasFDerivAt.prodMk hg.hasDerivAt.hasFDerivAt).hasDerivAt).deriv.trans (by simp)
  rw [hp] at h0
  obtain ⟨hf0, hg0⟩ : deriv (fun t => (γ.strand i t : ℂ)) s = 0 ∧ deriv (γ.height i) s = 0 :=
    Prod.mk.inj h0
  refine (γ.velocity_ne_zero i s).elim (fun h => h ?_) fun h => h hg0
  refine HasMFDerivAt.mfderiv ⟨(γ.contMDiff_strand i).continuous.continuousAt, ?_⟩
  have h1 : HasFDerivAt (fun t => (γ.strand i t : ℂ)) (0 : ℝ →L[ℝ] ℂ) s := by
    have := hf.hasDerivAt.hasFDerivAt
    rw [hf0] at this
    simpa using this
  exact h1.hasFDerivWithinAt

/-- The curves of a string link over the disc are a smooth string link. -/
theorem isSmoothStringLink_curve (γ : DiscStringLink p) :
    IsSmoothStringLink (centres p) γ.curve :=
  ⟨fun i => (γ.contDiff_curve i).contDiffOn, fun i s hs => by
      rw [((γ.contDiff_curve i).differentiable (by simp) s).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs)]
      exact γ.deriv_curve_ne_zero i s,
    fun i => ⟨γ.curve_zero i, γ.curve_one i⟩,
    fun i s hs => ⟨(γ.strand i s).2, γ.height_mem_Ioo i hs.1 hs.2⟩,
    fun i j s _ t _ e => γ.eq_of_eq (Subtype.ext (congrArg Prod.fst e)) (congrArg Prod.snd e)⟩

end DiscStringLink

end
