import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Lifts of convergent sequences of `PGL_m(ℝ)`

Along any filter, a convergent family in `PGL_m(ℝ)` has a family of lifts to `GL_m(ℝ)` that
converges to any given lift of its limit: normalise one entry.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_lifts_tendsto`.
-/

open Matrix FockGoncharov Filter Topology
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- Multiplying by a scalar matrix multiplies every entry. -/
theorem coe_scalar_mul_apply (c : ℝˣ) (B : GL (Fin m) ℝ) (a b : Fin m) :
    ((GeneralLinearGroup.scalar (Fin m) c * B : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) a b =
      c * (B : Matrix (Fin m) (Fin m) ℝ) a b := by
  simp [GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.diagonal_mul]

/-- **Lifts converge**: a family converging in `PGL_m(ℝ)` to the class of `A` has lifts converging
to `A`. -/
theorem exists_lifts_tendsto {ι : Type*} {l : Filter ι} {p : ι → RealPGL m} {A : GL (Fin m) ℝ}
    (h : Tendsto p l (𝓝 (A : RealPGL m))) :
    ∃ B : ι → GL (Fin m) ℝ, (∀ i, (B i : RealPGL m) = p i) ∧ Tendsto B l (𝓝 A) := by
  suffices ∃ s : RealPGL m → GL (Fin m) ℝ,
      (∀ q, (s q : RealPGL m) = q) ∧ Tendsto (fun B : GL (Fin m) ℝ => s B) (𝓝 A) (𝓝 A) by
    obtain ⟨s, hs, hlim⟩ := this
    refine ⟨fun i => s (p i), fun i => hs _, Tendsto.comp ?_ h⟩
    rw [QuotientGroup.nhds_eq, tendsto_map'_iff]
    exact hlim
  rcases isEmpty_or_nonempty (Fin m) with he | ⟨⟨a⟩⟩
  · refine ⟨Quotient.out, Quotient.out_eq', ?_⟩
    simp only [Subsingleton.elim _ A]
    exact tendsto_const_nhds
  obtain ⟨b, hb⟩ : ∃ b, (A : Matrix (Fin m) (Fin m) ℝ) a b ≠ 0 := by
    by_contra! hz
    exact (GeneralLinearGroup.det A).ne_zero
      (by simpa using Matrix.det_eq_zero_of_row_eq_zero a hz)
  let u : GL (Fin m) ℝ → ℝˣ := fun B =>
    if hB : (B : Matrix (Fin m) (Fin m) ℝ) a b = 0 then 1
    else Units.mk0 ((A : Matrix (Fin m) (Fin m) ℝ) a b / (B : Matrix (Fin m) (Fin m) ℝ) a b)
      (div_ne_zero hb hB)
  let g : GL (Fin m) ℝ → GL (Fin m) ℝ := fun B => GeneralLinearGroup.scalar (Fin m) (u B) * B
  have hc : ∀ r : ℝˣ, GeneralLinearGroup.scalar (Fin m) r ∈ Subgroup.center (GL (Fin m) ℝ) :=
    fun r => by rw [GeneralLinearGroup.center_eq_range_scalar]; exact ⟨r, rfl⟩
  refine ⟨fun q => g q.out, fun q => ?_, ?_⟩
  · rw [show ((g q.out : GL (Fin m) ℝ) : RealPGL m) = (q.out : RealPGL m) by
      rw [show g q.out = _ * q.out from rfl, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff _).2 (hc _), one_mul]]
    exact Quotient.out_eq' q
  have hval : Continuous fun B : GL (Fin m) ℝ => (B : Matrix (Fin m) (Fin m) ℝ) a b :=
    Units.continuous_val.matrix_elem a b
  have hne : ∀ᶠ B : GL (Fin m) ℝ in 𝓝 A, (B : Matrix (Fin m) (Fin m) ℝ) a b ≠ 0 :=
    hval.continuousAt.eventually_ne hb
  have hu : Tendsto u (𝓝 A) (𝓝 1) := by
    rw [Units.isEmbedding_val₀.tendsto_nhds_iff, Units.val_one]
    refine Tendsto.congr' (hne.mono fun B hB => ?_)
      (div_self hb ▸ (tendsto_const_nhds.div hval.continuousAt hb))
    simp [u, hB]
  have hg : Tendsto g (𝓝 A) (𝓝 A) := by
    have := ((Continuous.units_map (Matrix.scalar (Fin m)).toMonoidHom
      (continuous_pi fun _ => continuous_id).matrix_diagonal).tendsto 1).comp hu
    simpa [g, Function.comp_def, GeneralLinearGroup.scalar] using this.mul tendsto_id
  refine hg.congr' (hne.mono fun B hB => ?_)
  -- another lift of the class of `B` is normalised to the same matrix
  obtain ⟨r, hr⟩ : ∃ r : ℝˣ, GeneralLinearGroup.scalar (Fin m) r * B =
      (B : RealPGL m).out := by
    obtain ⟨r, hr⟩ := (SetLike.ext_iff.1 GeneralLinearGroup.center_eq_range_scalar _).1
      (QuotientGroup.eq.1 (Quotient.out_eq' (B : RealPGL m)).symm)
    exact ⟨r, by rw [← Subgroup.mem_center_iff.1 (hc r) B, hr, mul_inv_cancel_left]⟩
  refine Units.ext (Matrix.ext fun x y => ?_)
  simp only [g, ← hr, coe_scalar_mul_apply, u, dif_neg hB,
    dif_neg (mul_ne_zero r.ne_zero hB), Units.val_mk0]
  field_simp

end GarsideBaxter.HigherTeichmuller
