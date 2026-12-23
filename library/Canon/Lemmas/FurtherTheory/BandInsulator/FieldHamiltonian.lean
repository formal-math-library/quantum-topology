import Canon.Lemmas.BandInsulator.ReducedIso
import Canon.Lemmas.FurtherTheory.BandInsulator.Flattening

/-!
# Fields of Hamiltonians on a system

A Hamiltonian is determined by its field on the band, and the field of the Hamiltonian of a
gapped field is that field; so the flattened Hamiltonian commutes with the given one and the
segment between them keeps the gap.

## Main definitions

* `FurtherTheory.BandInsulator.flatten`: the Hamiltonian whose field is the sign of the field.

## Main results

* `FurtherTheory.BandInsulator.exists_flattening`: every gapped system is deformed, through the
  linear segment, into one whose Hamiltonian squares to one.
-/

noncomputable section

open KTheory Matrix AltlandZirnbauer
open scoped InnerProductSpace

namespace FurtherTheory.BandInsulator

open FreeFermion (cj sgn)

variable {d : ℕ} {σ : LatticeSymmetry d} {S : LatticeSystem σ}
  {h : σ.twist.space → Matrix (Fin S.rank) (Fin S.rank) ℂ}

variable (S) in
/-- The map that reads a lattice function in the system, as a continuous linear map. -/
def toSpaceL : σ.LatticeSpace S.rank →L[ℂ] S.space :=
  ⟨{ toFun := S.toSpace
     map_add' := S.toSpace_add
     map_smul' := S.toSpace_smul }, S.continuous_toSpace⟩

/-- The field of the Hamiltonian of a field is that field. -/
theorem field_ofField (hh : S.bandFrame.IsGapped h) (χ : σ.Torus) :
    (ofField S hh).field χ = h χ :=
  DFunLike.congr_fun (σ.mulOp_injective (a₁ := (ofField S hh).field) (a₂ := hh.symbol)
    (ContinuousLinearMap.ext fun f => by
      rw [← (ofField S hh).inFrame_op]
      show S.frame (fieldOp S hh (S.toSpace f)) = _
      rw [frame_fieldOp, S.frame_toSpace, mulOp_projOp S])) χ

/-- Hamiltonians with one operator are equal. -/
theorem hamiltonian_ext {H K : S.Hamiltonian} (e : H.op = K.op) : H = K := by
  cases H
  cases K
  cases e
  rfl

/-- In the frame a Hamiltonian is the multiplier of its field. -/
lemma frame_op (H : S.Hamiltonian) (v : S.space) :
    S.frame (H.op v) = σ.mulOp H.field (S.frame v) := by
  rw [← H.inFrame_op, S.toSpace_frame]

/-- A Hamiltonian is determined by its field. -/
theorem hamiltonian_ext_field {H K : S.Hamiltonian} (e : ∀ χ, H.field χ = K.field χ) : H = K :=
  hamiltonian_ext <| ContinuousLinearMap.ext fun v => S.frame.injective <| by
    rw [frame_op, frame_op, ContinuousMap.ext e]

/-- Fields multiply as the operators compose. -/
theorem op_op_eq_self {H : S.Hamiltonian} (hs : ∀ χ, H.field χ * H.field χ = S.projMatrix χ)
    (v : S.space) : H.op (H.op v) = v := by
  refine S.frame.injective ?_
  rw [frame_op, frame_op, ← ContinuousLinearMap.comp_apply,
    σ.mulOp_comp H.field H.field S.projMatrix (fun χ => (hs χ).symm), ← S.projOp_eq,
    S.projOp_frame]

/-- Conversely an involution has a field squaring to the projection. -/
theorem field_sq_of_op {H : S.Hamiltonian} (hH : ∀ v, H.op (H.op v) = v) (χ : σ.Torus) :
    H.field χ * H.field χ = S.projMatrix χ := by
  let L : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => H.field χ * H.field χ, H.field.continuous.matrix_mul H.field.continuous⟩
  refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := L) (a₂ := S.projMatrix)
    (ContinuousLinearMap.ext fun f => ?_)) χ
  rw [← σ.mulOp_comp H.field H.field L (fun _ => rfl), ContinuousLinearMap.comp_apply,
    ← H.inFrame_op f, ← frame_op, hH, S.frame_toSpace, S.projOp_eq]

/-- The flattened Hamiltonian: the one whose field is the sign of the field. -/
def flatten (H : S.Hamiltonian) : S.Hamiltonian :=
  ofField S H.isGapped_field.isSign_flatField.isGapped

/-- The flattened Hamiltonian squares to one. -/
theorem flatten_flatten_apply (H : S.Hamiltonian) (v : S.space) :
    (flatten H).op ((flatten H).op v) = v :=
  op_op_eq_self (fun χ => by
    rw [flatten, field_ofField]
    exact H.isGapped_field.flatField_sq χ) v

/-- The flattened Hamiltonian commutes with the original one. -/
theorem flatten_comm (H : S.Hamiltonian) (v : S.space) :
    (flatten H).op (H.op v) = H.op ((flatten H).op v) := by
  let L : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => (flatten H).field χ * H.field χ,
      (flatten H).field.continuous.matrix_mul H.field.continuous⟩
  refine S.frame.injective ?_
  rw [frame_op, frame_op, frame_op, frame_op, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply, σ.mulOp_comp _ _ L (fun _ => rfl),
    σ.mulOp_comp H.field (flatten H).field L fun χ => by
      show (flatten H).field χ * H.field χ = H.field χ * (flatten H).field χ
      rw [flatten, field_ofField]
      exact H.isGapped_field.flatField_comm χ]

/-- The Hamiltonian at the parameter `t` of the segment to the flattened one. -/
def segment (H : S.Hamiltonian) (t : unitInterval) : S.Hamiltonian :=
  ofField S (H.isGapped_field.isGapped_segment t)

/-- The segment is the linear interpolation of the operators. -/
theorem segment_op (H : S.Hamiltonian) (t : unitInterval) :
    (segment H t).op = (1 - (t : ℝ) : ℂ) • H.op + ((t : ℝ) : ℂ) • (flatten H).op := by
  refine ContinuousLinearMap.ext fun v => S.frame.injective ?_
  have e : (segment H t).field =
      (1 - (t : ℝ) : ℂ) • H.field + ((t : ℝ) : ℂ) • (flatten H).field := by
    ext1 χ
    simp only [segment, flatten, ContinuousMap.add_apply, ContinuousMap.smul_apply, field_ofField]
  rw [frame_op, e, σ.mulOp_add, σ.mulOp_smul, σ.mulOp_smul]
  simp only [_root_.add_apply, _root_.smul_apply, map_add, map_smul, ← frame_op]

/-- A system is deformed into its flattening, through the linear segment. -/
theorem homotopic_flatten (H : S.Hamiltonian) :
    (⟨S, H⟩ : GappedSystem σ).Homotopic ⟨S, flatten H⟩ := by
  refine ⟨S, segment H, ?_, ?_, ?_⟩
  · have hr : Continuous fun p : unitInterval × σ.twist.space => ((p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    exact continuous_ofField_op S _ (((continuous_const.sub hr).smul
      (H.field.continuous.comp continuous_snd)).add
      (hr.smul (H.isGapped_field.isSign_flatField.odd.continuous.comp continuous_snd)))
  · refine congrArg (GappedSystem.mk S) (hamiltonian_ext ?_)
    rw [segment_op]
    simp
  · refine congrArg (GappedSystem.mk S) (hamiltonian_ext ?_)
    rw [segment_op]
    simp

/-- **Spectral flattening.** Every gapped system is homotopic to one on the same system whose
Hamiltonian is an involution commuting with the given one, along the linear segment between the
two, every point of which keeps the gap. -/
theorem exists_flattening (P : GappedSystem σ) :
    ∃ F : P.system.Hamiltonian, (∀ v, F.op (F.op v) = v) ∧
      (∀ v, F.op (P.hamiltonian.op v) = P.hamiltonian.op (F.op v)) ∧
      (∀ t : unitInterval, IsUnit ((1 - (t : ℝ) : ℂ) • P.hamiltonian.op + ((t : ℝ) : ℂ) • F.op)) ∧
      P.Homotopic ⟨P.system, F⟩ :=
  ⟨flatten P.hamiltonian, flatten_flatten_apply _, flatten_comm _,
    fun t => segment_op _ t ▸ (segment _ t).isUnit, homotopic_flatten _⟩

end FurtherTheory.BandInsulator

end
