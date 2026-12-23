/-
Rows of discs with signs, each disc hanging at the last puncture of the one before it.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscNests
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CutSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.LevelFields
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Row

/-!
# Rows of discs with signs

Each disc of a row has a sign, for operators at its ends.  Where a disc hangs, these are the same
for both discs.  For discs near the row the equations of its discs tell the symmetries apart as on
these discs themselves.

## Main definition

* `KnotContact.IsSignedRow`: a row of discs with signs.

## Main results

* `KnotContact.IsSignedRow.tendsto_det`: the equations of the discs on symmetries.

Role: lemma.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {ν : Type*} {m K : ℕ}

/-- A row of discs with the signs `σ i`, for the operators `C₀ i` at infinity and `C i a` at the
punctures.  Each disc hangs at the last puncture of the one before it. -/
structure IsSignedRow (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ν)
    (N : Phase → Phase) (W : Fin (m + 1) → RowDisc ν) (r : Fin (m + 1) → Vec)
    (r' : ∀ i, Fin (W i).arity → Vec) (C₀ : Fin (m + 1) → EndOperator)
    (C : ∀ i, Fin (W i).arity → EndOperator) (σ : Fin (m + 1) → ℤˣ) : Prop where
  isSetting : IsSetting 𝒯 L R V
  isRetraction : IsRetraction L N
  exists_exponent : ∀ i, ∃ κ : ℝ, 0 < κ * V.action i ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
    V.map i (a * z) = scaleFibre (a ^ κ) (V.map i z)
  isTame : ∀ i, (W i).target.IsTame L ∧ (W i).target.SpansVelocities L
  isEndDisc : ∀ i, (W i).disc.target ∈ 𝒯 ∧
    IsEndDisc (W i).disc.target L R V (W i).disc.point (W i).top (W i).ends (W i).disc.map
  isSpread : ∀ i, (W i).disc.IsSpread ∧ StrictMono (W i).disc.point
  isSigned : ∀ i, 1 < (W i).dim ∧ (W i).disc.IsSigned (W i).target (r i) (C₀ i) (C i) (σ i)
  isCap : ∀ i, (C₀ i).IsCap (r i) ∧ ∀ a, (C i a).IsCap (r' i a)
  pos : ∀ i : Fin m, 0 < (W i.castSucc).arity
  link : ∀ (i : Fin m) (a : Fin (W i.castSucc).arity), (a : ℕ) + 1 = (W i.castSucc).arity →
    C i.castSucc a = C₀ i.succ ∧ r' i.castSucc a = r i.succ ∧
      (W i.castSucc).ends a = (W i.succ).top

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ν} {N : Phase → Phase}
  {W : Fin (m + 1) → RowDisc ν} {r : Fin (m + 1) → Vec} {r' : ∀ i, Fin (W i).arity → Vec}
  {C₀ : Fin (m + 1) → EndOperator} {C : ∀ i, Fin (W i).arity → EndOperator} {σ : Fin (m + 1) → ℤˣ}
  {T : Target} {s : Fin K → Σ i, Fin (W i).arity} {F : FramedTarget} {x : ℕ → Fin K → ℝ}
  {u : ℕ → ℂ → Phase} {c y t : ℕ → Fin (m + 1) → ℝ} {w : ℕ → Fin m → ℝ}
  {b : ℕ → ∀ i, Fin (W i).arity → ℝ} {v : ℕ → Fin (m + 1) → ℂ → Vec}

/-- The equations of the discs of a signed row tell their symmetries apart. -/
theorem IsSignedRow.det_ne_zero (h : IsSignedRow 𝒯 L R V N W r r' C₀ C σ) (i : Fin (m + 1)) :
    (Matrix.of fun a b => (W i).disc.read (W i).target a
      ((W i).target.symmetries (W i).disc.point (W i).disc.map (W i).dim b)).det ≠ 0 := by
  obtain ⟨α, hα⟩ := h.isSetting.exists_isConicMap h.exists_exponent
  have hκ (i : ν) : α i ≠ 0 ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map i (a * z) = scaleFibre (a ^ α i) (V.map i z) :=
    ⟨left_ne_zero_of_mul (hα i).1.ne', (hα i).2.map_mul⟩
  exact ((h.isSigned i).2.exists_cutProblem (zero_lt_one.trans (h.isSigned i).1) h.isSetting
    (h.isTame i).1 (h.isTame i).2 (h.isEndDisc i).1 (h.isSpread i).2 (h.isEndDisc i).2
    (κ := fun o => α (o.elim (W i).top (W i).ends)) (fun a => hκ ((W i).ends a)) (h.isCap i).1
    (h.isCap i).2).1

/-- Near a row the equations of its discs tell the symmetries apart as on these discs. -/
theorem IsSignedRow.tendsto_det (h : IsSignedRow 𝒯 L R V N W r r' C₀ C σ) (hF : F.IsComplex)
    (hu : IsNearRow T L R V W s F x u c y t w b)
    (hv : ∀ i, ∀ z ∈ (W i).disc.readPoints, Tendsto (fun n => v n i z) atTop (𝓝 0))
    (i : Fin (m + 1)) :
    Tendsto (fun n => (Matrix.of fun a b => (W i).disc.levelForm N (W i).target (v n i) (u n)
      (t n i) (y n i) (c n i) a (F.levelSymmetries (x n) (u n) (t n i) (y n i) (W i).dim b)).det)
        atTop (𝓝 (Matrix.of fun a b => (W i).disc.read (W i).target a
          ((W i).target.symmetries (W i).disc.point (W i).disc.map (W i).dim b)).det) := by
  refine (hu.level i).tendsto_det hF (h.isTame i).1 h.isSetting h.isRetraction hu.acs_eq
    hu.strictMono hu.isEndDisc (h.isSpread i).1 (h.isSpread i).2 (h.isEndDisc i).1
    (h.isSigned i).2.acs_eq (h.isEndDisc i).2 (fun z hz => ?_) (hv i)
  have him : 0 < z.im := by
    obtain ⟨j, hj⟩ := MarkedDisc.mem_readPoints.1 hz
    exact ((h.isSpread i).1.form_mem j z hj).1
  have h1 : ∀ᶠ n in atTop, ∀ j : Fin m, t n j.succ / w n j * ‖z‖ ≤ 1 := eventually_all.2 fun j => by
    have h2 := (hu.tendsto_radius j).1.mul_const ‖z‖
    rw [zero_mul] at h2
    exact h2.eventually_le_const one_pos
  filter_upwards [h1, eventually_all.2 fun j => (hu.tendsto_radius j).2.eventually_le_const him]
    with n h1 h2
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · subst hj
    have h3 := h1 j
    rwa [div_mul_eq_mul_div, div_le_one (hu.radius_pos n j)] at h3
  · subst hj
    have h3 := ((hu.level j.castSucc).pos n).1
    refine ((div_le_iff₀ h3).1 (h2 j)).trans ((mul_comm _ _).trans_le ?_)
    simpa using Complex.im_le_norm (y n j.castSucc + t n j.castSucc * z - y n j.succ)

end KnotContact

end
