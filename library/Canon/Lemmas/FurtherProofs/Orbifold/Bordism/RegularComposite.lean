/-
Regular data on composites of bordisms over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.PairLimits
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RegularEnds

/-!
# Regular data on composites over orbifolds

If the data on the parts of a composite are regular, then so are the data on the composite for long
necks.

## Main results

* `FurtherProofs.Orbifold.Bordism.canBeJoined_of_isStretching`: connections on the parts can be
  joined.
* `FurtherProofs.Orbifold.Bordism.eventually_isRegularOver`: **the data on long necks** are
  regular.
-/

open scoped Manifold
open Filter Module Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮]

/-- Each part of a stratum of a bordism has points on the later ends. -/
theorem Model.exists_late_time_pos {ι κ κ' : Type} [Finite κ'] {N : ι → 𝒮} {N' : κ → 𝒮}
    {X : Bordism N N'} (m : X.Model) {K : κ' → SliceDatum (𝓡 3)} {ε : κ' → ℝ}
    {W : m.bundle.Ends K ε} (hW : W.time = m.ends.time) {a : ℝ} (ha : 0 ≤ a) (U : Set X.Space)
    (hU : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U) (hne : U.Nonempty) :
    ∃ y ∈ U, 0 < (W.late ha).time y :=
  (W.isShift_late ha).exists_time_pos (fun _ hU hne => hW ▸ m.exists_time_pos hU hne) U hU hne

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Finite η]
  [IsEmpty η'] {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮} {N₁' : κ₁ → 𝒮} {N₂' : κ₂ → 𝒮} {K : η → 𝒮} {K' : η' → 𝒮}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} {m₁ : L.Model} {m₂ : R.Model} {s : L.Space → ℝ}
  {s' : R.Space → ℝ} {ι : Type} {l : Filter ι} {ρ : ι → ℝ} {m : ι → X.Model}
  {Y : ∀ i, LongNeck m₁.frame s m₂.frame s' (m i).frame (ρ i)} {P' : Family m₁.bundle Unit}
  {P'' : Family m₂.bundle Unit} {Q : ∀ i, Family (m i).bundle (Unit × Unit)} {a : ℝ} {ha : 0 ≤ a}
  (h : LongNeck.IsStretching l Y (m₁.leftEnds.late ha) (m₂.rightEnds.late ha)
    (fun i => (m i).outerEnds.late ha) P' P'' Q (fun _ _ => ()) (fun _ _ => ())
      fun _ _ _ => ((), ()))
  (hP' : P'.IsRegularOver m₁.ends (fun _ _ => ()) univ 0)
  (hP'' : P''.IsRegularOver m₂.ends (fun _ _ => ()) univ 0)

include h hP' in
omit [Finite ι₂] [Finite κ₂] in
/-- The data on the first part are regular for the ends of a long neck. -/
theorem isRegularOver_leftEnds : P'.IsRegularOver (m₁.leftEnds.late ha) (fun _ _ => ()) univ 0 :=
  (m₁.isReindexed_leftEnds.isRegularOver hP').of_withLimits h.isCylindrical_left fun x =>
    ⟨x, (m₁.leftEnds.isShift_late ha).withLimits_eq x⟩

include h hP'' in
omit [Finite ι₁] [Finite κ₁] in
/-- The data on the second part are regular for the ends of a long neck. -/
theorem isRegularOver_rightEnds : P''.IsRegularOver (m₂.rightEnds.late ha) (fun _ _ => ()) univ 0 :=
  (m₂.isReindexed_rightEnds.isRegularOver hP'').of_withLimits h.isCylindrical_right fun x =>
    ⟨x, (m₂.rightEnds.isShift_late ha).withLimits_eq x⟩

variable [l.NeBot]

include h in
omit [Finite η] in
/-- **Connections on the parts** of a composite can be joined. -/
theorem canBeJoined_of_isStretching (b : L.Space → FormSpace) (b' : R.Space → FormSpace) :
    (m₁.leftEnds.late ha).CanBeJoined (m₂.rightEnds.late ha) b b' := by
  obtain ⟨i⟩ := l.nonempty_of_neBot
  exact (Y i).canBeJoined ((m i).exists_late_time_pos (W := (m i).outerEnds) rfl ha)
    (h.joinsEnds i) (h.hasOuterEnds i) b b'

include h hP' hP'' in
/-- **On long necks the data are regular.** -/
theorem eventually_isRegularOver (hS : ∀ N : 𝒮, (datum N).IsMorse) (h0 : 0 < indexStep 𝒮)
    (hQ : ∀ i, (Q i).IsCylindrical ((m i).outerEnds.late ha)) :
    ∀ᶠ i in l, (Q i).IsRegularOver (m i).ends (fun _ _ => ((), ())) univ 0 := by
  have h3 : finrank ℝ Unit < indexStep 𝒮 := finrank_zero_of_subsingleton.trans_lt h0
  have h4 := h.eventually_isRegularOver (fun k => hS (K k)) (fun k => hS (Sum.elim N₁ N₁' k))
    (fun k => hS (Sum.elim N₂ N₂' k)) L.hasIndexStep R.hasIndexStep
    (m₁.exists_late_time_pos rfl ha) (m₂.exists_late_time_pos rfl ha) h3 h3
    (isRegularOver_leftEnds h hP') (isRegularOver_rightEnds h hP'')
    (canBeJoined_of_isStretching h) hQ
  refine h4.mono fun i hi => ?_
  rw [univ_prod_univ] at hi
  have h5 := (m i).isReindexed_ends
  exact hi.of_withLimits (h5.isCylindrical ((hQ i).of_late ha)) fun x => ⟨h5.limits x,
    (h5.withLimits_eq (h5.heq_limits x)).trans
      (((m i).outerEnds.isShift_late ha).withLimits_eq _).symm⟩

end FurtherProofs.Orbifold.Bordism
