/-
Families on a part between walls which are the given equations on a set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ClockCube
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.DataOff

/-!
# Families which are given on a set

Let a set in a part between walls be far away from the walls.  Where the equations are the given
ones on this set, their terms live on the rest of the part.  The metrics of clocks are the given one
away from the walls in between.

## Main results

* `FurtherProofs.Orbifold.WallPart.livesOn_of_isIn`: the terms live away from the set.
* `FurtherProofs.Orbifold.IsClockCube.toFun_eq_one`: the metrics of the clocks.
-/

open scoped Manifold
open Set Manifold
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Ends SingularCube

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- The regular points of an end are those of its slice. -/
theorem QuaternionBundle.EndAt.lift_mem_regular_of {N : SliceDatum J} {ε : ℝ} (e : F.EndAt N ε)
    {p : ℝ × N.Slice} (hp : 0 < ε * p.1) (h : lift (e.map p) ∈ (regular : Set (Cover I M))) :
    lift p.2 ∈ (regular : Set (Cover J N.Slice)) :=
  ((e.isIdentification.toIsIdentification.isPositive.lift_mem_regular_iff
    ((e.mem_source_map p).2 hp)).1 h).2

end End

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

namespace WallPart

variable {κ : Type} {N : κ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ}
  {X : WallPart w ε} {O C : Set M}

/-- The metrics of clocks only change one direction against each other. -/
theorem HasClock.isStraight_relative [T2Space M] {t θ θ' : M → ℝ} {G G' : X.frame.Stretch}
    (h : X.HasClock t θ G) (h' : X.HasClock t θ' G') (x : X.part) :
    IsStraight ((G.relative G').toFun x) := by
  obtain ⟨A, hA, hAG⟩ := h
  obtain ⟨A', hA', hAG'⟩ := h'
  have h1 : (G.relative G').toFun x = (A.relative A').toFun x := by
    show G'.toFun x * (G.toFun x)⁻¹ = A'.toFun x * (A.toFun x)⁻¹
    rw [hAG, hAG']
  exact h1 ▸ (hA.relative hA').isStraight (mem_univ _)

/-- Points away from the walls are not on the ends. -/
theorem time_le_zero (hr : 0 ≤ r) (hO : ∀ x ∈ O, ∀ k, x ∉ (w k).core) {x : X.part}
    (hx : (x : M) ∈ O) : X.ends.time x ≤ 0 := by
  by_contra! h
  obtain ⟨k, q, hq, rfl⟩ := X.ends.isEndSystem.exists_map_eq h
  exact hO _ hx k (X.isPiece.mem_core k hr ((X.ends.endAt k).map.map_source hq))

variable (hO : ∀ x : X.part, (x : M) ∈ O → X.ends.time x ≤ 0)
include hO

/-- Closed sets away from the walls are compact. -/
theorem isCompact_preimage [Finite κ] (hC : IsClosed C) (hCO : C ⊆ O) :
    IsCompact {x : X.part | (x : M) ∈ C} :=
  (X.ends.isEndSystem.isCompact_le 0).of_isClosed_subset (hC.preimage continuous_subtype_val)
    fun x hx => hO x (hCO hx)

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Q : Family X.bundle Λ}

/-- **The terms of a family** which is given on a set live away from this set.  On the set, and on
the ends, the metrics are the given one. -/
theorem livesOn_of_isIn (hQ : Q.IsIn X.ends X.late (X.dataOff O)) :
    X.bundle.LivesOn {x : X.part | (x : M) ∈ O}ᶜ Q.fixedTerm.toFun ∧
      (∀ l, X.bundle.LivesOn {x : X.part | (x : M) ∈ O}ᶜ (Q.term l)) ∧
      ∀ l, ∀ x : X.part, (x : M) ∈ O ∨ 0 < X.ends.time x → (Q.metric l).toFun x = 1 := by
  have h1 : ((1 : X.frame.Stretch), X.late.toFun) ∈ X.ends.lateData 1 :=
    ⟨fun _ _ => rfl, fun _ _ hx => X.late.eq_zero fun h => (X.isLateTerm.le_time _ h).not_gt hx,
      X.isLateTerm.isLate⟩
  exact ⟨hQ.fixedTerm_eq ▸ (livesOn_of_mem_lateData h1 one_pos).mono fun x hx h =>
      (hO x h).not_gt (one_pos.trans_le hx), fun l => (hQ.mem l).2, fun l x hx =>
    hx.elim (fun hx => (hQ.mem l).1.2 x (.inr hx)) (eq_one_of_mem_layeredData (hQ.mem l).1.1)⟩

end WallPart

variable {n m : ℕ} {S : (Fin n → Fin (m + 1)) → FloerSlice} {B : Set (Fin n → Fin (m + 1))}
  {K : ∀ v : B, Wall F (S v).datum r} {t : M → ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
  {q : (Fin n → Fin (m + 1)) → M → ℝ} {L : Slab r}

/-- **The metrics of the clocks** are the given one away from the walls in between. -/
theorem IsClockCube.toFun_eq_one [T2Space M] (h : IsClockCube t g q K) (hf : L.IsNeckClock g f)
    {v u : B} {p : Passage (K v) (K u)} {l : Times (changes v.1 u.1)} {Q : p.frame.Stretch}
    (hQ : p.HasClock t (cubeClock t f q v u l) Q) {x : p.part}
    (hx : ∀ w, u < w → w < v → (x : M) ∉ (K w).core) : Q.toFun x = 1 := by
  obtain ⟨G, hG, hGQ⟩ := hQ
  refine (hGQ x).trans (hG.toFun_eq_one (mem_univ _) fun i => h.frameDeriv_cubeClock_eq hf
    (fun w hw => ?_) l i)
  have hw' := Finset.mem_Ioo.1 hw
  have h1 := hx ⟨w, h.mem_of_mem_Ioo hw⟩ hw'.1 hw'.2
  rwa [h.core_eq, mem_ofPred_eq, not_le] at h1

end FurtherProofs.Orbifold
