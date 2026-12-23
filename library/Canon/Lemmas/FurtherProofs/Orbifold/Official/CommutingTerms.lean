/-
Terms over bifolds with ends which commute with the symmetries.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Slicewise
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Turns

/-!
# Terms which commute with automorphisms

A term of the equation over a bifold with cylindrical ends is a field of one-forms on the space of
connections of each slice.  If these fields commute with automorphisms of the slices, then the term
commutes with all automorphisms of the bundle over the orbifold whose slices far out are such ones.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.IsTermOf.isSlicewise`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb
open GaugeAnalysis (isOneForm_sub)
open FurtherProofs.InstantonKnot (formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Slice

variable {N : BifoldSlice} {v : FrameOneForm N.atlas → FrameOneForm N.atlas}
  {C : FrameOneForm N.atlas} {σ : FrameZeroForm N.atlas}

/-- The field `v` of one-forms on the space of connections, over the orbifold. -/
private def field (v : FrameOneForm N.atlas → FrameOneForm N.atlas)
    (a : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  toForm N.metric N.convex_domain
    (v (N.form + ofForm N.metric N.convex_domain N.bundle a))

private theorem field_toForm (hC : N.bundle.IsConnection C) :
    field v (toForm N.metric N.convex_domain (C - N.form)) =
      toForm N.metric N.convex_domain (v C) := by
  rw [field, ofForm_toForm _ _ (isOneForm_sub hC N.isConnection), add_sub_cancel]

/-- It commutes with the automorphisms with which `v` commutes. -/
private theorem keeps_field (hσ : N.bundle.IsBundleIso N.bundle σ)
    (hv : ∀ C, N.bundle.IsConnection C → N.bundle.IsOneForm (v C))
    (hvσ : ∀ {C C'}, N.bundle.IsConnection C → N.bundle.IsConnection C' → Carries σ C C' →
      ∀ i, ∀ x ∈ N.atlas.domain i, ∀ μ, v C' i x μ * σ i x = σ i x * v C i x μ)
    {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hc : N.quaternions.IsTurn N.quaternions (turn σ) c) : hc.Keeps (field v) := fun a ha y => by
  obtain ⟨C, hC, rfl⟩ : ∃ C, N.bundle.IsConnection C ∧
      toForm N.metric N.convex_domain (C - N.form) = a :=
    ⟨_, isConnection_add_ofForm _ N.isOriented _ N.isConnection ha,
      toForm_add_ofForm_sub _ N.isOriented _ N.isConnection ha⟩
  obtain ⟨C', hC', h1⟩ := exists_isConnection_carries hσ hC
  have h2 := carry_toForm N.metric N.isOriented N.convex_domain N.isConnection hσ hC' hC h1
  rw [hc.carry_eq (isTurn_turn N.metric N.isOriented N.convex_domain N.isConnection hσ) ha, h2,
    field_toForm hC', field_toForm hC]
  refine PiLp.ext fun j => ?_
  rw [formMap_one_apply]
  exact (LinearIsometryEquiv.eq_symm_apply _).2
    (turn_toForm _ _ hσ (hv _ hC') (hvσ hC' hC h1) y j)

end Slice

namespace BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  {m : D.Model ho hA S δ} {Q : (Bifold A → FormSpace) → Bifold A → FormSpace}
  {V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}
  {𝔗 : ∀ e, Set (FrameZeroForm (N e).atlas)}
  {G : ∀ e, Subgroup ((N e).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- **Terms which commute with automorphisms of the slices** are given slice by slice over the
orbifold. -/
theorem IsTermOf.isSlicewise (hδ : 0 ≤ δ) (hQ : m.IsTermOf Q V)
    (hV : ∀ e t C, (N e).bundle.IsConnection C → (N e).bundle.IsOneForm (V e t C))
    (h𝔗 : ∀ e, ∀ σ ∈ 𝔗 e, (N e).bundle.IsBundleIso (N e).bundle σ)
    (hG : ∀ e, ∀ u ∈ G e, ∃ σ ∈ 𝔗 e, Official.turn σ = u)
    (hVσ : ∀ e t, ∀ σ ∈ 𝔗 e, ∀ {C C'}, (N e).bundle.IsConnection C →
      (N e).bundle.IsConnection C' → Carries σ C C' → ∀ i, ∀ x ∈ (N e).atlas.domain i, ∀ μ,
        V e t C' i x μ * σ i x = σ i x * V e t C i x μ) : m.ends.IsSlicewise G Q where
  eq_zero {A x} hA hx := by
    obtain ⟨B, hB, rfl⟩ := m.exists_read_sub_eq hA
    exact (hQ B hB).1 x hx
  exists_eq e t ht := by
    refine ⟨field (V e (D.time δ e t)), fun u hu c hc => ?_, fun A hA y => ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := hG e u hu
      exact keeps_field (h𝔗 e σ hσ) (hV e _) (hVσ e _ σ hσ) hc
    · obtain ⟨B, hB, rfl⟩ := m.exists_read_sub_eq hA
      have hC := ((D.isPiece e).isConnection_slicePart (D.isPullBack e) (t := D.time δ e t) (by
        show ρ e < _
        rw [D.sign_mul_time]
        linarith) hB).2
      rw [m.slice_read_sub hB e ht, field_toForm hC]
      exact (hQ B hB).2 e (t, y) ht

end BifoldEnds.Model

end FurtherProofs.Orbifold.Official
