/-
Isomorphisms of paths carry the signs of trajectories along.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.Supplements.Monopole.GluingSign
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowPaths

/-!
# Signs of trajectories and isomorphisms

A linear isomorphism of paths commutes with the translations of time, carries one complex structure
to another one, and the equations along one path in the blow-up to those along another one, which
may belong to other data.  Then the two paths have the same sign, for borders which are carried
along.

## Main definition

* `FurtherTheory.CarriesPath he u q he' u' q' φ γ γ'`: the isomorphism `φ` is of this kind.

## Main results

* `FurtherTheory.CarriesPath.isFraming_iff`: framings are carried along.
* `FurtherTheory.CarriesPath.relSign_transport`: relative signs are carried along.
* `FurtherTheory.CarriesPath.spareSign_transport`: so are the unknowns that framings do not need.
* `FurtherTheory.CarriesPath.isGluingSign_iff`: **signs are carried along**.
-/

open Set Manifold MonopoleFloer
open FarTopology.InstantonClosed (BorderEquiv)
open FloerAnalysis.Orientation (isFraming_congr relSign_congr transportSign_congr)
open Supplements (IsGluingSign)
open SingularInstanton (Border relSign TransportSign)
open FurtherProofs.MonopoleKnot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- A border which is carried along an isomorphism and back. -/
theorem transport_symm {X : Type*} [AddCommGroup X] [Module ℝ X] (φ : X ≃ₗ[ℝ] X)
    (b : Border X X) : (b.transport φ φ.symm).transport φ.symm φ.symm.symm = b := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  simp only [Border.transport, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
  (u' : (x : Y) → TangentSpace (𝓡 3) x) (q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y)

/-- The isomorphism `φ` carries the equations along `γ` for the perturbation `q` to those along `γ'`
for `q'`. -/
structure CarriesPath (φ : ExtendedPath Y ≃ₗ[ℝ] ExtendedPath Y) (γ γ' : ℝ → BlownUp Y) : Prop where
  mem_weightedPaths (v : ExtendedPath Y) : φ v ∈ weightedPaths Y ↔ v ∈ weightedPaths Y
  mem_evalForms (l : ExtendedPath Y → ℝ) :
    (fun v => l (φ.symm v)) ∈ evalForms Y ↔ l ∈ evalForms Y
  map_shift (c : ℝ) (v : ExtendedPath Y) : φ (shift c v) = shift c (φ v)
  map_extendedI (v : ExtendedPath Y) :
    φ (fun t => extendedI he u (v t)) = fun t => extendedI he' u' (φ v t)
  map_pathOperator (c : ℝ) (s : ℝ → ℝ) {v : ExtendedPath Y} (hv : v ∈ weightedPaths Y) :
    φ (pathOperator he u q (fun t => γ (t + c)) s v) =
      pathOperator he' u' q' (fun t => γ' (t + c)) s (φ v)

variable {he u q he' u' q'} {φ : ExtendedPath Y ≃ₗ[ℝ] ExtendedPath Y} {γ γ' : ℝ → BlownUp Y}
  {b c f g : Border (ExtendedPath Y) (ExtendedPath Y)} {s : ℤ}

namespace CarriesPath

theorem symm (h : CarriesPath he u q he' u' q' φ γ γ') :
    CarriesPath he' u' q' he u q φ.symm γ' γ where
  mem_weightedPaths v := by rw [← h.mem_weightedPaths, φ.apply_symm_apply]
  mem_evalForms l := by
    rw [← h.mem_evalForms]
    simp
  map_shift c v := by rw [φ.symm_apply_eq, h.map_shift, φ.apply_symm_apply]
  map_extendedI v := by rw [φ.symm_apply_eq, h.map_extendedI, φ.apply_symm_apply]
  map_pathOperator c s v hv := by
    rw [φ.symm_apply_eq, h.map_pathOperator, φ.apply_symm_apply]
    rwa [← h.mem_weightedPaths, φ.apply_symm_apply]

/-- The isomorphism on borders. -/
private def equiv (h : CarriesPath he u q he' u' q' φ γ γ') :
    BorderEquiv (weightedPaths Y) (weightedPaths Y) (evalForms Y) (weightedPaths Y)
      (weightedPaths Y) (evalForms Y) where
  unknown := φ
  rhs := φ
  mem_unknown := h.mem_weightedPaths
  mem_rhs := h.mem_weightedPaths
  mem_form := h.mem_evalForms

private theorem push_eq (h : CarriesPath he u q he' u' q' φ γ γ')
    (b : Border (ExtendedPath Y) (ExtendedPath Y)) : h.equiv.push b = b.transport φ φ.symm := rfl

/-- Two borders at different times are carried along. -/
private theorem transport_append (h : CarriesPath he u q he' u' q' φ γ γ') (r r' : ℝ) :
    ((b.transport (shift r) (shift (-r))).append (f.transport (shift r') (shift (-r')))).transport
        φ φ.symm = ((b.transport φ φ.symm).transport (shift r) (shift (-r))).append
          ((f.transport φ φ.symm).transport (shift r') (shift (-r'))) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := f
  have h1 : (fun j => φ (Fin.append (fun j => shift r (ψ j)) (fun j => shift r' (ψ' j)) j)) =
      Fin.append (fun j => shift r (φ (ψ j))) (fun j => shift r' (φ (ψ' j))) :=
    funext fun j => Fin.addCases (fun j => by simp [h.map_shift]) (fun j => by simp [h.map_shift]) j
  have h2 : (fun u => Fin.append (Q (shift (-r) (φ.symm u))) (Q' (shift (-r') (φ.symm u)))) =
      fun u => Fin.append (Q (φ.symm (shift (-r) u))) (Q' (φ.symm (shift (-r') u))) :=
    funext fun u => by simp only [h.symm.map_shift]
  show (⟨m + m', n + n', _, _, _⟩ : Border _ _) = ⟨m + m', n + n', _, _, _⟩
  rw [← h1, ← h2]

private theorem gluesWithSign (h : CarriesPath he u q he' u' q' φ γ γ')
    (hs : GluesWithSign he u q γ b c f g s) :
    GluesWithSign he' u' q' γ' (b.transport φ φ.symm) (c.transport φ φ.symm)
      (f.transport φ φ.symm) (g.transport φ φ.symm) s := by
  obtain ⟨T₀, hT⟩ := hs
  refine ⟨T₀, fun T h0 => ?_⟩
  have h1 := h.equiv.transportSign_push (D' := fun r v => φ (switchFamily he u q γ T r (φ.symm v)))
    (fun v hv w hw => (slowPaths Y 0).sub_mem hv hw) (slowPaths Y 0).zero_mem
      (fun r v => congrArg (fun v => φ (switchFamily he u q γ T r v)) (φ.symm_apply_apply v))
        (hT T h0)
  have h2 := h.transport_append (b := b) (f := f) T (-T)
  have h3 := h.transport_append (b := c) (f := g) (-T) T
  rw [neg_neg] at h2 h3
  rw [push_eq, push_eq, h2, h3] at h1
  refine transportSign_congr (fun r _ v hv => ?_) h1
  have h4 (t : ℝ) : t - T + 2 * r * T = t + (2 * r * T - T) := by ring
  simp only [switchFamily, h4]
  rw [h.map_pathOperator _ _ ((h.symm.mem_weightedPaths v).2 hv), φ.apply_symm_apply]

private theorem isFraming (h : CarriesPath he u q he' u' q' φ γ γ') {r : ℝ → ℝ}
    (hb : b.IsFraming (pathOperator he u q γ r) (weightedPaths Y) (weightedPaths Y) (evalForms Y)) :
    (b.transport φ φ.symm).IsFraming (pathOperator he' u' q' γ' r) (weightedPaths Y)
      (weightedPaths Y) (evalForms Y) := by
  have h3 := (h.equiv.isFraming_push_iff (D' := fun v => φ (pathOperator he u q γ r (φ.symm v)))
    (fun v => congrArg (fun v => φ (pathOperator he u q γ r v)) (φ.symm_apply_apply v)) _).2 hb
  refine (isFraming_congr (fun v hv => ?_) _).1 h3
  have h4 := h.map_pathOperator 0 r ((h.symm.mem_weightedPaths v).2 hv)
  simpa using h4

/-- **Framings are carried along.** -/
theorem isFraming_iff (h : CarriesPath he u q he' u' q' φ γ γ') {r : ℝ → ℝ} :
    (b.transport φ φ.symm).IsFraming (pathOperator he' u' q' γ' r) (weightedPaths Y)
        (weightedPaths Y) (evalForms Y) ↔
      b.IsFraming (pathOperator he u q γ r) (weightedPaths Y) (weightedPaths Y) (evalForms Y) := by
  refine ⟨fun hb => ?_, h.isFraming⟩
  have h1 := h.symm.isFraming hb
  rwa [transport_symm] at h1

/-- **Relative signs are carried along.** -/
theorem relSign_transport (h : CarriesPath he u q he' u' q' φ γ γ') (r : ℝ → ℝ) :
    relSign (pathOperator he' u' q' γ' r) (weightedPaths Y) (weightedPaths Y) (evalForms Y)
        (f.transport φ φ.symm) (g.transport φ φ.symm) =
      relSign (pathOperator he u q γ r) (weightedPaths Y) (weightedPaths Y) (evalForms Y) f g := by
  rw [← h.equiv.relSign_push (D' := fun v => φ (pathOperator he u q γ r (φ.symm v)))
    (fun v => congrArg (fun v => φ (pathOperator he u q γ r v)) (φ.symm_apply_apply v))
    (fun v hv w hw => (slowPaths Y 0).sub_mem hv hw) (slowPaths Y 0).zero_mem]
  refine relSign_congr (fun v hv => ?_) _ _
  have h4 := h.map_pathOperator 0 r ((h.symm.mem_weightedPaths v).2 hv)
  simpa using h4.symm

/-- **The unknowns that framings do not need** are carried along. -/
theorem spareSign_transport (h : CarriesPath he u q he' u' q' φ γ γ') (r : ℝ → ℝ) :
    spareSign (pathOperator he' u' q' γ' r) (weightedPaths Y) (weightedPaths Y) (evalForms Y)
        (b.transport φ φ.symm) (f.transport φ φ.symm) =
      spareSign (pathOperator he u q γ r) (weightedPaths Y) (weightedPaths Y) (evalForms Y) b f :=
  congrArg (fun S => (-1) ^ ((b.m - sInf S) * (f.m + f.n))) <| Set.ext fun _ =>
    ⟨fun ⟨c, h1, h2⟩ => ⟨c.transport φ.symm φ.symm.symm, h1, h.symm.isFraming h2⟩,
      fun ⟨c, h1, h2⟩ => ⟨c.transport φ φ.symm, h1, h.isFraming h2⟩⟩

private theorem isComplexEndFraming (h : CarriesPath he u q he' u' q' φ γ γ')
    (hc : IsComplexEndFraming he u q γ c) :
    IsComplexEndFraming he' u' q' γ' (c.transport φ φ.symm) := by
  obtain ⟨k, l, ψ, Q, M, rfl, h1, h2⟩ := hc
  refine ⟨k, l, fun j => φ (ψ j), fun v => Q (φ.symm v), M, ?_, fun v hv i => ?_, h.isFraming h2⟩
  · have h3 : (fun j : Fin (k * 2) => φ (if (j.modNat : ℕ) = 0 then ψ j.divNat else
        fun t => extendedI he u (ψ j.divNat t))) = fun j => if (j.modNat : ℕ) = 0 then
          φ (ψ j.divNat) else fun t => extendedI he' u' (φ (ψ j.divNat) t) := funext fun j => by
      split_ifs
      · rfl
      · exact h.map_extendedI _
    show (⟨k * 2, l * 2, _, _, _⟩ : Border _ _) = ⟨k * 2, l * 2, _, _, _⟩
    rw [← h3]
  · refine (congrArg (Q · i) (h.symm.map_extendedI v)).trans ?_
    exact h1 _ ((h.symm.mem_weightedPaths v).2 hv) i

private theorem isGluingSign (h : CarriesPath he u q he' u' q' φ γ γ')
    (hs : IsGluingSign he u q γ b f g s) :
    IsGluingSign he' u' q' γ' (b.transport φ φ.symm) (f.transport φ φ.symm)
      (g.transport φ φ.symm) s := by
  obtain ⟨h1, ⟨c, hc, hcs⟩, h2⟩ := hs
  refine ⟨h1, ⟨_, h.isComplexEndFraming hc, h.gluesWithSign hcs⟩, fun c τ hc hτ hcτ => ?_⟩
  have h3 := h.symm.gluesWithSign hcτ
  simp only [transport_symm] at h3
  exact h2 _ τ (h.symm.isComplexEndFraming hc) hτ h3

/-- **Signs of trajectories are carried along.** -/
theorem isGluingSign_iff (h : CarriesPath he u q he' u' q' φ γ γ') :
    IsGluingSign he' u' q' γ' (b.transport φ φ.symm) (f.transport φ φ.symm)
      (g.transport φ φ.symm) s ↔ IsGluingSign he u q γ b f g s := by
  refine ⟨fun hs => ?_, h.isGluingSign⟩
  have h1 := h.symm.isGluingSign hs
  simpa only [transport_symm] using h1

end CarriesPath

end FurtherTheory
