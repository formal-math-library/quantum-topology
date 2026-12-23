/-
The matrix of a bordism from regular data over a term which begins late on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Comparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CylindricalData

/-!
# The matrix of a bordism from late data

The matrix of a bordism counts solutions for regular data on a model.  They may be chosen over a
fixed perturbation which begins late on the ends and only depends on the slices there.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.Model.exists_isCount`: **regular data over a late term**.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

open QuaternionBundle.Ends

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ}

/-- **The matrix of a bordism** from regular data over a late term. -/
theorem Model.exists_isCount [Finite ι] [Finite κ] (m : X.Model) (hr : Injective r)
    (hr' : Injective r')
    (hσ : ∀ Q : Perturbation m.bundle, Nonempty (SignSystem m.ends Q o₀ r r')) {R : ℝ}
    (hR : 0 < R) : ∃ (Q : Perturbation m.bundle) (σ : SignSystem m.ends Q o₀ r r')
      (P : Family m.bundle Unit) (hP : P.IsRegularIn m.ends Q (m.ends.cylindricalData R) 0),
        (1, Q.toFun) ∈ m.ends.lateData R ∧
          Bordism.IsCount o₀ X r r' fun x y => (σ.number hP.toIsOver univ (limits x y) : ℂ) := by
  obtain ⟨P, h1, h2, h3, h4⟩ := m.exists_isRegularOver hR
  obtain ⟨R₁, hR₁⟩ := (P.isCompact_core.image m.ends.isEndSystem.contMDiff.continuous).bddAbove
  obtain ⟨Q, hQR, hQl, hQ, hQ'⟩ := m.ends.exists_isLate (R := max R (R₁ + 1)) (by positivity)
  obtain ⟨σ⟩ := hσ Q
  obtain ⟨P', hP', h⟩ := h4.isCylindrical.exists_isOver (fun x hx =>
    (hR₁ (mem_image_of_mem _ hx)).trans_lt (by linarith [le_max_right R (R₁ + 1)])) hQR hQl hQ'
  have h5 : (P.problem fun _ _ => ()).Coincides (P'.problem fun _ _ => ()) :=
    ⟨funext fun l => (h l).1, rfl,
      fun l hA hw => (h l).2 _ (hA.1.add (QuaternionBundle.isConnection_toForm hw))⟩
  have h6 : P'.IsRegularIn m.ends Q (m.ends.cylindricalData R) 0 := by
    refine ⟨⟨hP', fun l => ?_⟩, fun x => h5.isRegularTo_iff.2 <| (h4.isRegularTo x).mono
      fun z hz => ⟨hz, subset_closure (mem_univ _)⟩⟩
    obtain ⟨η, Ω, t, N₁, J, h6, -, h7⟩ := h3 l
    rw [(h l).1]
    exact mem_cylindricalData_congr (z := (P.metric l, P.term l)) ⟨η, Ω, t, N₁, J, h6, h7⟩ (h l).2
  have h7 {x : X.Space} (hx : m.ends.time x < R) : x ∉ Q.support := fun h =>
    (hx.trans_le (le_max_left _ _)).not_ge (hQR x h)
  refine ⟨Q, σ, P', h6, ⟨fun _ _ => rfl, fun A x hx => Q.eq_zero (h7 hx),
    hQ.mono fun x (hx : _ < R) => hx.trans_le (le_max_left _ _)⟩, hr, hr', m, P, _, h1, ⟨R, hR, h3⟩,
      h4, (σ.isCoherent hP').signs h5.symm, ?_⟩
  funext x y
  refine congrArg Int.cast ((h5.symm.number_eq_mul (e := 1) fun _ _ _ _ _ _ => ?_).trans
    (one_mul _))
  exact (one_mul _).symm

end FurtherProofs.InstantonKnot.Bordism
