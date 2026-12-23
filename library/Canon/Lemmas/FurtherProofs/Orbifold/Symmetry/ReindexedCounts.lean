/-
The numbers of solutions modulo automorphisms if the ends are numbered in another way.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Reindex
import Canon.Lemmas.FurtherProofs.Orbifold.Count.ReindexedSystem
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ReindexedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ReindexedEnds

/-!
# Numbers of solutions modulo automorphisms and the numbering of the ends

The numbers of solutions on a bordism modulo automorphisms do not change if its ends are numbered in
another way.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsOrbitCount.of_reindex`: **the numbers of solutions.**
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

namespace Bordism

variable {ι κ ι' κ' : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ']
  {X : Bordism N N'} {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry} {r : ι → ℕ} {r' : κ → ℕ}
  {e : ι' ≃ ι} {e' : κ' ≃ κ}

/-- **The numbers of solutions modulo automorphisms** do not depend on the numbering of the ends. -/
theorem IsOrbitCount.of_reindex {a : X.OrientingForm S S'}
    {a' : (X.reindex e e').OrientingForm (fun i => S (e i)) fun k => S' (e' k)}
    (ha : a'.toFun = a.toFun) {c} (hc : (X.reindex e e').IsOrbitCount (r ∘ e) (r' ∘ e') a' c) :
    X.IsOrbitCount r r' a fun s t => c (fun i => s (e i)) fun k => t (e' k) := by
  obtain ⟨h₁, h₁', m, w, P, o, hm, ⟨R, hR, hs⟩, hP, hK, hw, ho, hO, rfl⟩ := hc
  obtain ⟨W, hW, h1, h2⟩ := m.exists_isReindexed
  have h3 : ∀ k, HEq (groups S S' k) (groups (fun i => S (e i)) (fun k => S' (e' k)) _) :=
    heq_sumCongr_symm (fun _ => .rfl) fun _ => .rfl
  refine ⟨(e.injective_comp _).1 h₁, (e'.injective_comp _).1 h₁',
    { frame := m.frame
      bundle := m.bundle
      agreesAlong := m.agreesAlong
      ends := W
      exists_incoming := h1
      exists_outgoing := h2 }, w, P, hW.signs o, hm, ⟨R, hR, hW.isSlicedAfter hs⟩,
    hW.isRegularOver hP, (hW.symmetries_eq h3).symm ▸ hK, ha ▸ hw,
    hW.isCoherent (fun k => eq_of_heq (heq_sumCongr_symm (fun _ => .rfl) (fun _ => .rfl) k))
      (heq_sumCongr_symm (fun _ => .rfl) fun _ => .rfl)
      (heq_sumCongr_symm (fun _ => .rfl) fun _ => .rfl) ho,
    hW.isOrientedBy (heq_sumCongr_symm (fun _ => .rfl) fun _ => .rfl)
      (fun k => eq_of_heq (heq_sumCongr_symm (fun _ => .rfl) (fun _ => .rfl) k)) hO,
    funext fun s => funext fun t => congr (congrArg₂ (fun 𝒰 K => QuaternionBundle.orbitNumber 𝒰
      (P.problem fun _ _ => ()) {z | z.2 ∈ K}) (hW.symmetries_eq h3).symm
        (hW.withOrbits_eq h3 (heq_sumCongr_symm (fun _ => .rfl) fun _ => .rfl)).symm)
          (funext fun z => ?_)⟩
  by_cases h4 : ∃ x, z.2 ∈ W.withLimits x
  · have h5 := (hW.withLimits_eq (hW.heq_limits h4.choose)).subset h4.choose_spec
    have h6 : ∃ x, z.2 ∈ m.ends.withLimits x := ⟨_, h5⟩
    refine (dif_pos h6).trans (.trans ?_ (dif_pos h4).symm)
    rw [QuaternionBundle.Ends.eq_of_mem_withLimits h6.choose_spec h5]
    exact (Problem.Signs.sgn_mono _ _ h4.choose_spec _).symm
  · have h5 : ¬∃ x, z.2 ∈ m.ends.withLimits x := fun ⟨x, hx⟩ => h4
      ⟨hW.symm.limits x, (hW.symm.withLimits_eq (hW.symm.heq_limits x)).subset hx⟩
    exact (dif_neg h5).trans (.symm (dif_neg h4))

end Bordism

end FurtherProofs.Orbifold
