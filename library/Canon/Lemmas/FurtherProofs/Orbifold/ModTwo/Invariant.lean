/-
Numbers of solutions modulo two which automorphisms of a bordism keep.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Comparison
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.KeptCount
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detecting
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Model
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Regular

/-!
# Invariant numbers of solutions

A bordism with symmetries has regular data which the symmetries keep.  The numbers modulo two of
their solutions are a cycle, and they are equal for limits which correspond.

## Main results

* `FurtherProofs.Orbifold.Bordism.Model.IsKept.isSymmetry`: the automorphisms on the ends of a
  model.
* `FurtherProofs.Orbifold.Bordism.IsKeptCount.apply_perm`: **the numbers for limits which
  correspond**.
* `FurtherProofs.Orbifold.Bordism.IsSymmetry.exists_isKeptCount`: **such numbers exist**.
-/

open scoped Manifold Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} {N : ι → ModTwoSlice} {N' : κ → ModTwoSlice} {X : Bordism N N'} {Γ : Type*}
  {U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {u : ∀ e, (slice N N' e).Symmetries Γ}

/-- Far out on the ends of a model the automorphisms are those of the slices. -/
private theorem IsSymmetry.exists_forall_map_eq (hX : X.IsSymmetry U u) (m : X.Model) (e : ι ⊕ κ) :
    ∃ r, ∀ g (p : ℝ × (slice N N' e).Slice), r < endSign ι κ e * p.1 →
      U g ((m.ends.endAt e).map p) = (u e).turn g p.2 := by
  rcases e with i | k
  · obtain ⟨r, hr⟩ := m.exists_incoming i
    obtain ⟨s, hs⟩ := hX.exists_incoming i
    refine ⟨max r s, fun g p hp => ?_⟩
    have h1 : max r s < -p.1 := hp.trans_eq (neg_one_mul _)
    exact (congrArg (U g) (hr p (by linarith [le_max_left r s]))).trans
      (hs g p (by linarith [le_max_right r s]))
  · obtain ⟨r, hr⟩ := m.exists_outgoing k
    obtain ⟨s, hs⟩ := hX.exists_outgoing k
    refine ⟨max r s, fun g p hp => ?_⟩
    have h1 : max r s < p.1 := hp.trans_eq (one_mul _)
    exact (congrArg (U g) (hr p ((le_max_left r s).trans_lt h1))).trans
      (hs g p ((le_max_right r s).trans_lt h1))

/-- **On the ends of a model** the automorphisms are those of the slices, if they do not depend on
the time there. -/
theorem Model.IsKept.isSymmetry {m : X.Model}
    {Q : (X.Space → PropertyP.FormSpace) → X.Space → PropertyP.FormSpace} (h : m.IsKept U Q)
    (hX : X.IsSymmetry U u) : m.ends.IsSymmetry U (fun g e => (u e).isTurn g) 0 where
  nonneg := le_rfl
  apply_map g e {p} hp := by
    obtain ⟨r, hr⟩ := hX.exists_forall_map_eq m e
    have h1 : endSign ι κ e * (endSign ι κ e * (|r| + 1)) = |r| + 1 := by
      rw [← mul_assoc, m.ends.sign_mul_self, one_mul]
    exact (h.apply_map g e (t := endSign ι κ e * (|r| + 1)) p.2 hp (by rw [h1]; positivity)).trans
      (hr g (endSign ι κ e * (|r| + 1), p.2) ((le_abs_self r).trans_lt
        ((lt_add_one _).trans_eq h1.symm)))
  isFreeSymmetry g e := (u e).isFreeSymmetry g

/-- **The numbers for limits which correspond** are equal. -/
theorem IsKeptCount.apply_perm {c : ModTwoSlice.EndFunction (Sum.elim N N')}
    (hc : X.IsKeptCount U c) (hX : X.IsSymmetry U u) (g : Γ)
    (x : ∀ e, (Sum.elim N N' e).Generator) : c (fun e => (u e).perm g (x e)) = c x := by
  obtain ⟨m, P, -, -, -, hP, rfl⟩ := hc
  choose b h hk using hP.exists_keeps
  exact (hP.isSymmetry hX).parity_perm h g (fun _ => hk g) x

/-- **Numbers which automorphisms keep exist**, and they are a cycle. -/
theorem IsSymmetry.exists_isKeptCount [Fintype ι] [Fintype κ] (hX : X.IsSymmetry U u)
    (hu : ∀ e, (u e).Detects) :
    ∃ c, X.IsKeptCount U c ∧ ModTwoSlice.EndFunction.boundary (endSign ι κ) c = 0 := by
  have (e : ι ⊕ κ) : PreconnectedSpace (slice N N' e).Slice :=
    inferInstanceAs (PreconnectedSpace (Sum.elim N N' e).datum.Slice)
  have (e : ι ⊕ κ) : Finite (slice N N' e).CriticalClass :=
    inferInstanceAs (Finite (Sum.elim N N' e).Generator)
  obtain ⟨m, hm⟩ := hX.exists_model
  choose b h using fun g => m.exists_isTurn (hX.exists_isBundleMap g) fun e y =>
    ⟨_, fun t ht => hm.apply_map g e (p := (t, y)) ht⟩
  obtain ⟨P, h0, -, hPs, hPc, hr, hk⟩ := hm.exists_isRegularTo h
    (fun _ hU => m.exists_time_pos (isClopenOnStrata hU)) (fun e => (Sum.elim N N' e).isRegular)
    hu one_pos
  refine ⟨_, ⟨m, P, h0, ⟨1, one_pos, hPs⟩, hPc.isRegularOver hr, ⟨fun g => ⟨b g, h g, hk g⟩,
    fun g e s t y hs ht => (hm.apply_map g e (p := (s, y)) hs).trans
      (hm.apply_map g e (p := (t, y)) ht).symm⟩, rfl⟩, ?_⟩
  exact ModTwoSlice.boundary_parity_eq_zero (N := Sum.elim N N') X.hasIndexStep one_lt_two
    (fun _ => m.exists_time_pos) hPc hr

end FurtherProofs.Orbifold.Bordism
