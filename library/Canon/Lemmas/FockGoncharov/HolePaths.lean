import Canon.FockGoncharov.FacePath
import Mathlib.Data.List.Cycle
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Holes and face paths

A hole of a trivalent ribbon graph is a cycle of the left turn, and a face path is a list of
oriented edges that turns left everywhere and stops before it repeats itself.  For finitely many
edges the holes are the face paths up to the choice of the first oriented edge.

## Main results

* `FockGoncharov.IsFacePath.coe_eq_periodicOrbit`: a face path lists the orbit of its first
  oriented edge under the left turn.
* `FockGoncharov.TrivalentRibbonGraph.exists_equiv_facePaths`: holes are cyclic face paths.
-/

namespace FockGoncharov

open Function

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

theorem TrivalentRibbonGraph.rot_eq_otherEnd_iff {a b : E × Bool} :
    Γ.rot b = otherEnd a ↔ b = Γ.left a := by
  rw [TrivalentRibbonGraph.left, Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq]

/-- A face path lists the orbit of its first oriented edge under the left turn. -/
theorem IsFacePath.coe_eq_periodicOrbit {p : List (E × Bool)} (hp : IsFacePath Γ.rot p)
    {d : E × Bool} (hd : p.head? = some d) : (p : Cycle (E × Bool)) = periodicOrbit Γ.left d := by
  obtain ⟨hnd, d', hd', hc⟩ := hp
  obtain rfl : d' = d := Option.some.inj (hd'.symm.trans hd)
  obtain ⟨t, rfl⟩ : ∃ t, p = d' :: t := by
    cases p with
    | nil => simp at hd
    | cons a t => exact ⟨t, by simpa using hd⟩
  have hget (i : ℕ) (hi : i < (d' :: t ++ [d']).length) :
      (d' :: t ++ [d'])[i] = Γ.left^[i] d' := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ← ih (by omega), ← TrivalentRibbonGraph.rot_eq_otherEnd_iff]
      exact List.isChain_iff_getElem.1 hc i hi
  have hlt (i : ℕ) (hi : i < (d' :: t).length) : (d' :: t)[i] = Γ.left^[i] d' := by
    rw [← hget i (by simp at hi ⊢; omega), List.getElem_append_left hi]
  have hper : IsPeriodicPt Γ.left (d' :: t).length d' := by
    rw [IsPeriodicPt, IsFixedPt, ← hget (d' :: t).length (by simp),
      List.getElem_append_right le_rfl]
    simp
  have hmin : minimalPeriod Γ.left d' = (d' :: t).length := by
    refine (hper.minimalPeriod_le (by simp)).antisymm (not_lt.1 fun h => ?_)
    have h0 := hper.minimalPeriod_pos (by simp)
    refine h0.ne' ((List.Nodup.getElem_inj_iff hnd (hi := h) (hj := by simp)).1 ?_)
    rw [hlt _ h, iterate_minimalPeriod]
    rfl
  rw [periodicOrbit, hmin]
  exact congrArg _ (List.ext_getElem (by simp) fun i hi _ => by
    rw [hlt i hi, List.getElem_map, List.getElem_range])

namespace TrivalentRibbonGraph

/-- The orbit of an oriented edge under the left turn is a face path. -/
theorem exists_isFacePath [Finite E] (Γ : TrivalentRibbonGraph E) (d : E × Bool) :
    ∃ p : List (E × Bool), IsFacePath Γ.rot p ∧ p = periodicOrbit Γ.left d := by
  have hd := Γ.left.injective.mem_periodicPts d
  have hpos := minimalPeriod_pos_of_mem_periodicPts hd
  have hn := nodup_periodicOrbit (f := Γ.left) (x := d)
  have hc := (periodicOrbit_chain' (fun a b => Γ.rot b = otherEnd a) hd).2 fun n => by
    rw [rot_eq_otherEnd_iff, iterate_succ_apply']
  rw [periodicOrbit] at hn hc ⊢
  generalize hp : (List.range (minimalPeriod Γ.left d)).map (fun n => Γ.left^[n] d) = p at *
  cases p with
  | nil => simp [hpos.ne'] at hp
  | cons a t => exact ⟨_, ⟨hn, a, rfl, hc⟩, rfl⟩

/-- **Holes are face paths**: for a trivalent ribbon graph with finitely many edges, the holes
correspond to the face paths up to the choice of their first oriented edge, and the hole on the
left of an oriented edge corresponds to the face path through this edge. -/
theorem exists_equiv_facePaths [Finite E] (Γ : TrivalentRibbonGraph E) :
    ∃ e : Γ.Hole ≃ {c : Cycle (E × Bool) // ∃ p : List (E × Bool), IsFacePath Γ.rot p ∧ p = c},
      ∀ h d, d ∈ (e h).1 ↔ Γ.hole d = h := by
  have hmem (d d' : E × Bool) : d' ∈ periodicOrbit Γ.left d ↔ Γ.left.SameCycle d' d := by
    rw [mem_periodicOrbit_iff (Γ.left.injective.mem_periodicPts d), Equiv.Perm.sameCycle_comm]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, hn]⟩,
      fun h => h.exists_nat_pow_eq.imp fun n hn => by rw [Equiv.Perm.iterate_eq_pow, hn]⟩
  refine ⟨Equiv.ofBijective (Quotient.lift (fun d => ⟨periodicOrbit Γ.left d,
    Γ.exists_isFacePath d⟩) fun d d' h => Subtype.ext ?_) ⟨?_, ?_⟩, ?_⟩
  · have hd := Γ.left.injective.mem_periodicPts d'
    obtain ⟨n, rfl⟩ := (mem_periodicOrbit_iff hd).1 ((hmem d' d).2 h)
    exact periodicOrbit_apply_iterate_eq hd n
  · rintro ⟨d⟩ ⟨d'⟩ h
    have h' : periodicOrbit Γ.left d = periodicOrbit Γ.left d' := congrArg Subtype.val h
    exact Quotient.sound ((hmem d' d).1
      (h' ▸ self_mem_periodicOrbit (Γ.left.injective.mem_periodicPts d)))
  · rintro ⟨_, p, hp, rfl⟩
    obtain ⟨d, hd, -⟩ := hp.2
    exact ⟨Γ.hole d, Subtype.ext (hp.coe_eq_periodicOrbit hd).symm⟩
  · rintro ⟨d'⟩ d
    exact (hmem d' d).trans (Quotient.eq (r := Equiv.Perm.SameCycle.setoid Γ.left)).symm

end TrivalentRibbonGraph

end FockGoncharov
