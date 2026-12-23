/-
Surfaces with a single open boundary.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SurfaceCounts
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Existence
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Next

/-!
# Surfaces with a single open boundary

If a surface has a single open boundary, its free boundary leads from one end of it to the other, so
both ends lie on the same D-brane.

## Main results

* `FurtherNotions.OpenClosedModuli.nontrivial_surfaceChains_interval_iff`
-/

open ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L : Type u}

/-- The ends of the only open boundary lie on the same D-brane. -/
theorem src_eq_tgt {α β : OpenClosedBoundary L} {n : ℕ} (X : SurfaceFamily α β n)
    [Subsingleton (Fin α.numOpen ⊕ Fin β.numOpen)] (k : Fin α.numOpen) : α.src k = α.tgt k := by
  obtain ⟨_, x, -, -, hx⟩ :=
    X.exists_mk_eq_side ((ExtendedSimplex.chart n).symm 0) (.inl k) true
  have h := SurfaceFamily.next_eq_iff.1 (Subsingleton.elim (X.next (.inl k)) (.inl k))
  exact (SurfaceFamily.label_eq_of_mk_eq_side (hx.trans h.symm)).symm.trans
    (SurfaceFamily.label_eq_of_mk_eq_side hx)

variable (K : Type u) [CommRing K] [Nontrivial K] (d : ℤ)

/-- There are surfaces with a single open boundary exactly if both ends of it lie on the same
D-brane. -/
theorem nontrivial_surfaceChains_interval_iff (p q : L) :
    Nontrivial (SurfaceChains (det K d (.interval p q) (OpenBoundary.empty L).1)) ↔ p = q := by
  let α : OpenBoundary L := ⟨.interval p q, rfl⟩
  constructor
  · intro h
    by_contra hpq
    have : Subsingleton (Fin α.1.numOpen ⊕ Fin (OpenBoundary.empty L).1.numOpen) :=
      (Equiv.sumEmpty (Fin 1) (Fin 0)).subsingleton
    have e : (LinearMap.id : SurfaceChains (det K d α.1 (OpenBoundary.empty L).1) →ₗ[K] _) = 0 :=
      hom_ext_ofOriented fun {n} x => (hpq (src_eq_tgt x.1.toOpen (0 : Fin 1))).elim
    exact not_subsingleton _ (subsingleton_of_forall_eq 0 fun x => LinearMap.congr_fun e x)
  · rintro rfl
    obtain ⟨X, hX⟩ := exists_isPolygon (α := α.1) (β := (OpenBoundary.empty L).1) (n := 0) (k := 0)
      rfl rfl ((Equiv.sumEmpty (Fin 1) (Fin 0)).trans (Equiv.emptySum (Fin 0) (Fin 1)).symm)
      (fun _ => p) (v := fun _ _ => 0) (fun _ _ => Subsingleton.elim (α := Fin 1) _ _) (by
        rintro (_ | k) (_ | _)
        exacts [rfl, rfl, k.elim0, k.elim0])
    have : SimplyConnectedSpace
        (X.toOpenClosed (α := α) (β := OpenBoundary.empty L)).carrier := hX.simplyConnectedSpace
    obtain ⟨o, ho⟩ := exists_boundary_ne_of_simplyConnected K d
      (X.toOpenClosed (α := α) (β := OpenBoundary.empty L))
    exact ⟨_, 0, fun h => ho 0 ((map_zero _).trans h.symm)⟩

end FurtherNotions.OpenClosedModuli

end
