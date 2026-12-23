/-
Surfaces without labels have no outgoing circles.
-/
import Canon.ChainFactorization.CellularChains
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Classes

/-!
# Surfaces without labels

If there are no D-branes, a surface has no free boundaries.  Without incoming circles it is then
empty, so there are no surfaces from open boundaries to circles.

## Main results

* `FurtherNotions.OpenClosedModuli.subsingleton_surfaceChains`: chains on the moduli spaces.
* `FurtherNotions.OpenClosedModuli.subsingleton_cellChains`: cellular chains.
-/

open StatementNotions.OpenModuli

universe w u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L : Type u} [IsEmpty L] {K : Type u} [Field K] {d : ℤ} {α β : OpenClosedBoundary L}

/-- Without labels there are no surfaces with outgoing circles and no incoming ones. -/
theorem isEmpty_openClosedFamily (hα : α.numClosed = 0) (hβ : β.numClosed ≠ 0) (n : ℕ) :
    IsEmpty (OpenClosedFamily α β n) := ⟨fun X => by
  let b : ExtendedSimplex n := Classical.arbitrary _
  let x := X.outgoing (.inl ⟨0, Nat.pos_of_ne_zero hβ⟩) b
    ⟨⟨!₂[11, 0], by simp⟩, by simp [collarRadius, EuclideanSpace.norm_eq]; norm_num, by
      simp [collarRadius, EuclideanSpace.norm_eq]; norm_num⟩
  rcases X.nonempty_boundary b x with ⟨y, -, hy⟩ | ⟨k, -⟩
  · exact isEmptyElim (X.label ⟨y, hy⟩)
  · exact (hα ▸ k).elim0⟩

theorem subsingleton_surfaceChains (hα : α.numClosed = 0) (hβ : β.numClosed ≠ 0) :
    Subsingleton (SurfaceChains (det K d α β)) := by
  have e : (LinearMap.id : SurfaceChains (det K d α β) →ₗ[K] _) = 0 :=
    hom_ext_ofOriented fun {n} x => ((isEmpty_openClosedFamily hα hβ n).false x.1).elim
  exact subsingleton_of_forall_eq 0 fun x => LinearMap.congr_fun e x

section Cells

open ChainFactorization

variable {R : Type w} [CommRing R]

/-- Without labels the cells of surfaces have no outgoing circles unless they have incoming ones. -/
theorem not_isNodal (hα : α.numClosed = 0) (hβ : β.numClosed ≠ 0) (l : CellList α β) :
    ¬ l.IsNodal := fun hl => by
  have hc := hl.annulus_perm.mem_iff.2 (List.mem_finRange ⟨0, Nat.pos_of_ne_zero hβ⟩)
  obtain ⟨x, hx, hc⟩ := List.mem_filterMap.1 hc
  obtain ⟨w, rfl⟩ : ∃ w, x = .annulus ⟨0, Nat.pos_of_ne_zero hβ⟩ w := by
    cases x <;> simp_all [CellItem.annulusIndex]
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w (hl.annulus_ne_nil _ w hx)
  obtain ⟨b, hb, -⟩ := hl.closed_face a.1
    (List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, hx, ha⟩)) (Subsingleton.elim _ _)
  obtain ⟨c, -, -⟩ := List.mem_map.1 hb
  exact (hα ▸ c.1).elim0

theorem subsingleton_cellChains (hα : α.numClosed = 0) (hβ : β.numClosed ≠ 0) :
    Subsingleton (ChainFactorization.SurfaceChains R d α β) := by
  have e : (LinearMap.id : ChainFactorization.SurfaceChains R d α β →ₗ[R] _) = 0 :=
    surfaceChains_ext fun l hl => (not_isNodal hα hβ l hl).elim
  exact subsingleton_of_forall_eq 0 fun x => LinearMap.congr_fun e x

end Cells

end FurtherNotions.OpenClosedModuli
