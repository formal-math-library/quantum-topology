/-
The two descriptions of suspensions agree.
-/
import Canon.Lemmas.InfinityCat.CompactObjects.StableHomotopy

/-!
# Suspensions by cocones and by squares

A suspension of `x` is the apex of a colimit cocone on a span `0 ← x → 0`, or the last corner of a
pushout square `x → 0`, `x → 0`.  In a quasicategory these are the same.

## Main result

* `InfinityCat.isSuspension_iff_sset`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}} {x y : X _⦋0⦌}

/-- A map out of the interval is the map of an edge between its values at the ends. -/
theorem exists_edge_toMap_eq (p : (Δ[1] : SSet.{u}) ⟶ X) :
    ∃ q : Edge (p.app _ (stdSimplex.obj₀Equiv.symm 0)) (p.app _ (stdSimplex.obj₀Equiv.symm 1)),
      q.toMap = p := by
  refine ⟨⟨yonedaEquiv p, ?_, ?_⟩, yonedaEquiv.symm_apply_apply p⟩ <;>
    exact (NatTrans.naturality_apply p _ _).symm.trans (congrArg (p.app _)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

/-- An object is a suspension by a pushout square exactly when it is one by a colimit cocone. -/
theorem isSuspension_iff_sset [Quasicategory X] :
    IsSuspension X x y ↔ SSet.IsSuspension X x y := by
  constructor
  · intro hac
    obtain ⟨o, o', q, q', h, ho, ho', h₀, hh⟩ := hac.exists_edgeSpan
    obtain ⟨c, rfl, rfl⟩ := exists_coconeCylinder_eq h y h₀ hh.1
    have h₁ := congrArg (fun φ => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) (δ_one_toMap q)
    have h₂ := congrArg (fun φ => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) (δ_zero_toMap q)
    have h₃ := congrArg (fun φ => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) (δ_zero_toMap q')
    rw [← ι₀₁_edgeSpan q q'] at h₁ h₂
    rw [← ι₀₂_edgeSpan q q'] at h₃
    refine ⟨edgeSpan q q', c, h₁.trans (const_app_vertex _ _), ?_, ?_, hh.sset, rfl⟩
    · exact (h₂.trans (const_app_vertex _ _)).symm ▸ ho
    · exact (h₃.trans (const_app_vertex _ _)).symm ▸ ho'
  · rintro ⟨p, c, rfl, h₁, h₂, hc, rfl⟩
    obtain ⟨q, hq⟩ := exists_edge_toMap_eq (horn₂₀.ι₀₁ ≫ p)
    obtain ⟨q', hq'⟩ := exists_edge_toMap_eq (horn₂₀.ι₀₂ ≫ p)
    refine isSuspension_of_edgeSpan q q' ((ι₀_coconeCylinder c).trans (horn₂₀.isPushout.hom_ext
      ?_ ?_)) (isColimitCocone_of_sset hc) h₁ h₂
    · exact hq.symm.trans (ι₀₁_edgeSpan q q').symm
    · exact hq'.symm.trans (ι₀₂_edgeSpan q q').symm

end InfinityCat
