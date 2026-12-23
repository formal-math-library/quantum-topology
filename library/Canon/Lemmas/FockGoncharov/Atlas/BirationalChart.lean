/-
The chart of an ideal triangulation is a birational chart over the rationals.
-/
import Canon.FockGoncharov.HigherTeichmuller.BirationalChart
import Canon.Lemmas.FockGoncharov.Atlas.BaseChange
import Canon.Lemmas.FockGoncharov.Atlas.Density
import Canon.Lemmas.FockGoncharov.Atlas.IsomorphicCoordinates
import Canon.Lemmas.FockGoncharov.Atlas.RationalChart

/-!
# The chart of a triangulation is birational over `ℚ`

## Main results

* `FockGoncharov.isBirationalChartOverRat_hasCoordinates`: the chart is birational over `ℚ`.
-/

open scoped MatrixGroups

namespace FockGoncharov

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- **The chart of an ideal triangulation of a compact surface is birational over `ℚ`.** -/
theorem isBirationalChartOverRat_hasCoordinates [CompactSpace M] [T2Space M] {F E : Type}
    {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3} (hm : 0 < m)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (hmate : ∀ q, ∃ q', T.IsMate q q') :
    IsBirationalChartOverRat (m := m) (P := P) fun _ _ => HasCoordinates T σ where
  injective_classes _ _ _ :=
    ⟨fun _ _ h => hasCoordinates_ne_zero hm hσ hmate h,
      fun _ _ _ _ h h' => isIsomorphic_iff_of_hasCoordinates hm hσ h h',
      fun _ _ _ h h' => h.of_isIsomorphic hσ h'⟩
  eq_one _ _ _ _ _ h _ hη := eq_one_of_hasCoordinates hm h hη
  exists_matrices := by
    obtain ⟨L, hL, ht, hf⟩ := exists_regular_system (T := T) hm hσ hmate
    choose A hA using fun (a b : ↥((P : Set M)ᶜ)) (γ : Path a b) =>
      (ht (Path.Homotopic.Quotient.mk γ)).exists_polynomial hm
    choose C hC hflag using hf
    choose B hB using fun p z => (hC p z).exists_polynomial hm
    have := T.finite_faces
    have : Finite E := Finite.of_surjective (fun q : F × Fin 3 => T.side q.1 q.2) fun e => by
      obtain ⟨f, k, h⟩ := T.side_surjective e
      exact ⟨(f, k), h⟩
    refine ⟨inferInstance, fun a b γ => A a b γ, B, 1, one_ne_zero, fun K _ _ x hx _ =>
      ⟨L K x hx, hL K x hx, fun a b γ => hA a b γ K x hx, fun p z => ?_⟩, fun L => ?_⟩
    rotate_left
    · obtain ⟨Lseq, hlim, hx⟩ := exists_isLimit_hasCoordinates hσ hmate L
      exact ⟨Lseq, hlim, fun k => ⟨(hx k).choose, (hx k).choose_spec, by simp⟩⟩
    obtain ⟨u, hu, e⟩ := hB p z K x hx
    exact ⟨u, hu, by rw [hflag p z K x hx, e, ← flag_eq_mk_smul]⟩
  map K K' _ _ _ _ φ L L' A B x hL hL' hx := by
    refine hasCoordinates_map φ (fun a b γ => ?_) (fun p z => ?_) hx
    · obtain ⟨u, hu, e⟩ := hL.1 γ
      obtain ⟨u', hu', e'⟩ := hL'.1 γ
      refine ⟨u, e, ?_⟩
      rw [e', show u' = Matrix.GeneralLinearGroup.map φ u from
        Units.ext (hu'.trans (congrArg (fun N => Matrix.map N φ) hu.symm))]
    · obtain ⟨u, hu, e⟩ := hL.2 p z
      obtain ⟨u', hu', e'⟩ := hL'.2 p z
      refine ⟨u, e, ?_⟩
      rw [e', show u' = Matrix.GeneralLinearGroup.map φ u from
        Units.ext (hu'.trans (congrArg (fun N => Matrix.map N φ) hu.symm))]

end FockGoncharov
