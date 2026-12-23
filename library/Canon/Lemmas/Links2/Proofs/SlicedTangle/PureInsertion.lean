import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Links2.Proofs.SlicedTangle.BraidWord
import Canon.Lemmas.Links2.Proofs.SlicedTangle.PlainIsotopy
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.BoxFamily
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Relators

/-!
# Insertions of pure braids in slices and in layers

In the proofs two words of slices differ by a change of depth `n`, `Canon.SlicedTangle.GammaChange`,
when up to isotopy a pure braid of the `n`-th term of the lower central series is put under the
maxima of a link diagram. The official relation `Published2.LayeredTangle.PEquivalent` puts such a
braid between any two layers. There is no difference: a braid in the middle of a link diagram is
moved under maxima.

## Main results

* `Published2.Links.SlicedTangle.map_lowerCentralSeries_pureGamma`: the terms of the lower central
  series agree.
* `Published2.Links.SlicedTangle.gammaChange_iff`: so do the two relations of diagrams.
-/

namespace Published2.Links.SlicedTangle

open Diagram.Layered (Layer)
open Canon (TangleEnd BraidWord)
open Canon.SlicedTangle
open LayeredTangle (PEquivalent IsIsotopic)

universe w

/-- **The lower central series agree.** The isomorphism of the braid groups carries each term of the
lower central series of the pure braids onto the subgroup that the proofs use. The proofs number the
terms from one. -/
theorem map_lowerCentralSeries_pureGamma (n N : ℕ) :
    ((_root_.Braid.PureBraidGroup N).lowerCentralSeries (n - 1)).map
        (Bridge.Braid.groupEquiv N).toMonoidHom = Canon.BraidGroup.pureGamma n N := by
  rw [Subgroup.map_lowerCentralSeries, _root_.Braid.map_groupEquiv_pureBraidGroup,
    Canon.BraidGroup.pureGamma, Subgroup.top_subtype_lowerCentralSeries]

/-- The braid of a word lies in a term of one of the series exactly when it does in the other. -/
theorem ofWord_mem_pureGamma_iff {n N : ℕ} {w : BraidWord N} :
    Canon.BraidGroup.ofWord w ∈ Canon.BraidGroup.pureGamma n N ↔
      _root_.Braid.BraidGroup.mk N (FreeGroup.mk w) ∈
        (_root_.Braid.PureBraidGroup N).lowerCentralSeries (n - 1) := by
  rw [← map_lowerCentralSeries_pureGamma, ← _root_.Braid.groupEquiv_mk]
  exact Subgroup.mem_map_iff_mem (f := (Bridge.Braid.groupEquiv N).toMonoidHom)
    (Bridge.Braid.groupEquiv N).injective

variable {Λ : Type w} {τ : Λ → Λ} {φ : TangleEnd Unit ≃ Λ}
  (e : (Σ s t, NoCoupon Unit s t) ≃ PEmpty.{1})

/-- **The insertions of pure braids agree**: two link diagrams differ by a change of depth `n` of
the proofs exactly when they are `P'_n`-equivalent. -/
theorem gammaChange_iff (hτ : ∀ a, φ a.flip = τ (φ a)) {n : ℕ}
    {v v' : List (Slice Unit (NoCoupon Unit))} :
    GammaChange n v v' ↔
      ∃ D D' : {A : List (Layer Λ PEmpty.{1}) //
          Diagram.Layered.IsPath τ PEmpty.elim PEmpty.elim [] A []},
        D.1 = v.map (layerEquiv φ e) ∧ D'.1 = v'.map (layerEquiv φ e) ∧ PEquivalent n D D' := by
  have hd : ∀ p : Σ s t, NoCoupon Unit s t, PEmpty.elim (e p) = p.1.map φ := fun p => (e p).elim
  have hc : ∀ p : Σ s t, NoCoupon Unit s t, PEmpty.elim (e p) = p.2.1.map φ := fun p => (e p).elim
  constructor
  · rintro ⟨as, X, w, hX, hw, h, h'⟩
    obtain ⟨h₁, h₂, h⟩ := (plainIsotopic_iff e hτ).1 h
    obtain ⟨h₁', h₂', h'⟩ := (plainIsotopic_iff e hτ).1 h'
    obtain ⟨t, ht⟩ : ∃ t : Fin (2 * as.length) → Λ, (pairEnds as).map φ = List.ofFn t :=
      ⟨fun i => φ ((pairEnds as)[i.1]'(by simp)), List.ext_getElem (by simp) fun _ _ _ => by simp⟩
    refine ⟨⟨_, h₁⟩, ⟨_, h₁'⟩, rfl, rfl, ⟨_, h₂⟩, ⟨_, h₂'⟩, _, t, w, X.map (layerEquiv φ e),
      (pairCaps as).map (layerEquiv φ e), h, h', ofWord_mem_pureGamma_iff.1 hw, ?_, by simp, ?_⟩
    · rw [← ht]
      exact (isPath_map_layerEquiv hτ hd hc).2 hX
    have := map_braidSlices (w := w) e ((congrArg _ (braidEnds_of_pure (length_pairEnds as)
      (pureGamma_le_pure _ _ hw))).trans ht)
    simp [this]
  · rintro ⟨D, D', hD, hD', E, E', N, t, w, A, B, h, h', hw, hA, hE, hE'⟩
    have key : ∀ {W W' : List (Slice Unit (NoCoupon Unit))} {D E : {A : List (Layer Λ PEmpty.{1}) //
        Diagram.Layered.IsPath τ PEmpty.elim PEmpty.elim [] A []}}, D.1 = W.map (layerEquiv φ e) →
          E.1 = W'.map (layerEquiv φ e) → IsIsotopic D E → PlainIsotopic [] [] W W' := by
      rintro W W' ⟨_, h⟩ ⟨_, h'⟩ rfl rfl H
      exact (plainIsotopic_iff e hτ).2 ⟨h, h', H⟩
    obtain ⟨s, hs⟩ : ∃ s : List (TangleEnd Unit), s.map φ = List.ofFn t :=
      ⟨(List.ofFn t).map φ.symm, by simp [Function.comp_def]⟩
    obtain ⟨X, rfl⟩ : ∃ X, X.map (layerEquiv φ e) = A := ⟨A.map (layerEquiv φ e).symm, by simp⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, Y.map (layerEquiv φ e) = B := ⟨B.map (layerEquiv φ e).symm, by simp⟩
    have hN : s.length = N := by simpa using congrArg List.length hs
    have hX : IsPath [] X s := (isPath_map_layerEquiv hτ hd hc).1 (hs ▸ hA)
    have hXY : IsPath [] (X ++ Y) [] :=
      (isPath_map_layerEquiv hτ hd hc).1 (by simpa [hE] using E.2)
    obtain ⟨m, hm, hY⟩ := isPath_append_iff.1 hXY
    obtain rfl := hm.tgt_unique hX
    have hw' := ofWord_mem_pureGamma_iff.2 hw
    have hwp := pureGamma_le_pure _ _ hw'
    obtain ⟨es, X', ψ, hX', -, ⟨a, d, hd', eψ⟩, iso⟩ := exists_box_under_caps hN hX hY
    obtain ⟨c, hc'⟩ := Canon.BraidGroup.ofWord_surjective (ψ (Canon.BraidGroup.ofWord w))
    have i : PlainIsotopic [] [] (X ++ Y) (X' ++ pairCaps es) := iso [] [] (one_mem _) (by simp)
    refine ⟨es, X', c, hX', ?_, (key hD (by simp [hE]) h).trans i,
      (key hD' ?_ h').trans (iso w c hwp hc')⟩
    · rw [hc', eψ]
      exact conj_mem_pureGamma a (Canon.BraidGroup.shift_mem_pureGamma _ hw')
    · have := map_braidSlices (w := w) e ((congrArg _ (braidEnds_of_pure hN hwp)).trans hs)
      simp [hE', this]

end Published2.Links.SlicedTangle
