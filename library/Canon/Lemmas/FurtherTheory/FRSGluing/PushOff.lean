/-
Bordisms pushed off their end near the hemispheres of a cut surface.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CapHeight
import Canon.Lemmas.FurtherTheory.FRSGluing.LensDepth
import Canon.Lemmas.Manifold.CollarTwist

/-!
# Pushing a bordism off the hemispheres

A bordism that ends at a cut surface is embedded into itself so that it leaves free a neighbourhood
of the open hemispheres whose depth is proportional to the height over the rims.

## Main definitions

* `FurtherTheory.FRSGluing.CutPieces.pushOff`: the embedding.

## Main results

* `FurtherTheory.FRSGluing.CutPieces.continuous_pushOff`,
  `FurtherTheory.FRSGluing.CutPieces.pushOff_injective`.
* `FurtherTheory.FRSGluing.CutPieces.exists_pushOff_eq`: the points that are reached.
-/

open BordismB Manifold Set Filter Topology
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FRSGluing.CutPieces

variable {L M N : ClosedOrientedManifold 2} {ι : Type} {f : ι → S2 → M.carrier} {ε d c : ℝ}
  (K : CutPieces f ε N) (W : BordismB L N)

/-- The bordism `W` pushed off its end near the hemispheres. -/
def pushOff (d c : ℝ) : W.carrier → W.carrier :=
  Function.extend W.outCollar (fun p => W.outCollar
    (halfLineMk (lensDepth d c (K.capHeight p.2) (halfLineCoord p.1)), p.2)) id

theorem pushOff_outCollar {t : ℝ} (ht : 0 ≤ t) (y : N.carrier) :
    K.pushOff W d c (W.outCollar (halfLineMk t, y)) =
      W.outCollar (halfLineMk (lensDepth d c (K.capHeight y) t), y) := by
  rw [pushOff, W.injective_outCollar.extend_apply, halfLineCoord_mk_of_nonneg ht]

theorem exists_outCollar_eq {x : W.carrier} (hx : x ∈ range W.outCollar) :
    ∃ t, 0 ≤ t ∧ ∃ y, W.outCollar (halfLineMk t, y) = x := by
  obtain ⟨⟨a, y⟩, rfl⟩ := hx
  exact ⟨_, halfLineCoord_nonneg a, y, by rw [halfLineMk_coord]⟩

variable (hd : 0 < d)
include hd

theorem pushOff_of_notMem {x : W.carrier} (hx : x ∉ W.outCollar '' {p | halfLineCoord p.1 < d}) :
    K.pushOff W d c x = x := by
  by_cases hr : x ∈ range W.outCollar
  · obtain ⟨t, ht, y, rfl⟩ := exists_outCollar_eq W hr
    rw [pushOff_outCollar K W ht, lensDepth_of_ge hd (le_of_not_gt fun h => hx
      ⟨_, show halfLineCoord (halfLineMk t) < _ by rwa [halfLineCoord_mk_of_nonneg ht], rfl⟩)]
  · exact Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hr ⟨p, hp⟩

theorem pushOff_eventuallyEq {x : W.carrier}
    (hx : x ∉ W.outCollar '' {p | halfLineCoord p.1 ≤ d}) : K.pushOff W d c =ᶠ[𝓝 x] id := by
  filter_upwards [(isClosed_image_halfLineCoord_le
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous d).isOpen_compl.mem_nhds hx] with w hw
  exact K.pushOff_of_notMem W hd fun ⟨p, hp, e⟩ => hw
    ⟨p, (show halfLineCoord p.1 < d from hp).le, e⟩

theorem continuous_pushOff : Continuous (K.pushOff W d c) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range W.outCollar
  · obtain ⟨p, rfl⟩ := hx
    have he : IsOpenEmbedding W.outCollar :=
      W.isLocalDiffeomorph_outCollar.isLocalHomeomorph.isOpenEmbedding_of_injective
        W.injective_outCollar
    refine he.continuousAt_iff.1 (Continuous.continuousAt ?_)
    rw [show K.pushOff W d c ∘ W.outCollar = _ from Function.extend_comp W.injective_outCollar _ _]
    exact he.continuous.comp ((continuous_halfLineMk.comp ((continuous_lensDepth d c).comp
      ((K.continuous_capHeight.comp continuous_snd).prodMk
        (continuous_halfLineCoord.comp continuous_fst)))).prodMk continuous_snd)
  · exact continuousAt_id.congr (K.pushOff_eventuallyEq W hd fun ⟨p, _, e⟩ => hx ⟨p, e⟩).symm

variable (hc : 0 ≤ c)
include hc

/-- **The points that are reached**: all but those whose depth is less than the height. -/
theorem exists_pushOff_eq (x : W.carrier) : (∃ w, K.pushOff W d c w = x) ∨
    ∃ τ y, 0 ≤ τ ∧ τ < c * K.capHeight y ∧ x = W.outCollar (halfLineMk τ, y) := by
  by_cases hx : x ∈ range W.outCollar
  · obtain ⟨τ, hτ, y, rfl⟩ := exists_outCollar_eq W hx
    rcases lt_or_ge τ (c * K.capHeight y) with h | h
    · exact Or.inr ⟨τ, y, hτ, h, rfl⟩
    · obtain ⟨t, ht, e⟩ := exists_lensDepth_eq hd (mul_nonneg hc (K.capHeight_nonneg y)) h
      exact Or.inl ⟨W.outCollar (halfLineMk t, y), by rw [pushOff_outCollar K W ht, e]⟩
  · exact Or.inl ⟨x, K.pushOff_of_notMem W hd fun ⟨p, _, e⟩ => hx ⟨p, e⟩⟩

variable (hm : ∀ h ∈ Icc (0 : ℝ) 1, StrictMono (lensDepth d c h))
include hm

omit hd in
theorem lensDepth_nonneg (y : N.carrier) {t : ℝ} (ht : 0 ≤ t) :
    c * K.capHeight y ≤ lensDepth d c (K.capHeight y) t ∧ 0 ≤ lensDepth d c (K.capHeight y) t := by
  have h := (hm _ ⟨K.capHeight_nonneg y, K.capHeight_le_one y⟩).monotone ht
  rw [lensDepth_zero] at h
  exact ⟨h, h.trans' (mul_nonneg hc (K.capHeight_nonneg y))⟩

/-- Only points on the same line of the collar are pushed into the collar. -/
theorem exists_of_pushOff_eq {x : W.carrier} {τ : ℝ} (hτ : 0 ≤ τ) {y : N.carrier}
    (h : K.pushOff W d c x = W.outCollar (halfLineMk τ, y)) :
    ∃ t, 0 ≤ t ∧ x = W.outCollar (halfLineMk t, y) ∧ lensDepth d c (K.capHeight y) t = τ := by
  by_cases hx : x ∈ range W.outCollar
  · obtain ⟨t, ht, z, rfl⟩ := exists_outCollar_eq W hx
    rw [pushOff_outCollar K W ht] at h
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (W.injective_outCollar h)
    have h2 := congrArg halfLineCoord h1
    rw [halfLineCoord_mk_of_nonneg (K.lensDepth_nonneg hc hm z ht).2,
      halfLineCoord_mk_of_nonneg hτ] at h2
    exact ⟨t, ht, rfl, h2⟩
  · rw [K.pushOff_of_notMem W hd fun ⟨p, _, e⟩ => hx ⟨p, e⟩] at h
    exact absurd ⟨_, h.symm⟩ hx

theorem pushOff_injective : Function.Injective (K.pushOff W d c) := by
  intro x x' h
  by_cases hx : x ∈ range W.outCollar
  · obtain ⟨t, ht, y, rfl⟩ := exists_outCollar_eq W hx
    rw [pushOff_outCollar K W ht] at h
    obtain ⟨t', ht', rfl, h2⟩ :=
      K.exists_of_pushOff_eq W hd hc hm (K.lensDepth_nonneg hc hm y ht).2 h.symm
    rw [(hm _ ⟨K.capHeight_nonneg y, K.capHeight_le_one y⟩).injective h2]
  · rw [K.pushOff_of_notMem W hd fun ⟨p, _, e⟩ => hx ⟨p, e⟩] at h
    by_cases hx' : x' ∈ range W.outCollar
    · obtain ⟨t, ht, y, rfl⟩ := exists_outCollar_eq W hx'
      rw [pushOff_outCollar K W ht] at h
      exact absurd ⟨_, h.symm⟩ hx
    · rwa [K.pushOff_of_notMem W hd fun ⟨p, _, e⟩ => hx' ⟨p, e⟩] at h

end FurtherTheory.FRSGluing.CutPieces

end
