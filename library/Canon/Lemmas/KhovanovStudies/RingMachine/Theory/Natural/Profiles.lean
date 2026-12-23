/-
The lasagna machine over a commutative ring: profiles (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Natural.Profiles
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.SpaceTheory

/-!
# Over a commutative ring: profiles

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Natural.Profiles`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SpaceTheory.map_eq_of_profiles`: cobordisms along monotone profiles with the same ends have one
  map, in the family and in any family that a map of parameters leads to.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

open LevelFamily

/-- Cobordisms along monotone profiles with the same ends have one map, in the family and in any
family that a map of parameters leads to. -/
theorem SpaceTheory.map_eq_of_profiles {k : Type} [CommRing k] (A : SpaceTheory k) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily ℝ}
    {W' : LevelFamily Q} {f : ℝ → Q} (hf : ContDiff ℝ ∞ f)
    (htr : ∀ ρ : ℝ → ℝ, W.IsTransversal ρ → W'.IsTransversal fun t => f (ρ t))
    {σ σ' : ℝ → ℝ} (hσ : W.IsTransversal σ) (hσ' : W.IsTransversal σ') (hdom : Convex ℝ W.dom)
    (h0 : σ' 0 = σ 0) (h1 : σ' 1 = σ 1) (hd : ∀ t, 0 ≤ deriv σ t) (hd' : ∀ t, 0 ≤ deriv σ' t)
    (hzero : ∀ t, deriv σ t = 0 → deriv σ' t = 0 → σ t = σ' t)
    {L M : SpaceLink} {S S' : Knot.LinkCobordism L.2 M.2}
    (hS : W'.IsPathCobordism (fun t => f (σ t)) S)
    (hS' : W'.IsPathCobordism (fun t => f (σ' t)) S') : A.map S = A.map S' := by
  obtain ⟨ε, hε, hb, ht⟩ := hσ.2.1
  obtain ⟨ε', hε', hb', ht'⟩ := hσ'.2.1
  refine A.map_isotopic' _ _ (isotopicB_of_homotopy (W := W')
      (H := fun u t => f ((1 - u) * σ t + u * σ' t))
    (hf.comp (((contDiff_const.sub contDiff_fst).mul (hσ.1.comp contDiff_snd)).add
      (contDiff_fst.mul (hσ'.1.comp contDiff_snd))))
    (fun u hu => htr _ (isTransversal_interpolate hσ hσ' hdom hd hd' hzero hu))
    ⟨min ε ε', lt_min hε hε', fun u t => ⟨fun h => ?_, fun h => ?_⟩⟩ S S'
    (by simpa using hS) (by simpa using hS'))
  · rw [hb t (h.trans_le (min_le_left _ _)), hb' t (h.trans_le (min_le_right _ _)), h0]
    congr 1
    ring
  · rw [ht t (by linarith [min_le_left ε ε']), ht' t (by linarith [min_le_right ε ε']), h1]
    congr 1
    ring

end KhovanovStudies.RingMachine

end
