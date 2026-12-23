/-
Factorisation through the symmetric groups from two twists with one map.
-/
import Canon.Lemmas.Lasagna.CableBraid.Model.EveryTube
import Canon.Lemmas.Lasagna.CableBraid.Reduction.SymmetricAction
import Canon.Lemmas.Lasagna.CableBraid.Slide.TwistClass

/-!
# Factorisation through the symmetric groups from the twists

If in narrow model tubes the full twist of two neighbours acts as the twist with its first
exchange reversed, it acts as the identity, since the latter is null homotopic; so the braids of
the cables of every tube act through the symmetric groups.

## Main results

* `FurtherProofs.LasagnaBraid.factorsThroughSymmetricGroups_of_twist`
-/

open scoped Manifold Topology
open Metric Filter Lasagna Lasagna.CableBraid

namespace FurtherProofs.LasagnaBraid

universe v w

variable {R : Type w} [CommRing R] {N m : ℕ} (A : Theory.{v} R N)
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A theory whose two twists of neighbours agree in narrow model tubes factors through the
symmetric groups. -/
theorem factorsThroughSymmetricGroups_of_twist
    (h : ∀ W : Winding m, W.IsEmbedded → W.IsGeneric →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L),
          W.IsModelTube ε T → ∃ (hε : 0 < ε) (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ)
            (hsmall : ∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1),
            ∀ (l : Fin m) (i : Fin (k.2 l + k.1 l - 1)) (d : ℤ × ℤ),
            A.classMap T (Path.Homotopic.Quotient.mk (Winding.isBraidPath_twistPath (W := W)
                (hε := hε) (hpos := hpos) (hb := Winding.neighbours_atRank l i)
                (l := -1) (l' := -1) hsmall).toPath) d =
              A.classMap T (Path.Homotopic.Quotient.mk (Winding.isBraidPath_twistPath (W := W)
                (hε := hε) (hpos := hpos) (hb := Winding.neighbours_atRank l i)
                (l := 1) (l' := -1) hsmall).toPath) d)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L) :
    A.FactorsThroughSymmetricGroups T k := by
  refine A.factorsThroughSymmetricGroups_of_modelTubes (fun W hemb hgen => ?_) T
  filter_upwards [h W hemb hgen] with ε hε L' T' hT
  obtain ⟨hpos₀, hpos, hsmall, hd⟩ := hε L' T' hT
  refine Theory.factorsThroughSymmetricGroups_of_neighbourTwist fun l i d => ?_
  rw [← Winding.mk_twistPath_neg_one (W := W) (hε := hpos₀) (hpos := hpos) hsmall l i, hd,
    Winding.mk_twistPath_neg hsmall, Theory.classMap_refl]

end FurtherProofs.LasagnaBraid
