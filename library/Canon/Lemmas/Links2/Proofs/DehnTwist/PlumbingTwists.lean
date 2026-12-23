import Canon.Lemmas.Links2.Proofs.DehnTwist.PlumbedBands
import Canon.Lemmas.Links2.Proofs.DehnTwist.Twist

/-!
# The plumbing of a chain of bands and its twists

The structure `Surface.GenusTwo.Plumbing` contains what the action of the twists along a chain of
plumbed bands on a fundamental group depends on: the bands and the twists, as maps of a space, and
some of their relations.  The proofs use it for the plumbed bands of a surface, in the complement
of a point.  There its bands are official annular bands, its twists are the official Dehn twists
along them, and the bands without the last, or without the first, are an official chain.

## Main results

* `Published2.Links.PlumbingTwists.band_eq`, `Published2.Links.PlumbingTwists.twist_eq`: the bands
  and the twists of the plumbing.
* `Published2.Links.PlumbingTwists.isPlumbedChain_init`,
  `Published2.Links.PlumbingTwists.isPlumbedChain_tail`: the official chains.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.PlumbingTwists

open Published2.DehnTwist (AnnularBand)
open Published2.Links.DehnTwist (middleBand middleBand_apply stepProfile)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {b : ℕ → ℝ × ℝ → F} {t : ℕ → ℝ} {ε : ℝ} {n : ℕ}

/-- Plumbed bands stay plumbed when they are made thinner. -/
theorem isPlumbed_mono (H : Surface.GenusTwo.IsPlumbed b t ε n) {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ ε) :
    Surface.GenusTwo.IsPlumbed b t δ n where
  isBandOn i hi := (H.isBandOn i hi).mono hδ h
  t_mem i hi := by
    have := H.t_mem i hi
    constructor <;> linarith
  turn i hi x s hx hs := H.turn i hi x s (hx.trans_le h) (hs.trans_le h)
  crossing i hi p hp q hq hpq := by
    have hp' : |p.2| < δ := hp
    obtain ⟨m, m', -, hm⟩ := H.crossing i hi p (hp'.trans_le h) q
      ((show |q.2| < δ from hq).trans_le h) hpq
    refine ⟨m, m', ?_, hm⟩
    rwa [hm] at hp'
  disjoint i hi j hj hij h0 := (H.disjoint i hi j hj hij h0).mono
    (image_mono fun p (hp : |p.2| < δ) => hp.trans_le h)
    (image_mono fun p (hp : |p.2| < δ) => hp.trans_le h)

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] (H : Surface.GenusTwo.IsPlumbed b t ε n)

/-- The part of a band of the plumbing between the heights `-3/2` and `3/2`, as an official annular
band. -/
def band {i : ℕ} (hi : i ≤ n) : AnnularBand (𝓡 2) F := middleBand (H.isAnnularBand hi)

/-- The bands of the plumbing. -/
theorem band_eq (hn : 3 ≤ n) {i : ℕ} (hi : i ≤ n) (x : ℝ) (s : Icc (0 : ℝ) 1) :
    band H hi (Circle.exp (2 * Real.pi * x), s) =
      ((H.plumbing hn).band i (x, 3 * ((s : ℝ) - 1 / 2)) : F) :=
  (middleBand_apply (H.isAnnularBand hi) x s).trans (H.coe_bandY hn hi _).symm

/-- **The twists of the plumbing are the official Dehn twists along its bands.** -/
theorem twist_eq (hn : 3 ≤ n) {i : ℕ} (hi : i ≤ n) (y : ({H.centre}ᶜ : Set F)) :
    ((H.plumbing hn).twist i y : F) = (band H hi).twist stepProfile 1 y :=
  (H.coe_twistY hn hi y).trans
    (congrFun (Published2.Links.DehnTwist.twist_eq (H.isAnnularBand hi) 1) (y : F))

/-- **The bands of the plumbing without the last one are an official chain.** -/
theorem isPlumbedChain_init : AnnularBand.IsPlumbedChain fun i : Fin n => band H i.2.le :=
  Published2.Links.DehnTwist.isPlumbedChain_init
    (isPlumbed_mono H (δ := ε / 4) (by linarith [H.eps_pos]) (by linarith [H.eps_pos]))
    (R := 3 / 2) (by norm_num)

/-- The bands of the plumbing without the first one are an official chain. -/
theorem isPlumbedChain_tail : AnnularBand.IsPlumbedChain fun i : Fin n => band H i.2 :=
  Published2.Links.DehnTwist.isPlumbedChain_tail
    (isPlumbed_mono H (δ := ε / 4) (by linarith [H.eps_pos]) (by linarith [H.eps_pos]))
    (R := 3 / 2) (by norm_num)

end Published2.Links.PlumbingTwists
