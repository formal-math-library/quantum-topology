/-
The first two circles of a thin triple confine strips.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.Proofs.TorusSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.CircleTarget
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.ThinStrips
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinDiscs
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkCutoffs

/-!
# Confined strips between the circles of a thin triple

Strips in the torus between the lower circle and a thin one, for structures that are the complex
structure near these, are holomorphic discs.  So they pass the marked points at known times only,
and they do not lead back from the second crossing to the first one.

## Main result

* `FurtherProofs.FloerNaturality.hasConfinedStrips_thinCircles`: the strips.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherProofs.NeckTriangles
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)

/-- **The first two circles of a thin triple** confine strips to a neighbourhood of the lower circle
without the marked points, off the times at which a holomorphic disc passes these. -/
theorem hasConfinedStrips_thinCircles {κ : Type*} [TopologicalSpace κ] [CompactSpace κ]
    {P : κ → EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (hP : Continuous P)
    (hstr : ∀ i, IsTorusStructure (P i))
    (hflat : ∀ i, ∀ z : ℂ, |z.im| < 1 / 4 → ∀ u : ℂ,
      P i (AngleTorus.proj z) u = (Complex.I * u : ℂ)) {I : Set ℝ}
    (hI : ∀ e, (thinCircles h0 h1 hq).IsDisc 0 1 e → ∀ z, e z ∈ markDiscs q (2 * R) →
      stripCoordinate z ∈ I) {U : Set AngleTorus}
    (hU : ∀ z : ℂ, |z.im| ≤ 1 / 8 → AngleTorus.proj z ∉ markDiscs q R →
      U ∈ 𝓝 (AngleTorus.proj z)) :
    HasConfinedStrips (fun i _ => P i) (range (thinTriple h 1)) (range (thinTriple h 0))
      (interior {p | p.1 ∈ Icc (0 : ℝ) 1 → p.2 ∈ U ∨ p.1 ∈ I})
      fun x y => 0 ≤ (thinCircles h0 h1 hq).discIndex 0 1 x y where
  isStripTarget := (thinCircles h0 h1 hq).isTorusSystem.isStripTarget (i := 0) (j := 1) (by decide)
  isStructureFamily := (thinCircles h0 h1 hq).isTorusSystem.isStructureFamily (i := 0) (j := 1)
    (continuous_induced_rng.1 hP) fun i => (hstr i).isAlmostComplexPath
  isOpen := isOpen_interior
  confined i g x y hg hA hx hy hbot htop := by
    obtain ⟨u, hu, hol, hub, hug⟩ := exists_disc_of_thin_strip h0.le (by linarith) (hstr i)
      (fun z hz => hflat i z (by linarith)) hg hA hx hy hbot htop
    have hidx : (thinCircles h0 h1 hq).discIndex 0 1 x y = 0 ∨
        (thinCircles h0 h1 hq).discIndex 0 1 x y = 1 :=
      ((hasSimpleDiscs_thinCircles h0 h1 hq).constant_or_injective 0 1 (by decide) x y u
        ⟨hu, hol⟩).imp And.right And.right
    have hdisc : (thinCircles h0 h1 hq).IsDisc 0 1 u := ⟨⟨x, y, by omega, hu⟩, hol⟩
    refine ⟨by omega, fun z hz => ?_⟩
    have hpt : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∃ ζ : closedBall (0 : ℂ) 1, u ζ = g w ∧
        (w.1 ∈ Ioo (0 : ℝ) 1 → stripCoordinate ζ = w.1) := fun w hw => by
      have h2 : stripMap (Complex.equivRealProdCLM.symm w) ∈ closedBall (0 : ℂ) 1 :=
        mem_closedBall_zero_iff.2 (norm_stripMap_le (by simpa using hw.1.1) (by simpa using hw.1.2))
      refine ⟨⟨_, h2⟩, ?_, fun h => (StripDisc.stripCoordinate_stripMap (by simpa using h)).trans
        (by simp)⟩
      rw [← hug w hw, StripDisc.stripForm_eq, diskExtension, dif_pos h2]
    -- the strip passes the marked points at the given times only
    have hmark : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g w ∈ markDiscs q (2 * R) → w.1 ∈ I := by
      rintro ⟨s, t⟩ hw hm
      obtain ⟨ζ, hζ, hs⟩ := hpt _ hw
      have hdis := fun i => disjoint_left.1 ((thinCircles h0 h1 hq).markDiscs_disjoint i) hm
      have h2 : s ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨hw.1.1.lt_of_ne' ?_, hw.1.2.lt_of_ne ?_⟩ <;> rintro rfl
        exacts [hdis 1 (hg.edge_zero t (mem_univ _)), hdis 0 (hg.edge_one t (mem_univ _))]
      exact hs h2 ▸ hI u hdisc ζ (hζ ▸ hm)
    rw [mem_interior_iff_mem_nhds]
    by_cases hm : g z ∈ markDiscs q R
    · have hO : AngleTorus.proj '' ⋃ i, ball (q i) (2 * R) ∈ 𝓝 (g z) :=
        (isOpenMap_proj _ (isOpen_iUnion fun _ => isOpen_ball)).mem_nhds
          (image_mono (iUnion_mono fun _ => closedBall_subset_ball (by linarith [hq.pos])) hm)
      have hc : ContinuousWithinAt (fun s : ℝ => g (s, z.2)) (Icc 0 1) z.1 :=
        ((hg.contMDiffOn.continuousOn.mono fun w hw => ⟨mem_univ w, hw⟩) z hz).comp
          (f := fun s : ℝ => (s, z.2)) (by fun_prop) fun s hs => ⟨hs, mem_univ _⟩
      rw [show z = (z.1, z.2) from rfl, nhds_prod_eq]
      filter_upwards [(eventually_nhdsWithin_iff.1 (hc.eventually hO)).prod_inl _] with p hp hp1
      exact .inr (hmark (p.1, z.2) ⟨hp1, mem_univ _⟩
        (image_mono (iUnion_mono fun _ => ball_subset_closedBall) (hp hp1)))
    · obtain ⟨ζ, hζ, -⟩ := hpt z hz
      obtain ⟨w, hw, hwζ⟩ := hub ζ
      rw [← hζ, ← hwζ] at hm ⊢
      exact mem_of_superset (prod_mem_nhds univ_mem (hU w (hw.trans h1) hm)) fun p hp _ => .inl hp.2

end FurtherProofs.FloerNaturality
