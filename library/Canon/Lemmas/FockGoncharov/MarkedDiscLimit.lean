/-
Limits of framed local systems on the closed disc with marked points on its boundary.
-/
import Canon.Lemmas.FockGoncharov.Atlas.LimitSystem
import Canon.Lemmas.FockGoncharov.MarkedDisc

/-!
# Limits on the closed disc with marked points

A sequence of framed local systems on the closed disc with marked points on its boundary converges
exactly when the configurations of flags, seen from the centre, converge modulo projective
transformations.

## Main result

* `FurtherNotions.MarkedDisc.isLimit_iff`: convergence is that of configurations of flags.
-/

open CategoryTheory Filter Topology FockGoncharov
open scoped MatrixGroups unitInterval

noncomputable section

namespace FurtherNotions.MarkedDisc

variable {m : ℕ} {P : Finset Disc} [hP : Fact (∀ p ∈ P, ‖(p : ℂ)‖ = 1)]

/-- Moving flags by one class is continuous. -/
theorem continuous_const_smul_flag (a : PGL(m, ℂ)) : Continuous fun G : Flag ℂ m => a • G :=
  (continuous_quotient_smul (m := m)).comp
    ((continuous_const (y := quotClass a)).prodMk continuous_id)

/-- **Convergence on the disc with marked points is that of configurations of flags**: some
projective transforms of the flags of the systems, seen from the centre, converge to the flags of
the limit. -/
theorem isLimit_iff {Lseq : ℕ → FramedLocalSystem ℂ m P} {L : FramedLocalSystem ℂ m P} :
    FramedLocalSystem.IsLimit Lseq L ↔ ∃ a : ℕ → PGL(m, ℂ), ∀ p,
      Tendsto (fun k => a k • centreFlag (Lseq k) p) atTop (𝓝 (centreFlag L p)) := by
  constructor
  · rintro ⟨L', hiso, htr, hflag⟩
    choose η hη using hiso
    refine ⟨fun k => η k (centre P), fun p => ?_⟩
    simp only [← centreFlag_of_isIsomorphism (hη _)]
    obtain ⟨U, hU, hflat, hlim⟩ := hflag p
    obtain ⟨V, hV, hVU, hseg⟩ := exists_nhds_segment (P := P) hU
    obtain ⟨z, hz, hzV⟩ := ((eventually_centreFlag L p).and (preimage_mem_comap hV)).exists
    have e : ∀ k, centreFlag (L' k) p =
        transport (L' k).localSystem (segment z (centre P)) • (L' k).flag p z := fun k =>
      centreFlag_eq (L' k) p hV hseg (fun x y γ hγ => hflat k x y γ fun t => hVU (hγ t)) hzV _
    simp only [e, hz (segment z (centre P))]
    exact ((continuous_quotient_smul (m := m)).tendsto (quotClass (transport L.localSystem
      (segment z (centre P))), L.flag p z)).comp ((htr _ _ _).prodMk_nhds (hlim z (hVU hzV)))
  · rintro ⟨a, ha⟩
    refine ⟨fun k => ofFlags L.localSystem fun p => a k • centreFlag (Lseq k) p,
      fun k => isIsomorphic_iff.2 ⟨a k, fun p => centreFlag_ofFlags _ _ p⟩,
      fun x y γ => tendsto_const_nhds, fun p => ?_⟩
    obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.1 (eventually_centreFlag L p)
    refine ⟨V, hV, fun k x y γ _ => transport_segment_smul _ _ γ, fun z hz => ?_⟩
    have e : L.flag p z = transport L.localSystem (segment (centre P) z) • centreFlag L p := by
      rw [hVU hz (segment z (centre P)), ← mul_smul, transport_segment_mul, one_smul]
    rw [e]
    exact ((continuous_const_smul_flag _).tendsto _).comp (ha p)

end FurtherNotions.MarkedDisc
