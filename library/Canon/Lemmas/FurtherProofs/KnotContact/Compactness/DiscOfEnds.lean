/-
Discs of the setting of a cylindrical structure are discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ExponentialEnds

/-!
# Discs with cylinder ends

A disc of the setting of a cylindrical structure tends to cylinders over chords.  If the chords are
nondegenerate it is asymptotic to them, so it is one of the discs that are counted.

## Main results

* `KnotContact.Compactness.HasCylinderEnds.isDisc`
-/

open Set Filter Topology Metric

noncomputable section

namespace KnotContact.Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {R : ℝ} {T : Target}

/-- A disc of the setting with nondegenerate chords is a disc. -/
theorem HasCylinderEnds.isDisc (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    (hnd : ∀ c : Chord L, c.IsNondegenerate) (hT : T ∈ cylindricalTargets J) {k : ℕ}
    {x : Fin k → ℝ} (hx : StrictMono x) {c : Chord L × Bool} {e' : ℝ → Chord L × Bool}
    {u : ℂ → Phase}
    (hu : HasCylinderEnds T L R (chordCylinders L) (Finset.univ.image x) c e' u) :
    IsDisc L J x u (stripCylinder c) fun j => stripCylinder (e' (x j)) := by
  have hD : ∀ z : ℂ, (∀ b ∈ Finset.univ.image x, z ≠ (b : ℂ)) ↔ ∀ i, z ≠ (x i : ℂ) :=
    fun z => by simp
  have hm : ∀ z ∈ puncturedHalf x,
      z ∈ {z : ℂ | ∀ b ∈ Finset.univ.image x, z ≠ (b : ℂ)} ∩ upperHalf :=
    fun z hz => ⟨(hD z).2 hz.2, hz.1⟩
  refine ⟨hx, hu.contDiffOn.mono hm, fun z hz => hu.mapsTo (hm z hz), fun z hz => ?_,
    fun s hs => hu.boundary ⟨(hD s).2 fun i hi => hs i (by exact_mod_cast hi), ?_⟩, ?_, fun j => ?_⟩
  · rw [← hT.1 (hu.mapsTo (hm z hz))]
    exact hu.holomorphic z (hm z hz)
  · rw [frontier_upperHalf]
    exact Complex.ofReal_im s
  · obtain ⟨s, hs, h⟩ := hu.top
    refine isAsymptoticToCylinder_of_tendsto_infinity (r := ∑ i, |x i|) hJ hL (hnd _) hT hs
      (hu.toIsBoundedCurve.mono isClosed_closedBall.isOpen_compl fun z hz => (hD z).2 ?_) h
    rintro i rfl
    refine hz (mem_closedBall_zero_iff.2 ?_)
    rw [Complex.norm_real]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  · obtain ⟨s, hs, h⟩ := hu.ends (x j) (Finset.mem_image_of_mem x (Finset.mem_univ j))
    have h1 : ∀ᶠ z in 𝓝 (x j : ℂ), ∀ i, i ≠ j → z ≠ (x i : ℂ) :=
      eventually_all.2 fun i => (em (i = j)).elim (fun h => .of_forall fun z h' => absurd h h')
        fun h => (eventually_ne_nhds (by exact_mod_cast hx.injective.ne (Ne.symm h))).mono
          fun z hz _ => hz
    obtain ⟨r, hr, h2⟩ := eventually_nhds_iff_ball.1 h1
    refine isAsymptoticToCylinder_of_tendsto hJ hL (hnd _) hT hr hs
      (hu.toIsBoundedCurve.mono (isOpen_ball.sdiff isClosed_singleton) fun z hz => (hD z).2 ?_) h
    intro i hi
    by_cases hij : i = j
    · exact hz.2 (hij ▸ hi)
    · exact h2 z hz.1 i hij hi

end KnotContact.Compactness

end
