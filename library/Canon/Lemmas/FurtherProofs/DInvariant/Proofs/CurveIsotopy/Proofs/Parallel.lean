import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Disjoint

/-!
# Parallels of a curve

A simple closed curve off a band that is homotopic to its core and not null-homotopic is carried
to a parallel of the core by an isotopy which keeps the core.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.exists_isotopy_parallel`
-/

noncomputable section

open Set Function Filter Metric Topology Surface Canon

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.CurveIsotopy

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ConnectedSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- A curve off a band that is homotopic to its core is isotopic, off the core, to a parallel of
it. -/
theorem exists_isotopy_parallel (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) {a : SimpleClosedCurve (𝓡 2) F}
    (hae : Disjoint a.range (range e)) (hh : IsHomotopicTo a (he.parallel 0))
    (hn : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) :
    ∃ s ≠ 0, ∃ h, IsIsotopicToIdIn (𝓡 2) (core e)ᶜ h ∧ h '' a.range = (he.parallel s).range := by
  have hcore : (he.parallel 0).range = core e := rfl
  have hce : core e ⊆ range e := fun x ⟨t, ht⟩ => ⟨_, ht⟩
  have hac : Disjoint a.range (core e) := hae.mono_right hce
  obtain ⟨K⟩ := nonempty_capping he
  obtain ⟨G, hG, hGs⟩ := K.exists_isDiscMap he (b := he.parallel 0) (fun t => rfl) hae hh
  have hball : G '' ball 0 1 ⊆ G '' closedBall 0 1 := image_mono ball_subset_closedBall
  have hrim : ∀ i, K.disc i 0 ∈ G '' closedBall 0 1 → K.disc i 0 ∈ G '' ball 0 1 := by
    rintro i ⟨z, hz, hzi⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact ⟨z, mem_ball_zero_iff.2 h, hzi⟩
    · obtain ⟨x, hx, hxz⟩ := hGs.subset ⟨z, mem_sphere_zero_iff_norm.2 h, hzi⟩
      exact absurd hxz (K.toFun_ne (disjoint_left.1 hac hx) i)
  obtain ⟨i, hi⟩ := K.exists_disc_mem (isClosed_core he) hac hn hG hGs
  by_cases hi' : K.disc (!i) 0 ∈ G '' closedBall 0 1
  · -- both new points in the disc: one curve separates and the other does not
    have hall : ∀ j, K.disc j 0 ∈ G '' ball 0 1 := fun j => by
      rcases Bool.eq_or_eq_not j i with rfl | rfl
      exacts [hi, hrim _ hi']
    obtain ⟨h, hh', him⟩ := exists_isotopy_of_disjoint o isOpen_univ (subset_univ _)
      (subset_univ _) hac hh hn fun x hx => absurd (mem_univ x) hx
    obtain ⟨φ, rfl⟩ := hh'.exists_diffeomorph
    refine absurd ?_ (K.not_isPreconnected_compl_range he hac hG hGs hall)
    have := K.isPreconnected_compl_core he hG fun j => hball (hall j)
    rw [← hcore, ← him, ← image_compl_eq (f := φ) φ.bijective] at this
    exact φ.toHomeomorph.isPreconnected_image.1 this
  · obtain ⟨θ, hθ, hθi, hθW, hθD, s, hs⟩ := K.exists_puncturedPlane he hG (hball hi)
      (W := {K.disc (!i) 0}ᶜ) isOpen_compl_singleton (fun y hy h => hi' (h ▸ hy)) fun h => h rfl
    have hθU : θ '' {0}ᶜ ⊆ (core e)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hθW z hz).1
    have hop := (isClosed_core he).isOpen_compl
    obtain ⟨h₁, hh₁, him₁⟩ := exists_isotopy_circle o hθ hθi hop hθU (fun t => hθD _
      (disjoint_left.1 hac ⟨t, rfl⟩) (image_mono sphere_subset_closedBall
        (hGs ▸ mem_image_of_mem _ ⟨t, rfl⟩))) hn
    obtain ⟨h₃, hh₃, hp⟩ := exists_isIsotopicToIdIn_parallel o isOpen_univ he (subset_univ _) s 0
    have him₃ : h₃ '' (he.parallel s).range = (he.parallel 0).range := by
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext hp)
    obtain ⟨h₂, hh₂, him₂⟩ := exists_isotopy_circle o hθ hθi hop hθU (γ := he.parallel s) hs
      (((isHomotopicTo_of_isotopy hh₃ him₃).trans hh.symm).not_null hn)
    obtain ⟨g, hg, hgl, -⟩ := hh₁.exists_inverse
    refine ⟨s, ?_, h₂ ∘ g, hh₂.comp hg, by rw [image_comp, ← him₁, hgl.image_image, him₂]⟩
    rintro rfl
    exact hθU (hs 0) ⟨0, rfl⟩

end FurtherProofs.DInvariant.CurveIsotopy
