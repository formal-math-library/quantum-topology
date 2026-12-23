import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.TwoCentres

/-!
# Disjoint homotopic curves

Two disjoint simple closed curves of a surface without boundary, compact or not, that are
homotopic and not null-homotopic are isotopic.  The isotopy stays in any open set about the
curves outside which there are only essential curves of other classes.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.exists_isotopy_of_disjoint`
-/

noncomputable section

open Set Function Filter Metric Topology Surface Canon

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.CurveIsotopy

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ConnectedSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- Disjoint homotopic curves are isotopic unless the first separates and the second does not. -/
theorem exists_isotopy_or_separates (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (haU : a.range ⊆ U) (hbU : b.range ⊆ U)
    (hab : Disjoint a.range b.range) (hh : IsHomotopicTo a b)
    (hn : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) (hO : HasOtherCurves U a) :
    (∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' a.range = b.range) ∨
      IsPreconnected b.rangeᶜ ∧ ¬ IsPreconnected a.rangeᶜ := by
  obtain ⟨e, he, rfl, heU⟩ := exists_annularBand_subset o
    (hU.inter a.isCompact_range.isClosed.isOpen_compl)
    (subset_inter hbU (disjoint_left.1 hab.symm))
  have hae : Disjoint a.range (range e) := disjoint_left.2 fun x hx hxe => (heU hxe).2 hx
  obtain ⟨K⟩ := nonempty_capping he
  obtain ⟨G, hG, hGs⟩ := K.exists_isDiscMap he (b := he.parallel 0) (fun t => rfl) hae hh
  have hac : Disjoint a.range (core e) := hab
  have hball : G '' ball 0 1 ⊆ G '' closedBall 0 1 := image_mono ball_subset_closedBall
  have hrim : ∀ i, K.disc i 0 ∈ G '' closedBall 0 1 → K.disc i 0 ∈ G '' ball 0 1 := by
    rintro i ⟨z, hz, hzi⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact ⟨z, mem_ball_zero_iff.2 h, hzi⟩
    · obtain ⟨x, hx, hxz⟩ := hGs.subset ⟨z, mem_sphere_zero_iff_norm.2 h, hzi⟩
      exact absurd hxz (K.toFun_ne (disjoint_left.1 hac hx) i)
  obtain ⟨i, hi⟩ := K.exists_disc_mem (isClosed_core he) hac hn hG hGs
  by_cases hi' : K.disc (!i) 0 ∈ G '' closedBall 0 1
  · have hall : ∀ j, K.disc j 0 ∈ G '' ball 0 1 := fun j => by
      rcases Bool.eq_or_eq_not j i with rfl | rfl
      exacts [hi, hrim _ hi']
    exact .inr ⟨K.isPreconnected_compl_core he hG fun j => hball (hall j),
      K.not_isPreconnected_compl_range he hac hG hGs hall⟩
  · exact .inl (K.exists_isotopy o hU he (heU.trans inter_subset_left) haU hac hh hn hO hG hGs
      (hball hi) hi')

/-- **Disjoint homotopic curves are isotopic**, inside any open set about them outside which there
are only essential curves of other classes. -/
theorem exists_isotopy_of_disjoint (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (haU : a.range ⊆ U) (hbU : b.range ⊆ U)
    (hab : Disjoint a.range b.range) (hh : IsHomotopicTo a b)
    (hn : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) (hO : HasOtherCurves U a) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' a.range = b.range := by
  rcases exists_isotopy_or_separates o hU haU hbU hab hh hn hO with h | ⟨hb, -⟩
  · exact h
  rcases exists_isotopy_or_separates o hU hbU haU hab.symm hh.symm (hh.symm.not_null hn)
    (hO.congr hh) with ⟨h, hh, hba⟩ | ⟨-, hb'⟩
  · obtain ⟨g, hg, hgl, -⟩ := hh.exists_inverse
    exact ⟨g, hg, by rw [← hba, hgl.image_image]⟩
  · exact absurd hb hb'

end FurtherProofs.DInvariant.CurveIsotopy
