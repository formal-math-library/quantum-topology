/-
Periodic domains of a connected balanced diagram as domains of classes.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.Sutured.CountedSpinc.PhaseFamily
import Canon.Lemmas.Sutured.Orientations.FramedTori

/-!
# Classes with a given domain

On a balanced diagram with connected surface and two or more circles in each family every function
of compact support with the corners of two generators is the domain of a class of disks between
them, and every periodic domain that of a class from a given generator to itself.  The boundary
paths of a function of compact support are invisible to the additive invariants of paths of the
surface without a point at which it vanishes.

## Main results

* `FurtherNotions.SuturedTransfer.exists_isDomain_of_corners`: the class of a function with corners.
* `FurtherNotions.SuturedTransfer.exists_loop_of_isPeriodicDomain`: the class of a periodic domain.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Topology Sutured Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace FurtherNotions.SuturedTransfer

universe u

section Surface

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S}

/-- The boundary paths of jumps of a function of compact support are invisible to the additive
invariants of paths of the surface without a point off the curves at which it vanishes. -/
theorem sum_boundary_eq_zero (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {o : S} (ho : o ∈ offCurves (range ∘ a) (range ∘ b)) {s t s' t' : Fin d → ℝ} {f : S → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p) (hfo : f o = 0)
    {K : Set S} (hK : IsCompact K) (hfK : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), p ∉ K → f p = 0)
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump f (a k) θ (crossCount θ (s k) (t k)))
    (hjb : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump f (b k) θ (crossCount θ (s' k) (t' k)))
    {G : Type u} [AddCommGroup G] {Θ : ∀ ⦃p q : puncture o⦄, Path p q → G}
    (hΘ : IsPathInvariant Θ) :
    (∑ k, Θ (curvePath (avoid o (a k) ((ne_of_mem_offCurves ho).1 k))
        ((ha.continuous k).subtype_mk _) (s k) (t k))) +
      ∑ k, Θ (curvePath (avoid o (b k) ((ne_of_mem_offCurves ho).2 k))
        ((hb.continuous k).subtype_mk _) (s' k) (t' k)) = 0 := by
  set g : Fin d ⊕ Fin d → Circle → puncture o :=
    Sum.elim (fun k => avoid o (a k) ((ne_of_mem_offCurves ho).1 k))
      fun k => avoid o (b k) ((ne_of_mem_offCurves ho).2 k)
  have key : ∀ {c c' : Circle → S} (h : ∀ z, c z ≠ o) (h' : ∀ z, c' z ≠ o),
      (range c ∩ range c').Finite → (range (avoid o c h) ∩ range (avoid o c' h')).Finite := by
    intro c c' h h' hf
    refine (hf.preimage Subtype.val_injective.injOn).subset ?_
    rintro _ ⟨⟨z, rfl⟩, w, hw⟩
    exact ⟨⟨z, rfl⟩, w, congrArg Subtype.val hw⟩
  have hfin : ∀ i j, (range (a i) ∩ range (b j)).Finite := fun i j =>
    (finite_curves_inter ha hb hab).subset (inter_subset_inter
      (subset_iUnion (fun k => range (a k)) i) (subset_iUnion (fun k => range (b k)) j))
  have hga : IsArrangement g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (k | k) z w hzw
      exacts [ha.injective k (congrArg Subtype.val hzw), hb.injective k (congrArg Subtype.val hzw)]
    · rintro (k | k)
      exacts [contMDiff_avoid _ (ha.contMDiff k), contMDiff_avoid _ (hb.contMDiff k)]
    · rintro (k | k) z
      exacts [ha.velocity_ne_zero k z, hb.velocity_ne_zero k z]
    · rintro (i | i) (j | j) hij
      · exact key _ _ ((ha.disjoint fun h => hij (congrArg Sum.inl h)).inter_eq ▸ finite_empty)
      · exact key _ _ (hfin i j)
      · exact key _ _ (inter_comm _ _ ▸ hfin j i)
      · exact key _ _ ((hb.disjoint fun h => hij (congrArg Sum.inr h)).inter_eq ▸ finite_empty)
  have hoff : ∀ p : puncture o, p ∉ ⋃ i, range (g i) →
      (p : S) ∈ offCurves (range ∘ a) (range ∘ b) := by
    intro p hp h
    rcases h with h | h <;> obtain ⟨k, z, hz⟩ := mem_iUnion.1 h
    exacts [hp (mem_iUnion.2 ⟨Sum.inl k, z, Subtype.ext hz⟩),
      hp (mem_iUnion.2 ⟨Sum.inr k, z, Subtype.ext hz⟩)]
  obtain ⟨U, hUf, hU, hoU⟩ := eventually_nhds_iff.1 (hf o ho)
  have hsupp : IsCompact (closure {p : puncture o | p ∉ ⋃ i, range (g i) ∧ f p ≠ 0}) := by
    have hKU : IsCompact (K \ U) := hK.diff hU
    refine IsCompact.of_isClosed_subset (s := (Subtype.val : puncture o → S) ⁻¹' (K \ U))
      (Subtype.isCompact_iff.2 ?_) isClosed_closure (closure_minimal (fun p hp => ⟨?_, fun h => ?_⟩)
        (hKU.isClosed.preimage continuous_subtype_val))
    · rwa [image_preimage_eq_of_subset fun z hz =>
        ⟨⟨z, fun h => hz.2 (mem_singleton_iff.1 h ▸ hoU)⟩, rfl⟩]
    · by_contra h
      exact hp.2 (hfK p (hoff p hp.1) h)
    · exact hp.2 ((hUf p h).trans hfo)
  have h := hga.sum_curvePath_eq_zero hΘ (f := fun p : puncture o => f p) (fun p hp => ?_) hsupp
    (s := Sum.elim s s') (t := Sum.elim t t') ?_
  · rw [Fintype.sum_sum_type] at h
    exact h
  · exact continuous_subtype_val.continuousAt.eventually (hf _ (hoff p hp))
  · rintro (k | k) θ hθ - -
    · exact (hasJump_avoid_iff _ _ θ _).2 (hja k θ fun j ⟨z, hz⟩ =>
        hθ (Sum.inr j) Sum.inr_ne_inl ⟨z, Subtype.ext hz⟩)
    · exact (hasJump_avoid_iff _ _ θ _).2 (hjb k θ fun j ⟨z, hz⟩ =>
        hθ (Sum.inl j) Sum.inl_ne_inr ⟨z, Subtype.ext hz⟩)

end Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {P : D.Surface → ℤ}

/-- **Every function of compact support with the corners of two generators is the domain of a
class** between them, on a connected surface with two or more circles in each family. -/
theorem exists_isDomain_of_corners [ConnectedSpace D.Surface] (hd : 2 ≤ D.size)
    {x y : D.Generator} (hP : ∀ z ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ z, P w = P z)
    {K : Set D.Surface} (hK : IsCompact K)
    (hPK : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), p ∉ K → P p = 0)
    (hc : DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) P
      (x : D.SymProduct) y) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P := by
  have : T2Space D.Surface := D.t2Space_surface
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjb⟩ :=
    DomainBoundary.exists_boundary ha hb D.crosses hP hc x.2 y.2
  have hC : IsCompact (circleSet D.lower ∪ circleSet D.upper) :=
    (isCompact_iUnion fun k => isCompact_range (ha.continuous k)).union
      (isCompact_iUnion fun k => isCompact_range (hb.continuous k))
  -- a point off the support
  obtain ⟨z, hz, hzn⟩ := not_subset.1 fun h => D.not_isCompact_connectedComponent
    (Classical.arbitrary D.Surface) ((hK.union hC).of_isClosed_subset isClosed_connectedComponent h)
  have hzo : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun h => hzn (Or.inr h)
  have hz0 : P z = 0 := hPK z hzo fun h => hzn (Or.inl h)
  have hloc : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ᶠ w in 𝓝 p, P w = P p :=
    fun p hp => DomainBoundary.eventually_eq_of_regions (DomainBoundary.isClosed_curves ha)
      (DomainBoundary.isClosed_curves hb) hP hp
  have hja' : ∀ k θ, (∀ j, D.lower k (Circle.exp θ) ∉ range (D.upper j)) →
      HasJump P (D.lower k) θ (crossCount θ (s k) (t k)) := fun k θ h => hja k θ (by simpa using h)
  have hjb' : ∀ k θ, (∀ j, D.upper k (Circle.exp θ) ∉ range (D.lower j)) →
      HasJump P (D.upper k) θ (crossCount θ (s' k) (t' k)) :=
    fun k θ h => hjb k θ (by simpa using h)
  obtain ⟨φ, hφ⟩ := exists_isDomain_sub ha hb D.crosses hd hzo hs ht hs' ht'
    (fun G _ Θ hΘ => sum_boundary_eq_zero ha hb D.crosses hzo hloc hz0 hK hPK hja' hjb' hΘ)
    hloc hja' hjb'
  exact ⟨φ, by simpa only [hz0, sub_zero] using hφ⟩

/-- **Every periodic domain is the domain of a class** from a given generator to itself, on a
connected surface with two or more circles in each family. -/
theorem exists_loop_of_isPeriodicDomain [ConnectedSpace D.Surface] (hd : 2 ≤ D.size)
    (x : D.Generator) (hP : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper)
      D.outerRegions P) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P := by
  obtain ⟨K, hK, hKP⟩ := D.exists_isCompact_of_nonOuter
  exact exists_isDomain_of_corners hd (DomainBoundary.eq_on_regions_of_isPeriodicDomain hP) hK
    (fun p hp hpK => hP.2.1 p (by_contra fun h => hpK (hKP p hp h)))
    (DomainBoundary.hasCorners_of_isPeriodicDomain D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses hP (x : D.SymProduct))

end FurtherNotions.SuturedTransfer

end
