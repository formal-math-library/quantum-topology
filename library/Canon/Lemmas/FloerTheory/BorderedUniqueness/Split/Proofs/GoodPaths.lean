/-
Regular paths that are the complex structure outside a core.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.SplitPair
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.Confinement
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.ScaledContinuity
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.RegularPoint
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.DivisorIsolated
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Regular
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Good paths

In a based diagram let `U` be a set that holds the upper circles and whose complement lies
in the closure of the regions of the basepoints.  The discs of the complex structure in classes
avoiding the basepoints then have all points in the closure of `U`: by positivity they miss the
regions of the basepoints, and a point that stays fixed would be a point of a generator on a lower
circle outside `U`.  So near the complex structure the discs of the paths of the data have their
points in any open set `U'` around that closure, and scaling a regular path towards the complex
structure by a function that is one on the tuples in `U'` and zero at the tuples that leave a
larger set gives a regular path of the same data.

## Main results

* `FloerTheory.BorderedUniqueness.discValues_subset_of_baseRegion`: the discs at the complex
  structure.
* `FloerTheory.BorderedUniqueness.exists_tupleCutoff`: the function.
* `FloerTheory.BorderedUniqueness.eventually_scaledPath_regular`: the scaled paths near the complex
  structure.
-/

open scoped Manifold ContDiff Topology ENNReal
open Topology
open Set Metric Filter HeegaardFloer FloerAnalysis FarFloer.Based
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Local

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ Tα' Tβ' : Set X} {x y : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- **Regularity is local at the disc**: the tori and the structures matter only in a
neighbourhood of its values. -/
private theorem isRegularDisc_congr_on (hp : 2 < p) (hp' : p ≠ ⊤) {O : Set X} (hO : IsOpen O)
    (hx : x ∈ O) (hy : y ∈ O) (hu : ∀ z, u z ∈ O)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ O, J s z = J' s z)
    (hα : ∀ z ∈ O, z ∈ Tα' ↔ z ∈ Tα) (hβ : ∀ z ∈ O, z ∈ Tβ' ↔ z ∈ Tβ)
    (h : TR.IsRegularDisc p J Tα Tβ x y u) : TR.IsRegularDisc p J' Tα' Tβ' x y u := by
  refine TR.isRegularDisc_of_intertwines (Θ := OpenPartialHomeomorph.ofSet O hO) hp hp'
    contMDiffOn_id contMDiffOn_id (fun s hs z hz v => ?_) hα hβ hu hx hy h u fun _ => rfl
  show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) id z (J s z v) =
    J' s z (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) id z v)
  rw [mfderiv_id, hJ s hs z hz]
  rfl

end Local

/-- The tuples in an open set form an open set, those in a closed one a closed one. -/
theorem isOpen_and_isClosed_setOf_points_subset {S : Type*} [TopologicalSpace S] {d : ℕ}
    (U : Set S) :
    (IsOpen U → IsOpen {x : SymmetricProductSpace S d | ∀ a ∈ points x, a ∈ U}) ∧
      (IsClosed U → IsClosed {x : SymmetricProductSpace S d | ∀ a ∈ points x, a ∈ U}) := by
  have h : SymmetricProductSpace.mk ⁻¹' {x : SymmetricProductSpace S d | ∀ a ∈ points x, a ∈ U} =
      univ.pi fun _ : Fin d => U := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, mem_univ_pi]
    exact ⟨fun h i => h _ (SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩),
      fun h a ha => by obtain ⟨i, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha; exact h i⟩
  exact ⟨fun hU => SymmetricProductSpace.isQuotientMap_mk.isOpen_preimage.1
      (h ▸ isOpen_set_pi finite_univ fun _ _ => hU),
    fun hU => SymmetricProductSpace.isQuotientMap_mk.isClosed_preimage.1
      (h ▸ isClosed_set_pi fun _ _ => hU)⟩

variable {D : BasedDiagram}

/-- A generator has its points on the upper circles. -/
theorem points_generator_subset {U : Set D.Surface} (hup : ∀ k, range (D.upper k) ⊆ U)
    (x : D.Generator) {a : D.Surface} (ha : a ∈ points x.1) : a ∈ U := by
  obtain ⟨q, hq, hqx⟩ := x.2.2
  obtain ⟨i, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hqx ▸ ha)
  exact hup i (hq i)

/-- The discs of the complex structure in classes avoiding the basepoints miss the regions of
the basepoints in the open disc. -/
theorem notMem_points_of_baseRegion {x y : D.Generator}
    {φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1}
    (hφ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (SymmetricProductSpace D.Surface D.d)) (TR.lowerTorus D)
      (TR.upperTorus D) x.1 y.1 φ)
    {q : D.Surface} (hq : q ∈ D.baseRegion) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    q ∉ points (diskExtension u z) := fun hqz => by
  obtain ⟨m, hm⟩ := mem_iUnion.1 hq
  have hq' := connectedComponentIn_subset _ _ hm
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves hq'
  have hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) q
      φ 0 := by
    have h0 := (hφ m 0).2 rfl
    have hw := D.w_notMem m
    rw [offCurves, curveUnion, curveUnion, ← iUnion_union_distrib] at hq'
    rw [← iUnion_union_distrib] at hw
    rw [offCurves, curveUnion, curveUnion, ← iUnion_union_distrib] at hm
    exact CLS.hasClassMultiplicity_of_mem_connectedComponentIn
      (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hw hm h0
  obtain ⟨hfin, hle⟩ := Bubble.finite_and_ncard_preimage_le isOpen_univ hqa hqb
    (fun _ _ => mem_univ _) hn hu.2.choose hu.2.choose_spec.1
    (Bubble.IsHolomorphicIn.of_mem_moduliSpace (fun _ _ _ _ _ => rfl) hu)
  have hempty := (ncard_eq_zero hfin).1 (by omega)
  refine (eq_empty_iff_forall_notMem.1 hempty) ((stripInv z).re, (stripInv z).im) ?_
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  refine ⟨⟨⟨re_stripInv_pos hz', re_stripInv_lt_one hz'⟩, mem_univ _⟩, ?_⟩
  show q ∈ points (diskExtension u (stripMap (_ + _ * Complex.I)))
  rwa [Complex.re_add_im, HeegaardFloer.stripMap_stripInv hz']

/-- **The discs at the complex structure.**  Their points lie in the closure of `U`. -/
theorem discValues_subset_of_baseRegion {U : Set D.Surface}
    (hup : ∀ k, range (D.upper k) ⊆ U) (hout : Uᶜ ⊆ closure D.baseRegion) :
    discValues D (complexStructurePath (SymmetricProductSpace D.Surface D.d)) ⊆
      {x | ∀ a ∈ points x, a ∈ closure U} := by
  rintro _ (⟨x, rfl⟩ | ⟨x, y, φ, hφ, u, hu, z₀, rfl⟩) a ha
  · exact subset_closure (points_generator_subset hup x ha)
  set f := diskExtension u
  have hfc : ContinuousOn f (closedBall (0 : ℂ) 1) := StripDisc.continuousOn_diskExtension
  have hhol : ∀ w ∈ ball (0 : ℂ) 1, ∀ᶠ v in 𝓝 w,
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) f v ∧
        planeDeriv f v Complex.I = Complex.I • planeDeriv f v 1 := fun w hw => by
    have h := Bubble.IsHolomorphicIn.of_mem_moduliSpace (V := univ) (fun _ _ _ _ _ => rfl) hu
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    exact ⟨((h.contMDiffOn v hv).contMDiffAt (isOpen_ball.mem_nhds hv)).mdifferentiableAt
      (by simp), h.equation v hv (mem_univ _)⟩
  -- in the open disc every point lies in `U`
  have key : ∀ w ∈ ball (0 : ℂ) 1, ∀ p ∈ points (f w), p ∈ U := by
    intro w hw p hp
    by_contra hpU
    have hwc : ContinuousAt f w := hfc.continuousAt (closedBall_mem_nhds_of_mem hw)
    rcases Bubble.eventually_mem_points_or_notMem hwc (hhol w hw) hp with hall | hiso
    · -- a point that stays is a point of a generator
      set H := {v : ℂ | p ∈ points (f v)}
      have hcl : ∀ v ∈ closedBall (0 : ℂ) 1, v ∈ closure (interior H ∩ ball 0 1) → v ∈ H :=
        fun v hv hvc =>
          (isClosed_setOf_mem_points p).closure_subset
            (((hfc v hv).mono fun b hb => ball_subset_closedBall hb.2).mem_closure hvc
              fun b hb => interior_subset (s := H) hb.1)
      have hsub : ball (0 : ℂ) 1 ⊆ interior H := by
        refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
          isOpen_interior ⟨w, hw, mem_interior_iff_mem_nhds.2 hall⟩ fun v ⟨hv, hvb⟩ => ?_
        have hvH : v ∈ H := hcl v (ball_subset_closedBall hvb)
          (mem_closure_iff_nhds.2 fun t ht => by
            obtain ⟨b, hbt, hb⟩ := mem_closure_iff_nhds.1 hv _
              (inter_mem ht (isOpen_ball.mem_nhds hvb))
            exact ⟨b, hbt.1, hb, hbt.2⟩)
        rcases Bubble.eventually_mem_points_or_notMem (hfc.continuousAt
          (closedBall_mem_nhds_of_mem hvb)) (hhol v hvb) hvH with h | h
        · exact mem_interior_iff_mem_nhds.2 h
        obtain ⟨b, hb, hbH⟩ := (mem_closure_iff_nhds.1 hv _
          (eventually_nhdsWithin_iff.1 h))
        rcases eq_or_ne b v with rfl | hne
        · exact hbH
        · exact absurd (interior_subset hbH) (hb hne)
      have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
      have hpI := hcl Complex.I hI (closure_mono (subset_inter hsub subset_rfl)
        (by rw [closure_ball _ one_ne_zero]; exact hI))
      have htop : f Complex.I = y.1 := by
        show diskExtension u Complex.I = _
        rw [StripDisc.diskExtension_apply hI]
        exact hu.2.choose.2.1 _ rfl
      exact hpU (points_generator_subset hup y (htop ▸ hpI))
    · -- otherwise a nearby point of a basepoint region is met
      obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        (inter_mem (isOpen_ball.mem_nhds hw) (eventually_nhdsWithin_iff.1 hiso))
      have : (𝓝[D.baseRegion] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hout hpU)
      obtain ⟨q, ⟨v, hv, hvq⟩, hqR⟩ := ((Bubble.eventually_exists_mem_points
        (l := 𝓝[D.baseRegion] p) (f := fun _ => f) (g := f) (q := id) isOpen_univ hr (mem_univ _) hp
        (fun v hv hvp => by_contra fun hne => (hrs hv).2 hne hvp)
        (hfc.mono fun v hv => ball_subset_closedBall (hrs hv).1)
        (fun v hv => ((hfc v (ball_subset_closedBall (hrs hv).1)).mono fun b hb =>
          ball_subset_closedBall (hrs hb).1).tendsto.comp tendsto_snd)
        (tendsto_id.mono_right nhdsWithin_le_nhds) (Eventually.of_forall fun _ v hv => by
          obtain ⟨h1, h2⟩ := (hhol v (hrs (ball_subset_closedBall hv)).1).self_of_nhds
          exact ⟨h1, fun _ => h2⟩)).and eventually_mem_nhdsWithin).exists
      exact notMem_points_of_baseRegion hφ hu hqR
        (hrs (ball_subset_closedBall hv)).1 hvq
  -- and so at the boundary, in the closure
  have hC := (isOpen_and_isClosed_setOf_points_subset (d := D.d) (closure U)).2 isClosed_closure
  have hz₀ : (z₀ : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; exact z₀.2
  have hmem : f (z₀ : ℂ) ∈ {x : SymmetricProductSpace D.Surface D.d |
      ∀ a ∈ points x, a ∈ closure U} :=
    hC.closure_subset (((hfc _ z₀.2).mono ball_subset_closedBall).mem_closure hz₀
      fun v hv b hb => subset_closure (key v hv b hb))
  rw [show f (z₀ : ℂ) = u z₀ from StripDisc.diskExtension_apply z₀.2] at hmem
  exact hmem a ha

/-- **A cut-off on tuples**: one at the tuples in a neighbourhood of a closed set, zero where a
point leaves a larger open set. -/
theorem exists_tupleCutoff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] [CompactSpace S] {d : ℕ} {F U : Set S} (hF : IsClosed F)
    (hU : IsOpen U) (hFU : F ⊆ U) :
    ∃ (ρ : SymmetricProductSpace S d → ℝ) (O : Set (SymmetricProductSpace S d)),
      ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧ IsOpen O ∧
      {x | ∀ a ∈ points x, a ∈ F} ⊆ O ∧ (∀ x ∈ O, ρ x = 1) ∧
      ∀ x, (∃ a ∈ points x, a ∉ U) → ρ x = 0 := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨χ, h0, h1, hI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (I := 𝓘(ℝ, Fin d → ℂ)) (n := ⊤)
    ((isOpen_and_isClosed_setOf_points_subset (d := d) U).1 hU).isClosed_compl
    ((isOpen_and_isClosed_setOf_points_subset (d := d) F).2 hF)
    (disjoint_compl_left.mono_right fun x hx a ha => hFU (hx a ha))
  obtain ⟨O, hO, hFO, hO1⟩ := eventually_nhdsSet_iff_exists.1 h1
  exact ⟨χ, O, χ.contMDiff, hI, hO, hFO, hO1, fun x ⟨a, ha, haU⟩ =>
    h0.self_of_nhdsSet x fun h => haU (h a ha)⟩

/-- **Scaled regular paths are regular.**  Let the values at the complex structure lie in the open
set on which the function is one.  Then near the complex structure the scaled paths are paths of
the data, and those of regular paths are regular. -/
theorem eventually_scaledPath_regular (A : AnalyticData D) (hD : D.IsAdmissible) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {ρ : SymmetricProductSpace D.Surface D.d → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hρI : ∀ x, ρ x ∈ Icc (0 : ℝ) 1)
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O) (hρ1 : ∀ x ∈ O, ρ x = 1)
    (hsub : discValues D (complexStructurePath (SymmetricProductSpace D.Surface D.d)) ⊆ O) :
    Filter.Eventually (α := EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)) (fun K =>
        A.IsPath (Scaling.scaledPath (fun _ => ρ) K) ∧
        ∀ (x y : D.Generator) (φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1),
          IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (Scaling.scaledPath (fun _ => ρ) K) (TR.lowerTorus D)
            (TR.upperTorus D) x.1 y.1 φ,
          ((∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ,
              (∃ z z', v z ≠ v z') →
                TR.IsRegularDisc p K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 v) →
            (∃ z z', u z ≠ u z') →
              TR.IsRegularDisc p (Scaling.scaledPath (fun _ => ρ) K) (TR.lowerTorus D)
                (TR.upperTorus D) x.1 y.1 u))
      (𝓝[{K | A.IsPath K}] complexStructurePath (SymmetricProductSpace D.Surface D.d)) := by
  set j := complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)
  have hj : A.IsPath j :=
    HeegaardFloer.ComplexStructurePath.isNearlySymmetricPathFor_smul_I A.isData.2.2.2.1 A.metric
  set l := 𝓝[{K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    A.IsPath K}] j
  let Φ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
      EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun K => Scaling.scaledPath (fun _ => ρ) K
  have hpath : ∀ K, A.IsPath K → A.IsPath (Φ K) := fun K hK =>
    Scaling.isNearlySymmetricPathFor_scaledPath A.diagonal_subset A.metric_mul_I hK
      (hρ.comp contMDiff_snd).contMDiffOn fun _ _ x => hρI x
  have hmem : ∀ᶠ K in l, A.IsPath K := mem_inf_of_right (mem_principal_self _)
  have hlim : Tendsto Φ l l := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem.mono hpath⟩
    have h := tendsto_scaledPath A.toNearlySymmetricData hρ hρI
      (l := comap Subtype.val l) (J := fun K : {K // A.IsPath K} => K.1) (fun K => K.2) hj
      (tendsto_comap.mono_right nhdsWithin_le_nhds)
    rw [scaledPath_complexStructurePath (d := D.d)] at h
    exact (tendsto_comap'_iff (m := Φ) (i := (Subtype.val : {K // A.IsPath K} → _))
      (Subtype.range_coe_subtype ▸ hmem)).1 h
  refine (hmem.and (hlim.eventually (eventually_forall_value_mem hD hj hO hsub))).mono
    fun K ⟨hK, hKO⟩ => ?_
  refine ⟨hpath K hK, fun x y φ hφ u hu hreg hne => ?_⟩
  have huO : ∀ z, u z ∈ O := fun z => hKO (Or.inr ⟨x, y, φ, hφ, u, hu, z, rfl⟩)
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ O,
      Scaling.scaledPath (fun _ => ρ) K s z = K s z := fun s hs z hz => by
    show Scaling.scaleToI (ρ z) (Scaling.modelMap (K s z)) = K s z
    rw [hρ1 z hz]
    exact Scaling.scaleToI_one (ContinuousLinearMap.ext fun v => hK.1.1 s hs z v)
      (A.isUnit_scaling hK hs z (right_mem_Icc.2 zero_le_one)).1
  obtain ⟨-, hW, hcls, hsm, heqn⟩ := hu
  have hv : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ :=
    ⟨hK.1, hW, hcls, hsm, fun z hz => (heqn z hz).trans (by
      rw [heq _ (MultiplicityPositive.stripCoordinate_mem_Icc hz)]
      rw [StripDisc.diskExtension_apply (ball_subset_closedBall hz)]
      exact huO _)⟩
  exact isRegularDisc_congr_on hp hp' hO (hKO (Or.inl ⟨x, rfl⟩)) (hKO (Or.inl ⟨y, rfl⟩)) huO
    (fun s hs z hz => (heq s hs z hz).symm) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (hreg u hv hne)

end FloerTheory.BorderedUniqueness

end
