/-
Sections of rank one and the functions on the surface.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Values

/-!
# Functions with a pole at the marked point

The functions on the surface of a marking with a pole at the marked point are the sections of the
trivial bundle of rank one.

## Main results

* `LaszloTheta.exists_mem_polarSections`: a function on the surface read on the half-plane.
* `LaszloTheta.finrank_riemannRochSpace_le`: the number of independent functions.
* `LaszloTheta.exists_exact_pole`: some function has a pole at the marked point and nowhere else.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops QuantumRep.SUn LowDimensionalTopology.TwistedHodge

namespace LaszloTheta

variable {g n : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X}

/-- The translation to a point of the plane, next to that point. -/
theorem tendsto_const_add_nhdsNE (a : ℂ) : Tendsto (fun s => a + s) (𝓝[≠] 0) (𝓝[≠] a) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_const_add a).tendsto' _ _
    (add_zero _)).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with s hs using by simpa using hs⟩

/-- Next to every point of the half-plane there is no other point of the marked orbit. -/
theorem eventually_ne_notMem_markedOrbit (hP : IsUniformisation h P) (z : ℍ) :
    ∀ᶠ w in 𝓝[≠] (z : ℂ), w ∈ {z : ℂ | 0 < z.im} \ markedOrbit h := by
  by_cases hz : (z : ℂ) ∈ markedOrbit h
  · obtain ⟨U, hU, hinj⟩ := hP.injOn z
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU,
      mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with w hw hwU hwi
    exact ⟨hwi, fun hm => hw (hinj hwU (mem_of_mem_nhds hU)
      (((hP.eq_iff_mem_markedOrbit ⟨w, hwi⟩).2 hm).trans
        ((hP.eq_iff_mem_markedOrbit z).2 hz).symm))⟩
  · exact mem_nhdsWithin_of_mem_nhds (eventually_notMem_markedOrbit hP hz)

/-- A function on the surface with a pole of order at most `n` is a section of rank one. -/
theorem exists_mem_polarSections (hP : IsUniformisation h P) {f : X → ℂ}
    (hf : RiemannSurface.MeromorphicOn f univ)
    (hn : ∀ x, ((-Finsupp.single (P Complex.I) (n : ℤ) x : ℤ) : WithTop ℤ) ≤
      RiemannSurface.order f x) :
    ∃ t ∈ polarSections h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n,
      ∀ z : ℍ, ∀ᶠ w in 𝓝[≠] (z : ℂ), t w 0 = f (P w) := by
  have hm : MeromorphicOn (f ∘ P) upperHalfPlaneSet := fun z hz =>
    (hP.meromorphicAt_apply f ⟨z, hz⟩).1 (hf _ (mem_univ _))
  set S := toMeromorphicNFOn (f ∘ P) upperHalfPlaneSet
  have hS : ∀ z : ℍ, S =ᶠ[𝓝[≠] (z : ℂ)] f ∘ P := fun z =>
    hm.toMeromorphicNFOn_eq_self_on_nhdsNE z.im_pos
  have han : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → AnalyticAt ℂ S z := fun z hz => by
    rw [← (meromorphicNFOn_toMeromorphicNFOn (f ∘ P) upperHalfPlaneSet
      z.im_pos).meromorphicOrderAt_nonneg_iff_analyticAt, meromorphicOrderAt_congr (hS z),
      ← hP.order_apply]
    simpa [Finsupp.single_eq_of_ne fun he => hz ((hP.eq_iff_mem_markedOrbit z).1 he)] using
      hn (P z)
  set t : ℂ → Fin 1 → ℂ := indicator ({z | 0 < z.im} \ markedOrbit h) fun z _ => S z
  have ht : ∀ w ∈ {z : ℂ | 0 < z.im} \ markedOrbit h, ∀ i, t w i = S w := fun w hw i =>
    congrFun (indicator_of_mem hw _) i
  have htf : ∀ z : ℍ, ∀ᶠ w in 𝓝[≠] (z : ℂ), t w 0 = f (P w) := fun z => by
    filter_upwards [hS z, eventually_ne_notMem_markedOrbit hP z] with w hw hw'
    rw [ht w hw', hw, comp_apply]
  refine ⟨t, ⟨fun i => ?_, fun x z hz => ?_, fun z hz => indicator_of_notMem (fun hzS => ?_) _, ?_⟩,
    htf⟩
  · exact DifferentiableOn.congr (f := S) (fun z hz =>
      (han ⟨z, hz.1⟩ hz.2).differentiableAt.differentiableWithinAt) fun z hz => ht z hz i
  · have hγ : ((markedGenerator h x • z : ℍ) : ℂ) ∉ markedOrbit h := fun hm =>
      hz ((smul_mem_markedOrbit_iff h _ z).1 hm)
    have hd := (hasDerivAt_moebius (markedGenerator h x) z.im_pos).tendsto_nhdsNE
      (inv_ne_zero (pow_ne_zero _ (denom_moebius_ne_zero (markedGenerator h x) z.im_pos)))
    rw [moebius_coe] at hd
    ext i
    rw [Matrix.one_mulVec, ht _ ⟨z.im_pos, hz⟩, ht _ ⟨UpperHalfPlane.im_pos _, hγ⟩]
    refine tendsto_nhds_unique
      ((han _ hγ).continuousAt.tendsto.comp (hd.mono_right nhdsWithin_le_nhds))
      (((han z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [hS z, hd.eventually (hS _),
      mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with w hw hw' hwi
    rw [comp_apply, hw, hw', moebius_coe _ ⟨w, hwi⟩]
    exact congrArg f ((hP.eq_iff ⟨w, hwi⟩ _).2 ⟨PresentedGroup.of (some x), rfl⟩)
  · exact hz.elim (not_le.2 hzS.1) hzS.2
  · have hI := hn (P Complex.I)
    rw [Finsupp.single_eq_same, ← UpperHalfPlane.coe_I, hP.order_apply] at hI
    obtain ⟨u, hu, hfu⟩ := (le_meromorphicOrderAt_iff (hm _ UpperHalfPlane.I.im_pos)).1 hI
    refine ⟨fun s _ => u (Complex.I + s), analyticAt_pi_iff.2 fun i =>
      AnalyticAt.comp_of_eq hu (by fun_prop) (add_zero _), ?_⟩
    have h0 := tendsto_const_add_nhdsNE Complex.I
    filter_upwards [h0.eventually hfu, h0.eventually (htf UpperHalfPlane.I), self_mem_nhdsWithin]
      with s hs hs' hne
    ext i
    rw [Subsingleton.elim i 0, Pi.smul_apply, hs']
    change s ^ n • (f ∘ P) (Complex.I + s) = _
    rw [hs, smul_smul, UpperHalfPlane.coe_I, add_sub_cancel_left, ← zpow_natCast,
      ← zpow_add₀ hne, add_neg_cancel, zpow_zero, one_smul]

variable [CompactSpace X] [ConnectedSpace X]

/-- **There are at least as many sections of rank one as functions on the surface.** -/
theorem finrank_riemannRochSpace_le (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (n : ℕ) :
    finrank ℂ (RiemannSurface.riemannRochSpace (Finsupp.single (P Complex.I) (n : ℤ))) ≤
      functionCount h n := by
  have hR : ∀ _ : Fin g × Fin 2, (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ Matrix.unitaryGroup (Fin 1) ℂ :=
    fun _ => one_mem _
  have hfin := finiteDimensional_polarSections (n := n) hP hc hR
  choose σ hσ using hP.surjective
  let T : (ℂ → Fin 1 → ℂ) →ₗ[ℂ] Germ (codiscrete X) ℂ :=
    { toFun := fun f => (fun x => f (σ x) 0 : X → ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (Submodule.finrank_mono fun φ hφ => ?_).trans (Submodule.finrank_map_le T _)
  obtain ⟨f, rfl, hf, -⟩ := id hφ
  rw [RiemannSurface.coe_mem_riemannRochSpace hf] at hφ
  obtain ⟨t, ht, htf⟩ := exists_mem_polarSections hP hf hφ
  refine ⟨t, ht, Germ.coe_eq.2 (eventuallyEq_iff_sub.2
    (RiemannSurface.eventuallyEq_zero_of_order_eq_top fun x => ?_))⟩
  rw [← hσ x, hP.order_apply, meromorphicOrderAt_eq_top_iff]
  filter_upwards [htf (σ x), eventually_ne_notMem_markedOrbit hP (σ x)] with w hw hw'
  obtain ⟨y, hy⟩ := (hP.eq_iff ⟨w, hw'.1⟩ (σ (P w))).1 (hσ _).symm
  have h1 := IsUniformisation.apply_smul hc (f := fun z => t z 0)
    ⟨ht.1 0, fun x z hz => by simp only [ht.2.1 x z hz, Matrix.one_mulVec]⟩ y ⟨w, hw'.1⟩ hw'.2
  rw [hy] at h1
  change t (σ (P w)) 0 - f (P w) = 0
  rw [h1, hw, sub_self]

/-- Some function has a pole of exact order. -/
theorem exists_exact_pole (hP : IsUniformisation h P) : ∃ c > 0,
    ∃ t ∈ polarSections h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) c,
      ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ b 0 ≠ 0 ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ^ c * t (Complex.I + s) 0 = b s := by
  obtain ⟨c, hX⟩ : ∃ c, StableMappingClass.Moduli.HasSharpSeries X c :=
    ⟨_, StableMappingClass.Moduli.hasSharpSeries⟩
  obtain ⟨f, hf, hfD, hfp⟩ := hX (P Complex.I)
    (Finsupp.single (P Complex.I) ((c.toNat + 1 : ℕ) : ℤ)) (by
      rw [RiemannSurface.componentDegree_eq_degree, Finsupp.degree_single]
      have := Int.self_le_toNat c
      omega)
  obtain ⟨t, ht, htf⟩ := exists_mem_polarSections hP hf hfD
  rw [Finsupp.single_eq_same, ← UpperHalfPlane.coe_I, hP.order_apply, meromorphicOrderAt_eq_int_iff
    ((hP.meromorphicAt_apply f UpperHalfPlane.I).1 (hf _ (mem_univ _)))] at hfp
  obtain ⟨u, hu, hu0, hfu⟩ := hfp
  refine ⟨c.toNat + 1, Nat.succ_pos _, t, ht, fun s => u (Complex.I + s),
    AnalyticAt.comp_of_eq hu (by fun_prop) (add_zero _), by simpa using hu0, ?_⟩
  have h0 := tendsto_const_add_nhdsNE Complex.I
  filter_upwards [h0.eventually hfu, h0.eventually (htf UpperHalfPlane.I), self_mem_nhdsWithin]
    with s hs hs' hne
  rw [hs']
  change s ^ (c.toNat + 1) * (f ∘ P) (Complex.I + s) = _
  rw [hs, smul_eq_mul, ← mul_assoc, UpperHalfPlane.coe_I, add_sub_cancel_left, ← zpow_natCast,
    ← zpow_add₀ hne, add_neg_cancel, zpow_zero, one_mul]

end LaszloTheta
