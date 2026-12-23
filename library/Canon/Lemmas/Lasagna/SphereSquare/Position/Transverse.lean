/-
Motions that make a surface of the product of two spheres transverse to the spheres at infinity.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Motion
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# General position against the two spheres at infinity

`fibreValue` and `sectionValue` vanish on `{north} × S²` and on the antidiagonal.  By Sard's
theorem a small motion carries finitely many points, and a compact surface, to general position:
the surface meets each sphere in finitely many interior points, none on both, at each of which
the value of that sphere has injective differential along the surface.

## Main definitions

* `Lasagna.SphereSquare.fibreValue`, `Lasagna.SphereSquare.sectionValue`: the defining maps.

## Main results

* `Lasagna.SphereSquare.exists_motion_notMem`: finitely many points moved off the spheres.
* `Lasagna.SphereSquare.exists_motion_transverse`: a surface made transverse to them.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Metric Function Filter

noncomputable section

namespace Lasagna.SphereSquare

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The first point less the north pole, zero on `{north} × S²`. -/
def fibreValue (p : S2 × S2) : E3 := (p.1 : E3) - northPole

/-- The sum of the points, zero on the antidiagonal. -/
def sectionValue (p : S2 × S2) : E3 := (p.1 : E3) + p.2

/-- The zeros of `fibreValue`. -/
theorem fibreValue_eq_zero {p : S2 × S2} : fibreValue p = 0 ↔ p ∈ fibreEnd := by
  rw [fibreValue, sub_eq_zero]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The zeros of `sectionValue`. -/
theorem sectionValue_eq_zero {p : S2 × S2} : sectionValue p = 0 ↔ p ∈ sectionEnd := by
  rw [sectionValue, add_eq_zero_iff_neg_eq]
  exact ⟨fun h => Subtype.ext (h.symm.trans (coe_neg_sphere p.1).symm),
    fun h => ((congrArg Subtype.val h).trans (coe_neg_sphere p.1)).symm⟩

/-- The defining map of `{north} × S²` is smooth. -/
theorem contMDiff_fibreValue : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, E3) ∞ fibreValue :=
  (contMDiff_coe_sphere.comp contMDiff_fst).sub contMDiff_const

/-- The defining map of the antidiagonal is smooth. -/
theorem contMDiff_sectionValue : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, E3) ∞ sectionValue :=
  (contMDiff_coe_sphere.comp contMDiff_fst).add (contMDiff_coe_sphere.comp contMDiff_snd)

/-- The union of the two spheres is closed. -/
theorem isClosed_ends : IsClosed (fibreEnd ∪ sectionEnd) := by
  have h1 : fibreEnd = {p | fibreValue p = 0} := ext fun p => fibreValue_eq_zero.symm
  have h2 : sectionEnd = {p | sectionValue p = 0} := ext fun p => sectionValue_eq_zero.symm
  rw [h1, h2]
  exact (isClosed_eq contMDiff_fibreValue.continuous continuous_const).union
    (isClosed_eq contMDiff_sectionValue.continuous continuous_const)

/-- The parameters carrying one unit vector to another form a null set. -/
theorem null_setOf_cayley_eq {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    volume {v : E3 | cayley v b = a} = 0 :=
  measure_mono_null (t := {v | ∃ s ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), cayley v b = a ∧
      ∃ ξ, ξ ≠ 0 ∧ cayley v (fderiv ℝ (fun _ => b) s ξ) = fderiv ℝ (fun _ => a) s ξ})
    (fun v hv => ⟨0, mem_univ _, hv, EuclideanSpace.single 0 1, by simp, by simp⟩)
    (null_setOf_critical_cayley (a := fun _ => a) (b := fun _ => b) isOpen_univ
      (differentiableOn_const a) (differentiableOn_const b) (fun _ _ => ha) fun _ _ => hb)

/-- A neighbourhood contains a point off a null set. -/
theorem exists_mem_notMem_of_null {P : E3 → Prop} {N : Set E3} (hP : ∀ᶠ v in 𝓝 0, P v)
    (hN : volume N = 0) : ∃ v, P v ∧ v ∉ N := by
  by_contra h
  push Not at h
  exact (Measure.measure_pos_of_mem_nhds volume hP).ne' (measure_mono_null h hN)

/-- **Finitely many points are moved off the two spheres.** -/
theorem exists_motion_notMem {ι : Type*} [Finite ι] (c : ι → S2 × S2) :
    ∃ w, ∀ i, motion w (c i) ∉ fibreEnd ∪ sectionEnd := by
  obtain ⟨u, -, hu⟩ := exists_mem_notMem_of_null (P := fun _ => True) (by simp)
    (measure_iUnion_null fun i => null_setOf_cayley_eq (a := (northPole : E3))
      (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere (c i).1))
  obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_null (P := fun _ => True) (by simp)
    (measure_iUnion_null fun i => null_setOf_cayley_eq (a := -((c i).1 : E3)) (by simp)
      (norm_eq_of_mem_sphere (c i).2))
  refine ⟨(u, v), fun i h => ?_⟩
  rcases h with h | h
  · exact hu (mem_iUnion.2 ⟨i, congrArg Subtype.val h⟩)
  · refine hv (mem_iUnion.2 ⟨i, ?_⟩)
    have h' : cayley u (cayley v (c i).2) = -cayley u (c i).1 := congrArg Subtype.val h
    rw [← map_neg] at h'
    exact (LeftInverse.injective (cayley_neg_cayley u)) h'

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Zeros in the interior with injective differential on a compact surface are finitely many. -/
theorem finite_setOf_eq_zero [CompactSpace S] {h : S → E3}
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3) ∞ h)
    (hz : ∀ s, h s = 0 → (𝓡∂ 2).IsInteriorPoint s ∧ Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E3) h s)) :
    {s | h s = 0}.Finite := by
  refine (isClosed_eq hh.continuous continuous_const).isCompact.finite
    (isDiscrete_iff_nhdsWithin.2 ?_)
  intro s hs
  refine le_antisymm (fun U hU => ?_) (pure_le_nhdsWithin hs)
  suffices ∀ᶠ x in 𝓝 s, h x = 0 → x = s by
    rw [mem_pure] at hU
    exact mem_nhdsWithin_iff_eventually.2 (this.mono fun x hx hx0 => hx hx0 ▸ hU)
  obtain ⟨hi, hinj⟩ := hz s hs
  set e := extChartAt (𝓡∂ 2) s
  have hr : range (𝓡∂ 2) ∈ 𝓝 (e s) := mem_interior_iff_mem_nhds.1
    (interior_mono (extChartAt_target_subset_range s) (ModelWithCorners.isInteriorPoint_iff.1 hi))
  have hd : HasFDerivAt (h ∘ e.symm)
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E3 from mfderiv (𝓡∂ 2) 𝓘(ℝ, E3) h s) (e s) := by
    have := ((hh s).mdifferentiableAt (by simp)).hasMFDerivAt.2
    exact this.hasFDerivAt hr
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith
    (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E3 from mfderiv (𝓡∂ 2) 𝓘(ℝ, E3) h s).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  have hne : ∀ᶠ z in 𝓝[≠] (e s), (h ∘ e.symm) z ≠ 0 := by
    have := hd.eventually_ne ⟨K, hK⟩ (c := (0 : E3))
    simpa using this
  have hc : ContinuousAt e s := continuousAt_extChartAt s
  filter_upwards [hc.preimage_mem_nhds (eventually_nhdsWithin_iff.1 hne),
    extChartAt_source_mem_nhds (I := 𝓡∂ 2) s] with x hx hxs hx0
  by_contra hxne
  refine hx (fun he => hxne (e.injOn hxs (mem_extChartAt_source s) he)) ?_
  simp [e.left_inv hxs, hx0]

/-- **Critical parameters along a surface are null.** -/
theorem null_setOf_critical [SecondCountableTopology S] {f g : S → E3}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3) ∞ f) (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3) ∞ g)
    (hfn : ∀ s, ‖f s‖ = 1) (hgn : ∀ s, ‖g s‖ = 1) :
    volume {v : E3 | ∃ s, (𝓡∂ 2).IsInteriorPoint s ∧ cayley v (g s) = f s ∧
      ¬ Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E3) (fun x => cayley v (g x) - f x) s)} = 0 := by
  let O : S → Set (EuclideanSpace ℝ (Fin 2)) := fun x => interior (extChartAt (𝓡∂ 2) x).target
  let V : S → Set S := fun x =>
    (extChartAt (𝓡∂ 2) x).source ∩ extChartAt (𝓡∂ 2) x ⁻¹' O x
  obtain ⟨t, -, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := {s : S | (𝓡∂ 2).IsInteriorPoint s}) (f := V) fun x hx => mem_nhdsWithin_of_mem_nhds
      ((isOpen_extChartAt_preimage' x isOpen_interior).mem_nhds
        ⟨mem_extChartAt_source x, ModelWithCorners.isInteriorPoint_iff.1 hx⟩)
  have hsm : ∀ {k : S → E3}, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3) ∞ k → ∀ x, ∀ z ∈ O x,
      DifferentiableAt ℝ (k ∘ (extChartAt (𝓡∂ 2) x).symm) z := fun hk x z hz =>
    mdifferentiableAt_iff_differentiableAt.1 (((hk _).comp z
      ((contMDiffOn_extChartAt_symm x).contMDiffAt
        (mem_interior_iff_mem_nhds.1 hz))).mdifferentiableAt (by simp))
  refine measure_mono_null (fun v => ?_) ((measure_biUnion_null_iff htc).2 fun x _ =>
    null_setOf_critical_cayley (isOpen_interior : IsOpen (O x))
      (fun z hz => (hsm hf x z hz).differentiableWithinAt)
      (fun z hz => (hsm hg x z hz).differentiableWithinAt)
      (fun z _ => hfn _) fun z _ => hgn _)
  rintro ⟨s, hs, hv, hni⟩
  obtain ⟨x, hxt, hxs, hxO⟩ := mem_iUnion₂.1 (ht hs)
  refine mem_iUnion₂.2 ⟨x, hxt, extChartAt (𝓡∂ 2) x s, hxO, ?_⟩
  set e := extChartAt (𝓡∂ 2) x
  have hes : e.symm (e s) = s := e.left_inv hxs
  refine ⟨by simpa [hes] using hv, ?_⟩
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨ξ, h0, hξ⟩ := hni
  have hde : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e s
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e s) :=
    ((contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source (I := 𝓡∂ 2)])
      ).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd : HasFDerivAt (fun z => cayley v (g (e.symm z)) - f (e.symm z))
      ((cayley v).comp (fderiv ℝ (g ∘ e.symm) (e s)) - fderiv ℝ (f ∘ e.symm) (e s)) (e s) :=
    ((cayley v).hasFDerivAt.comp (e s) (hsm hg x _ hxO).hasFDerivAt).sub
      (hsm hf x _ hxO).hasFDerivAt
  have heq : (fun y => cayley v (g y) - f y) =ᶠ[𝓝 s]
      (fun z => cayley v (g (e.symm z)) - f (e.symm z)) ∘ e := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hxs] with y hy
    simp [e.left_inv hy]
  have hm := (hd.hasMFDerivAt.comp s hde).congr_of_eventuallyEq heq
  rw [hm.mfderiv] at h0
  refine ⟨mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e s ξ, fun hη => hξ ?_, sub_eq_zero.1 h0⟩
  exact (isInvertible_mfderiv_extChartAt hxs).injective (hη.trans (map_zero _).symm)

/-- **A surface is made transverse to the two spheres by a small motion.**  The motion keeps a
compact set off them which holds the boundary of the surface. -/
theorem exists_motion_transverse [CompactSpace S] {j : S → S2 × S2}
    (hj : ContMDiff (𝓡∂ 2) ((𝓡 2).prod (𝓡 2)) ∞ j) {K : Set (S2 × S2)} (hK : IsCompact K)
    (hjK : MapsTo j ((𝓡∂ 2).boundary S) K) (hKC : Disjoint K (fibreEnd ∪ sectionEnd)) :
    ∃ w, (∀ p ∈ K, motion w p ∉ fibreEnd ∪ sectionEnd) ∧
      {s | motion w (j s) ∈ fibreEnd ∪ sectionEnd}.Finite ∧
      (∀ s, motion w (j s) ∈ fibreEnd ∪ sectionEnd → (𝓡∂ 2).IsInteriorPoint s) ∧
      (∀ s, motion w (j s) ∈ fibreEnd → motion w (j s) ∉ sectionEnd ∧
        Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E3) (fun x => fibreValue (motion w (j x))) s)) ∧
      ∀ s, motion w (j s) ∈ sectionEnd →
        Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E3) (fun x => sectionValue (motion w (j x))) s) := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  -- the parameters that keep `K` off the spheres
  have hev : ∀ᶠ w in 𝓝 (0 : E3 × E3), ∀ p ∈ K, motion w p ∉ fibreEnd ∪ sectionEnd :=
    hK.eventually_forall_of_forall_eventually fun p hp =>
      (isClosed_ends.isOpen_compl.preimage contMDiff_motion.continuous).mem_nhds (by
        simpa [motion_zero] using disjoint_left.1 hKC hp)
  rw [show (0 : E3 × E3) = (0, 0) from rfl, nhds_prod_eq] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hev
  have hbd : ∀ {u v}, P u → Q v → ∀ s, motion (u, v) (j s) ∈ fibreEnd ∪ sectionEnd →
      (𝓡∂ 2).IsInteriorPoint s := fun hu hv s hs =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint s).resolve_right fun hb =>
      hPQ hu hv _ (hjK hb) hs
  have hp : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3) ∞ fun s => ((j s).1 : E3) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp hj)
  have hq : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3) ∞ fun s => ((j s).2 : E3) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp hj)
  -- the first parameter
  obtain ⟨u, hu, huN⟩ := exists_mem_notMem_of_null hP (null_setOf_critical
    (contMDiff_const (c := (northPole : E3))) hp (fun _ => norm_eq_of_mem_sphere northPole)
    fun s => norm_eq_of_mem_sphere (j s).1)
  have hfib : ∀ s, cayley u (j s).1 - (northPole : E3) = 0 → (𝓡∂ 2).IsInteriorPoint s ∧
      Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E3) (fun x => cayley u (j x).1 - (northPole : E3)) s) := by
    intro s hs
    have hi : (𝓡∂ 2).IsInteriorPoint s :=
      hbd hu hQ.self_of_nhds s (Or.inl (fibreValue_eq_zero.1 hs))
    exact ⟨hi, not_not.1 fun hn => huN ⟨s, hi, sub_eq_zero.1 hs, hn⟩⟩
  have hZ : {s | cayley u (j s).1 - (northPole : E3) = 0}.Finite :=
    finite_setOf_eq_zero (((cayley u).contMDiff.comp hp).sub contMDiff_const) hfib
  -- the second parameter
  obtain ⟨v, hv, hvN⟩ := exists_mem_notMem_of_null hQ (measure_union_null (null_setOf_critical
    hp.neg hq (fun s => (norm_neg _).trans (norm_eq_of_mem_sphere (j s).1))
      fun s => norm_eq_of_mem_sphere (j s).2)
    ((measure_biUnion_null_iff hZ.countable).2 fun s _ =>
      null_setOf_cayley_eq (a := -((j s).1 : E3)) (by simp) (norm_eq_of_mem_sphere (j s).2)))
  have hsec : ∀ s, sectionValue (motion (u, v) (j s)) =
      cayley u (cayley v (j s).2 - -((j s).1 : E3)) := fun s => by
    rw [sub_neg_eq_add, map_add, add_comm]
    rfl
  have hu0 : ∀ x, cayley u x = 0 → x = 0 := fun x h =>
    (LeftInverse.injective (cayley_neg_cayley u)) (h.trans (map_zero _).symm)
  have hmem : ∀ s, motion (u, v) (j s) ∈ sectionEnd → cayley v (j s).2 = -((j s).1 : E3) :=
    fun s hs => sub_eq_zero.1 (hu0 _ ((hsec s).symm.trans (sectionValue_eq_zero.2 hs)))
  have hd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3) ∞ fun x => cayley v (j x).2 - -((j x).1 : E3) :=
    ((cayley v).contMDiff.comp hq).sub hp.neg
  have hsinj : ∀ s, motion (u, v) (j s) ∈ sectionEnd →
      Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E3) (fun x => sectionValue (motion (u, v) (j x))) s) := by
    intro s hs
    rw [funext hsec]
    have h := ((cayley u).hasMFDerivAt).comp s ((hd s).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [show (fun x => cayley u (cayley v (j x).2 - -((j x).1 : E3))) =
      cayley u ∘ fun x => cayley v (j x).2 - -((j x).1 : E3) from rfl, h.mfderiv]
    exact (LeftInverse.injective (cayley_neg_cayley u)).comp (not_not.1 fun hn =>
      hvN (Or.inl ⟨s, hbd hu hv s (Or.inr hs), hmem s hs, hn⟩))
  refine ⟨(u, v), hPQ hu hv, ?_, hbd hu hv, fun s hs => ⟨fun hs' => ?_, ?_⟩, hsinj⟩
  · refine (hZ.union (finite_setOf_eq_zero
      (contMDiff_sectionValue.comp ((motion (u, v)).contMDiff.comp hj)) fun s hs => ?_)).subset ?_
    · exact ⟨hbd hu hv s (Or.inr (sectionValue_eq_zero.1 hs)),
        hsinj s (sectionValue_eq_zero.1 hs)⟩
    · rintro s (hs | hs)
      · exact Or.inl (fibreValue_eq_zero.2 hs)
      · exact Or.inr (sectionValue_eq_zero.2 hs)
  · exact hvN (Or.inr (mem_iUnion₂.2 ⟨s, fibreValue_eq_zero.2 hs, hmem s hs'⟩))
  · exact (hfib s (fibreValue_eq_zero.2 hs)).2

end Lasagna.SphereSquare

end
