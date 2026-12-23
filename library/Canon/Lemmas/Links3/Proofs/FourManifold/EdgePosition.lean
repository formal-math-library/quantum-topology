/-
Position along the edge of a Whitney disc is the official framed Whitney disc with clean arcs.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.EdgePosition
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.TopologicalFour.Immersion.WhitneyDisc

/-!
# Position along the edge and framed Whitney discs

The Whitney discs of `DiscEmbedding.IsEdgePosition` are local diffeomorphisms from the model with
coordinates `(w, z)`, those of `TopologicalFour.WhitneyDisc` from the model with coordinates
`((t, u, v), r)`; the two models agree under `w = t - i r`, `z = u + i v`.

## Main results

* `Published3.Links.EdgePosition.isEdgePosition`: a Whitney disc of two compact surfaces whose arcs
  are clean is in position along its edge.
* `Published3.Links.EdgePosition.isEdgePosition_iff`: for immersed surfaces the two notions agree.
-/

open Set Function Filter Manifold DiscEmbedding HandleCalculus.Wall TopologicalFour
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.EdgePosition

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A]
  [ChartedSpace HA A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {f : A → M} {Q : P → M} {j : ℝ × ℝ → P}

omit [NormedSpace ℝ P] in
/-- Near a point with one preimage, a family parametrised by a strip is the sheet of the strip. -/
theorem eventually_mem_range [CompactSpace A] [T2Space M] (hf : Continuous f)
    {S : OpenPartialHomeomorph (ℝ × ℝ) A} (hS : ∀ a ∈ S.source, f (S a) = Q (j a))
    (hj : Continuous j) {V : Set P} (hV : IsOpen V) (hVi : InjOn Q V) {a : ℝ × ℝ}
    (ha : a ∈ S.source) (haV : j a ∈ V) (hQ : ContinuousAt Q (j a))
    (hone : ∀ x, f x = f (S a) → x = S a) :
    ∀ᶠ z in 𝓝 (j a), Q z ∈ range f → z ∈ range j := by
  have hO : S '' (S.source ∩ j ⁻¹' V) ∈ 𝓝 (S a) :=
    S.image_mem_nhds ha (inter_mem (S.open_source.mem_nhds ha) ((hV.preimage hj).mem_nhds haV))
  have h := hf.isClosedMap.eventually_nhds_fiber (p := fun x => x ∈ S '' (S.source ∩ j ⁻¹' V))
    (f (S a)) fun x hx => by rw [hone x hx]; exact hO
  rw [hS a ha] at h
  filter_upwards [hQ.eventually h, hV.mem_nhds haV] with z hz hzV
  rintro ⟨x, hx⟩
  obtain ⟨b, ⟨hb, hbV⟩, rfl⟩ := hz x hx
  exact ⟨b, hVi hbV hzV ((hS b hb).symm.trans hx)⟩

/-- A surface which at a point is in a sheet is there parametrised by the sheet. -/
theorem exists_localStrip [IsManifold IA ∞ A]
    (hdim : Module.finrank ℝ EA = 2) (hf : ContMDiff IA I ∞ f)
    (hfd : ∀ x, Injective (mfderiv IA I f x)) (hj : ContDiff ℝ ∞ j)
    {r : P → ℝ × ℝ} (hr : ContDiff ℝ ∞ r) (hrj : ∀ a, r (j a) = a) {a₀ : ℝ × ℝ}
    (hQ : IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ Q (j a₀))
    (hsheet : ∀ᶠ z in 𝓝 (j a₀), Q z ∈ range f → z ∈ range j)
    {x : A} (hx : f x = Q (j a₀)) (hxi : IA.IsInteriorPoint x) :
    (∃ U ∈ 𝓝 x, InjOn f U) ∧
    ∃ χ : ℝ × ℝ → A, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) IA ∞ χ a₀ ∧ χ a₀ = x ∧
      ∀ᶠ a in 𝓝 a₀, f (χ a) = Q (j a) := by
  have : FiniteDimensional ℝ EA := FiniteDimensional.of_finrank_pos (by omega)
  have : CompleteSpace EA := FiniteDimensional.complete ℝ EA
  set Φ := hQ.localInverse
  have hΦ : Φ (f x) = j a₀ := by
    rw [hx]; exact hQ.localInverse_left_inv hQ.localInverse_mem_target
  set ψ : A → ℝ × ℝ := fun y => r (Φ (f y)) with hψ
  have hψx : ψ x = a₀ := by simp only [hψ, hΦ, hrj]
  have hsrc : f x ∈ Φ.source := by rw [hx]; exact hQ.localInverse_mem_source
  have hfc : ContinuousAt f x := hf.continuous.continuousAt
  have hψs : ∀ᶠ y in 𝓝 x, ContMDiffAt IA 𝓘(ℝ, ℝ × ℝ) ∞ ψ y := by
    filter_upwards [hfc.preimage_mem_nhds (Φ.open_source.mem_nhds hsrc)] with y hy
    exact (hr.contMDiff.contMDiffAt (x := Φ (f y))).comp y
      ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hy)).comp y (hf y))
  have hΦc : ContinuousAt (fun y => Φ (f y)) x :=
    (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hsrc)).continuousAt.comp hfc
  have hfψ : f =ᶠ[𝓝 x] (Q ∘ j) ∘ ψ := by
    filter_upwards [hfc.preimage_mem_nhds (Φ.open_source.mem_nhds hsrc),
      hΦc.eventually (hΦ.symm ▸ hsheet)] with y hy hy'
    have h1 : Q (Φ (f y)) = f y := hQ.localInverse_right_inv hy
    obtain ⟨b, hb⟩ := hy' (by rw [h1]; exact mem_range_self y)
    simp only [comp_apply, hψ]
    rw [← hb, hrj, hb, h1]
  have hQj : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (Q ∘ j) (ψ x) := by
    rw [hψx]
    exact (hQ.contMDiffAt.comp a₀ hj.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hψi : Injective (mfderiv IA 𝓘(ℝ, ℝ × ℝ) ψ x) := by
    have h := hfd x
    rw [hfψ.mfderiv_eq, mfderiv_comp x hQj (hψs.self_of_nhds.mdifferentiableAt (by simp))] at h
    exact Injective.of_comp h
  have hbij : ∀ ℓ : EA →L[ℝ] ℝ × ℝ, Injective ℓ → Bijective ℓ := fun ℓ h =>
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdim]; simp)
      (f := ℓ.toLinearMap)).1 h⟩
  have hψl : IsLocalDiffeomorphAt IA 𝓘(ℝ, ℝ × ℝ) ∞ ψ x :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hxi hψs (hbij _ hψi)
  refine ⟨?_, hψl.localInverse, ?_, ?_, ?_⟩
  · obtain ⟨U, hU, hUi⟩ := hψl.exists_injOn
    exact ⟨U, hU, fun y hy y' hy' h => hUi hy hy' (by simp only [hψ, h])⟩
  · rw [← hψx]; exact hψl.localInverse_isLocalDiffeomorphAt
  · rw [← hψx]; exact hψl.localInverse_left_inv hψl.localInverse_mem_target
  · have h1 : hψl.localInverse (ψ x) = x := hψl.localInverse_left_inv hψl.localInverse_mem_target
    have h2 := hψl.localInverse_contMDiffAt.continuousAt.eventually (h1.symm ▸ hfψ)
    rw [← hψx]
    filter_upwards [h2, hψl.localInverse_eventuallyEq_right] with a ha ha'
    rw [ha]
    exact congrArg (Q ∘ j) ha'

/-- A surface which near an arc of a sheet is in the sheet is there parametrised by a strip. -/
theorem exists_strip [IsManifold IA ∞ A] [CompactSpace A] [T2Space M]
    (hdim : Module.finrank ℝ EA = 2) (hf : ContMDiff IA I ∞ f)
    (hfd : ∀ x, Injective (mfderiv IA I f x)) {D : Set P} (hD : IsOpen D)
    (hQ : ∀ z ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ Q z) (hj : ContDiff ℝ ∞ j)
    {r : P → ℝ × ℝ} (hr : ContDiff ℝ ∞ r) (hrj : ∀ a, r (j a) = a)
    (harc : ∀ t ∈ Icc (-1 : ℝ) 1, j (t, 0) ∈ D)
    (hmem : ∀ t ∈ Icc (-1 : ℝ) 1, Q (j (t, 0)) ∈ range f)
    (hsheet : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 (j (t, 0)), Q z ∈ range f → z ∈ range j)
    (hinj : InjOn (fun t : ℝ => Q (j (t, 0))) (Icc (-1) 1))
    (hone : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ x, f x = Q (j (t, 0)) →
      IA.IsInteriorPoint x ∧ ∀ x', f x' = f x → x' = x) :
    ∃ S : OpenPartialHomeomorph (ℝ × ℝ) A,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) IA ∞ S S.source ∧ ContMDiffOn IA 𝓘(ℝ, ℝ × ℝ) ∞ S.symm S.target ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, (t, 0) ∈ S.source) ∧
      ∀ a ∈ S.source, j a ∈ D ∧ f (S a) = Q (j a) := by
  have : Nonempty A := ⟨(hmem 0 (by simp)).choose⟩
  have hQc : ∀ t ∈ Icc (-1 : ℝ) 1, ContinuousAt (Q ∘ j) (t, 0) := fun t ht =>
    (hQ _ (harc t ht)).contMDiffAt.continuousAt.comp hj.continuous.continuousAt
  -- the arc in the surface, near which the map is injective
  set K := f ⁻¹' ((fun t : ℝ => Q (j (t, 0))) '' Icc (-1) 1)
  have hK : IsCompact K := by
    refine (IsCompact.isClosed ?_).preimage hf.continuous |>.isCompact
    exact isCompact_Icc.image_of_continuousOn fun t ht =>
      ((hQc t ht).comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop)).continuousWithinAt
  have hloc : ∀ t (ht : t ∈ Icc (-1 : ℝ) 1) x (hx : f x = Q (j (t, 0))), _ := fun t ht x hx =>
    exists_localStrip hdim hf hfd hj hr hrj (hQ _ (harc t ht)) (hsheet t ht) hx (hone t ht x hx).1
  obtain ⟨O, hO, hOi⟩ := InjOn.exists_mem_nhdsSet (s := K) (f := f)
    (by
      rintro x ⟨t, ht, hx⟩ x' - h
      exact ((hone t ht x hx.symm).2 x' h.symm).symm)
    hK (fun x _ => hf.continuous.continuousAt)
    (by
      rintro x ⟨t, ht, hx⟩
      exact (hloc t ht x hx.symm).1)
  set σ : ℝ × ℝ → A := fun a => invFunOn f O (Q (j a))
  have hσ : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ a in 𝓝 ((t, 0) : ℝ × ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) IA ∞ σ a ∧ j a ∈ D ∧ f (σ a) = Q (j a) := by
    intro t ht
    obtain ⟨x, hx⟩ := hmem t ht
    obtain ⟨-, χ, hχ, hχx, hχf⟩ := hloc t ht x hx
    have hOx : O ∈ 𝓝 (χ (t, 0)) := hχx ▸ mem_nhdsSet_iff_forall.1 hO x ⟨t, ht, hx.symm⟩
    have hσχ : χ =ᶠ[𝓝 (t, 0)] σ := by
      filter_upwards [hχf, hχ.contMDiffAt.continuousAt.preimage_mem_nhds hOx] with a ha haO
      exact ((congrArg (invFunOn f O) ha).symm.trans (hOi.leftInvOn_invFunOn haO)).symm
    obtain ⟨Φ, hΦ, he⟩ := isLocalDiffeomorphAt_congr_of_eventuallyEq hχ hσχ
    filter_upwards [Φ.open_source.mem_nhds hΦ, hσχ, hχf,
      (hD.preimage hj.continuous).mem_nhds (harc t ht)] with a h1 h2 h3 h4
    exact ⟨⟨Φ, h1, he⟩, h4, by rw [← h2, h3]⟩
  obtain ⟨V, hV, hVi⟩ := InjOn.exists_mem_nhdsSet (f := Q ∘ j)
    (s := (fun t : ℝ => ((t, 0) : ℝ × ℝ)) '' Icc (-1) 1)
    (by
      rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
      rw [hinj ht ht' h])
    (isCompact_Icc.image (by fun_prop))
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact hQc t ht)
    (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨U, hU, hUi⟩ := (hQ _ (harc t ht)).exists_injOn
      exact ⟨j ⁻¹' U, hj.continuous.continuousAt.preimage_mem_nhds hU,
        fun a ha b hb h => (LeftInverse.injective hrj) (hUi ha hb h)⟩)
  obtain ⟨S, hSs, -, hS, hS1, hS2⟩ := exists_openPartialHomeomorph_of_injOn (I := 𝓘(ℝ, ℝ × ℝ))
    (J := IA) (n := ∞) (f := σ)
    (isOpen_interior (s := V ∩ {a | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) IA ∞ σ a ∧ j a ∈ D ∧
      f (σ a) = Q (j a)}))
    (fun a ha b hb h => hVi (interior_subset ha).1 (interior_subset hb).1 (by
      rw [comp_apply, comp_apply, ← (interior_subset ha).2.2.2, ← (interior_subset hb).2.2.2, h]))
    fun a ha => (interior_subset ha).2.1
  refine ⟨S, hS1, hS2, fun t ht => ?_, fun a ha => ?_⟩
  · rw [hSs, mem_interior_iff_mem_nhds]
    exact inter_mem (mem_nhdsSet_iff_forall.1 hV _ ⟨t, ht, rfl⟩) (hσ t ht)
  · rw [hSs] at ha
    rw [hS]
    exact (interior_subset ha).2.2

/-- The coordinates `((t, u, v), r)` of the point `(t - i r, u + i v)`. -/
def discCoord : (ℂ × ℂ) ≃L[ℝ] (ℝ × ℝ × ℝ) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ((p.1.re, p.2.re, p.2.im), -p.1.im)
      invFun := fun z => (⟨z.1.1, -z.2⟩, ⟨z.1.2.1, z.1.2.2⟩)
      left_inv := fun p => by simp
      right_inv := fun z => by simp
      map_add' := fun p p' => by simp [add_comm]
      map_smul' := fun c p => by simp }

/-- The coordinates, written out. -/
theorem discCoord_apply (p : ℂ × ℂ) : discCoord p = ((p.1.re, p.2.re, p.2.im), -p.1.im) := rfl

/-- The point with given coordinates. -/
theorem discCoord_symm_apply (z : (ℝ × ℝ × ℝ) × ℝ) :
    discCoord.symm z = (⟨z.1.1, -z.2⟩, ⟨z.1.2.1, z.1.2.2⟩) := rfl

/-- The plane, parametrised. -/
def plane (a : ℝ × ℝ) : (ℝ × ℝ × ℝ) × ℝ := ((a.1, a.2, 0), 0)

/-- The bent plane, parametrised. -/
def bentPlane (b : ℝ × ℝ) : (ℝ × ℝ × ℝ) × ℝ := ((b.1, 0, b.2), b.1 ^ 2 - 1)

/-- The plane is the first sheet. -/
theorem discCoord_mem_range_plane {p : ℂ × ℂ} : discCoord p ∈ range plane ↔ p ∈ sheet := by
  simp only [mem_range, plane, discCoord_apply, sheet, mem_ofPred_eq, Prod.ext_iff, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, -, h1⟩, h2⟩
    exact ⟨by linarith, h1.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, ⟨rfl, rfl, h2.symm⟩, by rw [h1, neg_zero]⟩

/-- The bent plane is the second sheet. -/
theorem discCoord_mem_range_bentPlane {p : ℂ × ℂ} :
    discCoord p ∈ range bentPlane ↔ p ∈ sheet' := by
  simp only [mem_range, bentPlane, discCoord_apply, sheet', mem_ofPred_eq, Prod.ext_iff,
    Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨h0, h1, -⟩, h2⟩
    exact ⟨by rw [← h0]; linarith, h1.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, ⟨rfl, h2.symm, rfl⟩, by rw [h1]; ring⟩

/-- The bottom edge lies in the plane. -/
theorem discCoord_ofReal (t : ℝ) : discCoord ((t : ℂ), 0) = plane (t, 0) := by
  simp [discCoord_apply, plane]

/-- The top edge lies in the bent plane. -/
theorem discCoord_parabola (t : ℝ) : discCoord ((⟨t, 1 - t ^ 2⟩ : ℂ), 0) = bentPlane (t, 0) := by
  simp [discCoord_apply, bentPlane]

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B] {k : B → M} {q : ℂ × ℂ → M} {N : Set (ℂ × ℂ)}

/-- A Whitney disc whose arcs are clean is in position along its edge. -/
theorem isEdgePosition [CompactSpace A] [CompactSpace B] [T2Space M] (hf : Continuous f)
    (hk : Continuous k) {p p' : A × B} (W : WhitneyDisc IA IB I f k p p')
    (hfone : ∀ w ∈ bottomEdge, ∀ x, f x = W.toFun (discCoord (w, 0)) → ∀ x', f x' = f x → x' = x)
    (hkone : ∀ w ∈ topEdge, ∀ y, k y = W.toFun (discCoord (w, 0)) → ∀ y', k y' = k y → y' = y)
    (hbot : ∀ w ∈ bottomEdge, W.toFun (discCoord (w, 0)) ∈ range k → w ∈ topEdge)
    (htop : ∀ w ∈ topEdge, W.toFun (discCoord (w, 0)) ∈ range f → w ∈ bottomEdge) :
    IsEdgePosition I (W.toFun ∘ discCoord) (discCoord ⁻¹' W.domain) (range f) (range k) := by
  obtain ⟨V, hV, hVe, hVi⟩ := W.exists_injOn
  have hplate : whitneyPlate ⊆ discCoord ⁻¹' W.domain := by
    rintro ⟨w, z⟩ ⟨hw, hz⟩
    obtain rfl : z = 0 := hz
    have := W.bigon_subset w.re (-w.im) (by linarith [hw.2]) (by linarith [hw.1])
    simpa [discCoord_apply] using this
  have hb : ∀ w ∈ bottomEdge, ∃ t ∈ Icc (-1 : ℝ) 1, discCoord (w, 0) = plane (t, 0) :=
    fun w hw => by
      obtain ⟨ht, he⟩ := eq_of_mem_bottomEdge hw
      exact ⟨w.re, ht, by rw [← discCoord_ofReal, ← he]⟩
  have ht : ∀ w ∈ topEdge, ∃ t ∈ Icc (-1 : ℝ) 1, discCoord (w, 0) = bentPlane (t, 0) :=
    fun w hw => by
      obtain ⟨ht, he⟩ := eq_of_mem_topEdge hw
      exact ⟨w.re, ht, by rw [← discCoord_parabola, ← he]⟩
  refine ⟨W.isOpen_domain.preimage discCoord.continuous, fun z hz => ?_, hplate, fun w hw => ?_,
    fun w hw => ?_, hbot, fun w hw => ?_, fun w hw => ?_, htop, ?_⟩
  · exact (discCoord.toDiffeomorph.isLocalDiffeomorph z).comp I M (W.isLocalDiffeomorphAt _ hz)
  · obtain ⟨t, ht, he⟩ := hb w hw
    exact ⟨W.stripA (t, 0), by rw [comp_apply, he]; exact (W.eq_plane _ (W.arcA_subset t ht)).2⟩
  · obtain ⟨t, ht, he⟩ := hb w hw
    have h := eventually_mem_range (j := plane) (Q := W.toFun) (S := W.stripA) hf
      (fun a ha => (W.eq_plane a ha).2) (by unfold plane; fun_prop) hV hVi (W.arcA_subset t ht)
      (hVe t ht).1
      (W.isLocalDiffeomorphAt _ (W.eq_plane _ (W.arcA_subset t ht)).1).contMDiffAt.continuousAt
      (hfone w hw _ (by rw [he]; exact (W.eq_plane _ (W.arcA_subset t ht)).2))
    rw [← he] at h
    filter_upwards [discCoord.continuous.continuousAt.eventually h] with z hz hzf
    exact discCoord_mem_range_plane.1 (hz hzf)
  · obtain ⟨t, ht, he⟩ := ht w hw
    exact ⟨W.stripB (t, 0), by
      rw [comp_apply, he]; exact (W.eq_bentPlane _ (W.arcB_subset t ht)).2⟩
  · obtain ⟨t, ht, he⟩ := ht w hw
    have h := eventually_mem_range (j := bentPlane) (Q := W.toFun) (S := W.stripB) hk
      (fun a ha => (W.eq_bentPlane a ha).2) (by unfold bentPlane; fun_prop) hV hVi
      (W.arcB_subset t ht) (hVe t ht).2
      (W.isLocalDiffeomorphAt _ (W.eq_bentPlane _ (W.arcB_subset t ht)).1).contMDiffAt.continuousAt
      (hkone w hw _ (by rw [he]; exact (W.eq_bentPlane _ (W.arcB_subset t ht)).2))
    rw [← he] at h
    filter_upwards [discCoord.continuous.continuousAt.eventually h] with z hz hzf
    exact discCoord_mem_range_bentPlane.1 (hz hzf)
  · have hVw : ∀ w ∈ bottomEdge ∪ topEdge, discCoord (w, 0) ∈ V := by
      rintro w (hw | hw)
      · obtain ⟨t, ht, he⟩ := hb w hw
        exact he ▸ (hVe t ht).1
      · obtain ⟨t, ht, he⟩ := ht w hw
        exact he ▸ (hVe t ht).2
    intro w hw w' hw' h
    exact congrArg Prod.fst (discCoord.injective (hVi (hVw w hw) (hVw w' hw') h))

/-- A map in position along its edge to two immersed surfaces is a Whitney disc. -/
theorem exists_whitneyDisc [IsManifold IA ∞ A] [IsManifold IB ∞ B] [CompactSpace A]
    [CompactSpace B] [T2Space M] (hA : Module.finrank ℝ EA = 2) (hB : Module.finrank ℝ EB = 2)
    (hf : ContMDiff IA I ∞ f) (hk : ContMDiff IB I ∞ k)
    (hfd : ∀ x, Injective (mfderiv IA I f x)) (hkd : ∀ y, Injective (mfderiv IB I k y))
    (h : IsEdgePosition I q N (range f) (range k))
    (hfone : ∀ w ∈ bottomEdge, ∀ x, f x = q (w, 0) →
      IA.IsInteriorPoint x ∧ ∀ x', f x' = f x → x' = x)
    (hkone : ∀ w ∈ topEdge, ∀ y, k y = q (w, 0) →
      IB.IsInteriorPoint y ∧ ∀ y', k y' = k y → y' = y) :
    ∃ (p p' : A × B) (W : WhitneyDisc IA IB I f k p p'),
      W.toFun ∘ discCoord = q ∧ discCoord ⁻¹' W.domain = N := by
  set Q : (ℝ × ℝ × ℝ) × ℝ → M := q ∘ discCoord.symm with hQ
  have hQa : ∀ z, Q (discCoord z) = q z := fun z => by simp [hQ]
  have hD : IsOpen (discCoord.symm ⁻¹' N) := h.isOpen.preimage discCoord.symm.continuous
  have hQl : ∀ z ∈ discCoord.symm ⁻¹' N,
      IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) I ∞ Q z := fun z hz =>
    (discCoord.symm.toDiffeomorph.isLocalDiffeomorph z).comp I M (h.isLocalDiffeomorphAt _ hz)
  have hN : ∀ w ∈ whitneyDisc, discCoord (w, 0) ∈ discCoord.symm ⁻¹' N := fun w hw => by
    rw [mem_preimage, discCoord.symm_apply_apply]
    exact h.plate_subset ⟨hw, rfl⟩
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := exists_strip (j := plane) (r := fun z => (z.1.1, z.1.2.1)) hA
    hf hfd hD hQl (by unfold plane; fun_prop) (by fun_prop) (fun _ => rfl)
    (fun t ht => by
      rw [← discCoord_ofReal]
      exact hN _ (ofReal_mem_bottomEdge ht).1)
    (fun t ht => by
      rw [← discCoord_ofReal, hQa]
      exact h.bottom_mem _ (ofReal_mem_bottomEdge ht))
    (fun t ht => by
      rw [← discCoord_ofReal]
      filter_upwards [discCoord.symm.continuous.continuousAt.eventually
        (by rw [discCoord.symm_apply_apply]; exact h.bottom_sheet _ (ofReal_mem_bottomEdge ht))]
        with z hz hzf
      rw [← discCoord.apply_symm_apply z]
      exact discCoord_mem_range_plane.2 (hz hzf))
    (fun t ht t' ht' he => by
      simp only [← discCoord_ofReal, hQa] at he
      exact Complex.ofReal_injective (h.edge_injOn (Or.inl (ofReal_mem_bottomEdge ht))
        (Or.inl (ofReal_mem_bottomEdge ht')) he))
    (fun t ht x hx => hfone _ (ofReal_mem_bottomEdge ht) x (by
      rw [hx, ← discCoord_ofReal, hQa]))
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ := exists_strip (j := bentPlane)
    (r := fun z => (z.1.1, z.1.2.2)) hB
    hk hkd hD hQl (by unfold bentPlane; fun_prop) (by fun_prop) (fun _ => rfl)
    (fun t ht => by
      rw [← discCoord_parabola]
      exact hN _ (parabola_mem_topEdge ht).1)
    (fun t ht => by
      rw [← discCoord_parabola, hQa]
      exact h.top_mem _ (parabola_mem_topEdge ht))
    (fun t ht => by
      rw [← discCoord_parabola]
      filter_upwards [discCoord.symm.continuous.continuousAt.eventually
        (by rw [discCoord.symm_apply_apply]; exact h.top_sheet _ (parabola_mem_topEdge ht))]
        with z hz hzf
      rw [← discCoord.apply_symm_apply z]
      exact discCoord_mem_range_bentPlane.2 (hz hzf))
    (fun t ht t' ht' he => by
      simp only [← discCoord_parabola, hQa] at he
      exact congrArg Complex.re (h.edge_injOn (Or.inr (parabola_mem_topEdge ht))
        (Or.inr (parabola_mem_topEdge ht')) he))
    (fun t ht x hx => hkone _ (parabola_mem_topEdge ht) x (by
      rw [hx, ← discCoord_parabola, hQa]))
  refine ⟨(S (1, 0), T (1, 0)), (S (-1, 0), T (-1, 0)),
    { toFun := Q
      domain := discCoord.symm ⁻¹' N
      stripA := S
      stripB := T
      isOpen_domain := hD
      bigon_subset := fun t r htr hr => h.plate_subset ⟨⟨?_, ?_⟩, ?_⟩
      isLocalDiffeomorphAt := hQl
      exists_injOn := ?_
      contMDiffOn_stripA := hS1
      contMDiffOn_stripA_symm := hS2
      contMDiffOn_stripB := hT1
      contMDiffOn_stripB_symm := hT2
      arcA_subset := hS3
      arcB_subset := hT3
      cornerA := ⟨rfl, rfl⟩
      cornerB := ⟨rfl, rfl⟩
      eq_plane := hS4
      eq_bentPlane := hT4 }, funext hQa, ?_⟩
  · simpa [discCoord_symm_apply] using hr
  · simpa [discCoord_symm_apply, add_comm] using htr
  · rfl
  · have hs : ∀ z ∈ (fun t : ℝ => plane (t, 0)) '' Icc (-1) 1 ∪
        (fun t : ℝ => bentPlane (t, 0)) '' Icc (-1) 1,
        ∃ w ∈ bottomEdge ∪ topEdge, discCoord (w, 0) = z := by
      rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨_, Or.inl (ofReal_mem_bottomEdge ht), discCoord_ofReal t⟩
      · exact ⟨_, Or.inr (parabola_mem_topEdge ht), discCoord_parabola t⟩
    have hsD : ∀ z ∈ (fun t : ℝ => plane (t, 0)) '' Icc (-1) 1 ∪
        (fun t : ℝ => bentPlane (t, 0)) '' Icc (-1) 1, z ∈ discCoord.symm ⁻¹' N := fun z hz => by
      obtain ⟨w, hw | hw, rfl⟩ := hs z hz
      exacts [hN w hw.1, hN w hw.1]
    obtain ⟨V, hV, hVi⟩ := InjOn.exists_mem_nhdsSet (f := Q)
      (s := (fun t : ℝ => plane (t, 0)) '' Icc (-1) 1 ∪
        (fun t : ℝ => bentPlane (t, 0)) '' Icc (-1) 1)
      (fun z hz z' hz' he => by
        obtain ⟨w, hw, rfl⟩ := hs z hz
        obtain ⟨w', hw', rfl⟩ := hs z' hz'
        rw [hQa, hQa] at he
        rw [h.edge_injOn hw hw' he])
      ((isCompact_Icc.image (by unfold plane; fun_prop)).union
        (isCompact_Icc.image (by unfold bentPlane; fun_prop)))
      (fun z hz => (hQl z (hsD z hz)).contMDiffAt.continuousAt)
      fun z hz => (hQl z (hsD z hz)).exists_injOn
    refine ⟨interior V, isOpen_interior, fun t ht => ⟨?_, ?_⟩, hVi.mono interior_subset⟩
    · exact mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hV _ (Or.inl ⟨t, ht, rfl⟩))
    · exact mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hV _ (Or.inr ⟨t, ht, rfl⟩))
  · ext z; simp

/-- **Position along the edge is a Whitney disc with clean arcs.**  Let `f` and `k` be immersions
of compact surfaces.  If every point of the bottom edge comes from one point of the first surface
and every point of the top edge from one point of the second, off the boundary, then `q` is in
position along its edge to the two images exactly when it is, in the coordinates `discCoord`, a
Whitney disc of `f` and `k` whose arcs meet the other surface only in the corners. -/
theorem isEdgePosition_iff [IsManifold IA ∞ A] [IsManifold IB ∞ B] [CompactSpace A]
    [CompactSpace B] [T2Space M] (hA : Module.finrank ℝ EA = 2) (hB : Module.finrank ℝ EB = 2)
    (hf : ContMDiff IA I ∞ f) (hk : ContMDiff IB I ∞ k)
    (hfd : ∀ x, Injective (mfderiv IA I f x)) (hkd : ∀ y, Injective (mfderiv IB I k y))
    (hfone : ∀ w ∈ bottomEdge, ∀ x, f x = q (w, 0) →
      IA.IsInteriorPoint x ∧ ∀ x', f x' = f x → x' = x)
    (hkone : ∀ w ∈ topEdge, ∀ y, k y = q (w, 0) →
      IB.IsInteriorPoint y ∧ ∀ y', k y' = k y → y' = y) :
    IsEdgePosition I q N (range f) (range k) ↔
      (∃ (p p' : A × B) (W : WhitneyDisc IA IB I f k p p'),
        W.toFun ∘ discCoord = q ∧ discCoord ⁻¹' W.domain = N) ∧
      (∀ w ∈ bottomEdge, q (w, 0) ∈ range k → w ∈ topEdge) ∧
      ∀ w ∈ topEdge, q (w, 0) ∈ range f → w ∈ bottomEdge := by
  refine ⟨fun h => ⟨exists_whitneyDisc hA hB hf hk hfd hkd h hfone hkone, h.bottom_corner,
    h.top_corner⟩, ?_⟩
  rintro ⟨⟨p, p', W, rfl, rfl⟩, hb, ht⟩
  exact isEdgePosition hf.continuous hk.continuous W (fun w hw x hx => (hfone w hw x hx).2)
    (fun w hw y hy => (hkone w hw y hy).2) hb ht

end Published3.Links.EdgePosition
