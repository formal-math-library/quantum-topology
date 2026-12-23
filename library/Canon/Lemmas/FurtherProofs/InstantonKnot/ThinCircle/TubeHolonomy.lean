/-
The holonomy of a connection with a twist along a knot.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DefectMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Stretched
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TorusSections

/-!
# The holonomy around the circles of the tube

The sum of a cylinder over a three-manifold and a closed four-manifold along a knot has a constant
connection on the side of the cylinder.  If this connection has a twist along the knot, then its
holonomy around the circles of the tube on the other side is neither `1` nor `-1`.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.inner_mem_target`: the shell which both sides contain.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.abs_re_holonomy_lt_one`: the holonomy.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A critical connection of the slice is flat in the tube, where there is no perturbation. -/
theorem CircleSum.IsSplit.curvature_tube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
    {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
    [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ}
    {S : CircleSum N.Slice L M u ℓ} {G : T.Stretch} {Q : (M → FormSpace) → M → FormSpace}
    {F' : QuaternionBundle T'} {Q' : (L → FormSpace) → L → FormSpace} (h : S.IsSplit W G Q F' Q')
    {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : N.term.IsCritical B) {p : Circle × ℂ}
    (hp : ‖p.2‖ ≤ S.size 2) (i j : Fin 3) : N.bundle.curvature B i j (S.tube p) = 0 := by
  have h1 (i : Fin 3) : N.bundle.curvature B (i + 1) (i + 2) (S.tube p) = 0 := by
    have h2 := hB.2 i (S.tube p)
    rwa [h.sliceTerm_eq_zero hB.1 hp, PiLp.zero_apply, add_zero] at h2
  have h3 := N.bundle.curvature_swap B i j (S.tube p)
  obtain rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ := (by decide : ∀ i j : Fin 3,
    i = j ∨ (∃ k, i = k + 1 ∧ j = k + 2) ∨ ∃ k, j = k + 1 ∧ i = k + 2) i j
  · rwa [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h3
  · exact h1 k
  · rw [h3, h1, neg_zero]

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {L : Type*} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] [IsManifold (𝓡 4) ∞ L] {T' : MetricFrame (𝓡 4) L 4}
  {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ c ρ : ℝ} {S : CircleSum N.Slice L M u ℓ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {G : T.Stretch}
  {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {U : FlatTube T' ℓ c (-1) ρ}
  {v : ℝ × EuclideanSpace ℝ (Fin 3)}

namespace CircleSum

/-- **Both sides contain a shell** about the circle. -/
theorem inner_mem_target (S : CircleSum N.Slice L M u ℓ) (hu : U.map = u) (hρ : S.radius 1 ≤ ρ)
    (hv : v ∈ tubeDomain (S.radius 0) (S.radius 1)) :
    u v ∈ S.inner.source ∧ S.inner (u v) ∈ S.outer.target := by
  have h1 {r : ℝ} (hr : r ≤ S.radius 1) (h : u v ∈ u '' {v | ‖v.2‖ ≤ r}) : ‖v.2‖ ≤ r := by
    obtain ⟨w, hw, hwv⟩ := h
    by_contra! hvr
    subst hu
    have h2 := ((U.map_eq_iff ⟨by linarith [norm_nonneg w.2], by
      linarith [hv.2, (show ‖w.2‖ ≤ r from hw)]⟩
        ⟨by linarith [norm_nonneg v.2], by linarith [hv.2]⟩).1 hwv).1
    exact hvr.not_ge (h2 ▸ hw)
  have h2 : u v ∈ S.inner.source := by
    rw [S.source_inner]
    exact fun h => hv.1.not_ge (h1 (S.strictMono_radius.monotone (by decide)) h)
  refine ⟨h2, ?_⟩
  obtain ⟨q, hq, hqv⟩ | ⟨p, hp, hpv⟩ := S.exists_eq (S.inner (u v))
  · rw [← hqv]
    refine S.outer.map_source ?_
    rw [S.source_outer]
    refine fun h => hq ⟨h.1.trans (S.strictMono_size.monotone (by decide)), ?_⟩
    obtain ⟨p, hp, hpq⟩ := h.2
    exact ⟨p, hp.trans (S.strictMono_size.monotone (by decide)), hpq⟩
  · have h3 : p ∈ S.inner.source := by
      rw [S.source_inner]
      rintro ⟨w, hw, rfl⟩
      exact hp ⟨w, (show ‖w.2‖ ≤ S.radius 0 from hw).trans
        (S.strictMono_radius.monotone (by decide)), rfl⟩
    rw [S.inner.injOn h3 h2 hpv] at hp
    exact (hp ⟨v, hv.2.le, rfl⟩).elim

/-- The shell lies over the open solid torus about the knot. -/
theorem exists_norm_lt (S : CircleSum N.Slice L M u ℓ) (hu : U.map = u) (hρ : S.radius 1 ≤ ρ)
    (hv : v ∈ tubeDomain (S.radius 0) (S.radius 1)) :
    ∃ w : ℂ, ‖w‖ < S.size 2 ∧ (S.outer.symm (S.inner (u v))).2 =
      S.tube (Circle.exp (2 * Real.pi / ℓ * v.1), w) := by
  obtain ⟨h1, h2⟩ := S.inner_mem_target hu hρ hv
  obtain ⟨w, hw⟩ := S.exists_tube_eq hv.1 hv.2.le
  refine ⟨w, ?_, hw⟩
  set q := S.outer.symm (S.inner (u v))
  set a := Circle.exp (2 * Real.pi / ℓ * v.1)
  have h3 : S.outer.source ∩ S.outer ⁻¹' S.inner.target ∈ 𝓝 (q.1, S.tube (a, (1 : ℝ) • w)) := by
    rw [one_smul, ← hw]
    refine (S.outer.isOpen_inter_preimage S.inner.open_target).mem_nhds
      ⟨S.outer.map_target h2, ?_⟩
    rw [mem_preimage, S.outer.right_inv h2]
    exact S.inner.map_source h1
  have h4 : Continuous fun r : ℝ => (q.1, S.tube (a, r • w)) :=
    continuous_const.prodMk (S.isTube.isLocalDiffeomorph.isLocalHomeomorph.continuous.comp
      (continuous_const.prodMk (continuous_id.smul continuous_const)))
  obtain ⟨r, hr, hr1⟩ := (((h4.continuousAt.eventually h3).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
  obtain ⟨-, p, hp, hpr⟩ := not_not.1 fun h => S.outer_notMem h hr.2
  rw [S.isTube.injective hpr, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr1.le)] at hp
  have h5 : 0 < S.size 2 := S.size_pos.trans (S.strictMono_size (by decide))
  by_contra! hw2
  nlinarith [mul_pos (sub_pos.2 hr1) (h5.trans_le hw2)]

variable {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {p : L} {s : N.Slice → ℍ[ℝ]}

/-- The constant connection is smooth where both sides meet. -/
theorem IsSplit.isSmoothAt_constant (h : S.IsSplit W G Q F' Q') (hB : N.bundle.IsConnection B)
    (hp : p ∈ S.inner.source) (hp' : S.inner p ∈ S.outer.target) :
    F'.forms.IsSmoothAt (G.components (S.constant B) ∘ S.inner) p := by
  have h1 : N.bundle.cylinder.IsConnection fun q => liftForm (B q.2) :=
    hB.path.isConnection_pathForm
  have h2 := (h.isIdentification_outer.symm.forms.isSmoothAt_comp_iff
    (f := fun q => liftForm (B q.2)) hp').2 (h1.1.isSmoothAt _)
  exact (h.isIdentification_inner.forms.isSmoothAt_comp_iff
    (f := G.components (S.constant B)) hp).2
      ((MetricBundle.isSmoothAt_components G F.toMetricBundle).2 h2)

/-- Parallel sections on the slice give parallel sections where both sides meet. -/
theorem IsSplit.defect_constant (h : S.IsSplit W G Q F' Q') (hp : p ∈ S.inner.source)
    (hp' : S.inner p ∈ S.outer.target)
    (hs : N.bundle.IsSmoothAt s (S.outer.symm (S.inner p)).2)
    (hd : N.bundle.defect B B s (S.outer.symm (S.inner p)).2 = 0) :
    F'.IsSmoothAt (fun p => s (S.outer.symm (S.inner p)).2) p ∧
      F'.defect (G.components (S.constant B) ∘ S.inner) (G.components (S.constant B) ∘ S.inner)
        (fun p => s (S.outer.symm (S.inner p)).2) p = 0 := by
  have h1 := QuaternionBundle.isSmoothAt_comp_snd hs
  have h2 := (h.isIdentification_outer.symm.isSmoothAt_comp_iff (f := fun q => s q.2) hp').2 h1
  have h3 := QuaternionBundle.defect_comp (A := fun q => liftForm (B q.2))
    (B := fun q => liftForm (B q.2)) h.isIdentification_outer.symm hp' h1.isDiffAt
  rw [QuaternionBundle.defect_liftForm hs, hd, show liftForm 0 = 0 from
    PiLp.ext (Fin.cases rfl fun _ => rfl)] at h3
  have h4 : (F.stretch G).defect (G.components (S.constant B)) (G.components (S.constant B))
      ((fun q => s q.2) ∘ S.outer.symm) (S.inner p) = 0 := by
    rw [QuaternionBundle.defect_components]
    refine PiLp.ext fun i => ?_
    rw [MetricFrame.Stretch.components_apply, show F.defect (S.constant B) (S.constant B)
      ((fun q => s q.2) ∘ S.outer.symm) (S.inner p) = 0 from h3]
    simp
  have h5 : (F.stretch G).IsSmoothAt ((fun q => s q.2) ∘ S.outer.symm) (S.inner p) := h2
  exact ⟨(h.isIdentification_inner.isSmoothAt_comp_iff hp).2 h5,
    (QuaternionBundle.defect_comp h.isIdentification_inner hp h5.isDiffAt).trans h4⟩

variable [CompactSpace L] [T2Space L]

/-- **A twist along the knot gives a holonomy other than `1` and `-1`** around the circles of the
tube. -/
theorem IsSplit.abs_re_holonomy_lt_one (h : S.IsSplit W G Q F' Q') (hu : U.map = u) (hℓ : 0 < ℓ)
    (hρ : S.radius 1 ≤ ρ) (hB : N.term.IsCritical B)
    (hB' : N.bundle.HasTwist (S.tube '' {p | ‖p.2‖ < S.size 2}) B)
    (hv : v ∈ tubeDomain (S.radius 0) (S.radius 1)) :
    |(U.holonomy F' (G.components (S.constant B) ∘ S.inner) (U.map v)).re| < 1 := by
  subst hu
  have hvρ : v ∈ tubeDomain (-1) ρ := ⟨by linarith [norm_nonneg v.2], hv.2.trans_le hρ⟩
  let γ (s : ℝ) : L := U.map (v.1 + s, v.2)
  have hγ : Continuous γ := (U.contMDiff_circle hvρ).continuous
  have hγℓ : Function.Periodic γ ℓ := fun s => by
    simpa [add_assoc] using U.map_add_period (v := (v.1 + s, v.2)) hvρ 1
  set O : Set L := S.inner.source ∩ S.inner ⁻¹' S.outer.target
  have hO : IsOpen O := S.inner.isOpen_inter_preimage S.outer.open_target
  have hγO (s : ℝ) : γ s ∈ O := S.inner_mem_target rfl hρ (v := (v.1 + s, v.2)) hv
  -- a connection which agrees with the given one along the circle
  obtain ⟨A, hA, hAγ⟩ : ∃ A, F'.IsConnection A ∧
      ∀ s, A =ᶠ[𝓝 (γ s)] G.components (S.constant B) ∘ S.inner := by
    have h1 (p : L) (i : Fin 4) : ((G.components (S.constant B) ∘ S.inner) p i).re = 0 := by
      have h2 (x : M) (j : Fin 4) : (S.constant B x j).re = 0 :=
        Fin.cases rfl (fun j => hB.1.2 _ j) j
      simp [MetricFrame.Stretch.components_apply, Fin.sum_univ_four, h2]
    obtain ⟨f, hf, hfγ⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := F'.imaginaryForms)
      (hγℓ.compact_of_continuous hℓ.ne' hγ).isClosed hO (range_subset_iff.2 hγO)
      fun p hp => QuaternionBundle.isParallel_imaginaryPart.isSmoothAt
        (h.isSmoothAt_constant hB.1 hp.1 hp.2)
    refine ⟨_, QuaternionBundle.isConnection_toForm hf, fun s => ?_⟩
    filter_upwards [hfγ _ (mem_range_self s)] with p hp
    rw [hp]
    exact toForm_imaginaryPart (h1 p)
  -- the circle over the universal cover of the solid torus
  choose w hw hwγ using fun s => S.exists_norm_lt rfl hρ (v := (v.1 + s, v.2)) hv
  obtain ⟨g, hg, hg1⟩ := hB'.exists_ne S.isTube hℓ hB.1 (fun _ hp => h.curvature_tube hB hp.le)
    (x := (v.1, w 0)) (hw 0)
  let z (s : ℝ) : {x : ℝ × ℂ | ‖x.2‖ < S.size 2} := ⟨(v.1 + s, w s), hw s⟩
  have hφ (s : ℝ) : ContinuousAt (fun p => (S.outer.symm (S.inner p)).2) (γ s) :=
    continuousAt_snd.comp ((S.outer.symm.continuousAt (hγO s).2).comp
      (S.inner.continuousAt (hγO s).1))
  have hz : Continuous z := by
    have h1 : Continuous fun s => S.tube (Circle.exp (2 * Real.pi / ℓ * (v.1 + s)), w s) :=
      (continuous_iff_continuousAt.2 fun s => (hφ s).comp hγ.continuousAt).congr hwγ
    have h2 := (S.isTube.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      S.isTube.injective).isInducing.continuous_iff.2 h1
    exact ((continuous_const.add continuous_id).prodMk (continuous_snd.comp h2)).subtype_mk _
  have hξ : (F'.between hA hA).IsParallelAlong γ (g ∘ z) := fun s => by
    obtain ⟨σ, hσ, hgσ⟩ := hg (z s)
    refine ⟨fun p => σ (S.outer.symm (S.inner p)).2, ?_, ?_⟩
    · rw [show torusCover S.tube ℓ (S.size 2) (z s) = _ from (hwγ s).symm] at hσ
      filter_upwards [hO.mem_nhds (hγO s), hAγ s, (hφ s).eventually hσ] with p hpO hpA hpσ
      have h1 := hpσ.2
      rw [QuaternionBundle.gradient_between] at h1
      have h2 := h.defect_constant hpO.1 hpO.2 hpσ.1 h1
      refine ⟨h2.1, ?_⟩
      rw [QuaternionBundle.gradient_between, ← h2.2]
      exact PiLp.ext fun i => by
        rw [QuaternionBundle.defect_apply, QuaternionBundle.defect_apply, hpA]
    · filter_upwards [hz.continuousAt.eventually hgσ] with r hr
      exact hr.trans (congrArg σ (hwγ r).symm)
  have h1 := U.turn_mul_holonomy hvρ hA hξ
  have h2 : U.holonomy F' (G.components (S.constant B) ∘ S.inner) (U.map v) =
      U.holonomy F' A (U.map v) := by
    rw [U.holonomy_map hvρ, U.holonomy_map hvρ]
    congr 1
    funext s
    have h3 : A (U.map (v.1 + s, v.2)) = _ := (hAγ s).self_of_nhds
    simp only [QuaternionBundle.alongCurve, h3]
    rfl
  rw [h2]
  by_contra! h3
  have h4 := U.norm_holonomy hvρ hA
  set a := U.holonomy F' A (U.map v)
  have h5 : a = (a.re : ℍ[ℝ]) := by
    have h5 : a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, h4, one_mul]
    have h6 : 1 ≤ a.re ^ 2 := (one_le_sq_iff_one_le_abs _).2 h3
    have h7 := sq_nonneg a.imI
    have h8 := sq_nonneg a.imJ
    have h9 := sq_nonneg a.imK
    ext
    · rfl
    · exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    · exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    · exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
  have h6 : w ℓ = w 0 := by
    have h7 : S.tube _ = S.tube _ := (hwγ ℓ).symm.trans
      ((congrArg (fun p => (S.outer.symm (S.inner p)).2) hγℓ.eq).trans (hwγ 0))
    exact congrArg Prod.snd (S.isTube.injective h7)
  have h7 : g (z ℓ) = g (z 0) := by
    rw [h5, ← Quaternion.coe_commutes] at h1
    have h8 : (a.re : ℍ[ℝ]) ≠ 0 := h5 ▸ norm_ne_zero_iff.1 (by simp [h4])
    exact (F'.turn _ _).injective (mul_left_cancel₀ h8 h1)
  refine hg1 ((congrArg g (Subtype.ext ?_)).trans (h7.trans (congrArg g (Subtype.ext ?_))))
  · exact congrArg (v.1 + ℓ, ·) h6.symm
  · exact congrArg (·, w 0) (add_zero v.1)

end CircleSum

end FurtherProofs.InstantonKnot
