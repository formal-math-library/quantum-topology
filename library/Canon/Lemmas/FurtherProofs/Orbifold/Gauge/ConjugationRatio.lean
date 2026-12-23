/-
Ratios of isomorphisms of bundles which are conjugations by unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FixedFibre
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Paste
import Canon.Lemmas.FurtherProofs.Orbifold.Nonseparating
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Involution
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SmoothConjugation

/-!
# Ratios of conjugations

Let two isomorphisms of bundles of quaternion algebras over an orbifold be the conjugations by unit
quaternions off a set which does not separate.  If the ratio of these is continuous there, then it
extends to a smooth section.  For the isomorphisms differ by an automorphism.  On the manifold over
the orbifold this is near each point the conjugation by a smooth function, which is the ratio up to
the sign, and the sign is constant.

## Main results

* `FurtherProofs.Orbifold.exists_contMDiffAt_of_dense`,
  `FurtherProofs.Orbifold.exists_contMDiffAt_eq`: unit quaternions over smooth automorphisms.
* `FurtherProofs.Orbifold.IsDoubleAt.exists_move_eventuallyEq`: local diffeomorphisms of the
  manifold over the identity are moves.
* `FurtherProofs.Orbifold.QuaternionBundle.IsConjugation.exists_ratio`: ratios.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

private theorem eventually_continuousAt {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W} {y : M}
    (hf : ContMDiffAt I 𝓘(ℝ, W) ∞ f y) : ∀ᶠ z in 𝓝 y, ContinuousAt f z :=
  ((contMDiffAt_iff_contMDiffAt_nhds (n := 0) (by simp)).1 (hf.of_le zero_le)).mono
    fun _ h => h.continuousAt

/-- Smooth linear maps which are conjugations by unit quaternions on a dense set: these are smooth
up to the sign. -/
theorem exists_contMDiffAt_of_dense {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {S : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {w : M → ℍ[ℝ]} {y : M} {D : Set M}
    (hS : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ S y) (hD : Dense D) (hw : ∀ z, ‖w z‖ = 1)
    (h : ∀ᶠ z in 𝓝 y, z ∈ D → ∀ v, S z v = w z * v * (w z)⁻¹) :
    ∃ u : M → ℍ[ℝ], ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u y ∧
      ∀ᶠ z in 𝓝 y, z ∈ D → w z = u z ∨ w z = -u z := by
  let C (c : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] c c⁻¹
  have hC : IsClosed (C '' Metric.sphere 0 1) := by
    refine ((isCompact_sphere _ _).image_of_continuousOn fun c hc => ?_).isClosed
    have h0 : c ≠ 0 := norm_ne_zero_iff.1 (by simp [mem_sphere_zero_iff_norm.1 hc])
    exact (((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).continuous.continuousAt).clm_apply
      (continuousAt_inv₀ h0)).continuousWithinAt
  have h1 (z : M) : ∃ c : ℍ[ℝ], ‖c‖ = 1 ∧ (S z ∈ C '' Metric.sphere 0 1 → S z = C c) := by
    by_cases h1 : S z ∈ C '' Metric.sphere 0 1
    · obtain ⟨c, hc, hcz⟩ := h1
      exact ⟨c, mem_sphere_zero_iff_norm.1 hc, fun _ => hcz.symm⟩
    · exact ⟨1, norm_one, fun h2 => absurd h2 h1⟩
  choose c hc hcS using h1
  have h2 : ∀ᶠ z in 𝓝 y, ∀ v, S z v = c z * v * (c z)⁻¹ := by
    filter_upwards [eventually_continuousAt hS, h.eventually_nhds] with z hz hz' v
    refine congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L v) (hcS z (hC.mem_of_frequently_of_tendsto
      ((mem_closure_iff_frequently.1 (hD z)).mp (hz'.mono fun a ha haD => ?_)) hz))
    exact ⟨w a, mem_sphere_zero_iff_norm.2 (hw a),
      ContinuousLinearMap.ext fun v => (ha haD v).symm⟩
  obtain ⟨u, hu, huc⟩ := PropertyP.exists_contMDiffAt_of_conj hS hc h2
  refine ⟨u, hu, ?_⟩
  filter_upwards [h, h2, huc] with z h3 h4 h5 hz
  rcases PropertyP.eq_or_eq_neg_of_forall_conj (hw z) (hc z) fun v => by rw [← h3 hz, h4]
    with h6 | h6 <;> rcases h5 with h7 | h7 <;> simp [h6, h7]

variable [FiniteDimensional ℝ E] [I.Boundaryless] {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- **Local diffeomorphisms over the identity** are moves near points of the manifold whose local
group has order at most two. -/
theorem IsDoubleAt.exists_move_eventuallyEq {j : OpenPartialHomeomorph X X} {x : X}
    {e : OpenPartialHomeomorph (Cover I X) (Cover I X)} (h : IsDoubleAt I (lift x : Cover I X))
    (he : OrbifoldSpace.IsLift j x e) (hj : ∀ z ∈ j.source, j z = z) :
    ∃ m : Move I X, lift x ∈ (move m).source ∧ move m (lift x) = lift x ∧
      (∀ᶠ u in 𝓝 (lift x), move m (move m u) = u) ∧ e =ᶠ[𝓝 (lift x)] move m := by
  obtain ⟨W, s, a, m, hx, hWe, hW, hs, ha, hm, -⟩ :=
    h.exists_involution (e.open_source.mem_nhds he.lift_mem_source)
  have hex : e (lift x) = lift x := by rw [he.apply_lift, hj x he.mem_source]
  have hWx := hW.isOpen.mem_nhds hx
  have he1 : Tendsto e (𝓝 (lift x)) (𝓝 (lift x)) := by
    simpa only [hex] using (e.continuousAt he.lift_mem_source).tendsto
  -- the diffeomorphism agrees at each point with one of two moves
  have h1 {u} (hu : u ∈ W) (hu' : e u ∈ W) : e u = u ∨ e u = move m u := by
    obtain ⟨k, hk, hku⟩ := hW.surjOn hu (a := e u) ⟨hu', by
      rw [mem_preimage, mem_singleton_iff, he.proj_apply (hWe hu),
        hj _ (he.proj_mem_source (hWe hu))]⟩
    obtain rfl | rfl := (hs k).1 hk
    · exact .inl (hku.symm.trans (ha u hu))
    · exact .inr hku.symm
  by_cases h2 : ∀ᶠ u in 𝓝 (lift x), e u = u
  · refine ⟨a, hW.subset_source ((hs a).2 (.inl rfl)) hx, ha _ hx, ?_, ?_⟩
    · filter_upwards [hWx] with u hu
      rw [ha u hu, ha u hu]
    · filter_upwards [h2, hWx] with u hu hu'
      rw [hu, ha u hu']
  have hsm := hW.subset_source ((hs m).2 (.inr rfl))
  have hW1 : ∀ᶠ u in 𝓝 (lift x), u ∈ W ∧ e u ∈ W := inter_mem hWx (he1 hWx)
  -- it is an involution, hence not the identity near any point close to the given one
  have h3 : ∀ᶠ u in 𝓝 (lift x), e (e u) = u := by
    filter_upwards [hW1, he1.eventually hW1] with u hu hu'
    rcases h1 hu.1 hu.2 with h3 | h3
    · rw [h3, h3]
    · rcases h1 hu'.1 hu'.2 with h4 | h4
      · rw [h4]
        exact e.injOn (hWe hu.2) (hWe hu.1) h4
      · rw [h4, h3, hm u hu.1]
  have h4 : ∀ᶠ u in 𝓝 (lift x), e u = move m u := by
    have h5 := not_frequently.1 fun h5 => h2 (eventually_eq_of_frequently
      (he.contMDiffAt he.lift_mem_source) h3 h5)
    filter_upwards [h5, hW1.eventually_nhds] with u hu hu'
    obtain ⟨hu1, -⟩ := hu'.self_of_nhds
    exact tendsto_nhds_unique_of_frequently_eq (e.continuousAt (hWe hu1))
      ((move m).continuousAt (hsm hu1)) ((not_eventually.1 hu).mp (hu'.mono fun z hz hne =>
        (h1 hz.1 hz.2).resolve_left hne))
  exact ⟨m, hsm hx, h4.self_of_nhds.symm.trans hex, mem_of_superset hWx hm, h4⟩

section Sections

variable {n : ℕ} {T : MetricFrame I X n} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {F : MetricBundle T W}

/-- **Automorphisms of bundles** are smooth on the fibres over the manifold. -/
private theorem exists_contMDiffAt_turn {j : OpenPartialHomeomorph X X} {U : X → W ≃ₗᵢ[ℝ] W} {x : X}
    (h : IsDoubleAt I (lift x : Cover I X)) (hU : F.IsCovered F j U) (hj : ∀ z ∈ j.source, j z = z)
    (hx : x ∈ j.source) :
    ∃ S : Cover I X → W →L[ℝ] W, ContMDiffAt I 𝓘(ℝ, W →L[ℝ] W) ∞ S (lift x) ∧
      ∀ᶠ u in 𝓝 (lift x), u ∈ regular → ∀ v,
        F.cover.turn (T.cover.index (lift x)) u (U (proj u) v) =
          S u (F.cover.turn (T.cover.index (lift x)) u v) := by
  obtain ⟨e, V, he⟩ := hU x hx
  obtain ⟨m, hm, hmx, hmm, hem⟩ := h.exists_move_eventuallyEq he.toIsLift hj
  set k := T.cover.index (lift x)
  have hk : lift x ∈ T.cover.source k := T.cover.mem_source_index _
  have hek : e (lift x) ∈ T.cover.source k := by rwa [hem.self_of_nhds, hmx]
  have h1 := (F.eventually_contMDiffAt_fibreMove hm hmx).self_of_nhds
  refine ⟨fun u => (F.fibreMove m (lift x) (move m u)).comp (F.cover.readMap F.cover e V k k u),
    ContMDiffAt.clm_comp (ContMDiffAt.comp_of_eq (g := F.fibreMove m (lift x)) h1
      ((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm)) hmx)
      (he.isCovered k k _ he.lift_mem_source hek hk), ?_⟩
  filter_upwards [hem, F.eventually_turn_move hm, F.eventually_fibreMove_fibreMove hm hmx hmm,
    e.open_source.mem_nhds he.lift_mem_source] with u h2 h3 h4 h5 hu v
  show _ = F.fibreMove m (lift x) (move m u) (F.cover.turn k (e u) (V u
    ((F.cover.turn k u).symm (F.cover.turn k u v))))
  rw [LinearIsometryEquiv.symm_apply_apply, he.apply_eq h5 (.inr hu), h2, h3 hu, h4 hu]

end Sections

variable {V : Set X}

/-- Two functions which are equal up to the sign off a set which does not separate. -/
theorem exists_contMDiffAt_eq (hV : IsNonseparating (proj ⁻¹' V : Set (Cover I X))ᶜ)
    {w u : Cover I X → ℍ[ℝ]} {y : Cover I X} (hu : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u y)
    (hw : ∀ z, ‖w z‖ = 1)
    (hwc : ∀ᶠ z in 𝓝 y, proj z ∈ V → ContinuousWithinAt w (proj ⁻¹' V) z)
    (h : ∀ᶠ z in 𝓝 y, proj z ∈ V → w z = u z ∨ w z = -u z) :
    ∃ c : Cover I X → ℍ[ℝ], ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ c y ∧
      ∀ᶠ z in 𝓝 y, proj z ∈ V → w z = c z := by
  have : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace (Cover I X) := ChartedSpace.locallyConnectedSpace H _
  obtain ⟨O, ⟨hO, hy, hOc⟩, hO'⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.1
    (hwc.and (h.and (eventually_continuousAt hu)))
  have h1 := hV.isPreconnected_diff hO hOc.isPreconnected
  rw [sdiff_compl] at h1
  have h2 {z} (hz : z ∈ O ∩ proj ⁻¹' V) : inner ℝ (w z) (u z) = 1 ∧ w z = u z ∨
      inner ℝ (w z) (u z) = -1 ∧ w z = -u z := by
    have h3 : inner ℝ (w z) (w z) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    refine ((hO' hz.1).2.1 hz.2).imp (fun h => ⟨by rw [← h, h3], h⟩) fun h => ⟨?_, h⟩
    rw [← neg_eq_iff_eq_neg.2 h, inner_neg_right, h3]
  rcases h1.eq_or_eq_neg_of_sq_eq (f := fun z => inner ℝ (w z) (u z)) (g := fun _ => (1 : ℝ))
    (fun z hz => (((hO' hz.1).1 hz.2).mono inter_subset_right).inner
      (hO' hz.1).2.2.continuousWithinAt) continuousOn_const
    (fun z hz => by rcases h2 hz with h | h <;> simp [h.1]) fun _ => one_ne_zero with h3 | h3
  · refine ⟨u, hu, mem_of_superset (hO.mem_nhds hy) fun z hz hzV => ?_⟩
    refine (h2 ⟨hz, hzV⟩).elim And.right fun h => ?_
    have h4 := h.1.symm.trans (h3 ⟨hz, hzV⟩)
    norm_num at h4
  · refine ⟨fun z => -u z, hu.neg, mem_of_superset (hO.mem_nhds hy) fun z hz hzV => ?_⟩
    refine (h2 ⟨hz, hzV⟩).elim (fun h => ?_) And.right
    have h4 := h.1.symm.trans (h3 ⟨hz, hzV⟩)
    norm_num at h4

variable (hV : IsNonseparating (proj ⁻¹' V : Set (Cover I X))ᶜ)
  (hVr : proj ⁻¹' V ⊆ (regular : Set (Cover I X))) {n : ℕ} {T : MetricFrame I X n}
  {F : QuaternionBundle T}
include hV hVr

/-- **Automorphisms which are conjugations** by unit quaternions off a set which does not separate:
these extend to the manifold near each point. -/
private theorem exists_isSmoothAt_of_conj {j : OpenPartialHomeomorph X X}
    {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : X} (h : IsDoubleAt I (lift x : Cover I X))
    (hU : F.IsCovered F.toMetricBundle j U) (hj : ∀ z ∈ j.source, j z = z) (hx : x ∈ j.source)
    (hF : ∀ x ∈ j.source ∩ V, ∀ q, F.IsSmoothAt (fun _ => q) x) {s : X → ℍ[ℝ]}
    (hs : ∀ x, ‖s x‖ = 1) (hsU : ∀ x ∈ j.source ∩ V, ∀ q, U x q = s x * q * (s x)⁻¹)
    (hsc : ContinuousOn s (j.source ∩ V)) : ∃ σ : Cover I X → ℍ[ℝ],
      F.cover.IsSmoothAt σ (lift x) ∧ ∀ᶠ u in 𝓝 (lift x), proj u ∈ V → σ u = s (proj u) := by
  obtain ⟨S, hS, hSU⟩ := exists_contMDiffAt_turn h hU hj hx
  set k := T.cover.index (lift x)
  have hD := hV.dense_compl
  rw [compl_compl] at hD
  have hjx : ∀ᶠ u : Cover I X in 𝓝 (lift x), proj u ∈ j.source :=
    continuous_proj.continuousAt.eventually (j.open_source.mem_nhds (by rwa [proj_lift]))
  have hw (u : Cover I X) : ‖F.cover.turn k u (s (proj u))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hs]
  obtain ⟨u, hu, hus⟩ := exists_contMDiffAt_of_dense hS hD hw (by
    filter_upwards [hSU, hjx] with u hu huj huV v
    obtain ⟨v, rfl⟩ := (F.cover.turn k u).surjective v
    rw [← hu (hVr huV), hsU _ ⟨huj, huV⟩, F.turn_mul, F.turn_mul]
    exact congrArg _ (F.onCover.turn_inv k u _))
  obtain ⟨c, hc, hcs⟩ := exists_contMDiffAt_eq hV hu hw (by
    filter_upwards [hjx.eventually_nhds, (T.cover.isOpen_source k).mem_nhds
      (T.cover.mem_source_index (lift x))] with z hz hk hzV
    have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
        (fun u => ((F.cover.turn k u).toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) z :=
      InstantonKnot.contMDiffAt_clm_of_apply fun q => (InstantonKnot.MetricBundle.isSmoothAt_iff
        hk).1 (MetricBundle.isSmoothAt_proj.1 (hF _ ⟨hz.self_of_nhds, hzV⟩ q))
    refine h1.continuousAt.continuousWithinAt.clm_apply ((continuousWithinAt_inter hz).1 ?_)
    exact (hsc _ ⟨hz.self_of_nhds, hzV⟩).comp continuous_proj.continuousWithinAt
      fun u hu => ⟨hu.2, hu.1⟩) hus
  refine ⟨fun u => (F.cover.turn k u).symm (c u), hc.congr_of_eventuallyEq
    (.of_forall fun u => (F.cover.turn k u).apply_symm_apply _), ?_⟩
  filter_upwards [hcs] with u hu huV
  rw [← hu huV, LinearIsometryEquiv.symm_apply_apply]

/-- **The ratio of two isomorphisms** which are conjugations by unit quaternions off a set that does
not separate extends to a smooth section, if it is continuous there. -/
theorem QuaternionBundle.IsConjugation.exists_ratio {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
    {T' : MetricFrame I' X' n} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X X'}
    {A A' : Set X} {hA : IsOpen A} {hA' : IsOpen A'} {g g' : X → ℍ[ℝ]}
    (hg : F.IsConjugation F' (j.restrOpen A hA) V g)
    (hg' : F.IsConjugation F' (j.restrOpen A' hA') V g') (h : IsLocallyDouble I X)
    (hAj : A ⊆ j.source) (hAj' : A' ⊆ j.source)
    (hF : ∀ x ∈ A ∩ A' ∩ V, ∀ q, F.IsSmoothAt (fun _ => q) x)
    (hc : ContinuousOn (fun x => (g x)⁻¹ * g' x) (A ∩ A' ∩ V)) : ∃ s : X → ℍ[ℝ], ∀ x ∈ A ∩ A',
      F.IsSmoothAt s x ∧ (x ∈ V → s x = (g x)⁻¹ * g' x) := by
  obtain ⟨U, hU, -, hUg⟩ := hg.exists_isCovered
  obtain ⟨U', hU', -, hUg'⟩ := hg'.exists_isCovered
  have hi {x : X} (hx : x ∈ ((j.restrOpen A' hA').trans (j.restrOpen A hA).symm).source) :
      x ∈ A ∩ A' ∧ j.symm (j x) = x := by
    have h1 : j.symm (j x) = x := j.left_inv hx.1.1
    have h2 : j.symm (j x) ∈ A := ((j.restrOpen A hA).map_target hx.2).2
    rw [h1] at h2
    exact ⟨⟨h2, hx.1.2⟩, h1⟩
  have hD := hV.dense_compl
  rw [compl_compl] at hD
  refine MetricBundle.exists_isSmoothAt_of_dense hD (hA.inter hA') fun x hx => ?_
  refine exists_isSmoothAt_of_conj hV hVr (h.isDoubleAt _) (hU'.trans hU.symm)
    (fun z hz => (hi hz).2) ⟨⟨hAj' hx.2, hx.2⟩, (j.restrOpen A hA).map_source ⟨hAj hx.1, hx.1⟩⟩
    (fun x hx => hF x ⟨(hi hx.1).1, hx.2⟩) (fun x => ?_) (fun x hx q => ?_)
    (hc.mono fun x hx => ⟨(hi hx.1).1, hx.2⟩)
  · rw [norm_mul, norm_inv, hg.norm_eq_one, hg'.norm_eq_one, inv_one, one_mul]
  · obtain ⟨h1, h2⟩ := hi hx.1
    have h3 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.norm_eq_one])
    show (U (j.symm (j x))).symm (U' x q) = _
    rw [h2, LinearIsometryEquiv.symm_apply_eq, hUg x ⟨⟨hAj h1.1, h1.1⟩, hx.2⟩,
      hUg' x ⟨⟨hAj' h1.2, h1.2⟩, hx.2⟩]
    simp [mul_assoc, h3]

end FurtherProofs.Orbifold
