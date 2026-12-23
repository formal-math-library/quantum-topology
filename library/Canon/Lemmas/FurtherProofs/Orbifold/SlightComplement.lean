/-
Parts of an orbifold whose complement has codimension two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Isomorphisms

/-!
# Parts of an orbifold with slight complement

Let the points of the manifold over an orbifold which do not lie over a part be a slight set.  Then
the part is dense, it is connected if the orbifold is so, and sections whose covariant derivatives
extend to the orbifold and isomorphisms of connections over the part extend to the orbifold.

## Main results

* `FurtherProofs.Orbifold.isPreconnected_of_isSlight`: connected parts.
* `FurtherProofs.Orbifold.MetricBundle.exists_isSmoothAt_of_isSlight`: sections.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_of_isSlight`: isomorphisms of
  connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq re_apply_of_map_mul)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- A connected open set stays connected without a set which does not separate it near any point. -/
private theorem isPreconnected_inter_of_forall {X : Type*} [TopologicalSpace X] {R D : Set X}
    (hR : IsPreconnected R) (hD : Dense D)
    (h : ∀ x ∈ R, ∃ N ∈ 𝓝 x, N ⊆ R ∧ IsPreconnected (N ∩ D)) : IsPreconnected (R ∩ D) := by
  let P (x y : X) : Prop := ∃ C ⊆ R ∩ D, IsPreconnected C ∧ (∃ N ∈ 𝓝 x, N ∩ D ⊆ C) ∧
    ∃ N ∈ 𝓝 y, N ∩ D ⊆ C
  have hP {x y : X} (hx : x ∈ R) (hy : y ∈ R) : P x y := by
    refine hR.induction₂ P (fun x hx => ?_) (fun x y z _ hy _ h h' => ?_)
      (fun x y _ _ ⟨C, hC, hC', h, h'⟩ => ⟨C, hC, hC', h', h⟩) hx hy
    · obtain ⟨N, hN, hNR, hN'⟩ := h x hx
      filter_upwards [nhdsWithin_le_nhds (eventually_mem_nhds_iff.2 hN)] with y hy
      exact ⟨N ∩ D, inter_subset_inter_left _ hNR, hN', ⟨N, hN, subset_rfl⟩, N, hy, subset_rfl⟩
    · obtain ⟨C, hC, h1, ⟨L, hL, h2⟩, N, hN, h3⟩ := h
      obtain ⟨C', hC', h1', ⟨N', hN', h3'⟩, L', hL', h2'⟩ := h'
      obtain ⟨w, hwD, hw, hw'⟩ := hD.inter_nhds_nonempty (inter_mem hN hN')
      exact ⟨C ∪ C', union_subset hC hC', h1.union w (h3 ⟨hw, hwD⟩) (h3' ⟨hw', hwD⟩) h1',
        ⟨L, hL, h2.trans subset_union_left⟩, L', hL', h2'.trans subset_union_right⟩
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨C, hC, hC', ⟨N, hN, h1⟩, N', hN', h2⟩ := hP hx.1 hy.1
  exact ⟨C, hC, h1 ⟨mem_of_mem_nhds hN, hx.2⟩, h2 ⟨mem_of_mem_nhds hN', hy.2⟩, hC'⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {D R : Set X}

private theorem dense_preimage (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ) :
    Dense (proj ⁻¹' D : Set (Cover I X)) :=
  compl_compl (proj ⁻¹' D : Set (Cover I X)) ▸ hD.dense_compl

/-- Parts with slight complement are dense. -/
theorem dense_of_isSlight (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ) : Dense D :=
  ((isOpenQuotientMap_proj I X).surjective.denseRange.dense_image continuous_proj
    (dense_preimage hD)).mono (image_preimage_subset _ _)

/-- **Slight sets do not separate** connected open sets of an orbifold. -/
theorem isPreconnected_of_isSlight [LocallyConnectedSpace H]
    (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ) (hR : IsOpen R) (hR' : IsPreconnected R) :
    IsPreconnected (R ∩ D) := by
  have := ChartedSpace.locallyConnectedSpace H (Cover I X)
  refine isPreconnected_inter_of_forall hR' (dense_of_isSlight hD) fun x hx => ?_
  obtain ⟨O, hO, hO', hxO, hOc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this
    (lift x : Cover I X) _
    ((hR.preimage continuous_proj).mem_nhds (by rwa [mem_preimage, proj_lift]))
  have h1 := isOpenMap_proj.image_mem_nhds (hO'.mem_nhds hxO)
  rw [proj_lift] at h1
  refine ⟨_, h1, image_subset_iff.2 hO, ?_⟩
  have h2 := (hD.isPreconnected_diff hO' hOc.isPreconnected).image proj continuous_proj.continuousOn
  rwa [sdiff_compl, image_inter_preimage] at h2

omit [I.Boundaryless] in
/-- Near a regular point functions on the manifold are functions on the orbifold. -/
private theorem exists_comp_proj_eventuallyEq {y : Cover I X} (hy : y ∈ regular) {Z : Type*}
    (g : Cover I X → Z) : ∃ f : X → Z, f ∘ proj =ᶠ[𝓝 y] g := by
  obtain ⟨N, hN, hyN, -, hinj⟩ := exists_injOn_proj hy
  have : Nonempty (Cover I X) := ⟨y⟩
  exact ⟨g ∘ Function.invFunOn proj N, eventually_of_mem (hN.mem_nhds hyN) fun z hz =>
    congrArg g (hinj.leftInvOn_invFunOn hz)⟩

namespace MetricBundle

variable {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- **Sections whose covariant derivative extends** over a slight set extend. -/
theorem exists_isSmoothAt_of_isSlight (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ)
    (hR : IsOpen R) {b : X → PiLp 2 fun _ : Fin n => V} (hb : ∀ x ∈ R, F.forms.IsSmoothAt b x)
    {f : X → V} (hf : ∀ x ∈ R ∩ D, F.IsSmoothAt f x ∧ F.gradient f x = b x) :
    ∃ g, (∀ x ∈ R, F.IsSmoothAt g x ∧ F.gradient g x = b x) ∧ EqOn g f (R ∩ D) := by
  have hO := hR.preimage (continuous_proj (I := I))
  obtain ⟨g, hg, hgf⟩ := hD.exists_isSmoothAt (F := F.cover) hO (b := b ∘ proj) (f := f ∘ proj)
    (fun y hy => isSmoothAt_proj.1 (hb _ hy)) fun y hy => by
      obtain ⟨h1, h2⟩ := hf (proj y) ⟨hy.1, not_not.1 hy.2⟩
      exact ⟨h1.isDiffAt.cover, PiLp.ext fun i => (h1.isDiffAt.deriv_proj i).trans
        (congrArg (fun v : PiLp 2 fun _ : Fin n => V => v i) h2)⟩
  have hd := dense_preimage hD
  have hgf' {y : Cover I X} (hy : proj y ∈ R) : ∀ᶠ z in 𝓝 y, proj z ∈ D → g z = f (proj z) :=
    eventually_of_mem (hO.mem_nhds hy) fun z hz hzD => hgf ⟨hz, not_not.2 hzD⟩
  obtain ⟨φ, hφ⟩ := exists_isSmoothAt_of_dense (F := F) hd hR fun x hx =>
    have hx' : proj (lift (I := I) x) ∈ R := by rwa [proj_lift]
    ⟨g, (hg _ hx').1, hgf' hx'⟩
  have h1 {y : Cover I X} (hy : proj y ∈ R) : φ (proj y) = g y :=
    (F.cover.turn (T.cover.index y) y).injective <| tendsto_nhds_unique_of_frequently_eq
      (ContMDiffAt.continuousAt (isSmoothAt_proj.1 (hφ _ hy).1)).tendsto
      (ContMDiffAt.continuousAt (hg y hy).1).tendsto <|
        ((mem_closure_iff_frequently.1 (hd y)).and_eventually
          ((hgf' hy).and (hO.mem_nhds hy))).mono fun z hz => congrArg (F.cover.turn _ z)
            (((hφ _ hz.2.2).2 hz.1).trans (hz.2.1 hz.1).symm)
  refine ⟨φ, fun x hx => ⟨(hφ x hx).1, ?_⟩, fun x hx => (hφ x hx.1).2 hx.2⟩
  have hx' : proj (lift (I := I) x) ∈ R := by rwa [proj_lift]
  refine (PiLp.ext fun i => InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq
    (eventually_of_mem (hO.mem_nhds hx') fun y hy => h1 hy) i).trans ((hg _ hx').2.trans ?_)
  rw [Function.comp_apply, proj_lift]

/-- **Parallel isomorphisms** over a part with slight complement extend to the orbifold. -/
theorem exists_isCoveredLift_of_isSlight {F' : MetricBundle T V}
    (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ)
    (hr : proj ⁻¹' D ⊆ (regular : Set (Cover I X))) {U : X → V ≃ₗᵢ[ℝ] V}
    (hU : ∀ x ∈ D, ∀ f, F.IsSmoothAt f x →
      F'.IsSmoothAt (fun y => U y (f y)) x ∧
        ∀ i, F'.deriv i (fun y => U y (f y)) x = U x (F.deriv i f x)) :
    ∃ U', EqOn U' U D ∧ ∀ x, ∃ (s : Set (Cover I X)) (hs : IsOpen s) (W : Cover I X → V ≃ₗᵢ[ℝ] V),
      F.IsCoveredLift F' (.refl X) U' x (.ofSet s hs) W := by
  have hd := dense_preimage hD
  choose s hs W hx hW hWU using fun x : X => hD.exists_isCovered (F := F.cover) (F' := F'.cover)
    (U := U ∘ proj) (fun y hy g hg => by
      obtain ⟨f, hf⟩ := exists_comp_proj_eventuallyEq (hr (not_not.1 hy)) g
      have hfs : F.IsSmoothAt f (proj y) := isSmoothAt_proj.2 (hg.congr_of_eventuallyEq hf)
      obtain ⟨h1, h2⟩ := hU (proj y) (not_not.1 hy) f hfs
      have h3 : (fun z => U (proj z) (g z)) =ᶠ[𝓝 y] (fun x => U x (f x)) ∘ proj :=
        hf.mono fun z hz => congrArg (U (proj z)) hz.symm
      exact ⟨(isSmoothAt_proj.1 h1).congr_of_eventuallyEq h3, fun i =>
        (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h3 i).trans
          ((h1.isDiffAt.deriv_proj i).trans ((h2 i).trans (congrArg (U (proj y))
            ((hfs.isDiffAt.deriv_proj i).symm.trans
              (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq hf i)))))⟩) (lift x)
  refine ⟨fun x => W x (lift x), fun x hxD => ?_, fun x => ⟨s x, hs x, W x,
    isCoveredLift_of_dense (F' := F) (F := F') (j := .refl X) (U := U)
      (e := fun x _ => .ofSet (s x) (hs x)) hd (fun x _ => ⟨?_, hW x, fun y hy hyD =>
        hWU x y ⟨hy, not_not.2 hyD⟩⟩) (mem_univ x)⟩⟩
  · refine (hWU x _ ⟨hx x, not_not.2 (by rwa [mem_preimage, proj_lift])⟩).trans ?_
    rw [Function.comp_apply, proj_lift]
  · exact ⟨contMDiffOn_id, contMDiffOn_id, hx x, rfl, fun _ => mem_univ _, fun _ => rfl,
      fun _ => .rfl⟩

end MetricBundle

namespace QuaternionBundle

/-- Potentials are determined by covariant derivatives. -/
private theorem lie_sub_eq_zero {L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hL : ∀ p q, L (p * q) = L p * L q)
    {a b c d d' v : ℍ[ℝ]} (h : d = L.symm d' - ⁅c, v⁆) (h' : d' + ⁅b, L v⁆ = L (d + ⁅a, v⁆)) :
    ⁅a - (L.symm b + c), v⁆ = 0 := by
  obtain ⟨b, rfl⟩ := L.surjective b
  obtain ⟨d', rfl⟩ := L.surjective d'
  rw [LinearIsometryEquiv.symm_apply_apply] at h ⊢
  have h1 : L (d' + ⁅b, v⁆) = L (d + ⁅a, v⁆) := by
    rw [← h', map_add, Ring.lie_def, Ring.lie_def, map_sub, hL, hL]
  have h2 := L.injective h1
  rw [h, sub_add_eq_add_sub, add_sub_assoc, add_right_inj, Ring.lie_def, Ring.lie_def,
    Ring.lie_def] at h2
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, add_mul, mul_add, add_sub_add_comm, h2,
    sub_add_cancel, sub_self]

/-- **Isomorphisms of connections** over a part with slight complement extend to the orbifold. -/
theorem exists_isBundleMap_of_isSlight {n : ℕ} {T : MetricFrame I X n}
    {F F' : QuaternionBundle T} (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ)
    (hr : proj ⁻¹' D ⊆ (regular : Set (Cover I X))) {a b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.IsConnection a) (hb : F'.IsConnection b) {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hmul : ∀ x ∈ D, ∀ p q, U x (p * q) = U x p * U x q)
    (hU : ∀ x ∈ D, ∀ f, F.IsSmoothAt f x → F'.IsSmoothAt (fun y => U y (f y)) x ∧
      ∀ i, F'.covForm b (fun y => U y (f y)) x i = U x (F.covForm a f x i)) :
    ∃ (Φ : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (c : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      F.IsBundleMap F' (.refl X) Φ 1 c ∧ (∀ x, a x = formMap 1 (Φ x).symm (b x) + c x) ∧
        EqOn Φ U D := by
  have hd := dense_preimage hD
  obtain ⟨Φ, hΦ, hΦ'⟩ := MetricBundle.exists_isCoveredLift_of_isSlight (U := U)
    (F := (F.recentre ha.1).toMetricBundle) (F' := (F'.recentre hb.1).toMetricBundle) hD hr
    fun x hx f hf => ⟨(hU x hx f hf).1, fun i => by
      rw [deriv_recentre, deriv_recentre]
      exact (hU x hx f hf).2 i⟩
  replace hΦ' (x : X) : ∃ (s : Set (Cover I X)) (hs : IsOpen s) (W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F.toMetricBundle.IsCoveredLift F'.toMetricBundle (.refl X) Φ x (.ofSet s hs) W := by
    obtain ⟨s, hs, W, h⟩ := hΦ' x
    exact ⟨s, hs, W, h.toIsLift, h.isCovered, h.apply_eq⟩
  have h1 (x : X) (p q : ℍ[ℝ]) : Φ x (p * q) = Φ x p * Φ x q :=
    map_mul_of_dense (F := F') (F' := F) (j := .refl X) hd
      (fun x _ => by obtain ⟨s, hs, W, h⟩ := hΦ' x; exact ⟨_, W, h⟩)
      (fun x _ hx p q => by rw [hΦ hx, hmul x hx]) (mem_univ x) p q
  obtain ⟨c, hc⟩ := exists_isBundleMap_one (F := F) (F' := F') h1 hΦ'
  refine ⟨Φ, c, hc, congrFun ((isOpenQuotientMap_proj I X).surjective.injective_comp_right ?_), hΦ⟩
  -- both sides are smooth
  refine InstantonKnot.MetricBundle.IsSmooth.eq_of_dense (F := F.forms.cover) ha.1
    (MetricBundle.isSmooth_iff.2 fun x => .add (hc.isSmoothAt_form (mem_univ x) (hb.1.isSmoothAt x))
      (hc.isSmoothAt_shift (mem_univ x))) hd fun y hy => PiLp.ext fun i => ?_
  -- the equation over the part
  have hDo : IsOpen D := (isOpenQuotientMap_proj I X).isQuotientMap.isOpen_preimage.1
    (isClosed_compl_iff.1 hD.isClosed)
  set x := proj y
  have hx : x ∈ D := hy
  have h2 : formMap 1 (Φ x).symm (b x) i = (Φ x).symm (b x i) := by
    rw [formMap_apply_eq]
    simp [Matrix.one_apply]
  suffices h : a x i = (Φ x).symm (b x i) + c x i from h.trans (congrArg (· + c x i) h2.symm)
  refine sub_eq_zero.1 (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)
  · rw [Quaternion.re_sub, ha.2, Quaternion.re_add, hc.re_eq_zero,
      ← re_apply_of_map_mul (h1 x), (Φ x).apply_symm_apply, hb.2, add_zero, sub_zero]
  obtain ⟨f, hf⟩ := exists_comp_proj_eventuallyEq (hr hx)
    fun z => (F.cover.turn (T.cover.index y) z).symm (F.cover.turn (T.cover.index y) y v)
  have hfv : f x = v := hf.eq_of_nhds.trans ((F.cover.turn _ y).symm_apply_apply v)
  have hfs : F.IsSmoothAt f x := MetricBundle.isSmoothAt_proj.2 <|
    (contMDiffAt_const (c := F.cover.turn (T.cover.index y) y v)).congr_of_eventuallyEq <|
      hf.mono fun z hz => (congrArg (F.cover.turn _ z) hz).trans
        ((F.cover.turn _ z).apply_symm_apply _)
  have h3 : (fun y => Φ y (f y)) =ᶠ[𝓝 x] fun y => U y (f y) :=
    eventually_of_mem (hDo.mem_nhds hx) fun y hy => by simp only [hΦ hy]
  obtain ⟨h4, h5⟩ := hU x hx f hfs
  refine lie_sub_eq_zero (h1 x) (d := F.deriv i f x) (d' := F'.deriv i (fun y => Φ y (f y)) x) ?_ ?_
  · simpa [Matrix.one_apply, hfv] using hc.deriv_comp (φ := fun y => Φ y (f y)) i (mem_univ x)
      (MetricBundle.IsSmoothAt.congr_of_eventuallyEq h4 h3).isDiffAt
  · rw [MetricBundle.deriv_congr_of_eventuallyEq h3, hΦ hx, ← hfv]
    exact h5 i

end QuaternionBundle

end FurtherProofs.Orbifold
