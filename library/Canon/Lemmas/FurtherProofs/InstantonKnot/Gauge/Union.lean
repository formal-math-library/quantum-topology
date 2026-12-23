/-
Riemannian manifolds with bundles glued along identifications.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Unions

Let a manifold be covered by the images of two others, with metrics and bundles which are identified
on the overlap.  Then it has a metric and a bundle, and both maps are identifications.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.IsUnion`: the hypotheses.
* `FurtherProofs.InstantonKnot.MetricFrame.IsUnion.union`: the metric.
* `FurtherProofs.InstantonKnot.MetricBundle.union`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.union`: the bundle.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isIdentification_union_left`,
  `FurtherProofs.InstantonKnot.MetricBundle.isIdentification_union_right`.
-/

open scoped Manifold ContDiff Topology MeasureTheory
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ G K} {W : Type*} [TopologicalSpace W] [ChartedSpace K W]
  [IsManifold J ∞ W] {n : ℕ}

section Push

variable {j : OpenPartialHomeomorph M W} {X : Type*}

open scoped Classical in
/-- A function carried along a partial homeomorphism, with a given value off the image. -/
def pushFun (j : OpenPartialHomeomorph M W) (c : X) (f : M → X) (p : W) : X :=
  if p ∈ j.target then f (j.symm p) else c

omit [ChartedSpace H M] [ChartedSpace K W] in
theorem pushFun_of_mem (c : X) (f : M → X) {p : W} (hp : p ∈ j.target) :
    pushFun j c f p = f (j.symm p) := if_pos hp

omit [ChartedSpace H M] [ChartedSpace K W] in
theorem pushFun_apply (c : X) (f : M → X) {x : M} (hx : x ∈ j.source) :
    pushFun j c f (j x) = f x := by
  rw [pushFun, if_pos (j.map_source hx), j.left_inv hx]

omit [ChartedSpace H M] [ChartedSpace K W] in
theorem apply_pushFun {Y : Type*} (g : X → Y) (c : X) (f : M → X) (p : W) :
    g (pushFun j c f p) = pushFun j (g c) (g ∘ f) p := by
  classical exact apply_ite g _ _ _

omit [ChartedSpace H M] [ChartedSpace K W] in
theorem measurable_pushFun [MeasurableSpace X] (c : X) {f : M → X} (hf : Measurable[borel M] f) :
    Measurable[borel W] (pushFun j c f) := by
  borelize M
  borelize W
  refine measurable_of_restrict_of_restrict_compl j.open_target.measurableSet ?_ ?_
  · have h : j.target.domRestrict (pushFun j c f) = f ∘ j.target.domRestrict j.symm :=
      funext fun p => if_pos p.2
    rw [h]
    exact hf.comp j.continuousOn_symm.domRestrict.measurable
  · have h : (j.target)ᶜ.domRestrict (pushFun j c f) = fun _ => c := funext fun p => if_neg p.2
    rw [h]
    exact measurable_const

/-- A smooth frame carried along a partial diffeomorphism. -/
theorem isLocalFrameOn_push {e : Fin n → (x : M) → TangentSpace I x} {u : Set M}
    (he : IsLocalFrameOn I E ∞ e u) (hj : ContMDiffOn I J ∞ j j.source)
    (hj' : ContMDiffOn J I ∞ j.symm j.target) {e' : Fin n → (p : W) → TangentSpace J p}
    (h : ∀ i, ∀ x ∈ j.source, x ∈ u → mfderiv I J j x (e i x) = e' i (j x)) :
    IsLocalFrameOn J G ∞ e' (j.target ∩ j.symm ⁻¹' u) := by
  have hd : j.MDifferentiable I J :=
    ⟨hj.mdifferentiableOn (by simp), hj'.mdifferentiableOn (by simp)⟩
  refine ⟨fun {p} hp => ?_, fun {p} hp => ?_, fun i => ?_⟩
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = p :=
      ⟨j.symm p, j.map_target hp.1, j.right_inv hp.1⟩
    have hu : x ∈ u := by simpa [j.left_inv hx] using hp.2
    have h1 : (e' · (j x)) = mfderiv I J j x ∘ (e · x) := funext fun i => (h i x hx hu).symm
    rw [h1]
    exact (he.linearIndependent hu).map' (mfderiv I J j x).toLinearMap (hd.ker_mfderiv_eq_bot hx)
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = p :=
      ⟨j.symm p, j.map_target hp.1, j.right_inv hp.1⟩
    have hu : x ∈ u := by simpa [j.left_inv hx] using hp.2
    have h1 : (e' · (j x)) = mfderiv I J j x ∘ (e · x) := funext fun i => (h i x hx hu).symm
    rw [h1, range_comp]
    have h2 := Submodule.map_span (mfderiv I J j x).toLinearMap (range (e · x))
    rw [top_le_iff.1 (he.generating hu), Submodule.map_top] at h2
    exact (hd.range_mfderiv_eq_top hx).symm.le.trans h2.le
  · have h1 := (hj.contMDiffOn_tangentMapWithin (m := ∞) (by simp) j.open_source.uniqueMDiffOn).comp
      ((he.contMDiffOn i).comp (hj'.mono (inter_subset_left (t := j.symm ⁻¹' u)))
        fun p hp => hp.2) fun p hp => j.map_target hp.1
    refine h1.congr fun p hp => ?_
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = p :=
      ⟨j.symm p, j.map_target hp.1, j.right_inv hp.1⟩
    have hu : x ∈ u := by simpa [j.left_inv hx] using hp.2
    have h2 : (⟨j.symm (j x), e i (j.symm (j x))⟩ : TangentBundle I M) = ⟨x, e i x⟩ :=
      congrArg (fun y => (⟨y, e i y⟩ : TangentBundle I M)) (j.left_inv hx)
    have h3 : (⟨j x, e' i (j x)⟩ : TangentBundle J W) =
        tangentMapWithin I J j j.source ⟨x, e i x⟩ := by
      rw [tangentMapWithin, mfderivWithin_of_isOpen j.open_source hx, ← h i x hx hu]
    exact h3.trans (congrArg (tangentMapWithin I J j j.source) h2).symm

end Push

namespace MetricFrame

/-- The manifold `W` is covered by the images of `M` and `M'`, whose metrics are identified on the
overlap. -/
structure IsUnion (J : ModelWithCorners ℝ G K) (T : MetricFrame I M n) (T' : MetricFrame I' M' n)
    (j : OpenPartialHomeomorph M W) (j' : OpenPartialHomeomorph M' W) : Prop where
  contMDiffOn_left : ContMDiffOn I J ∞ j j.source
  contMDiffOn_left_symm : ContMDiffOn J I ∞ j.symm j.target
  contMDiffOn_right : ContMDiffOn I' J ∞ j' j'.source
  contMDiffOn_right_symm : ContMDiffOn J I' ∞ j'.symm j'.target
  union_target : j.target ∪ j'.target = univ
  isIdentification : T.IsIdentification T' (j.trans j'.symm)

variable (J) in
/-- The frame on the union. -/
def unionFrame (T : MetricFrame I M n) (T' : MetricFrame I' M' n) (j : OpenPartialHomeomorph M W)
    (j' : OpenPartialHomeomorph M' W) (i : Fin n) (p : W) : TangentSpace J p :=
  pushFun j (pushFun j' (0 : G) (fun y => mfderiv I' J j' y (T'.frame i y)) p)
    (fun x => mfderiv I J j x (T.frame i x)) p

variable {T : MetricFrame I M n} {T' : MetricFrame I' M' n} {j : OpenPartialHomeomorph M W}
  {j' : OpenPartialHomeomorph M' W}

omit [IsManifold J ∞ W] in
theorem mfderiv_frame_left {x : M} (hx : x ∈ j.source) (i : Fin n) :
    mfderiv I J j x (T.frame i x) = unionFrame J T T' j j' i (j x) :=
  (pushFun_apply (X := G) _ (fun x => mfderiv I J j x (T.frame i x)) hx).symm

omit [IsManifold J ∞ W] in
theorem IsUnion.mfderiv_frame_right (h : T.IsUnion J T' j j') {y : M'} (hy : y ∈ j'.source)
    (i : Fin n) : mfderiv I' J j' y (T'.frame i y) = unionFrame J T T' j j' i (j' y) := by
  by_cases hp : j' y ∈ j.target
  · obtain ⟨x, hx, hxy⟩ : ∃ x ∈ j.source, j x = j' y :=
      ⟨j.symm (j' y), j.map_target hp, j.right_inv hp⟩
    have hyx : j'.symm (j x) = y := by rw [hxy, j'.left_inv hy]
    have hx' : x ∈ (j.trans j'.symm).source := ⟨hx, by simpa [hxy] using j'.map_source hy⟩
    subst hyx
    have h1 := (h.isIdentification.contMDiffAt hx').mdifferentiableAt (by simp)
    have h2 := (h.contMDiffOn_right.contMDiffAt (j'.open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)
    have h3 := mfderiv_comp x (g := j') h2 h1
    have h4 : j' ∘ (j.trans j'.symm) =ᶠ[𝓝 x] j := by
      filter_upwards [(j.trans j'.symm).open_source.mem_nhds hx'] with z hz
      exact j'.right_inv (by simpa using hz.2)
    have h5 := h.isIdentification.mfderiv_frame i x hx'
    have h6 : mfderiv I J j x (T.frame i x) =
        mfderiv I' J j' (j'.symm (j x)) (mfderiv I I' (j.trans j'.symm) x (T.frame i x)) :=
      (congrArg (fun L : TangentSpace I x →L[ℝ] G => L (T.frame i x)) h4.mfderiv_eq).symm.trans
        (congrArg (fun L : TangentSpace I x →L[ℝ] G => L (T.frame i x)) h3)
    exact ((congrArg (mfderiv I' J j' (j'.symm (j x))) h5.symm).trans h6.symm).trans
      ((mfderiv_frame_left hx i).trans (congrArg (fun p => (unionFrame J T T' j j' i p : G)) hxy))
  · exact ((if_neg hp).trans (pushFun_apply (X := G) _
      (fun y => mfderiv I' J j' y (T'.frame i y)) hy)).symm

/-- **The union** of two Riemannian manifolds. -/
def IsUnion.union (h : T.IsUnion J T' j j') : MetricFrame J W n where
  frame := unionFrame J T T' j j'
  Index := T.Index ⊕ T'.Index
  countable_index := by
    have := T.countable_index
    have := T'.countable_index
    infer_instance
  source := Sum.elim (fun k => j.target ∩ j.symm ⁻¹' T.source k)
    fun k => j'.target ∩ j'.symm ⁻¹' T'.source k
  isOpen_source := Sum.rec (fun k => j.isOpen_inter_preimage_symm (T.isOpen_source k))
    fun k => j'.isOpen_inter_preimage_symm (T'.isOpen_source k)
  exists_mem_source p := by
    rcases h.union_target.ge (mem_univ p) with hp | hp
    · obtain ⟨k, hk⟩ := T.exists_mem_source (j.symm p)
      exact ⟨Sum.inl k, hp, hk⟩
    · obtain ⟨k, hk⟩ := T'.exists_mem_source (j'.symm p)
      exact ⟨Sum.inr k, hp, hk⟩
  turn := Sum.elim (fun k => pushFun j 1 (T.turn k)) fun k => pushFun j' 1 (T'.turn k)
  turn_mem := by
    rintro (k | k) p
    · unfold pushFun
      simp only [Sum.elim_inl]
      split_ifs
      exacts [T.turn_mem k _, one_mem _]
    · unfold pushFun
      simp only [Sum.elim_inr]
      split_ifs
      exacts [T'.turn_mem k _, one_mem _]
  measurable_turn := by
    rintro (k | k) a b
    · have h1 := measurable_pushFun (j := j) ((1 : Matrix (Fin n) (Fin n) ℝ) a b)
        (T.measurable_turn k a b)
      exact (funext fun p => apply_pushFun (fun A : Matrix (Fin n) (Fin n) ℝ => A a b) 1
        (T.turn k) p : _ = pushFun j _ _) ▸ h1
    · have h1 := measurable_pushFun (j := j') ((1 : Matrix (Fin n) (Fin n) ℝ) a b)
        (T'.measurable_turn k a b)
      exact (funext fun p => apply_pushFun (fun A : Matrix (Fin n) (Fin n) ℝ => A a b) 1
        (T'.turn k) p : _ = pushFun j' _ _) ▸ h1
  isLocalFrameOn := by
    rintro (k | k)
    · refine isLocalFrameOn_push (T.isLocalFrameOn k) h.contMDiffOn_left h.contMDiffOn_left_symm
        fun i x hx _ => ?_
      rw [Sum.elim_inl, pushFun_apply _ _ hx, map_sum]
      exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
        (congrArg (T.turn k x i l • ·) (mfderiv_frame_left hx l))
    · refine isLocalFrameOn_push (T'.isLocalFrameOn k) h.contMDiffOn_right h.contMDiffOn_right_symm
        fun i x hx _ => ?_
      rw [Sum.elim_inr, pushFun_apply _ _ hx, map_sum]
      exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
        (congrArg (T'.turn k x i l • ·) (h.mfderiv_frame_right hx l))

variable (h : T.IsUnion J T' j j')
include h

theorem IsUnion.isIdentification_left : T.IsIdentification h.union j where
  contMDiffOn := h.contMDiffOn_left
  contMDiffOn_symm := h.contMDiffOn_left_symm
  mfderiv_frame i _ hx := mfderiv_frame_left hx i

theorem IsUnion.isIdentification_right : T'.IsIdentification h.union j' where
  contMDiffOn := h.contMDiffOn_right
  contMDiffOn_symm := h.contMDiffOn_right_symm
  mfderiv_frame i _ hx := h.mfderiv_frame_right hx i

end MetricFrame

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {T : MetricFrame I M n}
  {T' : MetricFrame I' M' n} {F : MetricBundle T V} {F' : MetricBundle T' V}
  {j : OpenPartialHomeomorph M W} {j' : OpenPartialHomeomorph M' W}

/-- A partial diffeomorphism which agrees with an identification on its source is one. -/
theorem IsIdentification.of_eqOnSource {i j : OpenPartialHomeomorph M M'}
    (h : F.IsIdentification F' j) (hi : i ≈ j) : F.IsIdentification F' i := by
  have hs {x : M} (hx : x ∈ i.source) : x ∈ j.source := hi.source_eq ▸ hx
  have he {x : M} (hx : x ∈ i.source) : i =ᶠ[𝓝 x] j := by
    filter_upwards [i.open_source.mem_nhds hx] with y hy using hi.eqOn hy
  have ht (k : T'.Index) (l : T.Index) {x : M} (hx : x ∈ i.source) :
      F.transition F' i k l =ᶠ[𝓝 x] F.transition F' j k l := by
    filter_upwards [he hx] with y hy
    rw [transition, transition, hy]
  refine ⟨⟨?_, ?_, fun k x hx => ?_⟩, fun {k l x} hx hk hl => ?_, fun {k l x} a p hx hk hl => ?_⟩
  · exact (h.contMDiffOn.mono hi.source_eq.le).congr hi.eqOn
  · exact (h.contMDiffOn_symm.mono hi.target_eq.le).congr hi.symm_eqOn_target
  · have h1 := h.mfderiv_frame k x (hs hx)
    rw [← (he hx).mfderiv_eq] at h1
    exact h1.trans (congrArg (fun y => (T'.frame k y : E')) (hi.eqOn hx).symm)
  · exact (h.contMDiffAt_transition (hs hx) (hi.eqOn hx ▸ hk) hl).congr_of_eventuallyEq (ht k l hx)
  · have h1 := h.transition_form a p (hs hx) (hi.eqOn hx ▸ hk) hl
    rw [← (ht k l hx).eq_of_nhds, ← hi.eqOn hx] at h1
    exact h1.trans (congrArg (fun L : TangentSpace I x →L[ℝ] V →L[ℝ] V =>
      L (T.frame a x) p + F'.form k a (i x) (F.transition F' i k l x p))
        (ht k l hx).mfderiv_eq.symm)

omit [IsManifold J ∞ W] in
/-- The change between gauges of two pieces, on the union. -/
private theorem contMDiffOn_change (h : F.IsIdentification F' (j.trans j'.symm))
    (hj : ContMDiffOn J I ∞ j.symm j.target) (k : T'.Index) (l : T.Index) (p : V) :
    ContMDiffOn J 𝓘(ℝ, V) ∞ (fun q => pushFun j' (.refl ℝ V) (F'.turn k) q
        ((pushFun j (.refl ℝ V) (F.turn l) q).symm p))
      ((j'.target ∩ j'.symm ⁻¹' T'.source k) ∩ (j.target ∩ j.symm ⁻¹' T.source l)) := by
  rintro q ⟨⟨hq', hk⟩, hq, hl⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = q := ⟨j.symm q, j.map_target hq, j.right_inv hq⟩
  rw [mem_preimage, j.left_inv hx] at hl
  have h1 := (h.contMDiffAt_transition (x := x) ⟨hx, hq'⟩ hk hl).comp_of_eq
    (hj.contMDiffAt (j.open_target.mem_nhds hq)) (j.left_inv hx)
  refine ((h1.clm_apply (contMDiffAt_const (c := p))).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [j.open_target.mem_nhds hq, j'.open_target.mem_nhds hq'] with z hz hz'
  rw [Function.comp_apply, transition_apply, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    j.right_inv hz, pushFun_of_mem _ _ hz, pushFun_of_mem _ _ hz']

/-- The law of the change between gauges of two pieces, on the union. -/
private theorem turn_form_push (h : F.IsIdentification F' (j.trans j'.symm))
    (hj : ContMDiffOn J I ∞ j.symm j.target) {U : MetricFrame J W n} (hU : T.IsIdentification U j)
    {k : T'.Index} {l : T.Index} (i : Fin n) {q : W} (p : V)
    (hk : q ∈ j'.target ∩ j'.symm ⁻¹' T'.source k) (hl : q ∈ j.target ∩ j.symm ⁻¹' T.source l) :
    pushFun j' (.refl ℝ V) (F'.turn k) q ((pushFun j (.refl ℝ V) (F.turn l) q).symm
        (pushFun j 0 (F.form l i) q p)) =
      frameDeriv U.frame i (fun q => pushFun j' (.refl ℝ V) (F'.turn k) q
          ((pushFun j (.refl ℝ V) (F.turn l) q).symm p)) q +
        pushFun j' 0 (F'.form k i) q (pushFun j' (.refl ℝ V) (F'.turn k) q
          ((pushFun j (.refl ℝ V) (F.turn l) q).symm p)) := by
  have hf := ((contMDiffOn_change h hj k l p).contMDiffAt
    (((j'.isOpen_inter_preimage_symm (T'.isOpen_source k)).inter
      (j.isOpen_inter_preimage_symm (T.isOpen_source l))).mem_nhds ⟨hk, hl⟩)).mdifferentiableAt
    (by simp)
  obtain ⟨hq', hk⟩ := hk
  obtain ⟨hq, hl⟩ := hl
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = q := ⟨j.symm q, j.map_target hq, j.right_inv hq⟩
  rw [mem_preimage, j.left_inv hx] at hl
  have hx' : x ∈ (j.trans j'.symm).source := ⟨hx, hq'⟩
  have hd := (h.contMDiffAt_transition hx' hk hl).mdifferentiableAt (by simp)
  have h2 : (fun q => pushFun j' (.refl ℝ V) (F'.turn k) q
      ((pushFun j (.refl ℝ V) (F.turn l) q).symm p)) ∘ j =ᶠ[𝓝 x]
      fun y => F.transition F' (j.trans j'.symm) k l y p := by
    filter_upwards [(j.trans j'.symm).open_source.mem_nhds hx'] with z hz
    have hz' : j z ∈ j'.target := hz.2
    rw [Function.comp_apply, pushFun_apply _ _ hz.1, pushFun_of_mem _ _ hz']
    rfl
  rw [← hU.frameDeriv_comp hx i hf, pushFun_apply _ _ hx, pushFun_apply _ _ hx,
    pushFun_of_mem _ _ hq', pushFun_of_mem _ _ hq']
  refine (h.transition_form i p hx' hk hl).trans
    (congrArg (· + F'.form k i (j'.symm (j x)) (F.transition F' _ k l x p)) ?_)
  exact (frameDeriv_fun_apply_const T.frame i hd p).symm.trans
    (congrArg (fun L : TangentSpace I x →L[ℝ] V => L (T.frame i x)) h2.mfderiv_eq).symm

variable [FiniteDimensional ℝ V]

/-- **The union** of two bundles. -/
def union (F : MetricBundle T V) (h : T.IsUnion J T' j j') (F' : MetricBundle T' V)
    (hF : F.IsIdentification F' (j.trans j'.symm)) : MetricBundle h.union V where
  turn := Sum.elim (fun k => pushFun j (.refl ℝ V) (F.turn k))
    fun k => pushFun j' (.refl ℝ V) (F'.turn k)
  measurable_turn := by
    rintro (k | k) p
    · exact (funext fun q => apply_pushFun (fun A : V ≃ₗᵢ[ℝ] V => A p) _ (F.turn k) q :
        _ = pushFun j _ _) ▸ @measurable_pushFun _ _ _ _ j _ (borel V) _ _ (F.measurable_turn k p)
    · exact (funext fun q => apply_pushFun (fun A : V ≃ₗᵢ[ℝ] V => A p) _ (F'.turn k) q :
        _ = pushFun j' _ _) ▸
          @measurable_pushFun _ _ _ _ j' _ (borel V) _ _ (F'.measurable_turn k p)
  contMDiffOn_turn := by
    rintro (k | k) (l | l) p
    · exact contMDiffOn_change ((F.isIdentification_ofSet j.open_source).of_eqOnSource
        j.self_trans_symm) h.contMDiffOn_left_symm k l p
    · exact contMDiffOn_change hF.symm h.contMDiffOn_right_symm k l p
    · exact contMDiffOn_change hF h.contMDiffOn_left_symm k l p
    · exact contMDiffOn_change ((F'.isIdentification_ofSet j'.open_source).of_eqOnSource
        j'.self_trans_symm) h.contMDiffOn_right_symm k l p
  form := Sum.elim (fun k i => pushFun j 0 (F.form k i)) fun k i => pushFun j' 0 (F'.form k i)
  contMDiffOn_form := by
    rintro (k | k) i p
    · refine ((F.contMDiffOn_form k i p).comp (h.contMDiffOn_left_symm.mono inter_subset_left)
        fun q hq => hq.2).congr fun q hq => Finset.sum_congr rfl fun m _ => ?_
      show pushFun j 1 (T.turn k) q i m • pushFun j 0 (F.form k m) q p = _
      rw [pushFun_of_mem _ _ hq.1, pushFun_of_mem _ _ hq.1]
    · refine ((F'.contMDiffOn_form k i p).comp (h.contMDiffOn_right_symm.mono inter_subset_left)
        fun q hq => hq.2).congr fun q hq => Finset.sum_congr rfl fun m _ => ?_
      show pushFun j' 1 (T'.turn k) q i m • pushFun j' 0 (F'.form k m) q p = _
      rw [pushFun_of_mem _ _ hq.1, pushFun_of_mem _ _ hq.1]
  inner_form := by
    rintro (k | k) i x p q
    · unfold pushFun
      simp only [Sum.elim_inl]
      split_ifs
      exacts [F.inner_form k i _ p q, by simp]
    · unfold pushFun
      simp only [Sum.elim_inr]
      split_ifs
      exacts [F'.inner_form k i _ p q, by simp]
  turn_form := by
    rintro (k | k) (l | l) i x p hk hl
    · exact turn_form_push ((F.isIdentification_ofSet j.open_source).of_eqOnSource
        j.self_trans_symm) h.contMDiffOn_left_symm h.isIdentification_left i p hk hl
    · exact turn_form_push hF.symm h.contMDiffOn_right_symm h.isIdentification_right i p hk hl
    · exact turn_form_push hF h.contMDiffOn_left_symm h.isIdentification_left i p hk hl
    · exact turn_form_push ((F'.isIdentification_ofSet j'.open_source).of_eqOnSource
        j'.self_trans_symm) h.contMDiffOn_right_symm h.isIdentification_right i p hk hl

/-- A partial diffeomorphism is an identification if every gauge is carried to one. -/
theorem isIdentification_of_gauge {U : MetricFrame J W n} {B : MetricBundle U V}
    (hU : T.IsIdentification U j) (g : T.Index → U.Index)
    (hs : ∀ k, ∀ x ∈ j.source, x ∈ T.source k → j x ∈ U.source (g k))
    (ht : ∀ k, ∀ x ∈ j.source, B.turn (g k) (j x) = F.turn k x)
    (hf : ∀ k i, ∀ x ∈ j.source, B.form (g k) i (j x) = F.form k i x) : F.IsIdentification B j := by
  have h1 (k : U.Index) (l : T.Index) {x : M} (hx : x ∈ j.source) :
      F.transition B j k l =ᶠ[𝓝 x] B.change k (g l) ∘ j := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    rw [transition, Function.comp_apply, change, ht l y hy]
  refine ⟨hU, fun {k l x} hx hk hl => ?_, fun {k l x} i p hx hk hl => ?_⟩
  · exact ((B.contMDiffAt_change hk (hs l x hx hl)).comp x
      (hU.contMDiffAt hx)).congr_of_eventuallyEq (h1 k l hx)
  · have hc := (B.contMDiffAt_change hk (hs l x hx hl)).mdifferentiableAt (by simp)
    have h2 := B.turn_form k (g l) i (j x) p hk (hs l x hx hl)
    rw [ht l x hx, hf l i x hx, ← hU.frameDeriv_comp hx i
      (f := fun y => B.turn k y ((B.turn (g l) y).symm p))
      (hc.clm_apply (mdifferentiableAt_const (c := p)))] at h2
    have h3 := (hc.comp x ((hU.contMDiffAt hx).mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (h1 k l hx)
    refine h2.trans (congrArg (· + B.form k i (j x) (F.transition B j k l x p)) ?_)
    refine Eq.trans ?_ (frameDeriv_fun_apply_const T.frame i h3 p)
    refine congrArg (fun L : TangentSpace I x →L[ℝ] V => L (T.frame i x))
      (Filter.EventuallyEq.mfderiv_eq ?_)
    filter_upwards [h1 k l hx] with y hy using congrArg (fun L : V →L[ℝ] V => L p) hy.symm

variable (h : T.IsUnion J T' j j') (hF : F.IsIdentification F' (j.trans j'.symm))

theorem isIdentification_union_left : F.IsIdentification (F.union h F' hF) j :=
  isIdentification_of_gauge h.isIdentification_left Sum.inl
    (fun k x hx hk => ⟨j.map_source hx, by rwa [mem_preimage, j.left_inv hx]⟩)
    (fun k x hx => pushFun_apply _ _ hx) fun k i x hx => pushFun_apply _ _ hx

theorem isIdentification_union_right : F'.IsIdentification (F.union h F' hF) j' :=
  isIdentification_of_gauge h.isIdentification_right Sum.inr
    (fun k x hx hk => ⟨j'.map_source hx, by rwa [mem_preimage, j'.left_inv hx]⟩)
    (fun k x hx => pushFun_apply _ _ hx) fun k i x hx => pushFun_apply _ _ hx

end MetricBundle

open scoped Quaternion in
/-- **The union** of two bundles of quaternion algebras. -/
def QuaternionBundle.union {T : MetricFrame I M n} {T' : MetricFrame I' M' n}
    {j : OpenPartialHomeomorph M W} {j' : OpenPartialHomeomorph M' W} (F : QuaternionBundle T)
    (h : T.IsUnion J T' j j') (F' : QuaternionBundle T')
    (hF : F.IsIdentification F'.toMetricBundle (j.trans j'.symm)) : QuaternionBundle h.union where
  __ := F.toMetricBundle.union h F'.toMetricBundle hF
  turn_mul := by
    rintro (k | k) x p q
    · show pushFun j (.refl ℝ ℍ[ℝ]) (F.turn k) x (p * q) = pushFun j (.refl ℝ ℍ[ℝ]) (F.turn k) x p *
        pushFun j (.refl ℝ ℍ[ℝ]) (F.turn k) x q
      unfold pushFun
      split_ifs
      exacts [F.turn_mul k _ p q, rfl]
    · show pushFun j' (.refl ℝ ℍ[ℝ]) (F'.turn k) x (p * q) =
        pushFun j' (.refl ℝ ℍ[ℝ]) (F'.turn k) x p * pushFun j' (.refl ℝ ℍ[ℝ]) (F'.turn k) x q
      unfold pushFun
      split_ifs
      exacts [F'.turn_mul k _ p q, rfl]
  form_mul := by
    rintro (k | k) i x p q
    · show pushFun j 0 (F.form k i) x (p * q) =
        pushFun j 0 (F.form k i) x p * q + p * pushFun j 0 (F.form k i) x q
      unfold pushFun
      split_ifs
      exacts [F.form_mul k i _ p q, by simp]
    · show pushFun j' 0 (F'.form k i) x (p * q) =
        pushFun j' 0 (F'.form k i) x p * q + p * pushFun j' 0 (F'.form k i) x q
      unfold pushFun
      split_ifs
      exacts [F'.form_mul k i _ p q, by simp]

end FurtherProofs.InstantonKnot
