/-
Bundles which are carried along countably many partial diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DenseIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reframe

/-!
# Bundles along many partial diffeomorphisms

Let a manifold be covered by the sources of countably many partial diffeomorphisms to another
manifold, such as the lifts of a diffeomorphism of orbifolds.  A bundle of quaternion algebras with
a connection is carried along them if their changes identify it with itself on a dense set.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_forall_isBundleMap`: the bundle.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}

/-- Sections which are smooth at a point and agree on a dense set agree at the point. -/
theorem MetricBundle.IsSmoothAt.eq_of_dense {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F : MetricBundle T V} {s t : M → V} {x : M} (hs : F.IsSmoothAt s x)
    (ht : F.IsSmoothAt t x) {D : Set M} (hD : Dense D) (h : ∀ᶠ y in 𝓝 x, y ∈ D → s y = t y) :
    s x = t x := by
  have : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hD x)
  have h1 : Tendsto (F.read (T.index x) s) (𝓝[D] x) (𝓝 (F.read (T.index x) s x)) :=
    hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (F.read (T.index x) t) (𝓝[D] x) (𝓝 (F.read (T.index x) t x)) :=
    ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (F.turn (T.index x) x).injective (tendsto_nhds_unique h1 (h2.congr' ?_))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with y hy h
  exact congrArg (F.turn (T.index x) y) (h hy).symm

/-- Sections which are constant in a gauge are smooth. -/
private theorem isSmoothAt_turn_symm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : MetricBundle T V) {k : T.Index} {x : M} (hk : x ∈ T.source k)
    (p : V) : F.IsSmoothAt (fun y => (F.turn k y).symm p) x :=
  (MetricBundle.isSmoothAt_iff hk).2 ((contMDiffAt_const (c := p)).congr_of_eventuallyEq
    (.of_forall fun _ => (F.turn k _).apply_symm_apply p))

/-- Their derivatives are the potentials. -/
private theorem deriv_turn_symm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : MetricBundle T V) {k : T.Index} {x : M} (hk : x ∈ T.source k)
    (i : Fin n) (p : V) :
    F.deriv i (fun y => (F.turn k y).symm p) x = (F.turn k x).symm (F.form k i x p) := by
  have h : F.read k (fun y => (F.turn k y).symm p) = fun _ => p :=
    funext fun y => (F.turn k y).apply_symm_apply p
  refine (F.turn k x).injective ?_
  rw [MetricBundle.turn_deriv hk (isSmoothAt_turn_symm F hk p).isDiffAt, h, frameDeriv_fun_const,
    zero_add, LinearIsometryEquiv.apply_symm_apply]

variable {A : Type} {e : A → OpenPartialHomeomorph M N} {a b c : A} {x : M}

private theorem mem_source (ha : x ∈ (e a).source) (hb : x ∈ (e b).source) :
    e a x ∈ ((e a).symm.trans (e b)).source :=
  ⟨(e a).map_source ha, (congrArg (· ∈ (e b).source) ((e a).left_inv ha)).mpr hb⟩

private theorem trans_apply (ha : x ∈ (e a).source) : (e a).symm.trans (e b) (e a x) = e b x :=
  congrArg (e b) ((e a).left_inv ha)

variable {F' : QuaternionBundle T'} {R : Set M} {R' : Set N} (hd' : Dense R')
  (hRR' : ∀ a, ∀ x ∈ (e a).source, e a x ∈ R' ↔ x ∈ R)
  {W : A → A → N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : A → A → N → Matrix (Fin n) (Fin n) ℝ}
  (hW : ∀ a b, F'.IsBundleMap F' ((e a).symm.trans (e b)) (W a b) (C a b) fun _ => 0)
  (hWR : ∀ a b, ∀ y ∈ ((e a).symm.trans (e b)).source ∩ R', W a b y = .refl ℝ ℍ[ℝ])

include hd' hRR' hW hWR in
/-- The maps of the fibres over the changes compose. -/
private theorem map_trans (ha : x ∈ (e a).source) (hb : x ∈ (e b).source) (hc : x ∈ (e c).source) :
    W a c (e a x) = (W a b (e a x)).trans (W b c (e b x)) := by
  suffices h : ∀ w, (W a c (e a x)).symm w = (W a b (e a x)).symm ((W b c (e b x)).symm w) from
    LinearIsometryEquiv.ext fun v => by
      have h1 := h (W a c (e a x) v)
      rw [LinearIsometryEquiv.symm_apply_apply] at h1
      conv_rhs => rw [h1]
      simp
  intro w
  set l := T'.index (e c x)
  let φ (z : N) : ℍ[ℝ] := (F'.turn l z).symm (F'.turn l (e c x) w)
  have hφ : F'.IsSmoothAt φ (e c x) := isSmoothAt_turn_symm _ (T'.mem_source_index _) _
  have h1 : F'.IsSmoothAt (fun z => (W a c z).symm (φ ((e a).symm.trans (e c) z))) (e a x) :=
    (hW a c).isSmoothAt_comp (mem_source ha hc) ((trans_apply ha).symm ▸ hφ)
  have h2 : F'.IsSmoothAt (fun z => (W b c z).symm (φ ((e b).symm.trans (e c) z))) (e b x) :=
    (hW b c).isSmoothAt_comp (mem_source hb hc) ((trans_apply hb).symm ▸ hφ)
  have h3 := (hW a b).isSmoothAt_comp (mem_source ha hb) ((trans_apply ha).symm ▸ h2)
  have h4 := h1.eq_of_dense h3 hd' ?_
  · simpa [φ, (e a).left_inv ha, (e b).left_inv hb] using h4
  filter_upwards [(e a).open_target.mem_nhds ((e a).map_source ha),
    ((e a).continuousAt_symm ((e a).map_source ha)).preimage_mem_nhds
      (((e b).open_source.inter (e c).open_source).mem_nhds (by
        rw [(e a).left_inv ha]
        exact ⟨hb, hc⟩))] with z hz hz' hzR
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (e a).source, e a y = z :=
    ⟨(e a).symm z, (e a).map_target hz, (e a).right_inv hz⟩
  rw [mem_preimage, (e a).left_inv hy] at hz'
  have h6 : e b y ∈ R' := (hRR' b y hz'.1).2 ((hRR' a y hy).1 hzR)
  show (W a c (e a y)).symm (φ (e c ((e a).symm (e a y)))) = (W a b (e a y)).symm
    ((W b c (e b ((e a).symm (e a y)))).symm (φ (e c ((e b).symm (e b ((e a).symm (e a y)))))))
  rw [(e a).left_inv hy, (e b).left_inv hz'.1, hWR a c _ ⟨mem_source hy hz'.2, hzR⟩,
    hWR a b _ ⟨mem_source hy hz'.1, hzR⟩, hWR b c _ ⟨mem_source hz'.1 hz'.2, h6⟩]
  rfl

/-- The map to the fibre over `e a x` from that over `x`, which is the fibre over `e (β x) x`. -/
private def fibreMap (W : A → A → N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (e : A → OpenPartialHomeomorph M N)
    (β : M → A) (a : A) (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  open scoped Classical in if x ∈ (e a).source then W (β x) a (e (β x) x) else .refl ℝ ℍ[ℝ]

/-- The gauges over the source of `e a`. -/
private def gaugeMap (F' : QuaternionBundle T') (W : A → A → N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (e : A → OpenPartialHomeomorph M N) (β : M → A) (k : A × T'.Index) (x : M) :
    ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  open scoped Classical in if x ∈ (e k.1).source then
    (fibreMap W e β k.1 x).trans (F'.turn k.2 (e k.1 x)) else .refl ℝ ℍ[ℝ]

variable {β : M → A} (hβ : ∀ x, x ∈ (e (β x)).source)

private theorem gaugeMap_of_mem (ha : x ∈ (e a).source) (k : T'.Index) (v : ℍ[ℝ]) :
    gaugeMap F' W e β (a, k) x v = F'.turn k (e a x) (fibreMap W e β a x v) := by
  rw [gaugeMap, if_pos ha]
  rfl

include hW in
private theorem fibreMap_mul (p q : ℍ[ℝ]) :
    fibreMap W e β a x (p * q) = fibreMap W e β a x p * fibreMap W e β a x q := by
  rw [fibreMap]
  split_ifs with ha
  · exact (hW _ _).map_mul _ _ _
  · rfl

include hW in
private theorem gaugeMap_mul (k : A × T'.Index) (p q : ℍ[ℝ]) :
    gaugeMap F' W e β k x (p * q) = gaugeMap F' W e β k x p * gaugeMap F' W e β k x q := by
  by_cases ha : x ∈ (e k.1).source
  · simp only [gaugeMap_of_mem ha, fibreMap_mul hW, F'.turn_mul]
  · rw [gaugeMap, if_neg ha]
    rfl

include hd' hRR' hW hWR hβ in
/-- Sections which are constant in a gauge, in another one. -/
private theorem gaugeMap_symm (ha : x ∈ (e a).source) (hb : x ∈ (e b).source) (k l : T'.Index)
    (p : ℍ[ℝ]) : gaugeMap F' W e β (a, k) x ((gaugeMap F' W e β (b, l) x).symm p) =
      F'.read k (fun z => (W a b z).symm ((F'.turn l ((e a).symm.trans (e b) z)).symm p))
        (e a x) := by
  have h1 : fibreMap W e β b x = (fibreMap W e β a x).trans (W a b (e a x)) := by
    rw [fibreMap, if_pos hb, fibreMap, if_pos ha, map_trans hd' hRR' hW hWR (hβ x) ha hb]
  rw [gaugeMap_of_mem ha, MetricBundle.read, trans_apply ha, gaugeMap, if_pos hb, h1]
  simp

include hW in
/-- The gauges are measurable. -/
private theorem measurable_gaugeMap [Countable A] (hβ : ∀ x, x ∈ (e (β x)).source)
    (hm : @Measurable M A (borel M) ⊤ β) (k : A × T'.Index) (p : ℍ[ℝ]) :
    @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun x => gaugeMap F' W e β k x p := by
  borelize M N ℍ[ℝ]
  let : MeasurableSpace A := ⊤
  choose w hw hwW using fun b => MetricBundle.measurable_of_isCovered (hW b k.1).isCovered p
  have h1 (b : A) : Measurable (pushFun (e k.1).symm p fun y => F'.turn k.2 y (w b y)) :=
    measurable_pushFun p (F'.stronglyMeasurable_turn k.2 (hw b).stronglyMeasurable).measurable
  have h2 : (fun x => gaugeMap F' W e β k x p) = (fun q : A × M =>
      pushFun (e k.1).symm p (fun y => F'.turn k.2 y (w q.1 y)) q.2) ∘ fun x => (β x, x) := by
    funext x
    by_cases hk : x ∈ (e k.1).source
    · have h2 := hwW (β x) _ (OpenPartialHomeomorph.map_source _ (mem_source (hβ x) hk))
      rw [OpenPartialHomeomorph.left_inv _ (mem_source (hβ x) hk), trans_apply (hβ x)] at h2
      refine (gaugeMap_of_mem hk k.2 p).trans (Eq.trans ?_ (if_pos hk).symm)
      rw [fibreMap, if_pos hk, ← h2]
      rfl
    · exact Eq.trans (by rw [gaugeMap, if_neg hk]; rfl) (if_neg hk).symm
  rw [h2]
  exact (measurable_from_prod_countable_right h1).comp (hm.prodMk measurable_id)

section Reading

variable {j : OpenPartialHomeomorph M N} (hj : T.IsPositive T' j) (hx : x ∈ j.source)
  {k : T'.Index} (hk : j x ∈ T'.source k) {s : N → ℍ[ℝ]}
include hj hx hk

/-- The readings of smooth sections are smooth functions on the first manifold. -/
private theorem contMDiffAt_read_comp (hs : F'.IsSmoothAt s (j x)) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => F'.read k s (j y)) x :=
  ((MetricBundle.isSmoothAt_iff hk).1 hs).comp x (hj.contMDiffAt hx)

/-- The covariant derivatives of sections along a vector of the first manifold. -/
private theorem turn_sum_deriv {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i, mfderiv I I' j x (T.frame i x) = ∑ m, B i m • T'.frame m (j x))
    (hs : F'.IsDiffAt s (j x)) (i : Fin n) :
    F'.turn k (j x) (∑ m, B i m • F'.deriv m s (j x)) =
      frameDeriv T.frame i (fun y => F'.read k s (j y)) x +
        (∑ m, B i m • F'.form k m (j x)) (F'.read k s (j x)) := by
  have h1 : frameDeriv T.frame i (fun y => F'.read k s (j y)) x =
      ∑ m, B i m • frameDeriv T'.frame m (F'.read k s) (j x) := by
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (T.frame i x))
      (mfderiv_comp x ((MetricBundle.isDiffAt_iff hk).1 hs)
        ((hj.contMDiffAt hx).mdifferentiableAt (by simp)))).trans ?_
    refine (congrArg (mfderiv I' 𝓘(ℝ, ℍ[ℝ]) (F'.read k s) (j x)) (hB i)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => map_smul _ _ _
  rw [h1]
  simp only [map_sum, map_smul, MetricBundle.turn_deriv hk hs, smul_add, Finset.sum_add_distrib,
    LinearMap.sum_apply, LinearMap.smul_apply]

end Reading

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A countable open cover has a measurable choice of a set at each point. -/
private theorem exists_measurable_mem [Countable A] {s : A → Set M} (hs : ∀ a, IsOpen (s a))
    (h : ∀ x, ∃ a, x ∈ s a) : ∃ β : M → A, @Measurable M A (borel M) ⊤ β ∧ ∀ x, x ∈ s (β x) := by
  classical
  borelize M
  let : MeasurableSpace A := ⊤
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨isEmptyElim, measurable_of_empty _, isEmptyElim⟩
  have : Nonempty A := ⟨(h x₀).choose⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat A
  have h1 (x : M) : ∃ n, x ∈ s (f n) := by
    obtain ⟨a, ha⟩ := h x
    obtain ⟨n, rfl⟩ := hf a
    exact ⟨n, ha⟩
  exact ⟨fun x => f (Nat.find (h1 x)), measurable_from_top.comp
    (measurable_find h1 fun k => (hs (f k)).measurableSet), fun x => Nat.find_spec (h1 x)⟩

/-- **A bundle is carried** along countably many partial diffeomorphisms, the changes of which
identify it with itself on a dense set. -/
theorem QuaternionBundle.exists_forall_isBundleMap [CompleteSpace E'] (F' : QuaternionBundle T')
    [Countable A] (hp : ∀ a, T.IsPositive T' (e a)) (he : ∀ x, ∃ a, x ∈ (e a).source) {R : Set M}
    {R' : Set N} {hR' : IsOpen R'} (hd' : Dense R')
    (hRR' : ∀ a, ∀ x ∈ (e a).source, e a x ∈ R' ↔ x ∈ R)
    (hF : ∀ a b, F'.IsIdentificationOn F'.toMetricBundle ((e a).symm.trans (e b)) hR') :
    ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁), T₁.frame = T.frame ∧
      ∀ a, ∃ U B, F₁.IsBundleMap F' (e a) U B (fun _ => 0) ∧
        ∀ x ∈ (e a).source ∩ R, U x = .refl ℝ ℍ[ℝ] := by
  have := T'.countable_index
  obtain ⟨β, hm, hβ⟩ := exists_measurable_mem (fun a => (e a).open_source) he
  choose W C hW hWR using fun a b => exists_isBundleMap_of_dense hd' (hF a b)
  have hB (a : A) (x : M) : ∃ B : Matrix (Fin n) (Fin n) ℝ, x ∈ (e a).source →
      ∀ i, mfderiv I I' (e a) x (T.frame i x) = ∑ l, B i l • T'.frame l (e a x) := by
    by_cases hx : x ∈ (e a).source
    · obtain ⟨B, -, hB⟩ := (hp a).exists_matrix x hx
      exact ⟨B, fun _ => hB⟩
    · exact ⟨1, fun h => absurd h hx⟩
  choose B hB using hB
  have ho (p : A × T'.Index) : IsOpen ((e p.1).source ∩ e p.1 ⁻¹' T'.source p.2) :=
    (e p.1).isOpen_inter_preimage (T'.isOpen_source p.2)
  have hc (x : M) : ∃ p : A × T'.Index, x ∈ (e p.1).source ∩ e p.1 ⁻¹' T'.source p.2 :=
    ⟨(β x, T'.index (e (β x) x)), hβ x, T'.mem_source_index _⟩
  -- the matrices of the changes
  have hBC {a b : A} {x : M} (ha : x ∈ (e a).source) (hb : x ∈ (e b).source) :
      B a x * C a b (e a x) = B b x := by
    refine T'.eq_of_sum_smul_frame_eq (x := e b x) fun i => ?_
    have h1 : (e a).symm.trans (e b) ∘ e a =ᶠ[𝓝 x] e b := by
      filter_upwards [(e a).open_source.mem_nhds ha] with y hy using trans_apply hy
    have h2 := mfderiv_comp x (((hW a b).contMDiffAt (mem_source ha hb)).mdifferentiableAt
      (by simp)) (((hp a).contMDiffAt ha).mdifferentiableAt (by simp))
    rw [h1.mfderiv_eq] at h2
    refine (sum_mul_smul _ _ _ _).trans (Eq.trans ?_ (hB b x hb i))
    refine Eq.trans ?_ (congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I' (e b x) =>
      L (T.frame i x)) h2).symm
    refine Eq.trans ?_ (congrArg (mfderiv I' I' ((e a).symm.trans (e b)) (e a x))
      (hB a x ha i)).symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => Eq.trans ?_ (map_smul _ _ _).symm
    refine congrArg (B a x i m • ·) (Eq.trans ?_ ((hW a b).mfderiv_frame m
      (mem_source ha hb)).symm)
    rw [trans_apply ha]
  -- the sections which are constant in a gauge
  have hψ {a b : A} {l : T'.Index} {x : M} (ha : x ∈ (e a).source) (hb : x ∈ (e b).source)
      (hl : e b x ∈ T'.source l) (p : ℍ[ℝ]) : F'.IsSmoothAt (fun z =>
        (W a b z).symm ((F'.turn l ((e a).symm.trans (e b) z)).symm p)) (e a x) :=
    (hW a b).isSmoothAt_comp (φ := fun z => (F'.turn l z).symm p) (mem_source ha hb)
      ((trans_apply ha).symm ▸ isSmoothAt_turn_symm _ hl p)
  let F₁ : QuaternionBundle (T.refine ho hc) :=
    { turn k := gaugeMap F' W e β k.2
      measurable_turn k p := measurable_gaugeMap hW hβ hm k.2 p
      contMDiffOn_turn k l p x hx := by
        refine ((contMDiffAt_read_comp (hp k.2.1) hx.1.2.1 hx.1.2.2 (hψ hx.1.2.1 hx.2.2.1 hx.2.2.2
          p)).congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [(ho k.2).mem_nhds hx.1.2, (ho l.2).mem_nhds hx.2.2] with y hy hy'
        exact gaugeMap_symm hd' hRR' hW hWR hβ hy.1 hy'.1 _ _ p
      form k i x := ∑ m, B k.2.1 x i m • F'.form k.2.2 m (e k.2.1 x)
      contMDiffOn_form k i p := by
        have h1 : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x =>
            ∑ l, T.pushMatrix T' (e k.2.1) k.2.2 k.1 (e k.2.1 x) i l •
              ∑ m, T'.turn k.2.2 (e k.2.1 x) l m • F'.form k.2.2 m (e k.2.1 x) p)
            ((T.refine ho hc).source k) :=
          contMDiffOn_finsetSum fun l _ => ((MetricFrame.contMDiffOn_pushMatrix
            (hp k.2.1).contMDiffOn (hp k.2.1).contMDiffOn_symm k.2.2 k.1 i l).comp
              ((hp k.2.1).contMDiffOn.mono fun _ hx => hx.2.1) fun x hx =>
                ⟨⟨(e k.2.1).map_source hx.2.1, by
                  rw [mem_preimage, (e k.2.1).left_inv hx.2.1]
                  exact hx.1⟩, hx.2.2⟩).smul ((F'.contMDiffOn_form k.2.2 l p).comp
                    ((hp k.2.1).contMDiffOn.mono fun _ hx => hx.2.1) fun _ hx => hx.2.2)
        refine h1.congr fun x hx => ?_
        rw [MetricFrame.pushMatrix_eq k.1 hx.2.2 fun q => (push_apply _ hx.2.1).trans
          (hB _ x hx.2.1 q), ← sum_mul_smul, Matrix.mul_assoc,
          transpose_mul_of_mem (T'.turn_mem _ _), mul_one, (e k.2.1).left_inv hx.2.1, sum_mul_smul]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply]
        rfl
      inner_form k i x p q := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
          real_inner_smul_left, real_inner_smul_right, ← Finset.sum_add_distrib, ← mul_add,
          F'.inner_form, mul_zero, Finset.sum_const_zero]
      turn_form k l i x p hk hl := by
        have h1 : (fun y => gaugeMap F' W e β k.2 y ((gaugeMap F' W e β l.2 y).symm p)) =ᶠ[𝓝 x]
            fun y => F'.read k.2.2 (fun z => (W k.2.1 l.2.1 z).symm
              ((F'.turn l.2.2 ((e k.2.1).symm.trans (e l.2.1) z)).symm p)) (e k.2.1 y) := by
          filter_upwards [(ho k.2).mem_nhds hk.2, (ho l.2).mem_nhds hl.2] with y hy hy'
          exact gaugeMap_symm hd' hRR' hW hWR hβ hy.1 hy'.1 _ _ p
        have h2 := turn_sum_deriv (hp k.2.1) hk.2.1 hk.2.2 (hB _ _ hk.2.1)
          (hψ hk.2.1 hl.2.1 hl.2.2 p).isDiffAt i
        have h3 : ∑ m, B k.2.1 x i m • F'.deriv m (fun z => (W k.2.1 l.2.1 z).symm
            ((F'.turn l.2.2 ((e k.2.1).symm.trans (e l.2.1) z)).symm p)) (e k.2.1 x) =
              (W k.2.1 l.2.1 (e k.2.1 x)).symm ((F'.turn l.2.2 (e l.2.1 x)).symm
                ((∑ m, B l.2.1 x i m • F'.form l.2.2 m (e l.2.1 x)) p)) := by
          have h4 (m : Fin n) := (hW k.2.1 l.2.1).deriv_comp m (mem_source hk.2.1 hl.2.1)
            (φ := fun z => (F'.turn l.2.2 z).symm p)
            ((trans_apply hk.2.1).symm ▸ (isSmoothAt_turn_symm _ hl.2.2 p).isDiffAt)
          simp only [h4, trans_apply hk.2.1, deriv_turn_symm _ hl.2.2, PiLp.zero_apply,
            Ring.lie_def, zero_mul, mul_zero, sub_zero, map_sum, map_smul, LinearMap.sum_apply,
            LinearMap.smul_apply, ← hBC hk.2.1 hl.2.1, ← sum_mul_smul]
        refine (gaugeMap_symm hd' hRR' hW hWR hβ hk.2.1 hl.2.1 _ _ _).trans ?_
        rw [MetricBundle.read, trans_apply hk.2.1, ← h3, h2]
        exact (congrArg₂ (fun u v : ℍ[ℝ] =>
          u + (∑ m, B k.2.1 x i m • F'.form k.2.2 m (e k.2.1 x)) v)
            (congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (T.frame i x)) h1.mfderiv_eq)
              h1.self_of_nhds).symm
      turn_mul k x := gaugeMap_mul hW k.2
      form_mul k i x p q := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, F'.form_mul, smul_add,
          Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm] }
  refine ⟨_, F₁, rfl, fun a => ⟨fibreMap W e β a, B a, ?_, fun x hx => ?_⟩⟩
  · refine isBundleMap_of_forall (T := T') (T' := T.refine ho hc)
      ⟨(hp a).contMDiffOn, (hp a).contMDiffOn_symm, (hp a).exists_matrix⟩
      (fun x => fibreMap_mul hW) (hB a) fun φ x hx hφ => ?_
    have hl := T'.mem_source_index (e a x)
    let k : (T.refine ho hc).Index := (T.index x, a, T'.index (e a x))
    have hk : x ∈ (T.refine ho hc).source k := ⟨T.mem_source_index x, hx, hl⟩
    have h1 : F₁.read k (fun y => (fibreMap W e β a y).symm (φ (e a y))) =ᶠ[𝓝 x]
        fun y => F'.read (T'.index (e a x)) φ (e a y) := by
      filter_upwards [(e a).open_source.mem_nhds hx] with y hy
      refine (gaugeMap_of_mem hy _ _).trans ?_
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    have h2 : F₁.IsSmoothAt (fun y => (fibreMap W e β a y).symm (φ (e a y))) x :=
      (MetricBundle.isSmoothAt_iff hk).2
        ((contMDiffAt_read_comp (hp a) hx hl hφ).congr_of_eventuallyEq h1)
    refine ⟨h2, fun i => (F₁.turn k x).injective ?_⟩
    refine (MetricBundle.turn_deriv hk h2.isDiffAt i).trans ?_
    refine Eq.trans ?_ (gaugeMap_of_mem hx _ _).symm
    rw [LinearIsometryEquiv.apply_symm_apply, turn_sum_deriv (hp a) hx hl (hB a x hx) hφ.isDiffAt i]
    exact congrArg₂ (fun u v : ℍ[ℝ] =>
      u + (∑ m, B a x i m • F'.form (T'.index (e a x)) m (e a x)) v)
        (congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (T.frame i x)) h1.mfderiv_eq)
          h1.self_of_nhds
  · rw [fibreMap, if_pos hx.1, hWR _ _ _ ⟨mem_source (hβ x) hx.1, (hRR' _ x (hβ x)).2 hx.2⟩]

end FurtherProofs.InstantonKnot
