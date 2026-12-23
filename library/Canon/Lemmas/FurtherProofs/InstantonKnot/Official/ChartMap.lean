/-
Maps of bundles of quaternion algebras which in charts turn the frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.BundleIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Forms

/-!
# Maps of bundles in charts

Two manifolds with bifold bundles, connections and metrics have bundles of quaternion algebras.  Let
isometries of the fibres over a partial diffeomorphism turn the frames of charts by smooth
rotations.  If the components of the connections correspond under these rotations, then the
isometries are a map of bundles which keeps the connections, and one-forms whose components
correspond are carried to each other.

## Main definition

* `FurtherProofs.InstantonKnot.Official.IsChartMap`: a map of bundles in charts.

## Main results

* `FurtherProofs.InstantonKnot.Official.isBundleMap_of_isChartMap`
* `FurtherProofs.InstantonKnot.Official.IsChartMap.toForm_eq`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [LindelofSpace N] {A' : BifoldAtlas n I' N (∅ : Set N)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  (g' : BifoldMetric A') (ho' : A'.IsOriented) (hA' : ∀ i, Convex ℝ (A'.domain i))

/-- In the charts `i` and `j` near the point `x` the map `f` is `ψ`, and the isometries `U` of the
fibres turn the frames of the charts by `h`. -/
structure IsChartMap (P : BifoldBundle A) (P' : BifoldBundle A') (f : M → N)
    (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (i : A.Index) (j : A'.Index) (x : Coord n)
    (ψ : Coord n → Coord n) (h : Coord n → End3) : Prop where
  mem : x ∈ A.domain i
  mem_target : ψ x ∈ A'.domain j
  contDiffAt : ContDiffAt ℝ ∞ ψ x
  contDiffAt_turn : ContDiffAt ℝ ∞ h x
  apply_chart : ∀ᶠ y in 𝓝 x, f (A.chart i y) = A'.chart j (ψ y)
  isRotation : ∀ᶠ y in 𝓝 x, IsRotation (h y)
  turn_eq : ∀ᶠ y in 𝓝 x, ∀ q,
    chartTurn (I := I') g' ho' hA' P' j (f (A.chart i y)) (U (A.chart i y) q) =
      quaternionTurn (h y) (chartTurn (I := I) g ho hA P i (A.chart i y) q)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [LindelofSpace M] in
private theorem inv_apply (hA : ∀ i, Convex ℝ (A.domain i)) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) : inv A i (A.chart i x) = x :=
  inv_chart (injOn_chart (hA i) fun _ hx => isFree_of_mem_domain hx) hx

omit [LindelofSpace M] in
private theorem contMDiffAt_inv (hA : ∀ i, Convex ℝ (A.domain i)) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) : ContMDiffAt I 𝓘(ℝ, Coord n) ∞ (inv A i) (A.chart i x) :=
  (wholeSection (hA i)).contMDiffOn_toFun.contMDiffAt
    ((wholeSection (hA i)).isOpen_baseSet.mem_nhds ⟨x, hx, rfl⟩)

omit [LindelofSpace M] in
/-- The derivative of a function of the coordinates of a chart. -/
private theorem mfderiv_comp_inv (hA : ∀ i, Convex ℝ (A.domain i)) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) {h : Coord n → End3} (hh : DifferentiableAt ℝ h x)
    (v : TangentSpace I (A.chart i x)) : mfderiv I 𝓘(ℝ, End3) (h ∘ inv A i) (A.chart i x) v =
      ∑ μ, coordinates A i (A.chart i x) v μ • pderiv μ h x := by
  have h1 := inv_apply hA hx
  have h2 : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, End3) h (inv A i (A.chart i x)) := by
    rw [h1]
    exact hh.mdifferentiableAt
  have h3 := mfderiv_comp (A.chart i x) h2
    ((contMDiffAt_inv (I := I) hA hx).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, h1] at h3
  refine (congrArg (fun L : E →L[ℝ] End3 => L v) h3).trans ?_
  show fderiv ℝ h x (coordinates A i (A.chart i x) v) = _
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (coordinates A i (A.chart i x) v)]
  simp [map_sum, pderiv]

/-- The automorphism over the identity. -/
theorem quaternionTurn_one (p : ℍ[ℝ]) : quaternionTurn 1 p = p := by
  have h : IsRotation (1 : End3) := isRotation_one
  refine (quaternionTurn 1).injective ?_
  rw [← quaternionTurn_mul_apply h h, one_mul]

namespace IsChartMap

variable {g ho hA g' ho' hA'} {P : BifoldBundle A} {P' : BifoldBundle A'} {f : M → N}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {i : A.Index} {j : A'.Index} {x : Coord n} {ψ : Coord n → Coord n}
  {h : Coord n → End3} (hc : IsChartMap (I := I) (I' := I') g ho hA g' ho' hA' P P' f U i j x ψ h)
include hc

/-- The map of bundles near the point. -/
theorem eventually : ∀ᶠ p in 𝓝 (A.chart i x), p ∈ A.chart i '' A.domain i ∧
    f p ∈ A'.chart j '' A'.domain j ∧ inv A' j (f p) = ψ (inv A i p) ∧ IsRotation (h (inv A i p)) ∧
      ∀ q, chartTurn (I := I') g' ho' hA' P' j (f p) (U p q) =
        quaternionTurn (h (inv A i p)) (chartTurn (I := I) g ho hA P i p q) := by
  have h1 : Tendsto (inv A i) (𝓝 (A.chart i x)) (𝓝 x) := by
    have := (contMDiffAt_inv (I := I) hA hc.mem).continuousAt.tendsto
    rwa [inv_apply hA hc.mem] at this
  filter_upwards [(A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).mem_nhds ⟨x, hc.mem, rfl⟩,
    h1.eventually (hc.contDiffAt.continuousAt.eventually
      ((A'.isOpen_domain j).mem_nhds hc.mem_target)), h1.eventually hc.apply_chart,
    h1.eventually hc.isRotation, h1.eventually hc.turn_eq] with p hp h2 h3 h4 h5
  rw [(inv_spec hp).2] at h3 h5
  exact ⟨hp, ⟨_, h2, h3.symm⟩, by rw [h3, inv_apply hA' h2], h4, h5⟩

/-- The coordinates of the image of a tangent vector. -/
theorem coordinates_mfderiv (hf : MDifferentiableAt I I' f (A.chart i x))
    (v : TangentSpace I (A.chart i x)) :
    coordinates A' j (f (A.chart i x)) (mfderiv I I' f (A.chart i x) v) =
      fderiv ℝ ψ x (coordinates A i (A.chart i x) v) := by
  have h1 : inv A' j ∘ f =ᶠ[𝓝 (A.chart i x)] ψ ∘ inv A i := hc.eventually.mono fun p hp => hp.2.2.1
  have h2 : f (A.chart i x) = A'.chart j (ψ x) := hc.apply_chart.self_of_nhds
  have h3 : MDifferentiableAt I' 𝓘(ℝ, Coord n) (inv A' j) (f (A.chart i x)) := by
    rw [h2]
    exact (contMDiffAt_inv hA' hc.mem_target).mdifferentiableAt (by simp)
  have h4 := inv_apply hA hc.mem
  have h5 := mfderiv_comp (A.chart i x) h3 hf
  have h6 : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ψ (inv A i (A.chart i x)) := by
    rw [h4]
    exact (hc.contDiffAt.differentiableAt (by simp)).mdifferentiableAt
  have h7 := mfderiv_comp (A.chart i x) h6
    ((contMDiffAt_inv (I := I) hA hc.mem).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, h7, mfderiv_eq_fderiv, h4] at h5
  exact (congrArg (fun L : E →L[ℝ] Coord n => L v) h5).symm

/-- The values of one-forms whose components correspond up to `c`. -/
theorem formValue_mul (hf : MDifferentiableAt I I' f (A.chart i x)) {b : FrameOneForm A}
    {b' : FrameOneForm A'} {c : Fin n → End3}
    (hb : ∀ μ, (∑ ν, jacobian ψ x ν μ • b' j (ψ x) ν) * h x = h x * b i x μ - c μ)
    (v : TangentSpace I (A.chart i x)) :
    formValue b' j (f (A.chart i x)) (mfderiv I I' f (A.chart i x) v) * h x =
      h x * formValue b i (A.chart i x) v - ∑ μ, coordinates A i (A.chart i x) v μ • c μ := by
  set w := coordinates A i (A.chart i x) v
  have h1 : inv A' j (f (A.chart i x)) = ψ x := by
    rw [hc.apply_chart.self_of_nhds, inv_apply hA' hc.mem_target]
  have h2 (ν : Fin n) : fderiv ℝ ψ x w ν = ∑ μ, w μ * jacobian ψ x ν μ := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    simp [map_sum, jacobian]
  have h3 : ∑ ν, fderiv ℝ ψ x w ν • b' j (ψ x) ν =
      ∑ μ, w μ • ∑ ν, jacobian ψ x ν μ • b' j (ψ x) ν := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => by rw [← Finset.sum_smul, h2]
  rw [formValue_apply, formValue_apply, hc.coordinates_mfderiv hf, h1, inv_apply hA hc.mem, h3,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [smul_mul_end3, hb, mul_smul_end3, smul_sub_end3]

/-- **One-forms** whose components correspond are carried to each other. -/
theorem toForm_eq {p : M} (hp : A.chart i x = p) (hf : MDifferentiableAt I I' f p)
    {B b : FrameOneForm A} {B' b' : FrameOneForm A'} (hB : P.IsConnection B) (hb : P.IsOneForm b)
    (hB' : P'.IsConnection B') (hb' : P'.IsOneForm b')
    (hbb' : ∀ μ, (∑ ν, jacobian ψ x ν μ • b' j (ψ x) ν) * h x = h x * b i x μ)
    {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ a, mfderiv I I' f p ((frameCover (I := I) g ho hA).toMetricFrame.frame a p) =
      ∑ l, R a l • (frameCover (I := I') g' ho' hA').toMetricFrame.frame l (f p)) :
    toForm (I := I) g ho hA b p =
      formMap R (U p).symm (toForm (I := I') g' ho' hA' b' (f p)) := by
  obtain rfl := hp
  refine PiLp.ext fun a => ?_
  have h1 := hc.eventually.self_of_nhds
  have h2 := h1.2.2.2.2
  have h3 : IsRotation (h x) := hc.isRotation.self_of_nhds
  rw [inv_apply hA hc.mem] at h2
  have h4 (v : TangentSpace I (A.chart i x)) :
      formValue b' j (f (A.chart i x)) (mfderiv I I' f (A.chart i x) v) * h x =
        h x * formValue b i (A.chart i x) v := by
    rw [hc.formValue_mul hf (c := fun _ => 0) (fun μ => (hbb' μ).trans (sub_zero _).symm) v]
    exact (congrArg _ (Finset.sum_eq_zero fun μ _ => smul_zero _)).trans (sub_zero _)
  rw [formMap_apply_eq, LinearIsometryEquiv.eq_symm_apply]
  refine (chartTurn (I := I') g' ho' hA' P' j (f (A.chart i x))).injective ?_
  rw [h2, chartTurn_toForm g ho hA hB hb h1.1, quaternionTurn_spinValue_of_mul h3
    (star_formValue hb.2.2.1 i _ _) (h4 _), hR, map_sum, map_sum]
  refine (map_sum spinCLM _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [map_smul, map_smul, map_smul, chartTurn_toForm g' ho' hA' hB' hb' h1.2.1]
  rfl

end IsChartMap

/-- **A map of bundles which keeps the connections**: in charts it turns the frames by rotations
under which the components of the connections correspond. -/
theorem isBundleMap_of_isChartMap {P : BifoldBundle A} {P' : BifoldBundle A'} {B : FrameOneForm A}
    {B' : FrameOneForm A'} (hB : P.IsConnection B) (hB' : P'.IsConnection B')
    {f : OpenPartialHomeomorph M N} (hf : (frameCover (I := I) g ho hA).toMetricFrame.IsPositive
      (frameCover (I := I') g' ho' hA').toMetricFrame f) {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ p q r, U p (q * r) = U p q * U p r) {R : M → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ p ∈ f.source, ∀ a,
      mfderiv I I' f p ((frameCover (I := I) g ho hA).toMetricFrame.frame a p) =
        ∑ l, R p a l • (frameCover (I := I') g' ho' hA').toMetricFrame.frame l (f p))
    (h : ∀ p ∈ f.source, ∃ (k : (frameCover (I := I) g ho hA).Index)
      (l : (frameCover (I := I') g' ho' hA').Index) (x : Coord n) (ψ : Coord n → Coord n)
      (h : Coord n → End3), A.chart k.1 x = p ∧
        IsChartMap (I := I) (I' := I') g ho hA g' ho' hA' P P' f U k.1 l.1 x ψ h ∧
          ∀ μ, (∑ ν, jacobian ψ x ν μ • B' l.1 (ψ x) ν) * h x = h x * B k.1 x μ - pderiv μ h x) :
    (quaternionBundle g ho hA hB).IsBundleMap (quaternionBundle g' ho' hA' hB') f U R 0 := by
  refine QuaternionBundle.isBundleMap_of_forall hf hU hR fun φ p hp hφ => ?_
  obtain ⟨k, l, x, ψ, h, rfl, hc, hh⟩ := h p hp
  set p := A.chart k.1 x
  set F := quaternionBundle (I := I) g ho hA hB
  set F' := quaternionBundle (I := I') g' ho' hA' hB'
  set s : M → ℍ[ℝ] := fun q => (U q).symm (φ (f q)) with hs
  have hfp := (hf.contMDiffAt hp).mdifferentiableAt (by simp)
  have hk : p ∈ (frameCover (I := I) g ho hA).toMetricFrame.source k := ⟨x, hc.mem, rfl⟩
  have hl : f p ∈ (frameCover (I := I') g' ho' hA').toMetricFrame.source l :=
    hc.eventually.self_of_nhds.2.1
  have hx := inv_apply hA hc.mem
  have hhx : IsRotation (h x) := hc.isRotation.self_of_nhds
  -- the section in the frames of the charts
  have h1 : ∀ᶠ q in 𝓝 p, IsRotation (h (inv A k.1 q)) ∧
      F'.read l φ (f q) = quaternionTurn (h (inv A k.1 q)) (F.read k s q) := by
    filter_upwards [hc.eventually] with q hq
    refine ⟨hq.2.2.2.1, ?_⟩
    have h2 := hq.2.2.2.2 (s q)
    rw [hs, LinearIsometryEquiv.apply_symm_apply] at h2
    exact (turn_eq_chartTurn g' ho' hA' hB' hq.2.1 _).trans
      (h2.trans (congrArg _ (turn_eq_chartTurn g ho hA hB hq.1 _).symm))
  have hi := contMDiffAt_inv (I := I) hA hc.mem
  have hhi : ContMDiffAt I 𝓘(ℝ, End3) ∞ (h ∘ inv A k.1) p :=
    ContMDiffAt.comp p (hx.symm ▸ hc.contDiffAt_turn.contMDiffAt) hi
  have hφf := ContMDiffAt.comp p ((MetricBundle.isSmoothAt_iff hl).1 hφ) (hf.contMDiffAt hp)
  have hsm : F.IsSmoothAt s p := by
    obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
    refine (MetricBundle.isSmoothAt_iff hk).2 (((hΛ.contMDiff.contMDiffAt.comp p
      ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contMDiff.contMDiffAt.comp p hhi)).clm_apply
        hφf).congr_of_eventuallyEq ?_)
    filter_upwards [h1] with q hq
    have h2 := FarTopology.Excision.FrameHolonomy.isRotation_star hq.1
    refine Eq.trans ?_ (hΛ' _ h2 _).symm
    rw [Function.comp_apply, hq.2]
    refine Eq.trans ?_ (quaternionTurn_mul_apply h2 hq.1 _)
    rw [hq.1.1, quaternionTurn_one]
  refine ⟨hsm, fun a => ?_⟩
  -- the derivatives
  set e := (frameCover (I := I) g ho hA).toMetricFrame.frame
  set e' := (frameCover (I := I') g' ho' hA').toMetricFrame.frame
  set r := F.read k s
  have hr : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) r p :=
    (MetricBundle.isDiffAt_iff hk).1 hsm.isDiffAt
  let Λ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun p => (p.re : ℍ[ℝ])
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun c p => by ext <;> simp }
  let L : End3 →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ≃ₗ[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]).toLinearMap ∘ₗ
      imAction)
  have h2 : frameDeriv e a (h ∘ inv A k.1) p = ∑ μ, coordinates A k.1 p (e a p) μ • pderiv μ h x :=
    mfderiv_comp_inv hA hc.mem (hc.contDiffAt_turn.differentiableAt (by simp)) _
  have h3 : frameDeriv e a (F'.read l φ ∘ f) p = quaternionTurn (h x) (frameDeriv e a r p) +
      imAction (frameDeriv e a (h ∘ inv A k.1) p) (r p) := by
    have h4 : F'.read l φ ∘ f =ᶠ[𝓝 p] fun q =>
        Λ.toContinuousLinearMap (r q) + L ((h ∘ inv A k.1) q) (r q) := by
      filter_upwards [h1] with q hq
      exact hq.2.trans (quaternionTurn_eq hq.1 _)
    have hh := hhi.mdifferentiableAt (by simp)
    have h5 := frameDeriv_fun_bilin e a L hh hr
    have h6 := frameDeriv_clm_apply e a Λ.toContinuousLinearMap hr
    have h7 := frameDeriv_fun_add e a (Λ.toContinuousLinearMap.mdifferentiableAt.comp p hr)
      ((L.mdifferentiableAt.comp p hh).clm_apply hr)
    rw [frameDeriv, h4.mfderiv_eq]
    refine h7.trans ((congrArg₂ (· + ·) h6 h5).trans ?_)
    rw [quaternionTurn_eq hhx, show (h ∘ inv A k.1) p = h x from congrArg h hx]
    show ((frameDeriv e a r p).re : ℍ[ℝ]) + (imAction (frameDeriv e a (h ∘ inv A k.1) p) (r p) +
      imAction (h x) (frameDeriv e a r p)) = _
    abel
  have h4 : frameDeriv e a (F'.read l φ ∘ f) p =
      ∑ m, R p a m • frameDeriv e' m (F'.read l φ) (f p) := by
    have h5 := mfderiv_comp p ((MetricBundle.isDiffAt_iff hl).1 hφ.isDiffAt) hfp
    refine (congrArg (fun L : TangentSpace I p →L[ℝ] ℍ[ℝ] => L (e a p)) h5).trans ?_
    refine (congrArg (mfderiv I' 𝓘(ℝ, ℍ[ℝ]) (F'.read l φ) (f p)) (hR p hp a)).trans ?_
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun m _ => map_smul _ _ _)
  have h5 (q : ℍ[ℝ]) : F'.turn l (f p) (U p q) = quaternionTurn (h x) (F.turn k p q) := by
    have h6 := hc.eventually.self_of_nhds
    have h7 := h6.2.2.2.2 q
    rw [hx] at h7
    exact (turn_eq_chartTurn g' ho' hA' hB' h6.2.1 _).trans
      (h7.trans (congrArg _ (turn_eq_chartTurn g ho hA hB h6.1 _).symm))
  have h6 : F'.read l φ (f p) = quaternionTurn (h x) (r p) := by
    have h7 := h1.self_of_nhds.2
    rwa [hx] at h7
  have h7 := hc.formValue_mul hfp hh (e a p)
  -- the potentials
  have h8 : ∑ m, R p a m • F'.form l m (f p) (F'.read l φ (f p)) =
      imAction (formValue B' l.1 (f p) (mfderiv I I' f p (e a p)) * h x) (r p) := by
    rw [hR p hp a, map_sum, Finset.sum_mul, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_mul_end3, map_smul, LinearMap.smul_apply, imAction_mul_apply, h6,
      quaternionTurn_eq hhx]
    refine congrArg (R p a m • ·) ((map_add _ _ _).trans ?_)
    exact (congrArg (· + _) (imAction_coe _ _)).trans (zero_add _)
  refine (U p).injective ((F'.turn l (f p)).injective ?_)
  rw [LinearIsometryEquiv.apply_symm_apply, h5, MetricBundle.turn_deriv hk hsm.isDiffAt, map_sum]
  simp only [map_smul, MetricBundle.turn_deriv hl hφ.isDiffAt, smul_add, Finset.sum_add_distrib]
  rw [h8, ← h4, h3, h2, h7, map_add, map_sub, LinearMap.sub_apply, add_assoc, add_sub_cancel]
  refine congrArg (_ + ·) ((quaternionTurn_eq hhx _).trans ?_)
  rw [imAction_mul_apply]
  exact (congrArg (fun c : ℝ => (c : ℍ[ℝ]) + _) (im_re _)).trans (zero_add _)

end FurtherProofs.InstantonKnot.Official
