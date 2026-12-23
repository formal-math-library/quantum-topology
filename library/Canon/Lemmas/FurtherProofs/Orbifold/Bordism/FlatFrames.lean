/-
Bundles over orbifolds which are flat and trivial on the manifold above.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Descent
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field

/-!
# Parallel frames on the manifold over an orbifold

A bundle over an orbifold may have a parallel frame on the manifold above.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsFlatFrame F R`: the frame `R` is parallel.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsFlatFrame.cylinder`: frames of cylinders.
* `FurtherProofs.Orbifold.QuaternionBundle.IsFlatFrame.exists_isBundleMap`: maps of bundles which
  keep the connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {R : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The isomorphisms `R y` of the fibres over the manifold with the quaternions are a parallel
frame. -/
structure IsFlatFrame (F : QuaternionBundle T) (R : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  map_mul (y : Cover I X) (p q : ℍ[ℝ]) : R y (p * q) = R y p * R y q
  isSmoothAt (q : ℍ[ℝ]) (y : Cover I X) : F.cover.IsSmoothAt (fun y => (R y).symm q) y
  deriv_eq_zero (i : Fin n) (q : ℍ[ℝ]) (y : Cover I X) :
    F.cover.deriv i (fun y => (R y).symm q) y = 0

namespace IsFlatFrame

/-- Smooth sections are smooth functions in the frame. -/
theorem isSmoothAt_iff (h : F.IsFlatFrame R) {s : Cover I X → ℍ[ℝ]} {y : Cover I X} :
    F.cover.IsSmoothAt s y ↔ ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => R z (s z)) y := by
  have hk := T.cover.mem_source_index y
  set k := T.cover.index y
  let e (z : Cover I X) : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ] :=
    ((R z).symm.trans (F.cover.turn k z)).toContinuousLinearEquiv
  have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (fun z => (e z : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) y :=
    InstantonKnot.contMDiffAt_clm_of_apply fun q =>
      (InstantonKnot.MetricBundle.isSmoothAt_iff hk).1 (h.isSmoothAt q y)
  have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (fun z => (e z : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).inverse) y := by
    have h2 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (e y) := contDiffAt_map_inverse _
    exact h2.comp_contMDiffAt (f := fun z => (e z : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (x := y) h1
  rw [InstantonKnot.MetricBundle.isSmoothAt_iff hk]
  refine ⟨fun hs => (h2.clm_apply hs).congr_of_eventuallyEq (.of_forall fun z => ?_),
    fun hs => (h1.clm_apply hs).congr_of_eventuallyEq (.of_forall fun z => ?_)⟩
  · show R z (s z) = (e z : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).inverse (F.cover.turn k z (s z))
    rw [ContinuousLinearMap.inverse_equiv]
    exact congrArg (R z) ((F.cover.turn k z).symm_apply_apply _).symm
  · exact congrArg (F.cover.turn k z) ((R z).symm_apply_apply _).symm

/-- **Parallel frames of cylinders.** -/
theorem cylinder (h : F.IsFlatFrame R) :
    F.cylinder.IsFlatFrame fun p : ℝ × Cover I X => R p.2 where
  map_mul p := h.map_mul p.2
  isSmoothAt q p := ContMDiffAt.comp (I' := I) p (h.isSmoothAt q p.2) contMDiffAt_snd
  deriv_eq_zero i q p := by
    have h1 : InstantonKnot.MetricBundle.IsSmoothAt (F := F.cover.cylinder)
      (fun p : ℝ × Cover I X => (R p.2).symm q) p :=
        ContMDiffAt.comp (I' := I) p (h.isSmoothAt q p.2) contMDiffAt_snd
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (InstantonKnot.MetricBundle.cylinder_deriv_zero h1.isDiffAt).trans
        (deriv_const p.1 ((R p.2).symm q))
    · exact (InstantonKnot.MetricBundle.cylinder_deriv_succ h1.isDiffAt i).trans
        (h.deriv_eq_zero i q p.2)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y]
  [OrbifoldSpace J Y] {T' : MetricFrame J Y n} {F' : QuaternionBundle T'}
  {R' : Cover J Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {φ : OpenPartialHomeomorph (Cover I X) (Cover J Y)}

/-- The maps between the fibres which correspond to the frames are smooth. -/
theorem isCovered (h : F.IsFlatFrame R) (h' : F'.IsFlatFrame R')
    (hφ : ContMDiffOn I J ∞ φ φ.source) :
    F.cover.IsCovered F'.cover φ fun u => (R u).trans (R' (φ u)).symm :=
  InstantonKnot.MetricBundle.isCovered_of_forall fun _ u hu hs => h.isSmoothAt_iff.2 <|
    ((h'.isSmoothAt_iff.1 hs).comp u (hφ.contMDiffAt
      (φ.open_source.mem_nhds hu))).congr_of_eventuallyEq
        (.of_forall fun z => (R z).apply_symm_apply _)

variable [I.Boundaryless]

/-- A form which vanishes at the regular points near a point vanishes there. -/
private theorem eq_zero_of_regular {b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {O : Set X}
    (hO : IsOpen O) {x : X} (hx : x ∈ O) (hb : F.forms.IsSmoothAt b x)
    (h0 : ∀ y : Cover I X, y ∈ regular → proj y ∈ O → b (proj y) = 0) : b x = 0 := by
  have h1 := ContMDiffAt.continuousAt hb
  have h2 : (𝓝[regular] (lift x : Cover I X)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (dense_regular _)
  have h3 := tendsto_nhds_unique (h1.continuousWithinAt (s := regular)).tendsto
    (tendsto_const_nhds.congr' (f₁ := fun _ => 0) ?_)
  · have h4 := (F.forms.cover.turn (T.cover.index (lift x)) (lift x)).map_eq_zero_iff.1 h3
    rwa [Function.comp_apply, proj_lift] at h4
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hO.preimage continuous_proj).mem_nhds (show proj (lift x) ∈ O by rwa [proj_lift]))]
      with y hr hy
    rw [InstantonKnot.MetricBundle.read, Function.comp_apply, h0 y hr hy, map_zero]

variable [J.Boundaryless] [T2Space Y]

/-- **Maps of the manifolds which are compatible with parallel frames** are maps of the bundles
over the orbifolds, and these keep the connections. -/
theorem exists_isBundleMap (h : F.IsFlatFrame R) (h' : F'.IsFlatFrame R') (hX : IsSharp I X)
    (hY : IsSharp J Y) (hφ : ContMDiffOn I J ∞ φ φ.source) (hφ' : ContMDiffOn J I ∞ φ.symm φ.target)
    (hp : ∀ u ∈ φ.source, ∀ v ∈ φ.source, proj (φ u) = proj (φ v) ↔ proj u = proj v) {x₀ : X}
    (hx₀ : lift x₀ ∈ φ.source) (hφx : φ (lift x₀) = lift (proj (φ (lift x₀))))
    (hd : ∀ u ∈ φ.source, 0 < (T.cover.derivMatrix T'.cover φ u).det)
    (hR : ∀ u ∈ φ.source, ∀ v ∈ φ.source, u ∈ regular → proj u = proj v →
      ∀ q, (R' (φ u)).symm (R u q) = (R' (φ v)).symm (R v q)) :
    ∃ (j : OpenPartialHomeomorph X Y) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (B : X → Matrix (Fin n) (Fin n) ℝ) (b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      j.source = proj '' φ.source ∧ (∀ u ∈ φ.source, j (proj u) = proj (φ u)) ∧
        T.IsPositive T' j ∧ F.IsBundleMap F' j U B b ∧ ∀ x ∈ j.source, b x = 0 ∧
          ∃ u ∈ φ.source, proj u = x ∧ B x = T.cover.derivMatrix T'.cover φ u := by
  have hm (p q : ℍ[ℝ]) (y : Cover J Y) : (R' y).symm (p * q) = (R' y).symm p * (R' y).symm q :=
    (R' y).injective (by simp [h'.map_mul])
  obtain ⟨j, U, B, b, hj, hjp, hpos, hb, hUB⟩ := F.exists_isBundleMap_of_cover F' hX hY hφ hφ' hp
    hx₀ hφx hd (h.isCovered h' hφ) (fun u p q => by simp [h.map_mul, hm])
    fun u hu v hv hur huv => LinearIsometryEquiv.ext (hR u hu v hv hur huv)
  refine ⟨j, U, B, b, hj, hjp, hpos, hb, fun x hx => ⟨?_, ?_⟩⟩
  swap
  · obtain ⟨u, hu, hux, -, hB⟩ := hUB x hx
    exact ⟨u, hu, hux, hB⟩
  refine eq_zero_of_regular j.open_source hx (hb.isSmoothAt_shift hx) fun y hy hyj => ?_
  obtain ⟨u, hu, hux, -⟩ := hUB _ hyj
  rw [← hux] at hyj ⊢
  have hl : OrbifoldSpace.IsLift j x₀ φ := hX.isLift hY hφ hφ' hx₀
    (hφx.trans (by rw [← hjp _ hx₀, proj_lift]))
    fun u hu => ⟨hj ▸ mem_image_of_mem _ hu, (hjp u hu).symm⟩
  have hur : u ∈ regular := by rwa [← lift_mem_regular_iff, hux, lift_mem_regular_iff]
  have hU {z : Cover I X} (hz : z ∈ φ.source) (hzr : z ∈ regular) :
      U (proj z) = (R z).trans (R' (φ z)).symm := by
    obtain ⟨v, hv, hvz, h1, -⟩ := hUB (proj z) (hj ▸ mem_image_of_mem _ hz)
    exact h1.trans (LinearIsometryEquiv.ext fun q => (hR z hz v hv hzr hvz.symm q).symm)
  refine PiLp.ext fun i => InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie
    (hb.re_eq_zero _ i) fun w => ?_
  -- a section over the second orbifold which is parallel near the point
  obtain ⟨f, hf, hfe⟩ := MetricBundle.exists_comp_proj_eventuallyEq (F := F'.toMetricBundle)
    ((hl.mem_regular_iff hu).2 hur) (v := fun z => (R' z).symm (R u w))
    (InstantonKnot.MetricBundle.isSmooth_iff.2 (h'.isSmoothAt _))
  have hfj := (hf.isSmoothAt (j (proj u))).isDiffAt
  have h1 (l : Fin n) : F'.deriv l f (j (proj u)) = 0 := by
    rw [hjp u hu] at hfj ⊢
    rw [← hfj.deriv_proj l, InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq hfe l]
    exact h'.deriv_eq_zero l _ _
  have h2 : F.deriv i (fun y => (U y).symm (f (j y))) (proj u) = 0 := by
    rw [← (hb.isSmoothAt_comp hyj (hf.isSmoothAt _)).isDiffAt.deriv_proj i,
      InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq
        (g := fun z => (R z).symm (R u w)) ?_ i]
    · exact h.deriv_eq_zero i _ _
    · filter_upwards [φ.open_source.mem_nhds hu, isOpen_regular.mem_nhds hur,
        (φ.continuousAt hu).eventually hfe] with z hz hzr hzf
      rw [Function.comp_apply, hU hz hzr, hjp z hz, ← Function.comp_apply (f := f), hzf]
      simp
  have h3 := hb.deriv_comp i hyj hfj
  simp only [h1, h2, smul_zero, Finset.sum_const_zero, map_zero, zero_sub] at h3
  have h4 : (U (proj u)).symm (f (j (proj u))) = w := by
    rw [hjp u hu, ← Function.comp_apply (f := f), hfe.self_of_nhds, hU hu hur]
    simp
  rwa [h4, eq_comm, neg_eq_zero] at h3

end IsFlatFrame

end FurtherProofs.Orbifold.QuaternionBundle
