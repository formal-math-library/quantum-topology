/-
Changes of frame carried by a parametrised open set of a three-manifold.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.EndIntegral
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingNumberHomotopy

/-!
# Changes of frame carried by a parametrised open set

Let `e` be a smooth parametrisation of an open set of a three-manifold by an open set `U` of
three-space.  A map `B` of three-space into the endomorphisms which is one off a compact subset
of `U` is carried by `e` to a map of the manifold, which is one elsewhere.  The three-form
`tr (a ∧ a ∧ a)` of this map has up to the sign of `e` the integral of that of `B`.

## Main results

* `FurtherProofs.KuperbergFramed.pushChange`: the map of the manifold.
* `FurtherProofs.KuperbergFramed.continuous_pushChange`,
  `FurtherProofs.KuperbergFramed.contMDiff_pushChange`: it is as regular as `B`.
* `FurtherProofs.KuperbergFramed.integral_cubeTraceForm_pushChange`: the integral.
-/

open Set Filter Module Manifold Manifold3.KKT MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The map `B` carried by the parametrisation `e` of an open set, one elsewhere. -/
def pushChange (e : VecThree → M) (U : Set VecThree) (B : VecThree → EndThree) : M → EndThree :=
  Function.extend (fun w : U => e w) (fun w : U => B w) fun _ => 1

variable {e : VecThree → M} {U K : Set VecThree} {B : VecThree → EndThree}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The value on the parametrised set. -/
theorem pushChange_apply (hi : InjOn e U) {w : VecThree} (hw : w ∈ U) :
    pushChange e U B (e w) = B w :=
  (injOn_iff_injective.1 hi).extend_apply (fun w : U => B w) (fun _ => 1) ⟨w, hw⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The map is one off the image of the support. -/
theorem pushChange_eq_one (hi : InjOn e U) (h1 : ∀ w ∈ U, w ∉ K → B w = 1) {x : M}
    (hx : x ∉ e '' K) : pushChange e U B x = 1 := by
  by_cases h : ∃ w : U, e w = x
  · obtain ⟨⟨w, hw⟩, rfl⟩ := h
    rw [pushChange_apply hi hw]
    exact h1 w hw fun hK => hx ⟨w, hK, rfl⟩
  · exact Function.extend_apply' _ _ _ h

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A property of one and of the values of `B` holds for the values of the map. -/
theorem pushChange_induction {P : EndThree → Prop} (h1 : P 1) (hB : ∀ w, P (B w)) (x : M) :
    P (pushChange e U B x) := by
  by_cases h : ∃ w : U, e w = x
  · classical
    rw [pushChange, Function.extend_def, dif_pos h]
    exact hB _
  · rw [pushChange, Function.extend_apply' _ _ _ h]
    exact h1

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A product is carried to the product. -/
theorem pushChange_mul (hi : InjOn e U) (B B' : VecThree → EndThree) :
    pushChange e U (fun w => B w * B' w) = fun x => pushChange e U B x * pushChange e U B' x := by
  funext x
  by_cases hx : ∃ w : U, e w = x
  · obtain ⟨w, rfl⟩ := hx
    simp only [pushChange_apply hi w.2]
  · simp only [pushChange, Function.extend_apply' _ _ _ hx, mul_one]

variable (hU : IsOpen U) (he : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e U) (hi : InjOn e U)

include hU he hi in
/-- Near a point of the parametrised set the map is read by the local inverse. -/
theorem eventually_pushChange_eq {w : VecThree} (hw : w ∈ U) :
    ∀ᶠ x in 𝓝 (e w), (he ⟨w, hw⟩).localInverse x ∈ U ∧ e ((he ⟨w, hw⟩).localInverse x) = x ∧
      ∀ B : VecThree → EndThree, pushChange e U B x = B ((he ⟨w, hw⟩).localInverse x) := by
  have hd := he ⟨w, hw⟩
  have hw' : hd.localInverse (e w) = w := hd.localInverse_left_inv hd.localInverse_mem_target
  have h1 : ∀ᶠ x in 𝓝 (e w), hd.localInverse x ∈ U :=
    hd.localInverse_contMDiffAt.continuousAt.eventually (by rw [hw']; exact hU.mem_nhds hw)
  filter_upwards [h1, hd.localInverse_eventuallyEq_right] with x hx hx'
  have hx'' : e (hd.localInverse x) = x := hx'
  refine ⟨hx, hx'', fun B => ?_⟩
  conv_lhs => rw [← hx'']
  exact pushChange_apply hi hx

variable (hK : IsCompact K) (hKU : K ⊆ U)

include he hK hKU in
/-- The image of the support is closed. -/
theorem isClosed_image [T2Space M] :
    IsClosed (e '' K) :=
  (hK.image_of_continuousOn fun w hw =>
    (he ⟨w, hKU hw⟩).contMDiffAt.continuousAt.continuousWithinAt).isClosed

include hU he hi hK hKU in
/-- **A continuous family of maps is carried to a continuous family.** -/
theorem continuous_pushChange_family [T2Space M] {X : Type*} [TopologicalSpace X]
    {k : X × VecThree → EndThree} (hk : Continuous k) (h1 : ∀ t, ∀ w ∉ K, k (t, w) = 1) :
    Continuous fun q : X × M => pushChange e U (fun w => k (q.1, w)) q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases h : x ∈ e '' K
  · obtain ⟨w, hw, rfl⟩ := h
    have hd := he ⟨w, hKU hw⟩
    have h2 : ContinuousAt (fun q : X × M => k (q.1, hd.localInverse q.2)) (t, e w) :=
      hk.continuousAt.comp (continuousAt_fst.prodMk
        (hd.localInverse_contMDiffAt.continuousAt.comp (x := (t, e w)) continuousAt_snd))
    refine h2.congr ?_
    filter_upwards [(continuousAt_snd (p := (t, e w))).eventually
      (eventually_pushChange_eq hU he hi (hKU hw))] with q hq
    exact (hq.2.2 fun w => k (q.1, w)).symm
  · refine (continuousAt_const (y := (1 : EndThree))).congr ?_
    filter_upwards [(continuousAt_snd (p := (t, x))).eventually
      ((isClosed_image he hK hKU).isOpen_compl.mem_nhds h)] with q hq
    exact (pushChange_eq_one hi (fun w _ hw => h1 q.1 w hw) hq).symm

include hU he hi hK hKU in
/-- **A continuous map is carried to a continuous map.** -/
theorem continuous_pushChange [T2Space M] (hB : Continuous B) (h1 : ∀ w ∉ K, B w = 1) :
    Continuous (pushChange e U B) :=
  (continuous_pushChange_family hU he hi hK hKU (X := Unit) (k := fun q => B q.2)
    (hB.comp continuous_snd) fun _ => h1).comp (Continuous.prodMk_right ())

include hU he hi hK hKU in
/-- **A smooth map is carried to a smooth map.** -/
theorem contMDiff_pushChange [T2Space M] (hB : ContDiff ℝ ∞ B) (h1 : ∀ w ∉ K, B w = 1) :
    ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ (pushChange e U B) := by
  intro x
  by_cases h : x ∈ e '' K
  · obtain ⟨w, hw, rfl⟩ := h
    have hd := he ⟨w, hKU hw⟩
    refine ((hB.contMDiff _).comp (e w) hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [eventually_pushChange_eq hU he hi (hKU hw)] with q hq
    exact hq.2.2 B
  · refine (contMDiffAt_const (c := (1 : EndThree))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_image he hK hKU).isOpen_compl.mem_nhds h] with q hq
    exact pushChange_eq_one hi (fun w _ hw => h1 w hw) hq

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

include hU he hi hK hKU in
/-- **The integral of the three-form of a map carried by a parametrisation** which preserves
orientation. -/
theorem integral_cubeTraceForm_pushChange
    (ho : ∀ w ∈ U, (Orientation.euclidean 3).PreservesAt o e w) (hB : ContDiff ℝ ∞ B)
    (hBb : ∀ w, Function.Bijective (B w)) (h1 : ∀ w ∉ K, B w = 1) :
    Manifold.integral (𝓡 3) o (cubeTraceForm (pushChange e U B)) =
      ∫ w : VecThree, cubeTraceForm B w fun i => EuclideanSpace.single i 1 := by
  have hn : finrank ℝ VecThree = 3 := finrank_euclideanSpace_fin
  let b : Basis (Fin (finrank ℝ VecThree)) ℝ VecThree :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).reindex (finCongr hn.symm)).toBasis
  have hb : b.addHaar = volume := OrthonormalBasis.addHaar_eq_volume _
  have hg := contMDiff_pushChange hU he hi hK hKU hB h1
  have hgb : ∀ x, Function.Bijective (pushChange e U B x) := fun x =>
    pushChange_induction (P := fun X => Function.Bijective X) Function.bijective_id hBb x
  have hnull : ∀ c : M, b.addHaar {y | y ∈ (extChartAt (𝓡 3) c).target ∧
      cubeTraceForm (pushChange e U B) ((extChartAt (𝓡 3) c).symm y) ≠ 0 ∧
      (extChartAt (𝓡 3) c).symm y ∉ e '' U} = 0 := fun c => by
    refine measure_mono_null (fun y hy => ?_) (measure_empty (μ := b.addHaar))
    obtain ⟨-, hne, hmiss⟩ := hy
    refine hne (cubeTraceForm_eventually_one ?_)
    filter_upwards [(isClosed_image he hK hKU).isOpen_compl.mem_nhds
      fun h => hmiss (image_mono hKU h)] with q hq
    exact pushChange_eq_one hi (fun w _ hw => h1 w hw) hq
  rw [integral_eq_setIntegral_of_null (𝓡 3) o (continuousInCharts_cubeTraceForm hg hgb)
    hn.symm b hU.measurableSet (fun z hz => (he ⟨z, hz⟩).contMDiffAt.mdifferentiableAt (by simp))
    hi hnull, hb]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun w hw => ?_)
  · refine setIntegral_congr_fun hU.measurableSet fun w hw => ?_
    have hsign : frameSign (o.toFun (e w)) (fun i => mfderiv (𝓡 3) (𝓡 3) e w (b i)) = 1 := by
      obtain ⟨A, hA, hAo⟩ := ho w hw
      let A' : VecThree ≃ₗ[ℝ] VecThree := A
      have hbo : b.orientation = (Orientation.euclidean 3).toFun w := by
        show _ = _root_.Orientation.reindex ℝ VecThree _ _
        rw [← Basis.orientation_reindex]
        congr 1
        exact Basis.eq_of_apply_eq fun i => by simp [b]
      refine if_pos ⟨b.map A', funext fun i => hA _, (Basis.orientation_map b A').trans ?_⟩
      rw [hbo, ← hAo]
      exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl (R := ℝ) (M := VecThree)
        (ι := Fin (finrank ℝ VecThree))) _).symm
    show frameSign _ _ • _ = _
    rw [hsign, one_smul]
    refine (cubeTraceForm_comp (hg.mdifferentiableAt (by simp))
      ((he ⟨w, hw⟩).contMDiffAt.mdifferentiableAt (by simp)) _).trans ?_
    have h2 : pushChange e U B ∘ e =ᶠ[𝓝 w] B := by
      filter_upwards [hU.mem_nhds hw] with z hz
      exact pushChange_apply hi hz
    rw [cubeTraceForm_congr h2]
    simp [b]
  · have h2 : cubeTraceForm B w = 0 := cubeTraceForm_eventually_one (by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hw (hKU h)] with z hz
      exact h1 z hz)
    rw [h2]
    rfl

end FurtherProofs.KuperbergFramed

end
