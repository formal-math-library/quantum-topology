/-
Gauge transformations of the fields on the interior of a four-manifold with boundary.
-/
import Canon.Lemmas.Gauge.NahmPole.Components
import Canon.Lemmas.FurtherNotions.NahmPole.MovedForms
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.GaugeChange

/-!
# Gauge transformations of fields

An automorphism of the bundle over the interior carries fields `(A, Φ)` to
`(h⁻¹ A h + h⁻¹ dh, h⁻¹ Φ h)`.  In a chart this is the change of gauge of the components, so it
keeps the solutions of the Kapustin–Witten equations.

## Main definitions

* `FurtherNotions.NahmPole.Carries`: an automorphism carries some fields to others.
* `FurtherNotions.NahmPole.readIn`: a function on the interior in the coordinates of a chart.

## Main results

* `FurtherNotions.NahmPole.exists_carries`: the fields to which an automorphism carries given ones.
* `FurtherNotions.NahmPole.Carries.connectionIn_higgsIn`: the components of the carried fields.
* `FurtherNotions.NahmPole.Carries.isSolution`: solutions are carried to solutions.
-/

open Set Filter Gauge KapustinWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- The interior has no boundary. -/
instance : BoundarylessManifold (𝓡∂ 4) (interiorOpens W) :=
  ⟨fun x => (𝓡∂ 4).isInteriorPoint_iff_isInteriorPoint_val.2 x.2⟩

open scoped Classical in
/-- A function on the interior in the coordinates of a chart; one off the interior. -/
def readIn (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (f : interiorOpens W → 𝔸)
    (z : Coord) : 𝔸 :=
  if h : param φ z ∈ interiorOpens W then f ⟨param φ z, h⟩ else 1

omit [NormedAlgebra ℝ 𝔸] in
/-- The value of a function on the interior in a chart. -/
theorem readIn_apply (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ) (hpos : 0 < z 3) (f : interiorOpens W → 𝔸) :
    readIn φ f z = f ⟨param φ z, (param_mem_interior_iff hφ hz).2 hpos⟩ :=
  dif_pos _

/-- The points of a chart in the interior depend smoothly on the coordinates, with the coordinate
vectors as derivatives. -/
theorem exists_interiorPoint (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ ∩ {w | 0 < w 3}) :
    ∃ q : Coord → interiorOpens W, (∀ w ∈ domain φ ∩ {w | 0 < w 3}, (q w : W) = param φ w) ∧
      (∀ w ∈ domain φ ∩ {w | 0 < w 3}, ContMDiffAt 𝓘(ℝ, Coord) (𝓡∂ 4) ∞ q w) ∧
      ∀ w ∈ domain φ ∩ {w | 0 < w 3}, mfderiv 𝓘(ℝ, Coord) (𝓡∂ 4) q w =
        mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) (domain φ) w := by
  classical
  let x : interiorOpens W := ⟨param φ z, (param_mem_interior_iff hφ hz.1).2 hz.2⟩
  let q : Coord → interiorOpens W :=
    fun w => if h : param φ w ∈ interiorOpens W then ⟨param φ w, h⟩ else x
  have hmem : ∀ w ∈ domain φ ∩ {w | 0 < w 3}, param φ w ∈ interiorOpens W :=
    fun w hw => (param_mem_interior_iff hφ hw.1).2 hw.2
  have hval : ∀ w ∈ domain φ ∩ {w | 0 < w 3}, (q w : W) = param φ w := fun w hw => by
    simp only [q, dif_pos (hmem w hw)]
  have hqs : ∀ w ∈ domain φ ∩ {w | 0 < w 3}, ContMDiffAt 𝓘(ℝ, Coord) (𝓡∂ 4) ∞ q w := by
    intro w hw
    refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
    have hwn := (isOpen_domain_inter_pos φ).mem_nhds hw
    refine (((contMDiffOn_param hφ) w hw.1).contMDiffAt
      (mem_of_superset hwn inter_subset_left)).congr_of_eventuallyEq ?_
    filter_upwards [hwn] with v hv using hval v hv
  refine ⟨q, hval, hqs, fun w hw => ?_⟩
  have hwn := (isOpen_domain_inter_pos φ).mem_nhds hw
  rw [mfderivWithin_of_mem_nhds (mem_of_superset hwn inter_subset_left)]
  have h1 := mfderiv_comp w ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((hqs w hw).mdifferentiableAt (by simp))
  have h2 : mfderiv 𝓘(ℝ, Coord) (𝓡∂ 4) (Subtype.val ∘ q) w =
      mfderiv 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) w := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [hwn] with v hv using hval v hv
  rw [h2, Manifold.mfderiv_opens_subtype_val] at h1
  exact h1.symm.trans (ContinuousLinearMap.id_comp _)

/-- The derivative of a function on the interior in a chart. -/
theorem fderiv_readIn (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ) (hpos : 0 < z 3) {f : interiorOpens W → 𝔸}
    (hf : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, 𝔸) f
      ⟨param φ z, (param_mem_interior_iff hφ hz).2 hpos⟩) (μ : Fin 4) :
    fderiv ℝ (readIn φ f) z (Pi.single μ 1) =
      mvfderiv (𝓡∂ 4) f ⟨param φ z, (param_mem_interior_iff hφ hz).2 hpos⟩ (frame φ z μ) := by
  obtain ⟨q, hval, hqs, hqd⟩ := exists_interiorPoint hφ ⟨hz, hpos⟩
  have hqz : q z = ⟨param φ z, (param_mem_interior_iff hφ hz).2 hpos⟩ :=
    Subtype.ext (hval z ⟨hz, hpos⟩)
  have hev : readIn φ f =ᶠ[𝓝 z] f ∘ q := by
    filter_upwards [(isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩] with w hw
    rw [readIn_apply hφ hw.1 hw.2]
    exact congrArg f (Subtype.ext (hval w hw).symm)
  rw [hev.fderiv_eq]
  rw [← hqz] at hf ⊢
  have h1 := mfderiv_comp z hf ((hqs z ⟨hz, hpos⟩).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, hqd z ⟨hz, hpos⟩] at h1
  exact DFunLike.congr_fun h1 _

/-- A smooth function on the interior is smooth in a chart. -/
theorem contDiffAt_readIn (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ) (hpos : 0 < z 3) {f : interiorOpens W → 𝔸}
    (hf : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, 𝔸) ∞ f ⟨param φ z, (param_mem_interior_iff hφ hz).2 hpos⟩) :
    ContDiffAt ℝ ∞ (readIn φ f) z := by
  obtain ⟨q, hval, hqs, -⟩ := exists_interiorPoint hφ ⟨hz, hpos⟩
  have hqz : q z = ⟨param φ z, (param_mem_interior_iff hφ hz).2 hpos⟩ :=
    Subtype.ext (hval z ⟨hz, hpos⟩)
  rw [← hqz] at hf
  refine (contMDiffAt_iff_contDiffAt.1 (hf.comp z (hqs z ⟨hz, hpos⟩))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩] with w hw
  rw [readIn_apply hφ hw.1 hw.2]
  exact congrArg f (Subtype.ext (hval w hw).symm)

variable {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {h h' : (interiorBundle P).IsomorphismOn (interiorBundle P) univ} {F F' F'' : Fields P}

/-- The components of fields in a chart are smooth at the points of the member of the cover. -/
theorem contDiffAt_fields (F : Fields P) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι}
    {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3) (hi : param φ z ∈ P.baseSet i) (μ : Fin 4) :
    ContDiffAt ℝ ∞ (fun w => F.connectionIn φ i w μ) z ∧
      ContDiffAt ℝ ∞ (fun w => F.higgsIn φ i w μ) z :=
  ⟨contDiffAt_component hφ hz hpos
      (fun _ hx => contDiffWithinAt_formInChartB (F.connection.smoothOn i) (hx ▸ hi)) μ,
    contDiffAt_component hφ hz hpos
      (fun _ hx => contDiffWithinAt_formInChartB (F.higgs.2.1 i) (hx ▸ hi)) μ⟩

/-- The automorphism `h` of the bundle over the interior carries the fields `F` to `F'`. -/
def Carries (h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ) (F F' : Fields P) :
    Prop :=
  ∀ i, ∀ x ∈ (interiorBundle P).baseSet i,
    F'.connection.form i x = h.pullbackForm F.connection i i x ∧
    ∀ v, F'.higgs.1 i x v = Ring.inverse (h.toFun i i x) * F.higgs.1 i x v * h.toFun i i x

/-- The values of carried fields. -/
theorem carries_iff : Carries h F F' ↔ ∀ i, ∀ x ∈ (interiorBundle P).baseSet i,
    ∀ v : TangentSpace (𝓡∂ 4) x, F'.connection.form i x ![v] =
        gauged (h.toFun i i) (Ring.inverse (h.toFun i i x)) x v (F.connection.form i x ![v]) ∧
      F'.higgs.1 i x ![v] =
        Ring.inverse (h.toFun i i x) * F.higgs.1 i x ![v] * h.toFun i i x := by
  refine forall₃_congr fun i x _ => ⟨fun hF v => ⟨?_, hF.2 _⟩, fun hF => ⟨?_, fun v => ?_⟩⟩
  · rw [hF.1, pullbackForm_apply]
  · refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := funext fun k => by rw [Subsingleton.elim k 0]; rfl
    rw [hv, (hF (v 0)).1, pullbackForm_apply]
  · have hv : v = ![v 0] := funext fun k => by rw [Subsingleton.elim k 0]; rfl
    rw [hv, (hF (v 0)).2]

/-- The components of the carried fields. -/
theorem Carries.connectionIn_higgsIn (hF : Carries h F F')
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι} {z : Coord}
    (hz : z ∈ domain φ) (hpos : 0 < z 3) (hi : param φ z ∈ P.baseSet i) (μ : Fin 4) :
    F'.connectionIn φ i z μ =
        Ring.inverse (readIn φ (h.toFun i i) z) * F.connectionIn φ i z μ *
          readIn φ (h.toFun i i) z +
        Ring.inverse (readIn φ (h.toFun i i) z) *
          fderiv ℝ (readIn φ (h.toFun i i)) z (Pi.single μ 1) ∧
      F'.higgsIn φ i z μ =
        Ring.inverse (readIn φ (h.toFun i i) z) * F.higgsIn φ i z μ *
          readIn φ (h.toFun i i) z := by
  have hm : param φ z ∈ interiorOpens W := (param_mem_interior_iff hφ hz).2 hpos
  set x : interiorOpens W := ⟨param φ z, hm⟩
  have hx : x ∈ (interiorBundle P).baseSet i := hi
  have hd : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, 𝔸) (h.toFun i i) x :=
    ((h.smoothOn i i).contMDiffAt
      (by simpa using ((interiorBundle P).isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt
        (by simp)
  rw [fderiv_readIn hφ hz hpos hd, readIn_apply hφ hz hpos]
  simp only [Fields.connectionIn, Fields.higgsIn, component, dif_pos hm]
  exact carries_iff.1 hF i x hx _

/-- The fields carried by a product. -/
theorem Carries.product (hF : Carries h F F') (hF' : Carries h' F' F'') :
    Carries (product h h') F F'' := by
  rw [carries_iff] at hF hF' ⊢
  intro i x hx v
  have hx' : x ∈ (interiorBundle P).baseSet i ∩ (interiorBundle P).baseSet i ∩ univ := by
    simpa using hx
  have hn : (interiorBundle P).baseSet i ∩ (interiorBundle P).baseSet i ∩ univ ∈ 𝓝 x := by
    simpa using ((interiorBundle P).isOpen_baseSet i).mem_nhds hx
  have hd : ∀ k : (interiorBundle P).IsomorphismOn (interiorBundle P) univ,
      MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, 𝔸) (k.toFun i i) x := fun k =>
    ((k.smoothOn i i).contMDiffAt hn).mdifferentiableAt (by simp)
  obtain ⟨u, hu⟩ := h.isUnit i i x hx'
  obtain ⟨u', hu'⟩ := h'.isUnit i i x hx'
  have hinv : Ring.inverse ((NahmPole.product h h').toFun i i x) =
      Ring.inverse (h'.toFun i i x) * Ring.inverse (h.toFun i i x) := by
    show Ring.inverse (h.toFun i i x * h'.toFun i i x) = _
    rw [← hu, ← hu', ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
      mul_inv_rev, Units.val_mul]
  rw [(hF' i x hx v).1, (hF' i x hx v).2, (hF i x hx v).1, (hF i x hx v).2, hinv,
    gauged_gauged (hd h) (hd h') (Ring.inverse_mul_cancel _ (h.isUnit i i x hx'))]
  refine ⟨rfl, ?_⟩
  show _ = _ * (h.toFun i i x * h'.toFun i i x)
  simp only [mul_assoc]

variable [CompleteSpace 𝔸]

/-- The fields to which an automorphism carries given ones. -/
theorem exists_carries (hG : HasCurves G)
    (h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ) (F : Fields P) :
    ∃ F', Carries h F F' :=
  ⟨⟨movedConnection hG h F.connection, movedAdjointForm h F.higgs⟩, fun i x hx =>
    ⟨if_pos hx, fun v => by
      simp [movedAdjointForm, movedAdjoint, if_pos hx, mul_assoc]⟩⟩

/-- The inverse of an automorphism carries the fields back. -/
theorem Carries.inverse (hF : Carries h F F') : Carries (inverse h) F' F := by
  rw [carries_iff] at hF ⊢
  intro i x hx v
  have hx' : x ∈ (interiorBundle P).baseSet i ∩ (interiorBundle P).baseSet i ∩ univ := by
    simpa using hx
  have hn := ((interiorBundle P).isOpen_baseSet i).mem_nhds hx
  have hu := fun y (hy : y ∈ (interiorBundle P).baseSet i) =>
    h.isUnit i i y (by simpa using hy)
  have he : ∀ y ∈ (interiorBundle P).baseSet i,
      (NahmPole.inverse h).toFun i i y = Ring.inverse (h.toFun i i y) := fun _ => inverse_toFun h
  obtain ⟨u, hu'⟩ := hu x hx
  have hii : Ring.inverse (Ring.inverse (h.toFun i i x)) = h.toFun i i x := by
    rw [← hu', Ring.inverse_unit, Ring.inverse_unit, inv_inv]
  obtain ⟨h1, h2⟩ := contMDiffAt_toFun h hx
  rw [he x hx, hii, (hF i x hx v).1, (hF i x hx v).2, gauged_congr (mem_of_superset hn he),
    gauged_gauged (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))
      (Ring.inverse_mul_cancel _ (hu x hx)),
    gauged_congr (g := fun _ => 1)
      (mem_of_superset hn fun y hy => Ring.mul_inverse_cancel _ (hu y hy)),
    Ring.mul_inverse_cancel _ (hu x hx)]
  refine ⟨by simp [gauged, mvfderiv_const], ?_⟩
  rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ (hu x hx), one_mul, mul_assoc,
    Ring.mul_inverse_cancel _ (hu x hx), mul_one]

/-- The local maps of an automorphism of the bundle over the interior in a chart. -/
theorem readIn_toFun (h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι} {z : Coord} (hz : z ∈ domain φ)
    (hpos : 0 < z 3) (hi : param φ z ∈ P.baseSet i) :
    (ContDiffAt ℝ ∞ (readIn φ (h.toFun i i)) z ∧
      ContDiffAt ℝ ∞ (fun w => Ring.inverse (readIn φ (h.toFun i i) w)) z) ∧
    readIn φ (h.toFun i i) z ∈ G ∧ Ring.inverse (readIn φ (h.toFun i i) z) ∈ G ∧
    readIn φ (h.toFun i i) z * Ring.inverse (readIn φ (h.toFun i i) z) = 1 ∧
    Ring.inverse (readIn φ (h.toFun i i) z) * readIn φ (h.toFun i i) z = 1 := by
  have hm : param φ z ∈ interiorOpens W := (param_mem_interior_iff hφ hz).2 hpos
  have hx : (⟨param φ z, hm⟩ : interiorOpens W) ∈ (interiorBundle P).baseSet i := hi
  have hx' : (⟨param φ z, hm⟩ : interiorOpens W) ∈
      (interiorBundle P).baseSet i ∩ (interiorBundle P).baseSet i ∩ univ := by simpa using hx
  have hs := contDiffAt_readIn hφ hz hpos (contMDiffAt_toFun h hx).1
  have hu : IsUnit (readIn φ (h.toFun i i) z) := by
    rw [readIn_apply hφ hz hpos]; exact h.isUnit i i _ hx'
  refine ⟨⟨hs, ?_⟩, ?_, ?_, Ring.mul_inverse_cancel _ hu, Ring.inverse_mul_cancel _ hu⟩
  · obtain ⟨u, hu⟩ := hu
    exact (hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse _).comp z hs
  · rw [readIn_apply hφ hz hpos]; exact h.mem i i _ hx'
  · rw [readIn_apply hφ hz hpos]; exact h.inverse_mem i i _ hx'

/-- **The Kapustin–Witten equations are invariant under gauge transformations.** -/
theorem Carries.isSolution
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) W}
    (hF : Carries h F F') (hs : IsSolution g o F) : IsSolution g o F' := by
  intro φ hφ i z hz hpos hi
  set O := domain φ ∩ {w | 0 < w 3} ∩ param φ ⁻¹' P.baseSet i with hOdef
  have hO : IsOpen O := ((contMDiffOn_param hφ.1).continuousOn.mono
    inter_subset_left).isOpen_inter_preimage (isOpen_domain_inter_pos φ) (P.isOpen_baseSet i)
  have hr := fun w (hw : w ∈ O) => readIn_toFun h hφ.1 hw.1.1 hw.1.2 hw.2
  exact StatementNotions.jetEquations_gauge hO (fun w hw => (hr w hw).1.1.contDiffWithinAt)
    (fun w hw => (hr w hw).1.2.contDiffWithinAt) (fun w hw => (hr w hw).2.2.2.1)
    (fun w hw => (hr w hw).2.2.2.2)
    (fun μ w hw => (contDiffAt_fields F hφ.1 hw.1.1 hw.1.2 hw.2 μ).1.contDiffWithinAt)
    (fun μ w hw => (contDiffAt_fields F hφ.1 hw.1.1 hw.1.2 hw.2 μ).2.contDiffWithinAt)
    (fun w hw μ => (hF.connectionIn_higgsIn hφ.1 hw.1.1 hw.1.2 hw.2 μ).1)
    (fun w hw μ => (hF.connectionIn_higgsIn hφ.1 hw.1.1 hw.1.2 hw.2 μ).2)
    (show z ∈ O from ⟨⟨hz, hpos⟩, hi⟩) (hs φ hφ i z hz hpos hi)

end FurtherNotions.NahmPole

end
