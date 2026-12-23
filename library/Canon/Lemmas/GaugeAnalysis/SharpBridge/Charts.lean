/-
Free charts added to a bifold atlas of the three-sphere.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SharpAtlas

/-!
# Further charts at free points of an atlas of the sphere

Coordinates of space on open sets that avoid the singular set are charts of every bifold atlas of
the pair: the changes of charts exist, as the charts of the atlas are local diffeomorphisms over
the regular part.  So a positive atlas can be enlarged by any family of positive such coordinates,
in particular by open boxes, each seen from the whole of space.

## Main results

* `GaugeAnalysis.SharpBridge.exists_addCharts`: the enlarged atlas.
* `GaugeAnalysis.SharpBridge.isDiffeoAt_boxMap`: space as an open box.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
open GaugeAnalysis.WebAtlas

noncomputable section

namespace GaugeAnalysis.SharpBridge

attribute [local instance] fact_four

/-- Two maps into the sphere that are local diffeomorphisms in one system of coordinates are
matched by a lift. -/
theorem exists_lift_sphere {ε : Fin 4 → ℤˣ} {U₁ U₂ : Set E3} (h₁ : IsOpen U₁) (h₂ : IsOpen U₂)
    {f g : E3 → ThreeSphere} {x y : E3} (hx : x ∈ U₁) (hy : y ∈ U₂) (he : f x = g y)
    (hh : (f x : Four) ∈ half ε) (hf : ContinuousAt f x) (hg : ContinuousAt g y)
    (hdf : IsDiffeoAt (fun r => coords ε (f r)) x)
    (hdg : IsDiffeoAt (fun r => coords ε (g r)) y) :
    ∃ (U : Set E3) (ψ : E3 → E3), IsOpen U ∧ x ∈ U ∧ U ⊆ U₁ ∧ ψ x = y ∧
      MapsTo ψ U U₂ ∧ ContDiffOn ℝ ∞ ψ U ∧ ∀ r ∈ U, g (ψ r) = f r := by
  obtain ⟨e, hee, hye, -, hes⟩ := hdg.exists_chart
  have hval : e y = coords ε (f x) := by rw [hee, he]
  have hψ : SmoothNear (fun r => e.symm (coords ε (f r))) x :=
    SmoothNear.comp (f := e.symm) (g := fun r => coords ε (f r))
      (hval ▸ (hes _ (e.map_source hye)).smooth) hdf.smooth
  have hψx : e.symm (coords ε (f x)) = y := by rw [← hval, e.left_inv hye]
  refine exists_lift_of_eventually h₁ h₂ hx hy hψ hψx ?_
  have hψt : Tendsto (fun r => e.symm (coords ε (f r))) (𝓝 x) (𝓝 y) := by
    simpa [hψx] using hψ.contDiffAt.continuousAt.tendsto
  have hgt : Tendsto (fun r => (g (e.symm (coords ε (f r))) : Four)) (𝓝 x) (𝓝 (g y : Four)) :=
    (continuous_subtype_val.continuousAt.comp hg).tendsto.comp hψt
  filter_upwards [(continuous_subtype_val.continuousAt.comp hf).preimage_mem_nhds
      ((isOpen_half ε).mem_nhds hh),
    hgt.eventually ((isOpen_half ε).mem_nhds (he ▸ hh)),
    hdf.smooth.contDiffAt.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (hval ▸ e.map_source hye))] with r hr hr' ht
  calc g (e.symm (coords ε (f r))) = signedPoint ε (coords ε (g (e.symm (coords ε (f r))))) :=
        (signedPoint_coords ε hr').symm
    _ = signedPoint ε (coords ε (f r)) := by rw [← hee, e.right_inv ht]
    _ = f r := signedPoint_coords ε (p := f r) hr

variable {S : Set ThreeSphere}

/-- At a free point over a point of space a chart is a local diffeomorphism in the coordinates of
space. -/
theorem isDiffeoAt_coords (A : BifoldAtlas 3 (𝓡 3) ThreeSphere S) (ε : Fin 4 → ℤˣ) {i : A.Index}
    {x : E3} (hx : x ∈ A.domain i) (hf : IsFree (A.axes i) x)
    (hh : (A.chart i x : Four) ∈ half ε) :
    IsDiffeoAt (fun r => coords ε (A.chart i r)) x := by
  have hsm : SmoothNear (fun r => coords ε (A.chart i r)) x := by
    filter_upwards [(A.isOpen_domain i).mem_nhds hx, (isOpen_setOf_isFree _).mem_nhds hf,
      (continuous_subtype_val.continuousAt.comp ((A.continuousOn_chart i).continuousAt
        ((A.isOpen_domain i).mem_nhds hx))).preimage_mem_nhds
          ((isOpen_half ε).mem_nhds hh)] with r hr hrf hrh
    exact ContDiffAt.comp (g := coords ε) (f := fun q => (A.chart i q : Four)) r
      ((contDiffOn_coords ε).contDiffAt ((isOpen_half ε).mem_nhds hrh))
      (contMDiffAt_iff_contDiffAt.1 (((contMDiff_coe_sphere (m := ∞) (n := 3)
        (E := Four)).contMDiffAt).comp r (A.contMDiffAt_chart i r hr hrf)))
  refine ⟨hsm, bijective_of_injective ?_⟩
  have hev : A.chart i =ᶠ[𝓝 x] signedPoint ε ∘ fun r => coords ε (A.chart i r) := by
    filter_upwards [(continuous_subtype_val.continuousAt.comp ((A.continuousOn_chart i).continuousAt
        ((A.isOpen_domain i).mem_nhds hx))).preimage_mem_nhds
          ((isOpen_half ε).mem_nhds hh)] with r hr
    exact (signedPoint_coords ε (p := A.chart i r) hr).symm
  have hinj := (A.bijective_mfderiv i x hx hf).1
  rw [hev.mfderiv_eq, mfderiv_comp (I' := 𝓘(ℝ, E3)) x
    ((contMDiff_signedPoint ε _).mdifferentiableAt (by simp))
    (mdifferentiableAt_iff_differentiableAt.2 hsm.differentiableAt)] at hinj
  rw [← mfderiv_eq_fderiv]
  exact Function.Injective.of_comp hinj

/-- **Further charts.**  A positive atlas of a pair in the sphere, smooth off finitely many
points, is enlarged by positive injective coordinates of space which avoid the singular set; the
result is positive, with convex domains, in normal coordinates where the atlas is, and has a
metric. -/
theorem exists_addCharts (A : BifoldAtlas 3 (𝓡 3) ThreeSphere S) (hpos : IsPositiveAtlas A)
    (hconv : ∀ i, Convex ℝ (A.domain i)) {F : Set ThreeSphere} (hF : F.Finite)
    (hsm : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∉ F →
      SmoothNear (fun y => (A.chart i y : Four)) x)
    {κ : Type} (g : κ → E3 → E3) (hg : ∀ k x, IsDiffeoAt (g k) x)
    (hinj : ∀ k, Function.Injective (g k)) (hdet : ∀ k x, 0 < (jacobian (g k) x).det)
    (hS : ∀ k x, toSphere (g k x) ∉ S) :
    ∃ B : BifoldAtlas 3 (𝓡 3) ThreeSphere S, IsPositiveAtlas B ∧ B.IsOriented ∧
      (∀ i, Convex ℝ (B.domain i)) ∧ (∀ p, A.IsConicalAt p → B.IsConicalAt p) ∧
      Nonempty (BifoldMetric B) ∧ ∃ e : κ → B.Index, ∀ k,
        B.axes (e k) = ∅ ∧ B.domain (e k) = univ ∧ ∀ x, B.chart (e k) x = toSphere (g k x) := by
  set ε := standardSigns true
  have hS' : ∀ k x, signedPoint ε (g k x) ∉ S := fun k x => by
    rw [signedPoint_true]; exact hS k x
  have hsmooth : ∀ k, ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (g k) := fun k x =>
    contMDiffAt_iff_contDiffAt.2 (hg k x).smooth.contDiffAt
  have hcont : ∀ k, Continuous fun x => signedPoint ε (g k x) := fun k =>
    (continuous_signedPoint ε).comp (hsmooth k).continuous
  have hdg : ∀ k x, IsDiffeoAt (fun r => coords ε (signedPoint ε (g k r))) x := fun k x => by
    simpa [coords_signedPoint] using hg k x
  have hfree : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∉ S → IsFree (A.axes i) x := fun i x hx h =>
    not_not.1 fun hn => h ((A.chart_mem_iff i x hx).2 hn)
  let B : BifoldAtlas 3 (𝓡 3) ThreeSphere S :=
    { Index := A.Index ⊕ κ
      axes := Sum.elim A.axes fun _ => ∅
      card_axes := fun i => by rcases i with i | k <;> simp [A.card_axes]
      domain := Sum.elim A.domain fun _ => univ
      isOpen_domain := fun i => by rcases i with i | k <;> simp [A.isOpen_domain]
      stable_domain := fun i => by
        rcases i with i | k
        · exact A.stable_domain i
        · exact fun _ _ _ _ => mem_univ _
      chart := Sum.elim A.chart fun k x => signedPoint ε (g k x)
      continuousOn_chart := fun i => by
        rcases i with i | k
        · exact A.continuousOn_chart i
        · exact (hcont k).continuousOn
      isOpen_image := fun i U hU hUD => by
        rcases i with i | k
        · exact A.isOpen_image i U hU hUD
        · have hgU : IsOpen (g k '' U) := isOpen_iff_mem_nhds.2 <| by
            rintro _ ⟨x, hx, rfl⟩
            exact (hg k x).image_mem_nhds (hU.mem_nhds hx)
          change IsOpen ((fun x => signedPoint ε (g k x)) '' U)
          rw [← image_image (signedPoint ε) (g k), image_signedPoint]
          exact ((contDiffOn_coords _).continuousOn.isOpen_inter_preimage (isOpen_half _)
            hgU).preimage continuous_subtype_val
      chart_eq_iff := fun i x hx y hy => by
        rcases i with i | k
        · exact A.chart_eq_iff i x hx y hy
        · change signedPoint ε (g k x) = signedPoint ε (g k y) ↔ _
          rw [(signedPoint_injective _).eq_iff, (hinj k).eq_iff]
          refine ⟨fun h => ⟨1, one_mem_signGroup _, by simp [h]⟩, ?_⟩
          rintro ⟨s, hs, rfl⟩
          simp [mem_signGroup_empty.1 hs]
      chart_mem_iff := fun i x hx => by
        rcases i with i | k
        · exact A.chart_mem_iff i x hx
        · simp [hS' k x, isFree_empty]
      exists_chart := fun p => by
        obtain ⟨i, x, hx, hxp⟩ := A.exists_chart p
        exact ⟨Sum.inl i, x, hx, hxp⟩
      contMDiffAt_chart := fun i x hx hf => by
        rcases i with i | k
        · exact A.contMDiffAt_chart i x hx hf
        · exact ((contMDiff_signedPoint _).comp (hsmooth k)).contMDiffAt
      bijective_mfderiv := fun i x hx hf => by
        rcases i with i | k
        · exact A.bijective_mfderiv i x hx hf
        · have e := mfderiv_comp (I := 𝓘(ℝ, E3)) x
            ((contMDiff_signedPoint ε _).mdifferentiableAt (by simp))
            ((hsmooth k x).mdifferentiableAt (by simp))
          have inj : Function.Injective
              (mfderiv 𝓘(ℝ, E3) (𝓡 3) (fun y => signedPoint ε (g k y)) x) := by
            rw [show (fun y => signedPoint ε (g k y)) = signedPoint ε ∘ g k from rfl, e]
            refine (injective_mfderiv_signedPoint _ _).comp ?_
            rw [mfderiv_eq_fderiv]
            exact (hg k x).bij.1
          refine ⟨inj, ?_⟩
          let L : E3 →L[ℝ] E3 := mfderiv 𝓘(ℝ, E3) (𝓡 3) (fun y => signedPoint ε (g k y)) x
          exact (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 inj
      exists_lift := fun i j x hx y hy he => by
        rcases i with i | k <;> rcases j with j | l
        · exact A.exists_lift i j x hx y hy he
        · have he' : A.chart i x = signedPoint ε (g l y) := he
          have hh : (A.chart i x : Four) ∈ half ε := he' ▸ signedPoint_mem_half _ _
          exact exists_lift_sphere (A.isOpen_domain i) isOpen_univ hx hy he hh
            ((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx))
            (hcont l).continuousAt
            (isDiffeoAt_coords A ε hx (hfree i x hx (he' ▸ hS' l y)) hh) (hdg l y)
        · have he' : signedPoint ε (g k x) = A.chart j y := he
          have hh : (A.chart j y : Four) ∈ half ε := he' ▸ signedPoint_mem_half _ _
          exact exists_lift_sphere isOpen_univ (A.isOpen_domain j) hx hy he
            (signedPoint_mem_half _ _) (hcont k).continuousAt
            ((A.continuousOn_chart j).continuousAt ((A.isOpen_domain j).mem_nhds hy))
            (hdg k x) (isDiffeoAt_coords A ε hy (hfree j y hy (he' ▸ hS' k x)) hh)
        · exact exists_lift_sphere isOpen_univ isOpen_univ hx hy he (signedPoint_mem_half _ _)
            (hcont k).continuousAt (hcont l).continuousAt (hdg k x) (hdg l y) }
  have hB : IsPositiveAtlas B := fun i x hx hf => by
    rcases i with i | k
    · exact hpos i x hx hf
    · change 0 < (frame (fun y => (signedPoint ε (g k y) : Four)) x).det
      rw [det_frame_comp (g := fun z => (signedPoint ε z : Four))
        ((contDiff_signedPoint _).differentiable (by simp) _) (hg k x).differentiableAt]
      exact mul_pos (hdet k x) (det_frame_standard_pos _ _)
  refine ⟨B, hB, isOriented_of_isPositiveAtlas hB, fun i => ?_,
    fun _ ⟨i, hi⟩ => ⟨Sum.inl i, hi⟩, nonempty_metric_sphere B hF fun i x hx hv => ?_, Sum.inr,
    fun k => ⟨rfl, rfl, fun x => congrFun signedPoint_true (g k x)⟩⟩
  · rcases i with i | k
    · exact hconv i
    · exact convex_univ
  · rcases i with i | k
    · exact hsm i x hx hv
    · exact SmoothNear.map (φ := fun z => (signedPoint ε z : Four)) (contDiff_signedPoint _)
        (hg k x).smooth

/-! ### Space as an open box -/

/-- Space carried onto the open box with the given bounds, coordinate by coordinate. -/
def boxMap (lo hi : Fin 3 → ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 fun k => (lo k + hi k) / 2 + (hi k - lo k) / Real.pi * Real.arctan (x k)

/-- The inverse map, defined on the box. -/
def boxInv (lo hi : Fin 3 → ℝ) (p : E3) : E3 :=
  WithLp.toLp 2 fun k => Real.tan (Real.pi / (hi k - lo k) * (p k - (lo k + hi k) / 2))

/-- The open box with the given bounds. -/
def box (lo hi : Fin 3 → ℝ) : Set E3 := {p | ∀ k, lo k < p k ∧ p k < hi k}

variable {lo hi : Fin 3 → ℝ}

/-- A box is open. -/
theorem isOpen_box (lo hi : Fin 3 → ℝ) : IsOpen (box lo hi) := by
  simp only [box, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite fun k =>
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ k)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ k) continuous_const)

/-- A box is convex. -/
theorem convex_box (lo hi : Fin 3 → ℝ) : Convex ℝ (box lo hi) := fun p hp q hq a b ha hb hab k => by
  simpa using (convex_Ioo (lo k) (hi k)) (hp k) (hq k) ha hb hab

/-- The values of the map lie in the box. -/
theorem boxMap_mem (h : ∀ k, lo k < hi k) (x : E3) : boxMap lo hi x ∈ box lo hi := fun k => by
  have hp := Real.pi_pos
  have hl : (hi k - lo k) / Real.pi * -(Real.pi / 2) <
      (hi k - lo k) / Real.pi * Real.arctan (x k) :=
    mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan _) (div_pos (sub_pos.2 (h k)) hp)
  have hu : (hi k - lo k) / Real.pi * Real.arctan (x k) < (hi k - lo k) / Real.pi * (Real.pi / 2) :=
    mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) (div_pos (sub_pos.2 (h k)) hp)
  field_simp at hl hu
  simp only [boxMap]
  constructor <;> field_simp <;> linarith

/-- The inverse map undoes the map. -/
theorem boxInv_boxMap (h : ∀ k, lo k < hi k) (x : E3) : boxInv lo hi (boxMap lo hi x) = x := by
  refine coord_ext fun k => ?_
  simp only [boxInv, boxMap]
  rw [show Real.pi / (hi k - lo k) * ((lo k + hi k) / 2 +
    (hi k - lo k) / Real.pi * Real.arctan (x k) - (lo k + hi k) / 2) = Real.arctan (x k) by
    have := sub_pos.2 (h k); have := Real.pi_pos; field_simp; ring]
  exact Real.tan_arctan _

/-- The argument of the inverse map stays between the poles of the tangent. -/
theorem boxInv_arg_mem (h : ∀ k, lo k < hi k) {p : E3} (hp : p ∈ box lo hi) (k : Fin 3) :
    Real.pi / (hi k - lo k) * (p k - (lo k + hi k) / 2) ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hc := div_pos Real.pi_pos (sub_pos.2 (h k))
  have e : Real.pi / (hi k - lo k) * ((hi k - lo k) / 2) = Real.pi / 2 := by
    have := sub_pos.2 (h k); field_simp
  constructor <;> nlinarith [(hp k).1, (hp k).2]

/-- The map undoes the inverse map on the box. -/
theorem boxMap_boxInv (h : ∀ k, lo k < hi k) {p : E3} (hp : p ∈ box lo hi) :
    boxMap lo hi (boxInv lo hi p) = p := by
  refine coord_ext fun k => ?_
  simp only [boxInv, boxMap]
  rw [Real.arctan_tan (boxInv_arg_mem h hp k).1 (boxInv_arg_mem h hp k).2]
  have := sub_pos.2 (h k)
  have := Real.pi_pos
  field_simp
  ring

/-- The inverse map is smooth on the box. -/
theorem contDiffOn_boxInv (h : ∀ k, lo k < hi k) :
    ContDiffOn ℝ ∞ (boxInv lo hi) (box lo hi) := by
  refine contDiffOn_euclidean.2 fun k p hp => ContDiffAt.contDiffWithinAt ?_
  have hk := (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
    (n := ∞)).contDiffAt (x := p)
  exact (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (boxInv_arg_mem h hp k)).ne').comp p
    (contDiffAt_const.mul (hk.sub contDiffAt_const))

/-- The map is smooth. -/
theorem contDiff_boxMap (lo hi : Fin 3 → ℝ) : ContDiff ℝ ∞ (boxMap lo hi) :=
  contDiff_euclidean.2 fun k => contDiff_const.add (contDiff_const.mul
    (Real.contDiff_arctan.comp
      (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k))))

/-- Space is a copy of the box. -/
theorem isDiffeoAt_boxMap (h : ∀ k, lo k < hi k) (x : E3) : IsDiffeoAt (boxMap lo hi) x :=
  IsDiffeoAt.of_leftInverse (g := boxInv lo hi) (SmoothNear.of_contDiff (contDiff_boxMap lo hi))
    (((contDiffOn_boxInv h).contDiffAt
      ((isOpen_box lo hi).mem_nhds (boxMap_mem h x))).differentiableAt (by simp))
    (Eventually.of_forall (boxInv_boxMap h))

/-- The map is positive. -/
theorem det_boxMap_pos (h : ∀ k, lo k < hi k) (x : E3) :
    0 < (jacobian (boxMap lo hi) x).det := by
  have e : jacobian (boxMap lo hi) x =
      Matrix.diagonal fun k => (hi k - lo k) / Real.pi * (1 / (1 + x k ^ 2)) := by
    ext ν μ
    have hd : DifferentiableAt ℝ (boxMap lo hi) x :=
      (contDiff_boxMap lo hi).differentiable (by simp) x
    have h1 : fderiv ℝ (fun y => boxMap lo hi y ν) x (EuclideanSpace.single μ 1) =
        fderiv ℝ (boxMap lo hi) x (EuclideanSpace.single μ 1) ν := by
      have := ((EuclideanSpace.proj (𝕜 := ℝ) ν).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      exact congrArg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single μ 1)) this
    have hp : HasFDerivAt (fun y : E3 => y ν) (EuclideanSpace.proj (𝕜 := ℝ) ν) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) ν).hasFDerivAt
    have h2 : HasFDerivAt (fun y => boxMap lo hi y ν)
        (((hi ν - lo ν) / Real.pi) • (1 / (1 + x ν ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) ν) x :=
      ((((Real.hasDerivAt_arctan (x ν)).comp_hasFDerivAt x hp)).const_mul
        ((hi ν - lo ν) / Real.pi)).const_add _
    rw [h2.fderiv] at h1
    simp only [jacobian, Matrix.of_apply, ← h1]
    by_cases e : ν = μ
    · subst e; simp
    · simp [e]
  rw [e, Matrix.det_diagonal]
  exact Finset.prod_pos fun k _ =>
    mul_pos (div_pos (sub_pos.2 (h k)) Real.pi_pos) (by positivity)

end GaugeAnalysis.SharpBridge

end
