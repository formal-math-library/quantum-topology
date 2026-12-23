/-
Transport of a continuous field of unit normals of a surface in Euclidean three-space along a
homeomorphism, or an injective continuous map, from another surface.
-/
import Canon.Lemmas.Knot.ChartNormalChange
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Topology.PlanarSignConstant

/-!
# Two-sidedness is carried by homeomorphisms

Let `S₁` and `S₂` be smooth surfaces of `ℝ³`: near each of its points, each is carried by a chart
of `ℝ³` onto a piece of the plane `y₀ = 0` (`Knot.IsSurfaceAt`).  If `S₂` has a continuous field
of unit normals (`Knot.IsUnitNormal`) and `f` maps `S₁` into `S₂`, injectively and continuously,
then `S₁` has a continuous field of unit normals.  In particular two-sidedness is a topological
property of a smooth surface of `ℝ³`.

Read in a flattening chart `φ` of `S₁` and a flattening chart `ψ` of `S₂`, the map `f` is an
injective continuous map of an open set of the plane, which has a local sign at each point
(`Complex.localSign`).  The transported normal at `p` is the normal of the chart `φ`
(`Knot.chartNormal`), multiplied by the local sign of `f` at `p` and by the sign of the normal of
`ψ` at `f p` with respect to the given normal field.  It does not depend on the two charts: the
local sign is multiplicative under composition, and a change of the flattening chart multiplies
the chart normal by the local sign of the transition map.  With fixed charts it is continuous,
because the local sign is locally constant.

## Main results

* `Knot.exists_isUnitNormal_of_injOn`: transport of a field of unit normals along an injective
  continuous map between smooth surfaces of `ℝ³`.
* `Knot.exists_isUnitNormal_of_homeomorph`: transport along a homeomorphism.
-/

open scoped Manifold ContDiff
open Set Topology

namespace Knot

/-! ### Flattening charts and the comparison map -/

/-- `φ` is a flattening chart of the set `S`: a chart of the smooth structure of `ℝ³` that
carries the part of `S` in its domain onto the part of the plane `y₀ = 0` in its range. -/
private def IsFlat (S : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) : Prop :=
  φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) ∧
    φ '' (φ.source ∩ S) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0}

/-- The set of the plane on which the map `f`, read in the charts `φ` and `ψ`, is defined. -/
private def cmpDom
    (φ ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Set ℂ :=
  {z | complexPlaneIncl z ∈ φ.target ∧ f (φ.symm (complexPlaneIncl z)) ∈ ψ.source}

/-- The normal that the normal field `N` of the target gives at the point `p` of the source
through the map `f`, computed with a flattening chart `φ` of the source and a flattening chart
`ψ` of the target: the normal of `φ`, multiplied by the sign of the normal of `ψ` with respect to
`N` and by the local sign of `f` read in the two charts. -/
private noncomputable def pullNormal (N f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (φ ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Complex.localSign (planarPart (ψ ∘ f ∘ φ.symm)) (complexPlaneProj (φ p)) *
    inner ℝ (N (f p)) (chartNormal ψ (f p))) • chartNormal φ p

variable {S S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin 3))}
  {φ φ' ψ ψ' χ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
  {f g N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {p q : EuclideanSpace ℝ (Fin 3)}

/-- A flattening chart carries the points of the surface into the plane `y₀ = 0`. -/
private theorem IsFlat.apply_zero (hφ : IsFlat S φ) (hq : q ∈ φ.source) (hqS : q ∈ S) :
    φ q 0 = 0 :=
  chart_mem_of_mem hφ.2 hq hqS

/-- The image of the surface under a flattening chart lies in the plane `y₀ = 0`. -/
private theorem IsFlat.image_subset (hφ : IsFlat S φ) :
    φ '' (φ.source ∩ S) ⊆ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
  hφ.2.le.trans inter_subset_right

/-- The inverse of a flattening chart carries the plane `y₀ = 0` into the surface. -/
private theorem IsFlat.symm_mem (hφ : IsFlat S φ) {z : ℂ} (hz : complexPlaneIncl z ∈ φ.target) :
    φ.symm (complexPlaneIncl z) ∈ φ.source ∩ S := by
  have h : complexPlaneIncl z ∈ φ '' (φ.source ∩ S) := by
    rw [hφ.2]
    exact ⟨hz, complexPlaneIncl_apply_zero z⟩
  obtain ⟨q, hq, hqz⟩ := h
  rw [← hqz, φ.left_inv hq.1]
  exact hq

/-- The image of a point of the surface under a flattening chart is the point of the plane
`y₀ = 0` with its last two coordinates. -/
private theorem IsFlat.incl_proj (hφ : IsFlat S φ) (hq : q ∈ φ.source) (hqS : q ∈ S) :
    complexPlaneIncl (complexPlaneProj (φ q)) = φ q :=
  complexPlaneIncl_complexPlaneProj (hφ.apply_zero hq hqS)

/-- A continuous map of a surface is continuous in the coordinates of a flattening chart. -/
private theorem continuousOn_comp_symm (hφ : IsFlat S₁ φ) (hf : ContinuousOn f S₁) :
    ContinuousOn (fun z => f (φ.symm (complexPlaneIncl z))) (complexPlaneIncl ⁻¹' φ.target) :=
  hf.comp (φ.continuousOn_symm.comp continuous_complexPlaneIncl.continuousOn fun _ hz => hz)
    fun _ hz => (hφ.symm_mem hz).2

/-- The domain of a continuous map read in flattening charts is open. -/
private theorem isOpen_cmpDom (hφ : IsFlat S₁ φ) (hf : ContinuousOn f S₁) :
    IsOpen (cmpDom φ ψ f) :=
  (continuousOn_comp_symm hφ hf).isOpen_inter_preimage
    (φ.open_target.preimage continuous_complexPlaneIncl) ψ.open_source

/-- A continuous map read in flattening charts is continuous. -/
private theorem continuousOn_cmp (hφ : IsFlat S₁ φ) (hf : ContinuousOn f S₁) :
    ContinuousOn (planarPart (ψ ∘ f ∘ φ.symm)) (cmpDom φ ψ f) :=
  continuous_complexPlaneProj.comp_continuousOn
    (ψ.continuousOn.comp ((continuousOn_comp_symm hφ hf).mono fun _ hz => hz.1) fun _ hz => hz.2)

/-- An injective map between surfaces, read in flattening charts, is injective. -/
private theorem injOn_cmp (hφ : IsFlat S₁ φ) (hψ : IsFlat S₂ ψ) (hi : InjOn f S₁)
    (hm : MapsTo f S₁ S₂) : InjOn (planarPart (ψ ∘ f ∘ φ.symm)) (cmpDom φ ψ f) := by
  intro z₁ hz₁ z₂ hz₂ h
  have hq₁ := hφ.symm_mem hz₁.1
  have hq₂ := hφ.symm_mem hz₂.1
  have h' : complexPlaneProj (ψ (f (φ.symm (complexPlaneIncl z₁)))) =
      complexPlaneProj (ψ (f (φ.symm (complexPlaneIncl z₂)))) := h
  have h1 : ψ (f (φ.symm (complexPlaneIncl z₁))) = ψ (f (φ.symm (complexPlaneIncl z₂))) := by
    rw [← hψ.incl_proj hz₁.2 (hm hq₁.2), ← hψ.incl_proj hz₂.2 (hm hq₂.2), h']
  have h2 : φ.symm (complexPlaneIncl z₁) = φ.symm (complexPlaneIncl z₂) :=
    hi hq₁.2 hq₂.2 (ψ.injOn hz₁.2 hz₂.2 h1)
  have h3 : complexPlaneIncl z₁ = complexPlaneIncl z₂ := φ.symm.injOn hz₁.1 hz₂.1 h2
  rw [← complexPlaneProj_complexPlaneIncl z₁, h3, complexPlaneProj_complexPlaneIncl]

/-- The coordinates of a point of the surface lie in the domain of the map read in charts. -/
private theorem mem_cmpDom (hφ : IsFlat S₁ φ) (hp : p ∈ φ.source) (hpS : p ∈ S₁)
    (hfp : f p ∈ ψ.source) : complexPlaneProj (φ p) ∈ cmpDom φ ψ f := by
  show complexPlaneIncl (complexPlaneProj (φ p)) ∈ φ.target ∧
    f (φ.symm (complexPlaneIncl (complexPlaneProj (φ p)))) ∈ ψ.source
  rw [hφ.incl_proj hp hpS, φ.left_inv hp]
  exact ⟨φ.map_source hp, hfp⟩

/-- The value of a map read in charts at the coordinates of a point of the surface. -/
private theorem cmp_apply (hφ : IsFlat S₁ φ) (hp : p ∈ φ.source) (hpS : p ∈ S₁) :
    planarPart (ψ ∘ f ∘ φ.symm) (complexPlaneProj (φ p)) = complexPlaneProj (ψ (f p)) := by
  show complexPlaneProj (ψ (f (φ.symm (complexPlaneIncl (complexPlaneProj (φ p)))))) =
    complexPlaneProj (ψ (f p))
  rw [hφ.incl_proj hp hpS, φ.left_inv hp]

/-- Near the coordinates of a point, the composite of two maps read in charts is the composite
of the two maps read in charts. -/
private theorem cmp_comp_eventuallyEq (hφ : IsFlat S₁ φ) (hψ : IsFlat S₂ ψ)
    (hf : ContinuousOn f S₁) (hm : MapsTo f S₁ S₂) (hp : p ∈ φ.source) (hpS : p ∈ S₁)
    (hfp : f p ∈ ψ.source) :
    planarPart (χ ∘ (g ∘ f) ∘ φ.symm) =ᶠ[𝓝 (complexPlaneProj (φ p))]
      planarPart (χ ∘ g ∘ ψ.symm) ∘ planarPart (ψ ∘ f ∘ φ.symm) := by
  filter_upwards [(isOpen_cmpDom (ψ := ψ) hφ hf).mem_nhds (mem_cmpDom hφ hp hpS hfp)] with z hz
  have hq := hφ.symm_mem hz.1
  show complexPlaneProj (χ (g (f (φ.symm (complexPlaneIncl z))))) =
    complexPlaneProj (χ (g (ψ.symm (complexPlaneIncl
      (complexPlaneProj (ψ (f (φ.symm (complexPlaneIncl z)))))))))
  rw [hψ.incl_proj hz.2 (hm hq.2), ψ.left_inv hz.2]

/-- The local sign of a composite of two maps between surfaces, read in flattening charts, is
the product of the local signs of the two maps. -/
private theorem localSign_cmp_comp (hφ : IsFlat S₁ φ) (hψ : IsFlat S₂ ψ)
    (hf : ContinuousOn f S₁) (hfi : InjOn f S₁) (hfm : MapsTo f S₁ S₂)
    (hg : ContinuousOn g S₂) (hgi : InjOn g S₂) (hgm : MapsTo g S₂ S₃) (hχ : IsFlat S₃ χ)
    (hp : p ∈ φ.source) (hpS : p ∈ S₁) (hfp : f p ∈ ψ.source) (hgfp : g (f p) ∈ χ.source) :
    Complex.localSign (planarPart (χ ∘ (g ∘ f) ∘ φ.symm)) (complexPlaneProj (φ p)) =
      Complex.localSign (planarPart (χ ∘ g ∘ ψ.symm)) (complexPlaneProj (ψ (f p))) *
        Complex.localSign (planarPart (ψ ∘ f ∘ φ.symm)) (complexPlaneProj (φ p)) := by
  rw [Complex.localSign_congr (cmp_comp_eventuallyEq (χ := χ) (g := g) hφ hψ hf hfm hp hpS hfp),
    Complex.localSign_comp (isOpen_cmpDom (ψ := ψ) hφ hf) (continuousOn_cmp hφ hf)
      (injOn_cmp hφ hψ hfi hfm) (isOpen_cmpDom (ψ := χ) hψ hg) (continuousOn_cmp hψ hg)
      (injOn_cmp hψ hχ hgi hgm) (mem_cmpDom hφ hp hpS hfp)
      (by rw [cmp_apply hφ hp hpS]; exact mem_cmpDom hψ hfp (hfm hpS) hgfp),
    cmp_apply hφ hp hpS]

/-! ### The transported normal -/

/-- The transported normal does not depend on the two flattening charts. -/
private theorem pullNormal_eq (hφ : IsFlat S₁ φ) (hφ' : IsFlat S₁ φ') (hψ : IsFlat S₂ ψ)
    (hψ' : IsFlat S₂ ψ') (hf : ContinuousOn f S₁) (hi : InjOn f S₁) (hm : MapsTo f S₁ S₂)
    (hpS : p ∈ S₁) (hp : p ∈ φ.source) (hp' : p ∈ φ'.source) (hfp : f p ∈ ψ.source)
    (hfp' : f p ∈ ψ'.source) : pullNormal N f φ' ψ' p = pullNormal N f φ ψ p := by
  -- the change of the chart of the source
  have hA : Complex.localSign (planarPart (ψ ∘ f ∘ φ'.symm)) (complexPlaneProj (φ' p)) =
      Complex.localSign (planarPart (ψ ∘ f ∘ φ.symm)) (complexPlaneProj (φ p)) *
        Complex.localSign (planarPart (φ ∘ φ'.symm)) (complexPlaneProj (φ' p)) :=
    localSign_cmp_comp (f := id) (g := f) hφ' hφ continuousOn_id (injOn_id _) (mapsTo_id S₁)
      hf hi hm hψ hp' hpS hp hfp
  -- the change of the chart of the target
  have hB : Complex.localSign (planarPart (ψ' ∘ f ∘ φ'.symm)) (complexPlaneProj (φ' p)) =
      Complex.localSign (planarPart (ψ' ∘ ψ.symm)) (complexPlaneProj (ψ (f p))) *
        Complex.localSign (planarPart (ψ ∘ f ∘ φ'.symm)) (complexPlaneProj (φ' p)) :=
    localSign_cmp_comp (f := f) (g := id) hφ' hψ hf hi hm continuousOn_id (injOn_id _)
      (mapsTo_id S₂) hψ' hp' hpS hfp hfp'
  have hC : chartNormal φ' p =
      Complex.localSign (planarPart (φ ∘ φ'.symm)) (complexPlaneProj (φ' p)) •
        chartNormal φ p :=
    chartNormal_eq_localSign_smul hφ'.1 hφ.1 hφ'.2 hφ.2 hpS hp' hp
  have hD : chartNormal ψ (f p) =
      Complex.localSign (planarPart (ψ' ∘ ψ.symm)) (complexPlaneProj (ψ (f p))) •
        chartNormal ψ' (f p) :=
    chartNormal_eq_localSign_smul hψ.1 hψ'.1 hψ.2 hψ'.2 (hm hpS) hfp hfp'
  have hτ := Complex.localSign_mul_self (planarPart (φ ∘ φ'.symm)) (complexPlaneProj (φ' p))
  have hθ := Complex.localSign_mul_self (planarPart (ψ' ∘ ψ.symm)) (complexPlaneProj (ψ (f p)))
  unfold pullNormal
  rw [hB, hA, hC, hD, inner_smul_right, smul_smul]
  congr 1
  set a := Complex.localSign (planarPart (φ ∘ φ'.symm)) (complexPlaneProj (φ' p))
  set b := Complex.localSign (planarPart (ψ' ∘ ψ.symm)) (complexPlaneProj (ψ (f p)))
  set c := Complex.localSign (planarPart (ψ ∘ f ∘ φ.symm)) (complexPlaneProj (φ p))
  set d : ℝ := inner ℝ (N (f p)) (chartNormal ψ' (f p))
  calc b * (c * a) * d * a = (a * a) * (b * c * d) := by ring
    _ = (b * b) * (a * a) * (b * c * d) := by rw [hθ, one_mul]
    _ = c * (b * d) := by rw [hτ]; ring_nf; rw [show b ^ 3 = (b * b) * b by ring, hθ]; ring

/-- At a point of a surface, a unit normal field is the normal of a flattening chart or its
opposite. -/
private theorem IsUnitNormal.eq_or_eq_neg_chartNormal (hN : IsUnitNormal S N) (hψ : IsFlat S ψ)
    (hqS : q ∈ S) (hq : q ∈ ψ.source) : N q = chartNormal ψ q ∨ N q = -chartNormal ψ q := by
  refine normal_eq_or_eq_neg (C := ∅) hqS (Or.inl ⟨ψ, hψ.1, hq, hψ.2⟩)
    (norm_chartNormal hψ.1 hq) (hN.norm_eq_one q hqS) ?_ ?_
  · intro γ w hγ h0 hw
    have h := inner_chartNormal_eq_zero hψ.1 hψ.image_subset hγ (h0 ▸ hq) hw
    rwa [h0] at h
  · intro γ w hγ h0 hw
    have h := hN.inner_eq_zero γ w hγ hw
    rwa [h0] at h

/-- The transported normal has length one. -/
private theorem norm_pullNormal (hφ : IsFlat S₁ φ) (hψ : IsFlat S₂ ψ) (hm : MapsTo f S₁ S₂)
    (hN : IsUnitNormal S₂ N) (hpS : p ∈ S₁) (hp : p ∈ φ.source) (hfp : f p ∈ ψ.source) :
    ‖pullNormal N f φ ψ p‖ = 1 := by
  have h1 : |Complex.localSign (planarPart (ψ ∘ f ∘ φ.symm)) (complexPlaneProj (φ p))| = 1 := by
    rcases Complex.localSign_eq_one_or (planarPart (ψ ∘ f ∘ φ.symm))
      (complexPlaneProj (φ p)) with h | h <;> rw [h] <;> norm_num
  have h2 : |(inner ℝ (N (f p)) (chartNormal ψ (f p)) : ℝ)| = 1 := by
    have h3 : (inner ℝ (chartNormal ψ (f p)) (chartNormal ψ (f p)) : ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_chartNormal hψ.1 hfp, one_pow]
    rcases hN.eq_or_eq_neg_chartNormal hψ (hm hpS) hfp with h | h
    · rw [h, h3, abs_one]
    · rw [h, inner_neg_left, h3, abs_neg, abs_one]
  unfold pullNormal
  rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, h1, h2,
    norm_chartNormal hφ.1 hp]
  norm_num

/-- The transported normal is orthogonal to the curves of the surface. -/
private theorem inner_pullNormal (hφ : IsFlat S₁ φ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ s, 0 ≤ s → γ s ∈ S₁) (h0 : γ 0 ∈ φ.source)
    (hw : HasDerivWithinAt γ w (Ici 0) 0) : inner ℝ (pullNormal N f φ ψ (γ 0)) w = 0 := by
  unfold pullNormal
  rw [real_inner_smul_left, inner_chartNormal_eq_zero hφ.1 hφ.image_subset hγ h0 hw, mul_zero]

/-- With fixed flattening charts, the transported normal is continuous along the surface. -/
private theorem continuousWithinAt_pullNormal (hφ : IsFlat S₁ φ) (hψ : IsFlat S₂ ψ)
    (hf : ContinuousOn f S₁) (hi : InjOn f S₁) (hm : MapsTo f S₁ S₂) (hN : IsUnitNormal S₂ N)
    (hpS : p ∈ S₁) (hp : p ∈ φ.source) (hfp : f p ∈ ψ.source) :
    ContinuousWithinAt (pullNormal N f φ ψ) S₁ p := by
  have h1 : ContinuousWithinAt (chartNormal φ) S₁ p :=
    ((continuousOn_chartNormal hφ.1).continuousAt (φ.open_source.mem_nhds hp)).continuousWithinAt
  have h2 : ContinuousWithinAt (fun x => N (f x)) S₁ p := (hN.continuousOn.comp hf hm) p hpS
  have h3 : ContinuousWithinAt (fun x => chartNormal ψ (f x)) S₁ p :=
    ContinuousAt.comp_continuousWithinAt (g := chartNormal ψ)
      ((continuousOn_chartNormal hψ.1).continuousAt (ψ.open_source.mem_nhds hfp)) (hf p hpS)
  have h4 : ContinuousWithinAt (fun x => (inner ℝ (N (f x)) (chartNormal ψ (f x)) : ℝ)) S₁ p :=
    h2.inner h3
  have h5 : (fun x => Complex.localSign (planarPart (ψ ∘ f ∘ φ.symm))
      (complexPlaneProj (φ x))) =ᶠ[𝓝 p]
      fun _ => Complex.localSign (planarPart (ψ ∘ f ∘ φ.symm)) (complexPlaneProj (φ p)) := by
    have hev := Complex.eventually_localSign_eq (isOpen_cmpDom (ψ := ψ) hφ hf)
      (continuousOn_cmp hφ hf) (injOn_cmp hφ hψ hi hm) (mem_cmpDom hφ hp hpS hfp)
    have hcont : ContinuousAt (fun x => complexPlaneProj (φ x)) p :=
      continuous_complexPlaneProj.continuousAt.comp (φ.continuousAt hp)
    exact hcont.eventually hev
  have h6 : ContinuousWithinAt
      (fun x => Complex.localSign (planarPart (ψ ∘ f ∘ φ.symm)) (complexPlaneProj (φ x))) S₁ p :=
    (continuousAt_const.congr h5.symm).continuousWithinAt
  exact (h6.mul h4).smul h1

/-! ### Transport of two-sidedness -/

/-- **Transport of two-sidedness along an injective continuous map.**  Let `S₁` and `S₂` be
smooth surfaces of `ℝ³` (a flattening chart at every point) and let `f` map `S₁` into `S₂`,
injectively and continuously.  If `S₂` has a continuous field of unit normals, so has `S₁`. -/
theorem exists_isUnitNormal_of_injOn (h₁ : ∀ p ∈ S₁, IsSurfaceAt S₁ p)
    (h₂ : ∀ p ∈ S₂, IsSurfaceAt S₂ p) (hf : ContinuousOn f S₁) (hi : InjOn f S₁)
    (hm : MapsTo f S₁ S₂) (hN : IsUnitNormal S₂ N) :
    ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsUnitNormal S₁ ν := by
  have hc₁ : ∀ p : EuclideanSpace ℝ (Fin 3),
      ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      p ∈ S₁ → IsFlat S₁ φ ∧ p ∈ φ.source := by
    intro p
    by_cases hp : p ∈ S₁
    · obtain ⟨φ, hφ, hpφ, hS⟩ := h₁ p hp
      exact ⟨φ, fun _ => ⟨⟨hφ, hS⟩, hpφ⟩⟩
    · exact ⟨OpenPartialHomeomorph.refl _, fun h => absurd h hp⟩
  have hc₂ : ∀ p : EuclideanSpace ℝ (Fin 3),
      ∃ ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      p ∈ S₁ → IsFlat S₂ ψ ∧ f p ∈ ψ.source := by
    intro p
    by_cases hp : p ∈ S₁
    · obtain ⟨ψ, hψ, hpψ, hS⟩ := h₂ (f p) (hm hp)
      exact ⟨ψ, fun _ => ⟨⟨hψ, hS⟩, hpψ⟩⟩
    · exact ⟨OpenPartialHomeomorph.refl _, fun h => absurd h hp⟩
  choose Φ hΦ using hc₁
  choose Ψ hΨ using hc₂
  refine ⟨fun p => pullNormal N f (Φ p) (Ψ p) p, fun p₀ hp₀ => ?_, fun p hp => ?_,
    fun γ w hγ hw => ?_⟩
  · obtain ⟨hφ, hpφ⟩ := hΦ p₀ hp₀
    obtain ⟨hψ, hpψ⟩ := hΨ p₀ hp₀
    refine (continuousWithinAt_pullNormal hφ hψ hf hi hm hN hp₀ hpφ hpψ).congr_of_eventuallyEq
      ?_ rfl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((Φ p₀).open_source.mem_nhds hpφ), (hf p₀ hp₀).preimage_mem_nhdsWithin
      ((Ψ p₀).open_source.mem_nhds hpψ)] with p hpS hpφ' hpψ'
    exact pullNormal_eq hφ (hΦ p hpS).1 hψ (hΨ p hpS).1 hf hi hm hpS hpφ' (hΦ p hpS).2 hpψ'
      (hΨ p hpS).2
  · exact norm_pullNormal (hΦ p hp).1 (hΨ p hp).1 hm hN hp (hΦ p hp).2 (hΨ p hp).2
  · exact inner_pullNormal (hΦ _ (hγ 0 le_rfl)).1 hγ (hΦ _ (hγ 0 le_rfl)).2 hw

/-- **Two-sidedness is carried by homeomorphisms.**  Let `S₁` and `S₂` be smooth surfaces of
`ℝ³` (a flattening chart at every point).  If `S₂` has a continuous field of unit normals and
`S₁` is homeomorphic to `S₂`, then `S₁` has a continuous field of unit normals. -/
theorem exists_isUnitNormal_of_homeomorph {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (h₁ : ∀ p ∈ S₁, IsSurfaceAt S₁ p) (h₂ : ∀ p ∈ S₂, IsSurfaceAt S₂ p) (e : S₁ ≃ₜ S₂)
    {N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hN : IsUnitNormal S₂ N) :
    ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsUnitNormal S₁ ν := by
  classical
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => if h : q ∈ S₁ then (e ⟨q, h⟩ : EuclideanSpace ℝ (Fin 3)) else q
  have hfe : ∀ q : S₁, f q = e q := fun q => dif_pos q.2
  refine exists_isUnitNormal_of_injOn h₁ h₂ (f := f) ?_ ?_ ?_ hN
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : S₁.domRestrict f = fun q => (e q : EuclideanSpace ℝ (Fin 3)) := funext hfe
    rw [h]
    exact continuous_subtype_val.comp e.continuous
  · intro q₁ hq₁ q₂ hq₂ h
    have h' : (e ⟨q₁, hq₁⟩ : EuclideanSpace ℝ (Fin 3)) = e ⟨q₂, hq₂⟩ := by
      rw [← hfe ⟨q₁, hq₁⟩, ← hfe ⟨q₂, hq₂⟩]
      exact h
    exact congrArg Subtype.val (e.injective (Subtype.ext h'))
  · intro q hq
    rw [hfe ⟨q, hq⟩]
    exact (e ⟨q, hq⟩).2

end Knot
