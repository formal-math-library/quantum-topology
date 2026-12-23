/-
Surfaces whose boundary circles run round them in one direction are matched.
-/
import Canon.Lemmas.FurtherTheory.LocalSign
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Rims
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeHandle
import Canon.Lemmas.Surface.TypeNormalForm
import Canon.Lemmas.TopManifold.Boundary

/-!
# Surfaces with rims

Let a compact surface with boundary lie in two oriented surfaces by locally injective maps. At an
inside point both maps have a local sign, and the product of the two signs does not depend on the
coordinates; it is constant, as the inside is connected. Beside a boundary circle with a band
outside, the inside has the sign of the band, so there the product compares the directions of the
two parametrisations of the circle.

## Main results

* `InstantonKnot.HasRims.hasLocalSign_comp`: the two maps have one local sign if the bands run
  along the same circles.
* `InstantonKnot.HasRims.exists_homeomorph`: two surfaces of one type, whose boundary circles run
  round them in one direction, are homeomorphic, circle to circle.
-/

open Set Filter Topology Manifold
open Surface (IsPlanarAt)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {g n : ℕ} {S S' T T' : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  [TopologicalSpace T] [TopologicalSpace T']
  {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'}

/-- The reflection in the second axis. -/
private def flip : E2 ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[-x 0, x 1]
      invFun := fun x => !₂[-x 0, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

private theorem flip_apply (x : E2) : flip x = !₂[-x 0, x 1] := rfl

private theorem flip_flip (x : E2) : flip (flip x) = x := by
  ext i; fin_cases i <;> simp [flip_apply]

private theorem det_flip : LinearMap.det (flip.toLinearEquiv : E2 →ₗ[ℝ] E2) = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, flip_apply]

/-- The reflection of the plane changes local signs. -/
private theorem hasLocalSign_comp_flip {f : E2 → S} {y : E2} {s : ℤ}
    (h : o.HasLocalSign f (flip y) s) : o.HasLocalSign (f ∘ flip) y (-s) := by
  have := Orientation.HasLocalSign.comp_linear_add (o := o) (f := f) flip 0 (y := y) (d := -1)
    (Or.inr ⟨rfl, by rw [det_flip]; norm_num⟩) (by rwa [add_zero])
  simpa [Function.comp_def] using this

/-- A change of the variable multiplies the local signs of two maps by one factor. -/
private theorem mul_eq_mul_of_comp {f : E2 → S} {f' : E2 → S'} {g : E2 → E2} {U : Set E2} {y : E2}
    (hU : U ∈ 𝓝 y) (hc : ContinuousOn g U) (hi : InjOn g U) {s s' t t' : ℤ}
    (h : o.HasLocalSign f (g y) s) (h' : o'.HasLocalSign f' (g y) s')
    (ht : o.HasLocalSign (f ∘ g) y t) (ht' : o'.HasLocalSign (f' ∘ g) y t') :
    t * t' = s * s' := by
  obtain ⟨V, hVU, hV, hy⟩ := mem_nhds_iff.1 hU
  rcases LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg (by simp) hV (hc.mono hVU)
    (hi.mono hVU) hy flip (by rw [det_flip]; norm_num) with hg | hg
  · rw [FurtherTheory.hasLocalSign_unique ht (h.comp_isOrientationPreservingAt hg),
      FurtherTheory.hasLocalSign_unique ht' (h'.comp_isOrientationPreservingAt hg)]
  · have e : ∀ {M : Type} (k : E2 → M), (k ∘ flip) ∘ (flip ∘ g) = k ∘ g := fun k =>
      funext fun x => congrArg k (flip_flip _)
    have h1 : o.HasLocalSign (f ∘ flip) ((flip ∘ g) y) (-s) := hasLocalSign_comp_flip (by
      rwa [Function.comp_apply, flip_flip])
    have h2 : o'.HasLocalSign (f' ∘ flip) ((flip ∘ g) y) (-s') := hasLocalSign_comp_flip (by
      rwa [Function.comp_apply, flip_flip])
    have h3 := h1.comp_isOrientationPreservingAt hg
    have h4 := h2.comp_isOrientationPreservingAt hg
    rw [e] at h3 h4
    rw [FurtherTheory.hasLocalSign_unique ht h3, FurtherTheory.hasLocalSign_unique ht' h4,
      neg_mul_neg]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- Near a point with a chart, a locally injective map is injective in the chart. -/
private theorem exists_isOpen_injOn {j : T → S} (hj : Continuous j) {y : T}
    (hi : ∃ U ∈ 𝓝 y, InjOn j U) (Φ : OpenPartialHomeomorph T E2) (hy : y ∈ Φ.source) :
    ∃ W, IsOpen W ∧ Φ y ∈ W ∧ ContinuousOn (j ∘ Φ.symm) W ∧ InjOn (j ∘ Φ.symm) W := by
  obtain ⟨U, hU, hi⟩ := hi
  obtain ⟨V, hVU, hV, hyV⟩ := mem_nhds_iff.1 hU
  refine ⟨Φ.target ∩ Φ.symm ⁻¹' V, Φ.isOpen_inter_preimage_symm hV,
    ⟨Φ.map_source hy, by rwa [mem_preimage, Φ.left_inv hy]⟩,
    hj.comp_continuousOn (Φ.continuousOn_symm.mono inter_subset_left), ?_⟩
  exact fun a ha b hb e => Φ.symm.injOn ha.1 hb.1 (hi (hVU ha.2) (hVU hb.2) e)

/-- The product of the signs of two maps of a surface does not depend on the coordinates. -/
private theorem mul_eq_of_chart {j : T → S} {j' : T → S'} {b : E2 → T} {x : E2} {U : Set E2}
    (hU : U ∈ 𝓝 x) (hc : ContinuousOn b U) (hi : InjOn b U) (Φ : OpenPartialHomeomorph T E2)
    (hΦ : b x ∈ Φ.source) {s s' t t' : ℤ} (h : o.HasLocalSign (j ∘ b) x s)
    (h' : o'.HasLocalSign (j' ∘ b) x s') (ht : o.HasLocalSign (j ∘ Φ.symm) (Φ (b x)) t)
    (ht' : o'.HasLocalSign (j' ∘ Φ.symm) (Φ (b x)) t') : s * s' = t * t' := by
  have hV : U ∩ b ⁻¹' Φ.source ∈ 𝓝 x := inter_mem hU
    ((hc.continuousAt hU).preimage_mem_nhds (Φ.open_source.mem_nhds hΦ))
  have e : ∀ {M : Type} (k : T → M), k ∘ b =ᶠ[𝓝 x] (k ∘ Φ.symm) ∘ (Φ ∘ b) := fun k => by
    filter_upwards [hV] with z hz
    simp only [Function.comp_apply, Φ.left_inv hz.2]
  exact mul_eq_mul_of_comp (g := Φ ∘ b) hV
    (Φ.continuousOn.comp (hc.mono inter_subset_left) fun z hz => hz.2)
    (fun a ha c hc e => hi ha.1 hc.1 (Φ.injOn ha.2 hc.2 e)) ht ht' (h.congr (e j)) (h'.congr (e j'))

/-- **Two locally injective maps of a surface into oriented surfaces have one relative sign.** -/
private theorem mul_eq_mul (hT : Surface.IsOfType T g n 0) {j : T → S} {j' : T → S'}
    (hj : Continuous j) (hj' : Continuous j') (hi : ∀ y, ∃ U ∈ 𝓝 y, InjOn j U)
    (hi' : ∀ y, ∃ U ∈ 𝓝 y, InjOn j' U) {b c : E2 → T} {x z : E2} {U V : Set E2}
    (hU : U ∈ 𝓝 x) (hbc : ContinuousOn b U) (hbi : InjOn b U) (hb : IsPlanarAt (b x))
    (hV : V ∈ 𝓝 z) (hcc : ContinuousOn c V) (hci : InjOn c V) (hc : IsPlanarAt (c z))
    {s s' t t' : ℤ} (h : o.HasLocalSign (j ∘ b) x s) (h' : o'.HasLocalSign (j' ∘ b) x s')
    (ht : o.HasLocalSign (j ∘ c) z t) (ht' : o'.HasLocalSign (j' ∘ c) z t') : s * s' = t * t' := by
  let P := {y : T // IsPlanarAt y}
  have : ConnectedSpace P := hT.setOf_isPlanarAt.connectedSpace
  let A : ℤ → Set P := fun r => {y | ∃ Φ : OpenPartialHomeomorph T E2, y.1 ∈ Φ.source ∧ ∃ u u',
    o.HasLocalSign (j ∘ Φ.symm) (Φ y) u ∧ o'.HasLocalSign (j' ∘ Φ.symm) (Φ y) u' ∧ u * u' = r}
  have hA : ∀ r, ∀ y ∈ A r, ∀ Ψ : OpenPartialHomeomorph T E2, y.1 ∈ Ψ.source → ∀ v v',
      o.HasLocalSign (j ∘ Ψ.symm) (Ψ y) v → o'.HasLocalSign (j' ∘ Ψ.symm) (Ψ y) v' →
        v * v' = r := by
    rintro r y ⟨Φ, hy, u, u', hu, hu', rfl⟩ Ψ hΨ v v' hv hv'
    have e : Φ.symm (Φ y) = y := Φ.left_inv hy
    refine (mul_eq_of_chart (Φ.open_target.mem_nhds (Φ.map_source hy)) Φ.continuousOn_symm
      Φ.symm.injOn Ψ (by rwa [e]) hu hu' (by rwa [e]) (by rwa [e])).symm
  have hsign : ∀ (y : T) (Φ : OpenPartialHomeomorph T E2), y ∈ Φ.source → ∃ u u',
      o.HasLocalSign (j ∘ Φ.symm) (Φ y) u ∧ o'.HasLocalSign (j' ∘ Φ.symm) (Φ y) u' := by
    intro y Φ hy
    obtain ⟨W, hW, hyW, hWc, hWi⟩ := exists_isOpen_injOn hj (hi y) Φ hy
    obtain ⟨W', hW', hyW', hWc', hWi'⟩ := exists_isOpen_injOn hj' (hi' y) Φ hy
    obtain ⟨u, hu⟩ := Orientation.exists_hasLocalSign le_rfl o hW hWc hWi hyW
    obtain ⟨u', hu'⟩ := Orientation.exists_hasLocalSign le_rfl o' hW' hWc' hWi' hyW'
    exact ⟨u, u', hu, hu'⟩
  have hopen : ∀ r, IsOpen (A r) := by
    intro r
    refine isOpen_iff_mem_nhds.2 ?_
    rintro y ⟨Φ, hy, u, u', hu, hu', rfl⟩
    obtain ⟨W, hW, hyW, hWc, hWi⟩ := exists_isOpen_injOn hj (hi y) Φ hy
    obtain ⟨W', hW', hyW', hWc', hWi'⟩ := exists_isOpen_injOn hj' (hi' y) Φ hy
    have h1 := ((Φ.continuousAt hy).comp continuous_subtype_val.continuousAt).eventually
      ((hu.eventually hW hWc hWi hyW).and (hu'.eventually hW' hWc' hWi' hyW'))
    filter_upwards [h1, continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Φ.open_source.mem_nhds hy)] with w hw hw'
    exact ⟨Φ, hw', u, u', hw.1, hw.2, rfl⟩
  have hclosed : ∀ r, IsClosed (A r) := by
    intro r
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    obtain ⟨Φ, hΦ⟩ := y.2
    obtain ⟨u, u', hu, hu'⟩ := hsign y Φ hΦ
    have hy' : y ∈ A (u * u') := ⟨Φ, hΦ, u, u', hu, hu', rfl⟩
    filter_upwards [(hopen _).mem_nhds hy'] with w hw hwr
    obtain ⟨Ψ, hΨ, v, v', hv, hv', e⟩ := hw
    have e' := hA r w hwr Ψ hΨ v v' hv hv'
    exact hy (by rwa [← e', e])
  obtain ⟨Φ, hΦ⟩ := hb
  obtain ⟨u, u', hu, hu'⟩ := hsign _ Φ hΦ
  obtain ⟨Ψ, hΨ⟩ := hc
  obtain ⟨v, v', hv, hv'⟩ := hsign _ Ψ hΨ
  have hall : A (u * u') = univ := IsClopen.eq_univ ⟨hclosed _, hopen _⟩
    ⟨⟨b x, Φ, hΦ⟩, Φ, hΦ, u, u', hu, hu', rfl⟩
  have hz : (⟨c z, Ψ, hΨ⟩ : P) ∈ A (u * u') := hall ▸ mem_univ _
  rw [mul_eq_of_chart hU hbc hbi Φ hΦ h h' hu hu', mul_eq_of_chart hV hcc hci Ψ hΨ ht ht' hv hv',
    hA _ _ hz Ψ hΨ v v' hv hv']

/-- **Coordinates of the inside of a surface at a point of a boundary circle.** -/
private theorem exists_inner (hT : Surface.IsOfType T g n 0) {e : C(Circle, T)}
    (he : Function.Injective e) (hb : ∀ z, e z ∈ TopManifold.boundary 2 T) :
    ∃ (b : E2 → T) (W : Set E2), W ∈ 𝓝 0 ∧ ContinuousOn b (W ∩ {x | x 1 ≤ 0}) ∧
      InjOn b (W ∩ {x | x 1 ≤ 0}) ∧ (∀ x ∈ W, x 1 = 0 → b x = e (Circle.exp (x 0))) ∧
      ∀ x ∈ W, x 1 < 0 → IsPlanarAt (b x) := by
  obtain ⟨Φ, hΦ, h0⟩ := hb 1
  have h0' : ∀ z, e z ∈ Φ.source → (Φ (e z)).1 0 = 0 := fun z hz =>
    (TopManifold.mem_boundary_iff_of_mem_source Φ hz).1 (hb z)
  let p : E2 → EuclideanHalfSpace 2 := fun x =>
    ⟨!₂[max 0 (-x 1), (Φ (e (Circle.exp (x 0)))).1 1], le_max_left _ _⟩
  have hp : ∀ x : E2, e (Circle.exp (x 0)) ∈ Φ.source → x 1 = 0 →
      p x = Φ (e (Circle.exp (x 0))) := by
    intro x hx h1
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · simpa [p, h1] using (h0' _ hx).symm
    · simp [p]
  let O : Set E2 := {x | |x 0| < Real.pi} ∩ (fun x => e (Circle.exp (x 0))) ⁻¹' Φ.source
  have hO : IsOpen O := (isOpen_lt (by fun_prop) continuous_const).inter
    (Φ.open_source.preimage (by fun_prop))
  have hpc : ContinuousOn p O := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact (by fun_prop : Continuous fun x : E2 => max 0 (-x 1)).continuousOn
    · have h1 : ContinuousOn (fun x : E2 => Φ (e (Circle.exp (x 0)))) O :=
        Φ.continuousOn.comp (by fun_prop) fun x hx => hx.2
      exact (by fun_prop : Continuous fun v : EuclideanHalfSpace 2 => v.1 1).comp_continuousOn h1
  have hO0 : (0 : E2) ∈ O := ⟨by simp [Real.pi_pos], by simpa using hΦ⟩
  have hW : O ∩ p ⁻¹' Φ.target ∈ 𝓝 (0 : E2) := by
    refine (hpc.isOpen_inter_preimage hO Φ.open_target).mem_nhds ⟨hO0, ?_⟩
    rw [mem_preimage, hp 0 hO0.2 rfl]
    exact Φ.map_source hO0.2
  refine ⟨fun x => Φ.symm (p x), O ∩ p ⁻¹' Φ.target, hW, ?_, ?_, fun x hx h1 => ?_,
    fun x hx h1 => ?_⟩
  · exact Φ.continuousOn_symm.comp (hpc.mono fun x hx => hx.1.1) fun x hx => hx.1.2
  · intro x hx y hy hxy
    have h1 : p x = p y := Φ.symm.injOn hx.1.2 hy.1.2 hxy
    have h2 : max 0 (-x 1) = max 0 (-y 1) := congrArg (fun v : EuclideanHalfSpace 2 => v.1 0) h1
    have h3 : (Φ (e (Circle.exp (x 0)))).1 1 = (Φ (e (Circle.exp (y 0)))).1 1 := by
      have := congrArg (fun v : EuclideanHalfSpace 2 => v.1 1) h1
      exact this
    have hx1 : x 1 ≤ 0 := hx.2
    have hy1 : y 1 ≤ 0 := hy.2
    rw [max_eq_right (by linarith), max_eq_right (by linarith)] at h2
    have h4 : Φ (e (Circle.exp (x 0))) = Φ (e (Circle.exp (y 0))) := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      · exact (h0' _ hx.1.1.2).trans (h0' _ hy.1.1.2).symm
      · exact h3
    have h5 := he (Φ.injOn hx.1.1.2 hy.1.1.2 h4)
    have h6 : -Real.pi < x 0 ∧ x 0 < Real.pi := abs_lt.1 hx.1.1.1
    have h7 : -Real.pi < y 0 ∧ y 0 < Real.pi := abs_lt.1 hy.1.1.1
    have h8 : x 0 = y 0 := Circle.exp_injOn_Ioc (a := -Real.pi) (b := Real.pi) (by linarith)
      ⟨h6.1, h6.2.le⟩ ⟨h7.1, h7.2.le⟩ h5
    ext i
    fin_cases i
    · exact h8
    · exact neg_inj.1 h2
  · show Φ.symm (p x) = _
    rw [hp x hx.1.2 h1, Φ.left_inv hx.1.2]
  · by_contra hn
    have h2 : Φ.symm (p x) ∈ TopManifold.boundary 2 T := by
      rwa [hT.topManifold_boundary_eq_setOf_not_isPlanarAt]
    have h3 := (TopManifold.mem_boundary_iff_of_mem_source Φ (Φ.map_target hx.2)).1 h2
    rw [Φ.right_inv hx.2] at h3
    have h4 : max 0 (-x 1) = 0 := h3
    have := le_max_right 0 (-x 1)
    linarith

/-- Beside a boundary circle with a band outside, the inside has the sign of the band. -/
private theorem hasLocalSign_inner {e : Fin n → C(Circle, T)} {j : T → S}
    {κ : Fin n → Circle × ℝ → S} (h : HasRims o j e κ) (i : Fin n) {b : E2 → T} {W : Set E2}
    (hW : W ∈ 𝓝 0) (hc : ContinuousOn b (W ∩ {x | x 1 ≤ 0}))
    (hi : InjOn b (W ∩ {x | x 1 ≤ 0})) (hb : ∀ x ∈ W, x 1 = 0 → b x = e i (Circle.exp (x 0))) :
    ∀ᶠ x in 𝓝 (0 : E2), x 1 < 0 → o.HasLocalSign (j ∘ b) x 1 := by
  have hb0 : b 0 = e i 1 := by rw [hb 0 (mem_of_mem_nhds hW) rfl]; simp
  obtain ⟨U, hU, hjU⟩ := h.exists_injOn (e i 1)
  have h1 : ∀ᶠ x in 𝓝 (0 : E2), x 1 ≤ 0 →
      b x ∈ U ∧ ∀ p : Circle × ℝ, 0 < p.2 → κ i p ≠ j (b x) := by
    have h2 : ContinuousWithinAt b (W ∩ {x | x 1 ≤ 0}) 0 :=
      hc 0 ⟨mem_of_mem_nhds hW, le_refl (0 : ℝ)⟩
    have h3 := h2.eventually (p := fun y => y ∈ U ∧ ∀ p : Circle × ℝ, 0 < p.2 → κ i p ≠ j y)
      (by rw [hb0]; exact (Filter.eventually_mem_set.2 hU).and (h.eventually_ne i 1))
    filter_upwards [eventually_nhdsWithin_iff.1 h3, hW] with x hx hxW hx1 using hx ⟨hxW, hx1⟩
  have h2 : ∀ᶠ x in 𝓝 (0 : E2), |x 0| < Real.pi :=
    (by fun_prop : Continuous fun x : E2 => |x 0|).continuousAt.eventually_lt
      continuousAt_const (by simp [Real.pi_pos])
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((h1.and h2).and (Filter.eventually_mem_set.2 hW))
  let F : E2 → S := fun x => if 0 ≤ x 1 then κ i (Circle.exp (x 0), x 1) else j (b x)
  have hF0 : ∀ x ∈ Metric.closedBall (0 : E2) r, x 1 ≤ 0 → F x = j (b x) := by
    intro x hx hx1
    rcases hx1.lt_or_eq with h3 | h3
    · exact if_neg (not_le.2 h3)
    · show ite _ _ _ = _
      rw [if_pos h3.ge, h3, h.apply_zero, hb x (hball hx).2 h3]
  have hF1 : ∀ x : E2, 0 ≤ x 1 → F x = κ i (Circle.exp (x 0), x 1) := fun x hx => if_pos hx
  have hlo : IsClosed {x : E2 | x 1 ≤ 0} := isClosed_le (by fun_prop) continuous_const
  have hup : IsClosed {x : E2 | 0 ≤ x 1} := isClosed_le continuous_const (by fun_prop)
  have hFc : ContinuousOn F (Metric.closedBall 0 r) := by
    have h3 : ContinuousOn F (Metric.closedBall 0 r ∩ {x | x 1 ≤ 0}) :=
      (h.continuous.comp_continuousOn (hc.mono fun x hx => ⟨(hball hx.1).2, hx.2⟩)).congr
        fun x hx => hF0 x hx.1 hx.2
    have h4 : ContinuousOn F (Metric.closedBall 0 r ∩ {x | 0 ≤ x 1}) :=
      ((h.continuousOn i).comp (by fun_prop : Continuous fun x : E2 =>
        (Circle.exp (x 0), x 1)).continuousOn fun x hx => hx.2).congr fun x hx => hF1 x hx.2
    have h5 := h3.union_of_isClosed h4 (Metric.isClosed_closedBall.inter hlo)
      (Metric.isClosed_closedBall.inter hup)
    rwa [← inter_union_distrib_left, show {x : E2 | x 1 ≤ 0} ∪ {x | 0 ≤ x 1} = univ from
      eq_univ_of_forall fun x => le_total (x 1) 0, inter_univ] at h5
  have hcross : ∀ x ∈ Metric.closedBall (0 : E2) r, ∀ y ∈ Metric.closedBall (0 : E2) r, x 1 < 0 →
      0 ≤ y 1 → F x ≠ F y := by
    intro x hx y hy hx1 hy1 hxy
    rw [hF0 x hx hx1.le, hF1 y hy1] at hxy
    rcases hy1.lt_or_eq with h3 | h3
    · exact ((hball hx).1.1 hx1.le).2 _ h3 hxy.symm
    · rw [← hF1 y hy1, hF0 y hy h3.ge] at hxy
      have := hi ⟨(hball hx).2, hx1.le⟩ ⟨(hball hy).2, h3.ge⟩
        (hjU ((hball hx).1.1 hx1.le).1 ((hball hy).1.1 h3.ge).1 hxy)
      rw [this] at hx1
      exact absurd hx1 (by rw [← h3]; exact lt_irrefl _)
  have hFi : InjOn F (Metric.closedBall 0 r) := by
    intro x hx y hy hxy
    rcases lt_or_ge (x 1) 0 with h3 | h3 <;> rcases lt_or_ge (y 1) 0 with h4 | h4
    · rw [hF0 x hx h3.le, hF0 y hy h4.le] at hxy
      exact hi ⟨(hball hx).2, h3.le⟩ ⟨(hball hy).2, h4.le⟩
        (hjU ((hball hx).1.1 h3.le).1 ((hball hy).1.1 h4.le).1 hxy)
    · exact absurd hxy (hcross x hx y hy h3 h4)
    · exact absurd hxy.symm (hcross y hy x hx h4 h3)
    · rw [hF1 x h3, hF1 y h4] at hxy
      have h5 := h.injOn i h3 h4 hxy
      have h6 := abs_lt.1 (hball hx).1.2
      have h7 := abs_lt.1 (hball hy).1.2
      ext i
      fin_cases i
      · exact Circle.exp_injOn_Ioc (a := -Real.pi) (b := Real.pi) (by linarith)
          ⟨h6.1, h6.2.le⟩ ⟨h7.1, h7.2.le⟩ (Prod.ext_iff.1 h5).1
      · exact (Prod.ext_iff.1 h5).2
  have hsub := Metric.ball_subset_closedBall (x := (0 : E2)) (ε := r)
  have hcont : Continuous fun x : E2 => x 1 := by fun_prop
  let q : E2 := EuclideanSpace.single 1 (r / 2)
  have hq1 : q 1 = r / 2 := by simp [q]
  have hq : q ∈ Metric.ball (0 : E2) r := by
    rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
    linarith
  have hsq : o.HasLocalSign F q 1 := by
    refine (h.hasLocalSign i q (by rw [hq1]; linarith)).congr ?_
    have : ∀ᶠ x in 𝓝 q, 0 < x 1 :=
      continuousAt_const.eventually_lt hcont.continuousAt (by rw [hq1]; linarith)
    filter_upwards [this] with x hx using (hF1 x hx.le).symm
  filter_upwards [Metric.ball_mem_nhds (0 : E2) hr] with x hx hx1
  refine (hsq.of_isPreconnected le_rfl Metric.isOpen_ball (hFc.mono hsub) (hFi.mono hsub)
    (convex_ball _ _).isPreconnected Subset.rfl hq hx).congr ?_
  have : ∀ᶠ y in 𝓝 x, y 1 < 0 := hcont.continuousAt.eventually_lt continuousAt_const hx1
  filter_upwards [this, Metric.isOpen_ball.mem_nhds hx] with y hy hy' using hF0 y (hsub hy') hy.le

/-- Beside a boundary circle the relative sign of two maps of a surface compares the two
parametrisations of the circle. -/
private theorem exists_relative (hT : Surface.IsOfType T g n 0) {e e' : Fin n → C(Circle, T)}
    {j : T → S} {j' : T → S'} {κ : Fin n → Circle × ℝ → S} {κ' : Fin n → Circle × ℝ → S'}
    (hb : TopManifold.boundary 2 T = ⋃ i, range (e i)) (h : HasRims o j e κ)
    (h' : HasRims o' j' e' κ') (i : Fin n) {δ : ℤˣ} (hδ : ∀ z, e' i z = e i (z ^ (δ : ℤ))) :
    ∃ (b : E2 → T) (x : E2) (U : Set E2), U ∈ 𝓝 x ∧ ContinuousOn b U ∧ InjOn b U ∧
      IsPlanarAt (b x) ∧ o.HasLocalSign (j ∘ b) x 1 ∧ o'.HasLocalSign (j' ∘ b) x δ := by
  have he : Function.Injective (e i) := fun z w hzw => by
    have h1 : κ i (z, 0) = κ i (w, 0) := by rw [h.apply_zero, h.apply_zero, hzw]
    exact (Prod.ext_iff.1 (h.injOn i (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) h1)).1
  obtain ⟨b, W, hW, hc, hi, h0, hp⟩ := exists_inner hT he fun z => by
    rw [hb]; exact mem_iUnion.2 ⟨i, mem_range_self z⟩
  have h2 : ∀ᶠ x in 𝓝 (0 : E2), x 1 < 0 → o'.HasLocalSign (j' ∘ b) x δ := by
    rcases Int.units_eq_one_or δ with rfl | rfl
    · exact hasLocalSign_inner h' i hW hc hi fun x hx hx1 => by simp [h0 x hx hx1, hδ]
    · have hf0 : flip 0 = 0 := map_zero _
      have hf1 : ∀ x : E2, flip x 1 = x 1 := fun x => rfl
      have h3 := hasLocalSign_inner h' i (b := b ∘ flip) (W := flip ⁻¹' W)
        (flip.continuous.continuousAt.preimage_mem_nhds (by rwa [hf0]))
        (hc.comp flip.continuous.continuousOn fun x hx => hx)
        (hi.comp flip.injective.injOn fun x hx => hx) fun x hx hx1 => by
          rw [Function.comp_apply, h0 _ hx hx1, hδ]
          simp [flip_apply, Circle.exp_neg]
      have h4 := flip.continuous.tendsto 0
      rw [hf0] at h4
      filter_upwards [h4.eventually h3] with x hx hx1
      have h5 := hasLocalSign_comp_flip (hx hx1)
      rwa [Function.comp_assoc, Function.comp_assoc, show ⇑flip ∘ ⇑flip = id from
        funext flip_flip] at h5
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.eventually_iff.1
    (((hasLocalSign_inner h i hW hc hi h0).and h2).and (eventually_mem_nhds_iff.2 hW))
  let q : E2 := EuclideanSpace.single 1 (-(r / 2))
  have hq1 : q 1 < 0 := by simp [q, hr]
  have hq : q ∈ Metric.ball (0 : E2) r := by
    rw [mem_ball_zero_iff, PiLp.norm_single, norm_neg, Real.norm_of_nonneg (by linarith)]
    linarith
  have hU : W ∩ {x | x 1 ≤ 0} ∈ 𝓝 q := by
    refine inter_mem (hball hq).2 ?_
    have : ∀ᶠ x in 𝓝 q, x 1 < 0 :=
      (by fun_prop : Continuous fun x : E2 => x 1).continuousAt.eventually_lt continuousAt_const hq1
    filter_upwards [this] with x hx using hx.le
  exact ⟨b, q, _, hU, hc, hi, hp q (mem_of_mem_nhds (hball hq).2) hq1, (hball hq).1.1 hq1,
    (hball hq).1.2 hq1⟩

/-- A compact surface with boundary lies in two oriented surfaces with one orientation. -/
theorem HasRims.hasLocalSign_comp {e : Fin n → C(Circle, T)} {j : T → S} {j' : T → S'}
    {κ : Fin n → Circle × ℝ → S} {κ' : Fin n → Circle × ℝ → S'}
    (hT : Surface.IsOfType T g n 0) (hn : 0 < n)
    (hb : TopManifold.boundary 2 T = ⋃ i, range (e i))
    (h : HasRims o j e κ) (h' : HasRims o' j' e κ') {b : EuclideanSpace ℝ (Fin 2) → T}
    {x : EuclideanSpace ℝ (Fin 2)} {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hx : x ∈ W) (hbc : ContinuousOn b W) (hbi : InjOn b W) (hp : IsPlanarAt (b x)) {s : ℤ}
    (hs : o.HasLocalSign (j ∘ b) x s) : o'.HasLocalSign (j' ∘ b) x s := by
  obtain ⟨c, z, U, hU, hcc, hci, hc, hz, hz'⟩ := exists_relative hT hb h h' ⟨0, hn⟩ (δ := 1)
    fun z => by simp
  obtain ⟨V, hV, hi⟩ := h'.exists_injOn (b x)
  obtain ⟨V', hVV, hVo, hxV⟩ := mem_nhds_iff.1 hV
  obtain ⟨s', hs'⟩ := Orientation.exists_hasLocalSign (f := j' ∘ b) le_rfl o'
    (hbc.isOpen_inter_preimage hW hVo)
    (h'.continuous.comp_continuousOn (hbc.mono inter_subset_left))
    (fun p hp q hq e => hbi hp.1 hq.1 (hi (hVV hp.2) (hVV hq.2) e)) ⟨hx, hxV⟩
  have h1 := mul_eq_mul hT h.continuous h'.continuous h.exists_injOn h'.exists_injOn
    (hW.mem_nhds hx) hbc hbi hp hU hcc hci hc hs hs' hz hz'
  have h2 : s' = s := by
    rcases hs.eq_one_or_neg_one with rfl | rfl <;> rcases hs'.eq_one_or_neg_one with rfl | rfl <;>
      simp_all
  rwa [h2] at hs'

/-- A homeomorphism carries rims to rims. -/
private theorem HasRims.comp_homeomorph {e : Fin n → C(Circle, T')} {j : T' → S}
    {κ : Fin n → Circle × ℝ → S} (h : HasRims o j e κ) (Ψ : T ≃ₜ T') :
    HasRims o (j ∘ Ψ) (fun i => (Ψ.symm : C(T', T)).comp (e i)) κ where
  continuous := h.continuous.comp Ψ.continuous
  exists_injOn y :=
    let ⟨U, hU, hi⟩ := h.exists_injOn (Ψ y)
    ⟨Ψ ⁻¹' U, Ψ.continuous.continuousAt.preimage_mem_nhds hU,
      fun _ ha _ hb e => Ψ.injective (hi ha hb e)⟩
  continuousOn := h.continuousOn
  injOn := h.injOn
  apply_zero i z := by simp [h.apply_zero]
  eventually_ne i z := by
    have h1 := Ψ.continuous.continuousAt (x := Ψ.symm (e i z))
    rw [ContinuousAt, Ψ.apply_symm_apply] at h1
    exact h1.eventually (h.eventually_ne i z)
  hasLocalSign := h.hasLocalSign

/-- A standard closed surface has finitely many disjoint discs and a mirror that reflects all of
them. -/
private theorem exists_mirrored_discs (g n : ℕ) :
    ∃ (E : Fin n → E2 → Surface.standard g) (m : Surface.standard g ≃ₜ Surface.standard g),
      (∀ i, IsOpenEmbedding (E i)) ∧
      (Pairwise fun i k => Disjoint (E i '' Metric.closedBall 0 1) (E k '' Metric.closedBall 0 1)) ∧
      ∀ i v, m (E i v) = E i (Surface.planeConj v) := by
  obtain ⟨D, _, _, _, _, _, _, _, _, _, hD, -⟩ := Surface.exists_handle_standard g
  obtain ⟨m, hm⟩ := hD.exists_mirror
  let a : Fin n → E2 := fun i => !₂[3 * (i : ℝ), 0]
  refine ⟨fun i v => D (v + a i), m, fun i => hD.isOpenEmbedding₁.comp
    (Homeomorph.addRight (a i)).isOpenEmbedding, fun i k hik => ?_, fun i v => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    have h1 : w + a k = v + a i := hD.isOpenEmbedding₁.injective hvw
    have h2 : w 0 + 3 * (k : ℝ) = v 0 + 3 * (i : ℝ) := congrArg (fun x : E2 => x 0) h1
    have h3 : |v 0| ≤ 1 := (PiLp.norm_apply_le v 0).trans (mem_closedBall_zero_iff.1 hv)
    have h4 : |w 0| ≤ 1 := (PiLp.norm_apply_le w 0).trans (mem_closedBall_zero_iff.1 hw)
    rw [abs_le] at h3 h4
    refine hik (Fin.ext ?_)
    have h5 : (k : ℝ) < (i : ℕ) + 1 := by linarith
    have h6 : ((i : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith
    have h7 : (k : ℕ) < i + 1 := by exact_mod_cast h5
    have h8 : (i : ℕ) < k + 1 := by exact_mod_cast h6
    omega
  · show m (D (v + a i)) = D (Surface.planeConj v + a i)
    rw [(hm _).1]
    congr 1
    ext l
    fin_cases l <;> simp [Surface.planeConj, a]

/-- Two compact surfaces of one type, whose boundary circles run round them in one direction, are
homeomorphic by a map that carries circle to circle, point by point. -/
theorem HasRims.exists_homeomorph {e : Fin n → C(Circle, T)} {e' : Fin n → C(Circle, T')}
    {j : T → S} {j' : T' → S'} {κ : Fin n → Circle × ℝ → S} {κ' : Fin n → Circle × ℝ → S'}
    (hT : Surface.IsOfType T g n 0) (hT' : Surface.IsOfType T' g n 0)
    (he : ∀ i, IsEmbedding (e i)) (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hb : TopManifold.boundary 2 T = ⋃ i, range (e i))
    (he' : ∀ i, IsEmbedding (e' i))
    (hd' : Pairwise fun i j => Disjoint (range (e' i)) (range (e' j)))
    (hb' : TopManifold.boundary 2 T' = ⋃ i, range (e' i))
    (h : HasRims o j e κ) (h' : HasRims o' j' e' κ') :
    ∃ τ : T ≃ₜ T', ∀ i z, τ (e i z) = e' i z := by
  obtain ⟨E, m, hE, hEd, hm⟩ := exists_mirrored_discs g n
  have hpl : ∀ i z, ¬ IsPlanarAt (e i z) := fun i z => by
    have h1 : e i z ∈ TopManifold.boundary 2 T := by
      rw [hb]; exact mem_iUnion.2 ⟨i, mem_range_self z⟩
    rwa [hT.topManifold_boundary_eq_setOf_not_isPlanarAt] at h1
  have hpl' : ∀ i z, ¬ IsPlanarAt (e' i z) := fun i z => by
    have h1 : e' i z ∈ TopManifold.boundary 2 T' := by
      rw [hb']; exact mem_iUnion.2 ⟨i, mem_range_self z⟩
    rwa [hT'.topManifold_boundary_eq_setOf_not_isPlanarAt] at h1
  obtain ⟨H, ε, hH⟩ := Surface.IsOfType.exists_homeomorph_compl_discs_of_circles (k := n) (m := 0)
    hT (fun i => (e i).continuous) (fun i => (he i).injective) hpl hd ⟨Homeomorph.refl _⟩ hE hEd
  obtain ⟨H', ε', hH'⟩ := Surface.IsOfType.exists_homeomorph_compl_discs_of_circles (k := n)
    (m := 0) hT' (fun i => (e' i).continuous) (fun i => (he' i).injective) hpl' hd'
    ⟨Homeomorph.refl _⟩ hE hEd
  simp only [Fin.castAdd_zero, Fin.cast_refl, id_eq] at hH hH'
  let C : Set (Surface.standard g) := (⋃ i, E i '' Metric.ball 0 1)ᶜ
  -- the mirror of the complement
  have hμ : ∀ r : ℤˣ, ∃ μ : C ≃ₜ C, ∀ (x : C) i (w : Circle), x = E i (Surface.circlePlane w) →
      μ x = E i (Surface.circlePlane (w ^ (r : ℤ))) := by
    intro r
    rcases Int.units_eq_one_or r with rfl | rfl
    · exact ⟨Homeomorph.refl _, fun x i w hx => by simpa using hx⟩
    · have hC : ∀ x, x ∈ C ↔ m x ∈ C := by
        have h1 : m '' (⋃ i, E i '' Metric.ball 0 1) = ⋃ i, E i '' Metric.ball 0 1 := by
          rw [image_iUnion]
          refine iUnion_congr fun i => ?_
          rw [image_image]
          simp only [hm]
          rw [← image_image (E i), Surface.planeConj_image_ball]
        intro x
        rw [mem_compl_iff, mem_compl_iff, not_iff_not, ← m.injective.mem_set_image, h1]
      refine ⟨m.subtype hC, fun x i w hx => ?_⟩
      show m x = _
      rw [hx, hm, Surface.planeConj_circlePlane]
      simp
  have hpow : ∀ (z : Circle) (a b : ℤˣ), (z ^ (a : ℤ)) ^ (b : ℤ) = z ^ ((a * b : ℤˣ) : ℤ) :=
    fun z a b => by rw [← zpow_mul, Units.val_mul]
  -- the relative sign
  let Ψ : T ≃ₜ T' := H.trans H'.symm
  have hΨ : ∀ i w, Ψ.symm (e' i w) = e i (w ^ ((ε i * ε' i : ℤˣ) : ℤ)) := by
    intro i w
    refine H.injective (Subtype.ext ?_)
    show ((H (H.symm (H' (e' i w))) : C) : Surface.standard g) = _
    rw [H.apply_symm_apply, hH', hH, hpow, mul_right_comm, Int.units_mul_self, one_mul]
  have hr : ∃ r : ℤˣ, ∀ i, ε i * ε' i = r := by
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨k⟩⟩
    · exact ⟨1, fun i => isEmptyElim i⟩
    · refine ⟨ε k * ε' k, fun i => ?_⟩
      have h2 := h'.comp_homeomorph Ψ
      obtain ⟨b, x, U, hU, hc, hi, hp, hs, hs'⟩ := exists_relative hT hb h h2 i (hΨ i)
      obtain ⟨b', x', U', hU', hc', hi', hp', ht, ht'⟩ := exists_relative hT hb h h2 k (hΨ k)
      have h3 := mul_eq_mul hT h.continuous h2.continuous h.exists_injOn h2.exists_injOn hU hc hi hp
        hU' hc' hi' hp' hs hs' ht ht'
      rw [one_mul, one_mul] at h3
      exact Units.ext h3
  obtain ⟨r, hr⟩ := hr
  obtain ⟨μ, hμ⟩ := hμ r
  refine ⟨H.trans (μ.trans H'.symm), fun i z => H'.injective (Subtype.ext ?_)⟩
  show ((H' (H'.symm (μ (H (e i z)))) : C) : Surface.standard g) = _
  rw [H'.apply_symm_apply, hμ _ i _ (hH i z), hH', hpow, ← hr i, ← mul_assoc, Int.units_mul_self,
    one_mul]

end FurtherProofs.InstantonKnot
