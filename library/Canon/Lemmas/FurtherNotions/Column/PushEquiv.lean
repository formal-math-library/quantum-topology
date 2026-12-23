/-
The relative skein module of a region with a dent without a cocore of the handle.
-/
import Canon.Lemmas.FurtherNotions.Column.Push
import Canon.Lemmas.FurtherNotions.Column.Dent
import Canon.Lemmas.Skein.Relative.CocorePush.Transport
import Canon.Lemmas.Skein.RelKauffman.Flagpole
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Pushing relative framed links off a cocore

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold, `FurtherNotions.Column.outer Φ` the
complement of the open disc times `[0, 1]`, and `FurtherNotions.Column.dented Φ` its union with the
handle, the closed disc times `[3/4, 1]`.  For a point `w` of the open unit disc the segment
`{w} × [3/4, 1]` is a cocore of the handle (`FurtherNotions.Column.cocore`).

A relative framed link of `dented Φ` which misses the cocore is a relative framed link of the
region `dented Φ \ cocore Φ w` (`Skein.Directed.IsRelLink.diff`), and likewise for isotopies of
bands, skein triples and unions with trivial framed knots.  Pushing radially away from the cocore
(`FurtherNotions.Column.pushMap`) carries all of these into `outer Φ`.  Hence:

* `FurtherNotions.Column.IsColumn.exists_linearEquiv_diff_cocore`: the inclusion of `outer Φ` in
  `dented Φ \ cocore Φ w` induces an isomorphism of relative skein modules, for framed points on
  the boundary circle of the disc below height `5/8`;
* `FurtherNotions.Column.IsColumn.exists_isRelLink_mk_eq_of_segment`: a relative framed link of
  `dented Φ` which misses the cocores over all the points of a segment of the open disc has, in the
  complements of the cocores over the two end points of the segment, the class of one and the same
  relative framed link of `outer Φ`.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein

noncomputable section

namespace Manifold

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear maps close to a bijective one differ from it by a map of positive determinant. -/
private theorem eventually_exists_linearEquiv [FiniteDimensional ℝ E] {L₀ : E →L[ℝ] E}
    (h : Function.Bijective L₀) :
    ∀ᶠ L : E →L[ℝ] E in 𝓝 L₀, ∃ C : E ≃ₗ[ℝ] E,
      0 < LinearMap.det (C : E →ₗ[ℝ] E) ∧ ∀ v, L v = C (L₀ v) := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (L₀ : E →ₗ[ℝ] E) h
  let G : E →L[ℝ] E := LinearMap.toContinuousLinearMap (e.symm : E →ₗ[ℝ] E)
  have hG : ∀ v, G (L₀ v) = v := fun v => e.symm_apply_apply v
  have hG' : ∀ v, L₀ (G v) = v := fun v => e.apply_symm_apply v
  have hc : Continuous fun L : E →L[ℝ] E => (L.comp G).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_id.clm_comp continuous_const)
  have h1 : (0 : ℝ) < (L₀.comp G).det := by
    have h2 : L₀.comp G = ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext hG'
    have h3 : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
    rw [h2, h3]
    exact one_pos
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h1] with L hL
  have hL' : 0 < LinearMap.det ((L.comp G : E →L[ℝ] E) : E →ₗ[ℝ] E) := hL
  obtain ⟨C, hC⟩ : ∃ C : E ≃ₗ[ℝ] E,
      (C : E →ₗ[ℝ] E) = ((L.comp G : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    ⟨LinearMap.equivOfDetNeZero _ hL'.ne', LinearMap.ext fun _ => rfl⟩
  refine ⟨C, by rw [hC]; exact hL', fun v => ?_⟩
  have h3 : C (L₀ v) = L (G (L₀ v)) := LinearMap.congr_fun hC (L₀ v)
  rw [h3, hG v]

/-- Carrying orientations is unchanged by a linear equivalence which carries them. -/
private theorem carriesOrientation_iff
    {o o₁ o₂ : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))} {D D' : E →L[ℝ] E}
    (B : E ≃ₗ[ℝ] E) (hB : _root_.Orientation.map (Fin (Module.finrank ℝ E)) B o₁ = o₂)
    (h : ∀ v, D v = B (D' v)) :
    CarriesOrientation (E := E) (E' := E) o o₂ D ↔
      CarriesOrientation (E := E) (E' := E) o o₁ D' := by
  have hs : _root_.Orientation.map (Fin (Module.finrank ℝ E)) B.symm o₂ = o₁ := by
    rw [← _root_.Orientation.map_symm, Equiv.symm_apply_eq]
    exact hB.symm
  have h' : ∀ v, D' v = B.symm (D v) := fun v =>
    (B.symm_apply_apply _).symm.trans (congrArg B.symm (h v).symm)
  constructor
  · intro k
    exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B
      (by rw [_root_.Orientation.map_refl]; rfl) hB k h
  · intro k
    exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B.symm
      (by rw [_root_.Orientation.map_refl]; rfl) hs k h'

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- For a jointly `C¹` family of maps, preserving orientation at a fixed point is locally constant
in the parameter where the differential is bijective. -/
private theorem Orientation.PreservesAt.eventually_iff [FiniteDimensional ℝ E]
    {o : Orientation I M} {f : ℝ → M → M} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t₀, x₀))
    (hbij : Function.Bijective (mfderiv I I (f t₀) x₀)) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o (f t) x₀ ↔ o.PreservesAt o (f t₀) x₀) := by
  let D : ℝ → E →L[ℝ] E := inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
    (fun t => mfderiv I I (f t) x₀) t₀
  have hD : ContinuousAt D t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H (f t₀ x₀)).source := mem_chart_source H (f t₀ x₀)
  have hD₀ : D t₀ = mfderiv I I (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I (f t₀) x₀) h1)
  have hb : Function.Bijective (D t₀) := by
    rw [hD₀]
    exact hbij
  have h3 := Filter.Tendsto.eventually hD (eventually_exists_linearEquiv hb)
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H (f t₀ x₀)).source :=
    hc.eventually ((chartAt H (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨C, hC, hCv⟩ := ht3
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v : E, D t v = B' (mfderiv I I (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : D t v = tangentCoordChange I (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E => L v) key
    rw [h9, hB' (mfderiv I I (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I (f t) x₀ u)) h8
  have hCo : _root_.Orientation.map (Fin (Module.finrank ℝ E)) C (o.toFun (f t₀ x₀)) =
      o.toFun (f t₀ x₀) :=
    (_root_.Orientation.map_eq_iff_det_pos _ C (Fintype.card_fin _)).2 hC
  have e1 := carriesOrientation_iff (E := E) (o := o.toFun x₀) (o₁ := o.toFun (f t x₀))
    (o₂ := o.toFun (f t₀ x₀)) (D := D t) (D' := mfderiv I I (f t) x₀) B' hB'o hDx
  have e2 := carriesOrientation_iff (E := E) (o := o.toFun x₀) (o₁ := o.toFun (f t₀ x₀))
    (o₂ := o.toFun (f t₀ x₀)) (D := D t) (D' := mfderiv I I (f t₀) x₀) C hCo
    fun v => (hCv v).trans (congrArg C (congrArg (fun L : E →L[ℝ] E => L v) hD₀))
  exact e1.symm.trans e2

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E] {o : Orientation I M}
    {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o (f t₀) x₀) (t : ℝ) : o.PreservesAt o (f t) x₀ := by
  have key : IsLocallyConstant fun s : ℝ => o.PreservesAt o (f s) x₀ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
      (Orientation.PreservesAt.eventually_iff (o := o) (hf s) (hbij s)).mono
        fun _ h => propext h
  exact Eq.mp (key.apply_eq_of_preconnectedSpace t₀ t) h₀

end Family

end Manifold

namespace FurtherNotions.Column

/-! ### Cocores and tubes -/

section Tube

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W} {w : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}

namespace IsColumn

/-- A tube around a cocore is closed. -/
theorem isClosed_tube [T2Space W] (hΦ : IsColumn I Φ) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    IsClosed (tube Φ w τ) :=
  (((isCompact_closedBall w _).prod (isClosed_le continuous_const
    continuous_subtype_val).isCompact).image hΦ.contMDiff.continuous).isClosed

/-- A compact set which misses the cocores over a compact set `K` of points misses the tubes
around all these cocores, for parameters close to `1`. -/
theorem exists_forall_disjoint_tube [T2Space W] (hΦ : IsColumn I Φ) {C : Set W} (hC : IsCompact C)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hCK : ∀ w ∈ K, Disjoint C (cocore Φ w)) :
    ∃ τ₀ ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ico τ₀ 1, ∀ w ∈ K, Disjoint C (tube Φ w τ) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    Prod.fst '' (Φ ⁻¹' C ∩ univ ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}) with hS
  have hSc : IsClosed S := by
    exact isClosedMap_fst_of_compactSpace _ ((hC.isClosed.preimage hΦ.contMDiff.continuous).inter
      (isClosed_univ.prod (isClosed_le continuous_const continuous_subtype_val)))
  have hKS : Disjoint K S := by
    refine disjoint_left.2 fun w hw hwS => ?_
    obtain ⟨p, ⟨hpC, hpt⟩, hp1⟩ := hwS
    exact disjoint_left.1 (hCK w hw) hpC ⟨p, ⟨hp1, hpt.2⟩, rfl⟩
  obtain ⟨δ, hδ, hdisj⟩ := hKS.exists_thickenings hK hSc
  refine ⟨max 0 (1 - δ / 4), ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩,
    fun τ hτ w hw => ?_⟩
  refine disjoint_left.2 ?_
  rintro x hxC ⟨p, ⟨hv, ht⟩, rfl⟩
  have hvS : p.1 ∈ S := ⟨p, ⟨hxC, mem_univ _, ht⟩, rfl⟩
  have h1 : 1 - δ / 4 ≤ τ := (le_max_right _ _).trans hτ.1
  have hdist : dist p.1 w < δ := by
    rw [Metric.mem_closedBall] at hv
    linarith
  exact disjoint_left.1 hdisj (Metric.mem_thickening_iff.2 ⟨w, hw, hdist⟩)
    (Metric.self_subset_thickening hδ S hvS)

/-! ### The pushes as pushes of regions -/

section Push

variable [T2Space W] [IsManifold I ∞ W] {k : ℕ} {ξ : Fin k → ℝ → W}

omit [IsManifold I ∞ W] in
/-- The push away from a cocore pushes a part `C` of a region `N` into a region `N'` as soon as
it maps the points of `N` in an open set around `C` into `N'`, for framed points at heights up
to `5/8`. -/
theorem isRegionPush_pushMap (hΦ : IsColumn I Φ) (hw : ‖w‖ < 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) ≤ 5 / 8)
    {N N' C U : Set W} (hU : IsOpen U) (hCU : C ⊆ U)
    (hmaps : ∀ x ∈ N ∩ U, pushMap Φ w τ x ∈ N') :
    IsRegionPush I N N' ξ C (pushMap Φ w τ) :=
  have hinj : Injective Φ := hΦ.injective
  ⟨hΦ.contMDiff_pushMap hw.le hτ,
    ⟨pullMap Φ w τ, hΦ.contMDiff_pullMap hw.le τ, pullMap_pushMap hinj w hτ,
      pushMap_pullMap hinj w hτ⟩,
    ⟨U, hU, hCU, hmaps⟩, fun i t ht => pushMap_of_le hinj w τ (hξ i t ht)⟩

omit [IsManifold I ∞ W] in
/-- The push away from a cocore pushes into `outer Φ` every part, outside the tube around the
cocore, of a region contained in the region with a dent. -/
theorem isRegionPush_pushMap_of_disjoint_tube (hΦ : IsColumn I Φ) (hw : ‖w‖ < 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) ≤ 5 / 8)
    {N C : Set W} (hN : N ⊆ dented Φ) (hC : Disjoint C (tube Φ w τ)) :
    IsRegionPush I N (outer Φ) ξ C (pushMap Φ w τ) :=
  isRegionPush_pushMap hΦ hw hτ hξ (hΦ.isClosed_tube w τ).isOpen_compl
    (fun _ hx hxt => disjoint_left.1 hC hx hxt)
    fun _ hx => pushMap_mem_outer_of_notMem_tube hΦ.injective hw hτ (hN hx.1) hx.2

/-- The pushes away from a cocore preserve every orientation of `W`. -/
theorem preserves_pushMap (hΦ : IsColumn I Φ) (o : Manifold.Orientation I W) (hw : ‖w‖ ≤ 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) : o.Preserves o (pushMap Φ w τ) := by
  have hinj : Injective Φ := hΦ.injective
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hΦ.finrank_eq]; norm_num)
  have : IsManifold I 1 W := IsManifold.of_le (n := ∞) (by simp)
  have hθ : ContDiff ℝ ∞ fun u : ℝ => τ * Real.smoothTransition u :=
    contDiff_const.mul Real.smoothTransition.contDiff
  have hθc : ∀ u : ℝ, τ * Real.smoothTransition u ∈ Icc (0 : ℝ) τ := fun u =>
    ⟨mul_nonneg hτ.1 (Real.smoothTransition.nonneg u),
      mul_le_of_le_one_right hτ.1 (Real.smoothTransition.le_one u)⟩
  have hτu : ∀ u : ℝ, τ * Real.smoothTransition u ∈ Ico (0 : ℝ) 1 := fun u =>
    ⟨(hθc u).1, (hθc u).2.trans_lt hτ.2⟩
  have hfam : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (Function.uncurry fun (u : ℝ) (x : W) =>
        pushMap Φ w (τ * Real.smoothTransition u) x) :=
    hΦ.contMDiff_pushMap_comp (γ := fun _ => w) (θ := fun u => τ * Real.smoothTransition u)
      contDiff_const (fun _ => hw) hθ hτ.2 hθc
  intro x
  have hbij : ∀ u : ℝ, Bijective (mfderiv I I
      (pushMap Φ w (τ * Real.smoothTransition u)) x) := by
    intro u
    have h1 : MDifferentiable I I
        (pushMap Φ w (τ * Real.smoothTransition u)) :=
      (hΦ.contMDiff_pushMap hw (hτu u)).mdifferentiable (by simp)
    have h2 : MDifferentiable I I
        (pullMap Φ w (τ * Real.smoothTransition u)) :=
      (hΦ.contMDiff_pullMap hw _).mdifferentiable (by simp)
    refine ⟨injective_mfderiv_of_leftInverse (h1 x) (h2 _) (pullMap_pushMap hinj w (hτu u)), ?_⟩
    have h3 := surjective_mfderiv_of_rightInverse
      (y := pushMap Φ w (τ * Real.smoothTransition u) x) (h1 _) (h2 _)
      (pushMap_pullMap hinj w (hτu u))
    rwa [pullMap_pushMap hinj w (hτu u)] at h3
  have h0 : o.PreservesAt o (pushMap Φ w (τ * Real.smoothTransition 0)) x := by
    have hid : pushMap Φ w (τ * Real.smoothTransition 0) = id := by
      funext y
      rw [Real.smoothTransition.zero, mul_zero, pushMap_zero hinj]
      rfl
    rw [hid]
    exact Manifold.Orientation.preservesAt_id o x
  have key := Manifold.Orientation.PreservesAt.of_family
    (f := fun (u : ℝ) (x : W) => pushMap Φ w (τ * Real.smoothTransition u) x)
    (t₀ := 0) (fun u => (hfam.of_le (by simp)).contMDiffAt) hbij h0 1
  have h1 : τ * Real.smoothTransition 1 = τ := by rw [Real.smoothTransition.one, mul_one]
  rwa [h1] at key

/-- **Moving pushes move a link by an isotopy of bands.**  Let the centre `γ u` of the push move
smoothly in the open unit disc and the parameter `θ u` in a compact part of `[0, 1)`.  If at
every time `u` in `[0, 1]` the bands `b`, `a` are those of a relative framed link of some region
`N`, and the push at time `u` carries the points of `N` in an open set around the link into
`N'`, then the pushes at the times `0` and `1` of the link are joined by an isotopy of bands of
`N'`. -/
theorem relBandIsotopic_pushMap_image (hΦ : IsColumn I Φ)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) ≤ 5 / 8) {N' : Set W}
    (hξN' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ regionBoundary I N')
    {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ γ) (hγ1 : ∀ u, ‖γ u‖ < 1)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {c : ℝ} (hc : c < 1) (hθc : ∀ u, θ u ∈ Icc (0 : ℝ) c)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, ∃ N : Set W,
      IsRelLinkParam I N ξ b a ∧ ∃ U : Set W, IsOpen U ∧
        bandSet b ∪ arcSet a ⊆ U ∧ ∀ x ∈ N ∩ U, pushMap Φ (γ u) (θ u) x ∈ N') :
    Directed.RelBandIsotopic I N' ξ (pushMap Φ (γ 0) (θ 0) '' (bandSet b ∪ arcSet a))
      (pushMap Φ (γ 1) (θ 1) '' (bandSet b ∪ arcSet a)) := by
  obtain ⟨N0, hp0, -⟩ := hp 0 (left_mem_Icc.2 zero_le_one)
  exact relBandIsotopic_image_of_family hp0.1.1 hp0.2.2.1
    (fun u => pushMap Φ (γ u) (θ u))
    (hΦ.contMDiff_pushMap_comp hγ (fun u => (hγ1 u).le) hθ hc hθc) fun u hu => by
      obtain ⟨N, hpN, U, hU, hLU, hmaps⟩ := hp u hu
      exact hpN.regionPush (isRegionPush_pushMap hΦ (hγ1 u)
        ⟨(hθc u).1, (hθc u).2.trans_lt hc⟩ hξ hU hLU hmaps) hξN'

/-- A relative framed link of a region which every push away from the cocore over `w` keeps in
itself is joined to its pushes by isotopies of bands of the region. -/
theorem relBandIsotopic_image_pushMap_of_mapsTo (hΦ : IsColumn I Φ) (hw : ‖w‖ < 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) ≤ 5 / 8)
    {N : Set W}
    (hξN : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ regionBoundary I N)
    (hN : ∀ τ' ∈ Ico (0 : ℝ) 1, ∀ x ∈ N, pushMap Φ w τ' x ∈ N) {L : Set W}
    (hL : Directed.IsRelLink I N ξ L) :
    Directed.RelBandIsotopic I N ξ L (pushMap Φ w τ '' L) := by
  have hinj : Injective Φ := hΦ.injective
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  have hθc : ∀ u : ℝ, τ * Real.smoothTransition u ∈ Icc (0 : ℝ) τ := fun u =>
    ⟨mul_nonneg hτ.1 (Real.smoothTransition.nonneg u),
      mul_le_of_le_one_right hτ.1 (Real.smoothTransition.le_one u)⟩
  have key := relBandIsotopic_pushMap_image hΦ hξ hξN (b := b) (a := a)
    (γ := fun _ => w) contDiff_const (fun _ => hw)
    (θ := fun u => τ * Real.smoothTransition u)
    (contDiff_const.mul Real.smoothTransition.contDiff) hτ.2 hθc
    fun u _ => ⟨N, hp, univ, isOpen_univ, subset_univ _, fun x hx =>
      hN _ ⟨(hθc u).1, (hθc u).2.trans_lt hτ.2⟩ x hx.1⟩
  have h0 : pushMap Φ w (τ * Real.smoothTransition 0) '' (bandSet b ∪ arcSet a) =
      bandSet b ∪ arcSet a := by
    rw [Real.smoothTransition.zero, mul_zero]
    refine (image_congr fun x _ => pushMap_zero hinj w x).trans (image_id' _)
  have h1 : τ * Real.smoothTransition 1 = τ := by rw [Real.smoothTransition.one, mul_one]
  rw [h0, h1] at key
  exact key

end Push

end IsColumn

end Tube

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] (o : Manifold.Orientation I W)
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W} {w : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
  {ξ : Fin k → ℝ → W}

namespace IsColumn

/-! ### Framed points -/

/-- Framed points of `outer Φ` on the boundary circle of the disc below height `5/8` are framed
points of the region with a dent without a cocore. -/
theorem isFramedPoints_diff_cocore (hΦ : IsColumn I Φ)
    (w : EuclideanSpace ℝ (Fin 2))
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ) :
    IsFramedPoints I (dented Φ \ cocore Φ w) ξ := by
  have h := hΦ.isFramedPoints_dented hξ hc
  exact ⟨h.1, h.2.1, h.2.2.1, fun i t ht => (mem_regionBoundary_diff_iff (hΦ.isClosed_cocore w)
    (disjoint_left.1 (disjoint_lowCircle_cocore hΦ.injective w) (hc i t ht))).2 (h.2.2.2 i t ht)⟩

omit [IsManifold I ∞ W] in
/-- A compact part of the complement of the cocore misses the tubes around the cocore for
parameters close to `1`. -/
theorem exists_disjoint_tube (hΦ : IsColumn I Φ) {C : Set W}
    (hC : IsCompact C) (hCM : C ⊆ dented Φ \ cocore Φ w) :
    ∃ τ ∈ Ico (0 : ℝ) 1, Disjoint C (tube Φ w τ) := by
  obtain ⟨τ₀, hτ₀, h⟩ := hΦ.exists_forall_disjoint_tube hC (isCompact_singleton (x := w))
    fun w' hw' => by
      rw [mem_singleton_iff.1 hw']
      exact disjoint_left.2 fun x hx hxc => (hCM hx).2 hxc
  exact ⟨τ₀, hτ₀, h τ₀ ⟨le_rfl, hτ₀.2⟩ w rfl⟩

end IsColumn

/-! ### The class of the pushed link -/

section Class

variable (Φ w ξ) (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- The class in the relative skein module of `outer Φ` of a subset `K` of `W` pushed away from the
cocore over `w`, by a push whose tube does not meet `K`; it is `0` when `K` meets all the tubes.
For a relative framed link of the complement of the cocore the class does not depend on the push,
see `FurtherNotions.Column.IsColumn.pushClass_eq`. -/
def pushClass (K : Set W) : Directed.RelSkeinModule o (outer Φ) ξ R A :=
  if h : ∃ τ ∈ Ico (0 : ℝ) 1, Disjoint K (tube Φ w τ) then
    Directed.RelSkeinModule.mk o (outer Φ) ξ R A (pushMap Φ w (Classical.choose h) '' K)
  else 0

variable {Φ w ξ}

namespace IsColumn

/-- The class of the pushed link is the class of its image under every push whose tube does not
meet the link. -/
theorem pushClass_eq (hΦ : IsColumn I Φ) (hw : ‖w‖ < 1)
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) ≤ 5 / 8)
    {K : Set W}
    (hK : Directed.IsRelLink I (dented Φ \ cocore Φ w) ξ K) {τ : ℝ}
    (hτ : τ ∈ Ico (0 : ℝ) 1) (hd : Disjoint K (tube Φ w τ)) :
    pushClass o Φ w ξ R A K =
      Directed.RelSkeinModule.mk o (outer Φ) ξ R A (pushMap Φ w τ '' K) := by
  have hex : ∃ τ ∈ Ico (0 : ℝ) 1, Disjoint K (tube Φ w τ) := ⟨τ, hτ, hd⟩
  obtain ⟨hτ', hd'⟩ := Classical.choose_spec hex
  set τ' := Classical.choose hex with hτ'def
  rw [pushClass, dif_pos hex]
  obtain ⟨n, m, b, a, hp, rfl⟩ := hK
  set θ : ℝ → ℝ := fun u => τ' + Real.smoothTransition u * (τ - τ') with hθdef
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hθmem : ∀ u, min τ τ' ≤ θ u ∧ θ u ≤ max τ τ' := by
    intro u
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases le_total τ τ' with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      constructor <;> simp only [hθdef] <;> nlinarith
    · rw [min_eq_right hle, max_eq_left hle]
      constructor <;> simp only [hθdef] <;> nlinarith
  have hmin : Disjoint (bandSet b ∪ arcSet a) (tube Φ w (min τ τ')) := by
    rcases le_total τ τ' with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  have hθc : ∀ u, θ u ∈ Icc (0 : ℝ) (max τ τ') := fun u =>
    ⟨(le_min hτ.1 hτ'.1).trans (hθmem u).1, (hθmem u).2⟩
  have key := relBandIsotopic_pushMap_image hΦ hξh hξ.2.2.2 (b := b) (a := a)
    (γ := fun _ => w) contDiff_const (fun _ => hw) hθ (max_lt hτ.2 hτ'.2) hθc
    fun u _ => ⟨dented Φ \ cocore Φ w, hp, (tube Φ w (θ u))ᶜ,
      (hΦ.isClosed_tube w _).isOpen_compl,
      fun x hx hxt => disjoint_left.1 hmin hx (tube_subset_tube Φ w (hθmem u).1 hxt),
      fun x hx => pushMap_mem_outer_of_notMem_tube hΦ.injective hw
        ⟨(hθc u).1, (hθc u).2.trans_lt (max_lt hτ.2 hτ'.2)⟩ hx.1.1 hx.2⟩
  have h0 : θ 0 = τ' := by simp [hθdef, Real.smoothTransition.zero]
  have h1 : θ 1 = τ := by simp [hθdef, Real.smoothTransition.one]
  rw [h0, h1] at key
  exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A key

end IsColumn

end Class

/-! ### The isomorphism -/

namespace IsColumn

section Equiv

variable (R : Type*) [CommRing R] (A : Rˣ)

variable {o R A} in
/-- The linear map of relative skein modules which pushes the relative framed links of the
complement of a cocore in the region with a dent into `outer Φ`: it sends the class
of a link to the class of its image under every push whose tube does not meet the link. -/
theorem exists_pushHom (hΦ : IsColumn I Φ) (hw : ‖w‖ < 1)
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) ≤ 5 / 8) :
    ∃ f : Directed.RelSkeinModule o (dented Φ \ cocore Φ w) ξ R A →ₗ[R]
        Directed.RelSkeinModule o (outer Φ) ξ R A,
      ∀ (K : Set W) (τ : ℝ),
        Directed.IsRelLink I (dented Φ \ cocore Φ w) ξ K →
        τ ∈ Ico (0 : ℝ) 1 →
        Disjoint K (tube Φ w τ) →
        f (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w) ξ R A K) =
          Directed.RelSkeinModule.mk o (outer Φ) ξ R A (pushMap Φ w τ '' K) := by
  have hpush : ∀ {C : Set W} {τ : ℝ}, τ ∈ Ico (0 : ℝ) 1 →
      Disjoint C (tube Φ w τ) →
      IsRegionPush I (dented Φ \ cocore Φ w) (outer Φ) ξ C
        (pushMap Φ w τ) :=
    fun hτ hC => isRegionPush_pushMap_of_disjoint_tube hΦ hw hτ hξh sdiff_subset hC
  have hcls : ∀ {K C : Set W} {τ : ℝ},
      Directed.IsRelLink I (dented Φ \ cocore Φ w) ξ K →
      K ⊆ C → τ ∈ Ico (0 : ℝ) 1 →
      Disjoint C (tube Φ w τ) →
      pushClass o Φ w ξ R A K =
        Directed.RelSkeinModule.mk o (outer Φ) ξ R A (pushMap Φ w τ '' K) :=
    fun hK hKC hτ hC => pushClass_eq o R A hΦ hw hξ hξh hK hτ (hC.mono_left hKC)
  refine ⟨Directed.RelSkeinModule.lift (pushClass o Φ w ξ R A) ?_ ?_ ?_, fun K τ hK hτ hd => ?_⟩
  · intro L L' h
    obtain ⟨C, hC, hCM, hLC, hL'C, hall⟩ := h.exists_regionPush
    obtain ⟨τ, hτ, hd⟩ := exists_disjoint_tube hΦ hC hCM
    rw [hcls h.isRelLink_fst hLC hτ hd, hcls h.isRelLink_snd hL'C hτ hd]
    exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A
      (hall _ _ (hpush hτ hd) hξ.2.2.2)
  · intro Lp L0 Li h
    obtain ⟨C, hC, hCM, hpC, h0C, hiC, hall⟩ := h.exists_regionPush
    obtain ⟨τ, hτ, hd⟩ := exists_disjoint_tube hΦ hC hCM
    rw [hcls h.isRelLink_pos hpC hτ hd, hcls h.1 h0C hτ hd, hcls h.2.1 hiC hτ hd]
    exact Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple o _ ξ R A
      (hall _ _ (hpush hτ hd) (preserves_pushMap hΦ o hw.le hτ) hξ.2.2.2)
  · intro L L' h
    obtain ⟨C, hC, hCM, hLC, hL'C, hall⟩ := h.exists_regionPush
    obtain ⟨τ, hτ, hd⟩ := exists_disjoint_tube hΦ hC hCM
    rw [hcls h.1 hLC hτ hd, hcls h.2.1 hL'C hτ hd]
    exact Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion o _ ξ R A
      (hall _ _ (hpush hτ hd) (preserves_pushMap hΦ o hw.le hτ) hξ.2.2.2)
  · rw [Directed.RelSkeinModule.lift_mk _ _ _ _ hK]
    exact pushClass_eq o R A hΦ hw hξ hξh hK hτ hd

/-- **Pushing off a cocore, with the push.**  The relative skein module of the complement of the
cocore over `w` in the region with a dent is isomorphic to the relative skein module of
`outer Φ`, by an isomorphism which sends the class of every relative framed link of
`outer Φ` to its class and the class of every relative framed link `K` of the complement of
the cocore to the class of `pushMap Φ w τ '' K`, for every push whose tube does not meet `K`. -/
theorem exists_linearEquiv_pushMap (hΦ : IsColumn I Φ) (hw : ‖w‖ < 1)
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ) :
    ∃ e : Directed.RelSkeinModule o (dented Φ \ cocore Φ w) ξ R A ≃ₗ[R]
        Directed.RelSkeinModule o (outer Φ) ξ R A,
      (∀ L, Directed.IsRelLink I (outer Φ) ξ L →
        e (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w) ξ R A L) =
          Directed.RelSkeinModule.mk o (outer Φ) ξ R A L) ∧
      ∀ (K : Set W) (τ : ℝ),
        Directed.IsRelLink I (dented Φ \ cocore Φ w) ξ K →
        τ ∈ Ico (0 : ℝ) 1 →
        Disjoint K (tube Φ w τ) →
        e (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w) ξ R A K) =
          Directed.RelSkeinModule.mk o (outer Φ) ξ R A (pushMap Φ w τ '' K) := by
  have hinj : Injective Φ := hΦ.injective
  have hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) ≤ 5 / 8 := fun i t ht =>
    (height_lt_of_mem_lowCircle hΦ.injective (hc i t ht)).le
  have hsub : outer Φ ⊆ dented Φ \ cocore Φ w := fun x hx =>
    ⟨Or.inl hx, fun hxc => disjoint_left.1 (disjoint_outer_cocore hw) hx hxc⟩
  have hξM : IsFramedPoints I (dented Φ \ cocore Φ w) ξ :=
    isFramedPoints_diff_cocore hΦ w hξ hc
  obtain ⟨f, hf⟩ := exists_pushHom (o := o) (R := R) (A := A) hΦ hw hξ hξh
  -- the pushed link of a link of the complement of the cocore
  have hfK : ∀ K, Directed.IsRelLink I (dented Φ \ cocore Φ w) ξ K →
      ∃ τ ∈ Ico (0 : ℝ) 1,
        Directed.IsRelLink I (outer Φ) ξ (pushMap Φ w τ '' K) ∧
        f (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w) ξ R A K) =
          Directed.RelSkeinModule.mk o (outer Φ) ξ R A (pushMap Φ w τ '' K) := by
    intro K hK
    obtain ⟨τ, hτ, hd⟩ := exists_disjoint_tube hΦ hK.isCompact_of_isRelLink hK.subset_of_isRelLink
    exact ⟨τ, hτ, hK.regionPush
      (isRegionPush_pushMap_of_disjoint_tube hΦ hw hτ hξh sdiff_subset hd) hξ.2.2.2,
      hf K τ hK hτ hd⟩
  have h1 : f ∘ₗ Directed.RelSkeinModule.inclusion o R A hsub hξM = LinearMap.id := by
    refine Directed.RelSkeinModule.hom_ext fun L hL => ?_
    obtain ⟨τ, hτ, -, hτf⟩ := hfK L (hL.of_subset hsub hξM)
    rw [LinearMap.comp_apply, Directed.RelSkeinModule.inclusion_mk o R A hsub hξM hL, hτf,
      LinearMap.id_apply]
    exact (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A
      (relBandIsotopic_image_pushMap_of_mapsTo hΦ hw hτ hξh hξ.2.2.2
        (fun τ' hτ' x hx => pushMap_mem_outer hinj hw hτ' hx) hL)).symm
  have h2 : Directed.RelSkeinModule.inclusion o R A hsub hξM ∘ₗ f = LinearMap.id := by
    refine Directed.RelSkeinModule.hom_ext fun K hK => ?_
    obtain ⟨τ, hτ, hτL, hτf⟩ := hfK K hK
    rw [LinearMap.comp_apply, hτf, Directed.RelSkeinModule.inclusion_mk o R A hsub hξM hτL,
      LinearMap.id_apply]
    exact (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A
      (relBandIsotopic_image_pushMap_of_mapsTo hΦ hw hτ hξh hξM.2.2.2
        (fun τ' hτ' x hx => pushMap_mem_diff_cocore hinj hw hτ' hx) hK)).symm
  refine ⟨LinearEquiv.ofLinearMap f (Directed.RelSkeinModule.inclusion o R A hsub hξM) h1 h2,
    fun L hL => ?_, hf⟩
  have h3 := LinearMap.congr_fun h1 (Directed.RelSkeinModule.mk o (outer Φ) ξ R A L)
  rwa [LinearMap.comp_apply, Directed.RelSkeinModule.inclusion_mk o R A hsub hξM hL,
    LinearMap.id_apply] at h3

end Equiv

/-- **Pushing off a cocore.**  Let `Φ` be a column in a three-manifold, let `outer Φ` be the
complement of the open disc times `[0, 1]` and `dented Φ` its union with the handle, the closed disc
times `[3/4, 1]`.  For a point `w` of the open disc and framed points on the boundary circle of the
disc below height `5/8`, the relative skein module of the complement in `dented Φ` of the cocore
`{w} × [3/4, 1]` is isomorphic to the relative skein module of `outer Φ`, by an isomorphism which
sends the class of every relative framed link of `outer Φ` to its class: every relative framed
link, isotopy and skein relation of `dented Φ` that misses the cocore can be pushed radially into
`outer Φ`. -/
theorem exists_linearEquiv_diff_cocore (hΦ : IsColumn I Φ)
    (o : Manifold.Orientation I W)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : Directed.RelSkeinModule o (dented Φ \ cocore Φ w) ξ R A ≃ₗ[R]
        Directed.RelSkeinModule o (outer Φ) ξ R A,
      ∀ L, Directed.IsRelLink I (outer Φ) ξ L →
        e (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w) ξ R A L) =
          Directed.RelSkeinModule.mk o (outer Φ) ξ R A L := by
  obtain ⟨e, he, -⟩ := exists_linearEquiv_pushMap o R A hΦ (mem_ball_zero_iff.1 hw) hξ hc
  exact ⟨e, he⟩

/-- **Cocores over a segment.**  Let `K` be a relative framed link of the region with a dent
`dented Φ` which misses the cocores over all the points of the segment from `w₀` to `w₁` in the open
disc.  Then there is a relative framed link `L` of `outer Φ` which has the class of `K` both in the
complement of the cocore over `w₀` and in the complement of the cocore over `w₁`.
So the isomorphisms of `FurtherNotions.Column.IsColumn.exists_linearEquiv_diff_cocore` for `w₀` and for
`w₁` take the same value, the class of `L`, on the class of `K`. -/
theorem exists_isRelLink_mk_eq_of_segment (hΦ : IsColumn I Φ)
    (o : Manifold.Orientation I W)
    {w₀ w₁ : EuclideanSpace ℝ (Fin 2)} (hw₀ : w₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw₁ : w₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    (R : Type*) [CommRing R] (A : Rˣ) {K : Set W}
    (hK : Directed.IsRelLink I (dented Φ) ξ K)
    (hmiss : ∀ w ∈ segment ℝ w₀ w₁, Disjoint K (cocore Φ w)) :
    ∃ L, Directed.IsRelLink I (outer Φ) ξ L ∧
      Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w₀) ξ R A K =
        Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w₀) ξ R A L ∧
      Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w₁) ξ R A K =
        Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w₁) ξ R A L := by
  have hinj : Injective Φ := hΦ.injective
  have hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) ≤ 5 / 8 := fun i t ht =>
    (height_lt_of_mem_lowCircle hΦ.injective (hc i t ht)).le
  have hseg : ∀ w ∈ segment ℝ w₀ w₁, ‖w‖ < 1 := fun w hw =>
    mem_ball_zero_iff.1 ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).segment_subset hw₀ hw₁ hw)
  have hsegc : IsCompact (segment ℝ w₀ w₁) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨τ₀, hτ₀, hτall⟩ := hΦ.exists_forall_disjoint_tube hK.isCompact_of_isRelLink hsegc hmiss
  have hτ : τ₀ ∈ Ico τ₀ 1 := ⟨le_rfl, hτ₀.2⟩
  -- the two ends of the segment
  have hends : ∀ w ∈ segment ℝ w₀ w₁,
      Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w) ξ R A K =
        Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w) ξ R A
          (pushMap Φ w τ₀ '' K) := by
    intro w hw
    exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A
      (relBandIsotopic_image_pushMap_of_mapsTo hΦ (hseg w hw) hτ₀ hξh
        (isFramedPoints_diff_cocore hΦ w hξ hc).2.2.2
        (fun τ' hτ' x hx => pushMap_mem_diff_cocore hinj (hseg w hw) hτ' hx)
        (hK.diff (hΦ.isClosed_cocore w) (hmiss w hw)))
  -- the moving push
  obtain ⟨n, m, b, a, hp, rfl⟩ := hK
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => w₀ + Real.smoothTransition u • (w₁ - w₀)
    with hγdef
  have hγ : ContDiff ℝ ∞ γ :=
    contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  have hγseg : ∀ u, γ u ∈ segment ℝ w₀ w₁ := fun u => by
    rw [segment_eq_image']
    exact ⟨Real.smoothTransition u,
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩, rfl⟩
  have key := relBandIsotopic_pushMap_image hΦ hξh hξ.2.2.2 (b := b) (a := a) hγ
    (fun u => hseg _ (hγseg u)) (θ := fun _ => τ₀) contDiff_const hτ₀.2
    (fun _ => ⟨hτ₀.1, le_rfl⟩)
    fun u _ => ⟨dented Φ, hp, (tube Φ (γ u) τ₀)ᶜ, (hΦ.isClosed_tube _ _).isOpen_compl,
      fun x hx hxt => disjoint_left.1 (hτall τ₀ hτ _ (hγseg u)) hx hxt,
      fun x hx => pushMap_mem_outer_of_notMem_tube hinj (hseg _ (hγseg u)) hτ₀ hx.1 hx.2⟩
  have h0 : γ 0 = w₀ := by simp [hγdef, Real.smoothTransition.zero]
  have h1 : γ 1 = w₁ := by simp [hγdef, Real.smoothTransition.one]
  rw [h0, h1] at key
  have hsub : outer Φ ⊆ dented Φ \ cocore Φ w₁ := fun x hx =>
    ⟨Or.inl hx, fun hxc =>
      disjoint_left.1 (disjoint_outer_cocore (mem_ball_zero_iff.1 hw₁)) hx hxc⟩
  refine ⟨_, key.isRelLink_fst, hends w₀ (left_mem_segment ℝ w₀ w₁), ?_⟩
  rw [hends w₁ (right_mem_segment ℝ w₀ w₁)]
  exact (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o _ ξ R A
    (key.of_subset hsub (isFramedPoints_diff_cocore hΦ w₁ hξ hc))).symm

end IsColumn

end FurtherNotions.Column
