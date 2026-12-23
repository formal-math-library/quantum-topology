/-
Families of tubes about contractible circles.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Position.SideGerm
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Config
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleTubes
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Families of tubes about contractible circles

The parity of a tube about a circle of a closed four-manifold does not change in a family of tubes
given near the circle only, if the differentials stay bijective.

## Main results

* `HandleCalculus.Wall.IsCircleTube.isGoodNull_iff_of_homotopic`: tubes with homotopic frames.
* `HandleCalculus.Gompf.tubeParity_eq_of_family`: families of tubes.
* `HandleCalculus.Gompf.tubeParity_comp_linear`: linear changes of the normal directions.
* `HandleCalculus.Gompf.tubeParity_eq_of_handleFamily`: families of handles.
* `HandleCalculus.Gompf.tubeParity_swap`: the two circles exchanged.
-/

open Set Function Filter Topology Module
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The inverse of a linear equivalence carries orientations back. -/
private theorem map_symm_eq_of_map_eq {V W ι : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) {a : _root_.Orientation ℝ V ι}
    {b : _root_.Orientation ℝ W ι} (h : _root_.Orientation.map ι e a = b) :
    _root_.Orientation.map ι e.symm b = a := by
  rw [← _root_.Orientation.map_symm, Equiv.symm_apply_eq]
  exact h.symm

/-- Linear maps near a bijective one differ from it by a map of positive determinant. -/
private theorem eventually_exists_det_pos [FiniteDimensional ℝ E] {L : ℝ → E →L[ℝ] E'} {t₀ : ℝ}
    (hL : ContinuousAt L t₀) (h0 : Function.Bijective (L t₀)) :
    ∀ᶠ t in 𝓝 t₀, ∃ A : E ≃ₗ[ℝ] E, 0 < LinearMap.det (A : E →ₗ[ℝ] E) ∧
      ∀ v, L t₀ (A v) = L t v := by
  let e : E ≃ₗ[ℝ] E' := LinearEquiv.ofBijective (L t₀ : E →ₗ[ℝ] E') h0
  have : FiniteDimensional ℝ E' := Module.Finite.equiv e
  let c : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (e.symm : E' →ₗ[ℝ] E)
  have h : Continuous fun B : E →L[ℝ] E' => (c.comp B).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp continuous_id)
  have ho : IsOpen {B : E →L[ℝ] E' | 0 < (c.comp B).det} := isOpen_lt continuous_const h
  have h3 : c.comp (L t₀) = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v => e.symm_apply_apply v
  have hpos : 0 < (c.comp (L t₀)).det := by
    rw [h3]
    show 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)
    rw [LinearMap.det_id]
    exact one_pos
  filter_upwards [hL.preimage_mem_nhds (ho.mem_nhds hpos)] with t ht
  have ht' : 0 < (c.comp (L t)).det := ht
  let B : E ≃L[ℝ] E := (c.comp (L t)).toContinuousLinearEquivOfDetNeZero ht'.ne'
  have h5 : (B.toLinearEquiv : E →ₗ[ℝ] E) = (c.comp (L t) : E →L[ℝ] E) :=
    LinearMap.ext fun _ => rfl
  refine ⟨B.toLinearEquiv, ?_, fun v => e.apply_symm_apply (L t v)⟩
  rw [h5]
  exact ht'

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- For a jointly `C¹` family of maps, preserving orientation at a fixed point is locally constant
in the parameter where the differential is bijective. -/
private theorem eventually_preservesAt_iff [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (hb : Function.Bijective (mfderiv I I' (f t₀) x₀)) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o' (f t₀) x₀ ↔ o.PreservesAt o' (f t) x₀) := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have h3 := eventually_exists_det_pos (E := E) (E' := E') hD (by rw [hD₀]; exact hb)
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨A, hA, hAv⟩ := ht3
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v : E, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t v = B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  constructor
  · intro h
    have h' : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀))
        (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
          (fun t => mfderiv I I' (f t) x₀) t₀ t₀) := by
      rw [hD₀]
      exact h
    exact CarriesOrientation.of_conj (E := E) (E' := E') A B'
      (by exact (_root_.Orientation.map_eq_iff_det_pos _ A (by simp)).2 hA) hB'o h'
      (fun v => (hAv v).trans (hDx v))
  · intro h
    have h' : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t x₀))
        (mfderiv I I' (f t) x₀) := h
    have hinv : ∀ v : E, mfderiv I I' (f t) x₀ (A.symm v) =
        B'.symm (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
          (fun t => mfderiv I I' (f t) x₀) t₀ t₀ v) := by
      intro v
      have h10 := hAv (A.symm v)
      rw [A.apply_symm_apply, hDx] at h10
      rw [h10]
      exact (B'.symm_apply_apply _).symm
    have h6 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀))
        (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
          (fun t => mfderiv I I' (f t) x₀) t₀ t₀) :=
      CarriesOrientation.of_conj (E := E) (E' := E') A.symm B'.symm
        (by
          exact map_symm_eq_of_map_eq A
            ((_root_.Orientation.map_eq_iff_det_pos _ A (by simp)).2 hA))
        (by
          have h11 := map_symm_eq_of_map_eq B' hB'o
          exact h11) h' hinv
    rw [hD₀] at h6
    exact h6

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have ev : ∀ t, ∀ᶠ s in 𝓝 t, (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f s) x₀) :=
    fun t => eventually_preservesAt_iff (hf t) (hbij t)
  have hS : IsClopen {t | o.PreservesAt o' (f t) x₀} :=
    ⟨isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun t ht =>
      (ev t).mono fun s hs h => ht (hs.2 h)),
      isOpen_iff_eventually.2 fun t ht => (ev t).mono fun s hs => hs.1 ht⟩
  exact (hS.eq_univ ⟨t₀, h₀⟩).ge (Set.mem_univ t)

end Manifold

namespace HandleCalculus

/-- **Circle tubes with homotopic frames** are good at the same time. -/
theorem Wall.IsCircleTube.isGoodNull_iff_of_homotopic {Z : ClosedFour}
    {T T' : CircleModel → Z.carrier} (hT : IsCircleTube Z T) (hT' : IsCircleTube Z T')
    (h : (hT.frameLoop (B := univ) fun _ => mem_univ _).Homotopic
      (hT'.frameLoop fun _ => mem_univ _)) : hT'.IsGoodNull ↔ hT.IsGoodNull := by
  have h3 : ∀ {X : Type} [TopologicalSpace X] {γ δ : C(Circle, X)}, γ.Homotopic δ →
      (δ.Nullhomotopic ↔ γ.Nullhomotopic) := fun h =>
    ⟨fun ⟨x, hx⟩ => ⟨x, h.trans hx⟩, fun ⟨x, hx⟩ => ⟨x, h.symm.trans hx⟩⟩
  let π : C(↥(framesOn Z.orientation univ), Z.carrier) := ⟨fun e => (e.1.1 0).proj,
    (FiberBundle.continuous_proj _ _).comp ((continuous_apply 0).comp
      (continuous_subtype_val.comp continuous_subtype_val))⟩
  exact and_congr (h3 ((ContinuousMap.Homotopic.refl π).comp h))
    (not_congr (h3 ((ContinuousMap.Homotopic.refl _).comp h)))

namespace Gompf

section Family

variable {E E' H H' P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace P]
  [ChartedSpace H P] [IsManifold I 1 P] [TopologicalSpace Q] [ChartedSpace H' Q]
  [IsManifold J 1 Q] {K : ℝ × P → Q}

/-- The differentials of a family of maps depend continuously on the parameter and the vector. -/
theorem continuous_tangentMap_family {X : Type*} [TopologicalSpace X] {σ : X → ℝ}
    {v : X → TangentBundle I P} (hσ : Continuous σ) (hv : Continuous v)
    (hK : ∀ x, ContMDiffAt (𝓘(ℝ, ℝ).prod I) J 1 K (σ x, (v x).proj)) :
    Continuous fun x => tangentMap I J (fun q => K (σ x, q)) (v x) := by
  let O : Set (ℝ × P) := {p | ContMDiffAt (𝓘(ℝ, ℝ).prod I) J 1 K p}
  have hO : IsOpen O := isOpen_iff_eventually.2 fun p hp =>
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hp
  have hw : Continuous fun x => (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I P).symm
      ((⟨σ x, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ), v x) :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ)) (IB := 𝓘(ℝ, ℝ))
        (n := 0)).continuous.comp hσ).prodMk hv)
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J 1 K O := fun p hp => hp.contMDiffWithinAt
  refine ((h1.continuousOn_tangentMapWithin le_rfl hO.uniqueMDiffOn).comp_continuous hw hK).congr
    fun x => ?_
  have hx : (σ x, (v x).proj) ∈ O := hK x
  refine (tangentMapWithin_eq_tangentMap (hO.uniqueMDiffWithinAt hx)
    ((hK x).mdifferentiableAt one_ne_zero)).trans (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  refine (mfderiv_prod_eq_add_apply ((hK x).mdifferentiableAt one_ne_zero)).trans ?_
  refine (congrArg (· + _) (map_zero _)).trans ((zero_add _).trans ?_)
  rfl

/-- A family of maps whose differentials at a point are bijective preserves orientation there if
its first map does. -/
theorem preservesAt_of_family [FiniteDimensional ℝ E] {o : Manifold.Orientation I P}
    {o' : Manifold.Orientation J Q} {x : P}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ContMDiffAt (𝓘(ℝ, ℝ).prod I) J 1 K (s, x))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, Bijective (mfderiv I J (fun q => K (s, q)) x))
    (h0 : o.PreservesAt o' (fun q => K (0, q)) x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    o.PreservesAt o' (fun q => K (s, q)) x := by
  let β : ℝ → ℝ := fun u => Real.smoothTransition u * s
  have hβ : ∀ u, β u ∈ Icc (0 : ℝ) 1 := fun u => ⟨mul_nonneg (Real.smoothTransition.nonneg u) hs.1,
    mul_le_one₀ (Real.smoothTransition.le_one u) hs.1 hs.2⟩
  have hβd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 β :=
    (Real.smoothTransition.contDiff.mul contDiff_const).contMDiff
  have h := Manifold.Orientation.PreservesAt.of_family (f := fun u q => K (β u, q)) (t₀ := 0)
    (o := o) (o' := o') (x₀ := x)
    (fun u => ContMDiffAt.comp (u, x) (g := K) (hK _ (hβ u))
      ((hβd.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt)
    (fun u => hb _ (hβ u)) (by simpa [β] using h0) 1
  simpa [β] using h

end Family

variable {M : ClosedFour}

/-- **The parity does not change in a family** of tubes with bijective differentials along the
circle. -/
theorem tubeParity_eq_of_family {T T' : CircleModel → M.carrier} {K : ℝ × CircleModel → M.carrier}
    (hT : ∀ θ : Circle, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T (0, θ))
    (hT' : ∀ θ : Circle, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T' (0, θ))
    (hp : ∀ θ : Circle, modelOrientation.PreservesAt M.orientation T (0, θ))
    (hi : Injective fun θ : Circle => T (0, θ)) (hi' : Injective fun θ : Circle => T' (0, θ))
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Circle,
      ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 1))) (𝓡∂ 4) 1 K (s, (0, θ)))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : Circle,
      Bijective (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (fun q => K (s, q)) (0, θ)))
    (h0 : ∀ θ : Circle, (fun q => K (0, q)) =ᶠ[𝓝 (0, θ)] T)
    (h1 : ∀ θ : Circle, (fun q => K (1, q)) =ᶠ[𝓝 (0, θ)] T') : tubeParity T = tubeParity T' := by
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ,
      modelOrientation.PreservesAt M.orientation (fun q => K (s, q)) (0, θ) := fun s hs θ =>
    preservesAt_of_family (fun s hs => hK s hs θ) (fun s hs => hb s hs θ)
      ((hp θ).congr_of_eventuallyEq (h0 θ).symm) hs
  -- the thin tubes
  obtain ⟨r, ⟨h2, h3⟩, hr⟩ := (((eventually_isCircleTube hT hp hi).and (eventually_isCircleTube hT'
    (fun θ => (hpos 1 (by simp) θ).congr_of_eventuallyEq (h1 θ)) hi')).and
      self_mem_nhdsWithin).exists
  let S : CircleModel → CircleModel := Prod.map (squash r) id
  have hS0 : ∀ θ : Circle, S (0, θ) = (0, θ) := fun θ => Prod.ext (squash_zero r) rfl
  have hS : ∀ θ : Circle, ContMDiffAt ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) 1 S (0, θ) :=
    fun θ => ((isLocalDiffeomorph_squash hr 0).prodMap
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph θ)).contMDiffAt.of_le (by simp)
  -- the frames of the thin tubes of the family
  let N : ℝ × CircleModel → M.carrier := fun x => K (x.1, S x.2)
  have hN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 1))) (𝓡∂ 4) 1 N (s, (0, θ)) :=
    fun s hs θ => ContMDiffAt.comp (s, ((0, θ) : CircleModel)) (g := K)
      (f := fun x : ℝ × CircleModel => (x.1, S x.2)) (by rw [hS0]; exact hK s hs θ)
      (contMDiffAt_fst.prodMk ((hS θ).comp (s, ((0, θ) : CircleModel)) contMDiffAt_snd))
  have hNp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ,
      modelOrientation.PreservesAt M.orientation (fun q => N (s, q)) (0, θ) := fun s hs θ => by
    refine Manifold.Orientation.PreservesAt.comp (g := fun q => K (s, q)) (f := S)
      (o' := modelOrientation) (by rw [hS0]; exact hpos s hs θ)
      (Manifold.Orientation.PreservesAt.prodMap (preserves_squash hr 0)
        (Surface.circleOrientation.preservesAt_id θ)
        ((isLocalDiffeomorph_squash hr 0).contMDiffAt.mdifferentiableAt (by simp))
        mdifferentiableAt_id) ?_ ((hS θ).mdifferentiableAt one_ne_zero)
    rw [hS0]
    exact ((hK s hs θ).comp ((0, θ) : CircleModel) (g := K) (f := fun q => (s, q))
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
  have hend : ∀ {s : ℝ} {U : CircleModel → M.carrier},
      (∀ θ : Circle, (fun q => K (s, q)) =ᶠ[𝓝 (0, θ)] U) → ∀ θ i,
        tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (fun q => N (s, q)) ((coreLoop θ).1.1 i) =
          tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (thinCircle r U) ((coreLoop θ).1.1 i) := by
    intro s U hU θ i
    have h5 : Tendsto S (𝓝 (0, θ)) (𝓝 (S (0, θ))) := (hS θ).continuousAt
    rw [hS0] at h5
    have h4 : (fun q => N (s, q)) =ᶠ[𝓝 (0, θ)] thinCircle r U := h5.eventually (hU θ)
    have hp : ((coreLoop θ).1.1 i).proj = ((0, θ) : CircleModel) := rfl
    rw [tangentMap, tangentMap, hp, h4.mfderiv_eq, h4.eq_of_nhds]
  let G : unitInterval × Circle → ↥(framesOn M.orientation univ) := fun x =>
    ⟨⟨fun i => tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (fun q => N (x.1, q)) ((coreLoop x.2).1.1 i),
      isPositiveTangentFrame_tangentMap (coreLoop x.2).1.2 (hNp x.1 x.1.2 x.2)⟩, trivial⟩
  have hG : Continuous G := by
    refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).subtype_mk _
    exact continuous_tangentMap_family (continuous_subtype_val.comp continuous_fst)
      ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
        (coreLoop.continuous.comp continuous_snd)))) fun x => hN x.1 x.1.2 x.2
  have h4 := h2.isGoodNull_iff_of_homotopic h3 ⟨⟨⟨G, hG⟩,
    fun θ => Subtype.ext (Subtype.ext (funext fun i => hend h0 θ i)),
    fun θ => Subtype.ext (Subtype.ext (funext fun i => hend h1 θ i))⟩⟩
  rw [← tubeParity_eq_zero_iff hr, ← tubeParity_eq_zero_iff hr] at h4
  generalize tubeParity T = a at h4 ⊢
  generalize tubeParity T' = b at h4 ⊢
  revert a b
  decide

/-- The parity of a tube does not change when its normal directions are changed by a linear map of
positive determinant. -/
theorem tubeParity_comp_linear {T : CircleModel → M.carrier}
    (hT : ∀ θ : Circle, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T (0, θ))
    (hp : ∀ θ : Circle, modelOrientation.PreservesAt M.orientation T (0, θ))
    (hi : Injective fun θ : Circle => T (0, θ))
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hA : 0 < A.det) :
    tubeParity (fun q => T (A q.1, q.2)) = tubeParity T := by
  obtain ⟨γ, hγ, hγ0, hγ1, hγi⟩ := FurtherTheory.FloerNaturality.exists_path_of_det_pos hA
  have h : ∀ s, ∀ θ : Circle, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞
      (fun q => T (γ s q.1, q.2)) (0, θ) := fun s θ => by
    let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (LinearEquiv.ofInjectiveEndo (γ s : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)
        (hγi s)).toContinuousLinearEquiv
    refine IsLocalDiffeomorphAt.comp (g := T) (f := Prod.map e id) _ _
      ((e.toDiffeomorph.isLocalDiffeomorph 0).prodMap
        ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph θ)) ?_
    rw [show Prod.map e id ((0, θ) : CircleModel) = (0, θ) from Prod.ext (map_zero e) rfl]
    exact hT θ
  refine (tubeParity_eq_of_family (K := fun x => T (γ x.1 x.2.1, x.2.2)) hT
    (by simpa [hγ1] using h 1) hp hi (by simpa using hi) (fun s _ θ => ?_)
    (fun s _ θ => ((h s θ).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (fun θ => by simp [hγ0]) fun θ => by simp [hγ1]).symm
  exact ((hT θ).contMDiffAt.of_le (by simp)).comp_of_eq (g := T)
    (f := fun x : ℝ × CircleModel => (γ x.1 x.2.1, x.2.2))
    (((hγ.contMDiff.of_le (by simp)).comp contMDiff_fst).clm_apply
      (contMDiff_fst.comp contMDiff_snd) |>.prodMk
        (contMDiff_snd.comp contMDiff_snd)).contMDiffAt (by simp)

section Handle

variable {e e' : HandleModel → M.carrier} {K : ℝ × HandleModel → M.carrier}

/-- A tube about a curve in the wedge, given near the curve by a tube about the wedge. -/
private theorem tube_comp {T : CircleModel → HandleModel} {c : Circle → Circle × Circle}
    (hT : IsPositive modelOrientation handleOrientation T) (hc : ∀ θ, T (0, θ) = (c θ, 0))
    (hw : ∀ θ, c θ ∈ wedge) (hci : Injective c)
    (he : ∀ p ∈ wedge, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ e (p, 0))
    (hi : InjOn (fun p => e (p, 0)) wedge) :
    (∀ θ, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (e ∘ T) (0, θ)) ∧
      (Injective fun θ => (e ∘ T) (0, θ)) ∧
      ((∀ p ∈ wedge, handleOrientation.PreservesAt M.orientation e (p, 0)) →
        ∀ θ, modelOrientation.PreservesAt M.orientation (e ∘ T) (0, θ)) := by
  refine ⟨fun θ => (hT.1 _).comp _ _ (by rw [hc]; exact he _ (hw θ)),
    fun θ θ' h => hci (hi (hw θ) (hw θ') (by simpa [hc] using h)), fun hp θ => ?_⟩
  refine Manifold.Orientation.PreservesAt.comp (by rw [hc]; exact hp _ (hw θ)) (hT.2 _) ?_
    ((hT.1 _).mdifferentiableAt (by simp))
  rw [hc]
  exact (he _ (hw θ)).mdifferentiableAt (by simp)

/-- **The parities of the two tubes of a handle do not change in a family** with bijective
differentials along the two circles. -/
theorem tubeParity_eq_of_handleFamily
    (he : ∀ p ∈ wedge, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ e (p, 0))
    (he' : ∀ p ∈ wedge, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ e' (p, 0))
    (hp : ∀ p ∈ wedge, handleOrientation.PreservesAt M.orientation e (p, 0))
    (hi : InjOn (fun p => e (p, 0)) wedge) (hi' : InjOn (fun p => e' (p, 0)) wedge)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ wedge,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod (𝓡 2))) (𝓡∂ 4) 1 K (s, (p, 0)))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ wedge,
      Bijective (mfderiv (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) (fun q => K (s, q)) (p, 0)))
    (h0 : ∀ p ∈ wedge, (fun q => K (0, q)) =ᶠ[𝓝 (p, 0)] e)
    (h1 : ∀ p ∈ wedge, (fun q => K (1, q)) =ᶠ[𝓝 (p, 0)] e') :
    tubeParity (firstTube e) = tubeParity (firstTube e') ∧
      tubeParity (secondTube e) = tubeParity (secondTube e') := by
  have key : ∀ {T : CircleModel → HandleModel} {c : Circle → Circle × Circle},
      IsPositive modelOrientation handleOrientation T → (∀ θ, T (0, θ) = (c θ, 0)) →
      (∀ θ, c θ ∈ wedge) → Injective c → tubeParity (e ∘ T) = tubeParity (e' ∘ T) := by
    intro T c hT hc hw hci
    have hT' : ∀ θ, Tendsto T (𝓝 (0, θ)) (𝓝 (c θ, 0)) := fun θ => by
      rw [← hc]
      exact (hT.1 _).contMDiffAt.continuousAt
    obtain ⟨h2, h3, h4⟩ := tube_comp hT hc hw hci he hi
    obtain ⟨h5, h6, -⟩ := tube_comp hT hc hw hci he' hi'
    refine tubeParity_eq_of_family (K := fun x => K (x.1, T x.2)) h2 h5 (h4 hp) h3 h6
      (fun s hs θ => ?_) (fun s hs θ => ?_) (fun θ => (hT' θ).eventually (h0 _ (hw θ)))
      fun θ => (hT' θ).eventually (h1 _ (hw θ))
    · exact (hK s hs _ (hw θ)).comp_of_eq (g := K) (f := fun x : ℝ × CircleModel => (x.1, T x.2))
        (contMDiffAt_fst.prodMk (((hT.1 _).contMDiffAt.of_le (by simp)).comp
          (s, ((0, θ) : CircleModel)) contMDiffAt_snd)) (by simp [hc])
    · have h7 : MDifferentiableAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) (fun q => K (s, q))
          (T (0, θ)) := by
        rw [hc]
        exact ((hK s hs _ (hw θ)).comp ((c θ, 0) : HandleModel) (g := K) (f := fun q => (s, q))
          (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
      have h8 : Bijective (mfderiv (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) (fun q => K (s, q))
          (T (0, θ))) := by
        rw [hc]
        exact hb s hs _ (hw θ)
      show Bijective (mfderiv _ _ ((fun q => K (s, q)) ∘ T) (0, θ))
      rw [mfderiv_comp _ h7 ((hT.1 _).mdifferentiableAt (by simp))]
      exact h8.comp ((hT.1 (0, θ)).mfderivToContinuousLinearEquiv (by simp)).bijective
  exact ⟨key isPositive_firstModel (c := fun θ => (θ, 1)) (firstTube_zero id) (fun _ => .inr rfl)
      fun _ _ h => (Prod.ext_iff.1 h).1,
    key isPositive_secondModel (c := fun θ => (1, θ)) (secondTube_zero id) (fun _ => .inl rfl)
      fun _ _ h => (Prod.ext_iff.1 h).2⟩

/-- **The two tubes of a handle are exchanged** if the two circles are exchanged and the normal
directions are reflected. -/
theorem tubeParity_swap
    (he : ∀ p ∈ wedge, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ e (p, 0))
    (hp : ∀ p ∈ wedge, handleOrientation.PreservesAt M.orientation e (p, 0))
    (hi : InjOn (fun p => e (p, 0)) wedge) :
    tubeParity (firstTube fun q => e (q.1.swap, flipY q.2)) = tubeParity (secondTube e) ∧
      tubeParity (secondTube fun q => e (q.1.swap, flipY q.2)) = tubeParity (firstTube e) := by
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, -v 1, -v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  have hA : 0 < A.det := by
    show 0 < LinearMap.det (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, A]
  obtain ⟨h1, h2, h3⟩ := tube_comp isPositive_firstModel (c := fun θ => (θ, 1)) (firstTube_zero id)
    (fun _ => .inr rfl) (fun _ _ h => (Prod.ext_iff.1 h).1) he hi
  obtain ⟨h4, h5, h6⟩ := tube_comp isPositive_secondModel (c := fun θ => (1, θ))
    (secondTube_zero id) (fun _ => .inl rfl) (fun _ _ h => (Prod.ext_iff.1 h).2) he hi
  constructor
  · refine .trans (congrArg tubeParity (funext fun q => ?_))
      (tubeParity_comp_linear h4 (h6 hp) h5 hA)
    simp [firstTube, secondTube, A, flipY_apply]
  · refine .trans (congrArg tubeParity (funext fun q => ?_))
      (tubeParity_comp_linear h1 (h3 hp) h2 hA)
    simp [firstTube, secondTube, A, flipY_apply]

end Handle

end Gompf

end HandleCalculus
