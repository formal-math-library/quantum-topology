/-
Braid actions on cables along isotopies of tubes.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.Knot.SliceIsotopy
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Braid actions along isotopies of tubes

The end of an isotopy of the sphere extends over the ball radially on the shell in which braid
cobordisms live.  So if it carries one tube to another on the closed solid tori, it carries the
cables to cables and braid cobordisms to braid cobordisms, and the braid action factors through
the symmetric groups for one tube if and only if it does for the other.

## Main results

* `Lasagna.exists_radialDiffeomorph`, `Lasagna.exists_shellExtension`: the extension, radial on
  the shell.
* `Lasagna.isMappedTo_cable`: cables of carried tubes.
* `Lasagna.Diagram.IsBraid.exists_carried`: braid cobordisms of carried tubes.
* `Lasagna.Theory.factorsThroughSymmetricGroups_iff_of_isotopic`.
-/

open scoped Manifold ContDiff DirectSum Topology
open Metric Module Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Nearby bijective linear maps differ by a map of positive determinant. -/
private theorem eventually_exists_equiv [FiniteDimensional ℝ E'] {D : ℝ → E →L[ℝ] E'} {t₀ : ℝ}
    (hD : ContinuousAt D t₀) (h₀ : Function.Bijective (D t₀)) :
    ∀ᶠ t in 𝓝 t₀, Function.Bijective (D t) → ∃ B : E' ≃ₗ[ℝ] E',
      0 < LinearMap.det (B : E' →ₗ[ℝ] E') ∧ ∀ v, D t v = B (D t₀ v) := by
  let e : E ≃ₗ[ℝ] E' := LinearEquiv.ofBijective (D t₀ : E →ₗ[ℝ] E') h₀
  let S : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (e.symm : E' →ₗ[ℝ] E)
  have hS : (D t₀).comp S = ContinuousLinearMap.id ℝ E' :=
    ContinuousLinearMap.ext fun w => e.apply_symm_apply w
  have hc : Continuous fun L : E →L[ℝ] E' => (L.comp S).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_id.clm_comp continuous_const)
  have hp : 0 < ((D t₀).comp S).det := by
    have h1 : (ContinuousLinearMap.id ℝ E').det = 1 := LinearMap.det_id
    rw [hS, h1]
    exact one_pos
  have hO : IsOpen {L : E →L[ℝ] E' | 0 < (L.comp S).det} := isOpen_lt continuous_const hc
  filter_upwards [hD.preimage_mem_nhds (hO.mem_nhds hp)] with t ht hb
  have hB : ((e.symm.trans (LinearEquiv.ofBijective (D t : E →ₗ[ℝ] E') hb) : E' ≃ₗ[ℝ] E') :
      E' →ₗ[ℝ] E') = (((D t).comp S : E' →L[ℝ] E') : E' →ₗ[ℝ] E') :=
    LinearMap.ext fun _ => rfl
  refine ⟨e.symm.trans (LinearEquiv.ofBijective (D t : E →ₗ[ℝ] E') hb), ?_,
    fun v => congrArg (fun u : E => D t u) (e.symm_apply_apply v).symm⟩
  rw [hB]
  exact ht

/-- For a jointly `C¹` family of maps with bijective differentials at a point, preserving the
orientation there is locally constant in the parameter. -/
private theorem eventually_preservesAt_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o' (f t₀) x₀ ↔ o.PreservesAt o' (f t) x₀) := by
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  obtain ⟨D, hD, hDt⟩ : ∃ D : ℝ → E →L[ℝ] E', ContinuousAt D t₀ ∧
      ∀ t, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source → ∀ v : E, D t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀) (mfderiv I I' (f t) x₀ v) := by
    refine ⟨inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀,
      (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) (hf t₀) contMDiffAt_const
        le_rfl).continuousAt, ?_⟩
    intro t ht v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v :=
      tangentCoordChange_self (mem_extChartAt_source x₀)
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    exact h9.trans (congrArg (fun u : E => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8)
  have hD₀ : ∀ v : E, D t₀ v = mfderiv I I' (f t₀) x₀ v := fun v =>
    (hDt t₀ hfx₀ v).trans (tangentCoordChange_self (mem_extChartAt_source (f t₀ x₀)))
  have hb₀ : Function.Bijective (D t₀) :=
    ⟨fun v w h => (hbij t₀).1 ((hD₀ v).symm.trans (h.trans (hD₀ w))), fun w => by
      obtain ⟨v, hv⟩ := (hbij t₀).2 w
      exact ⟨v, (hD₀ v).trans hv⟩⟩
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      (hf t₀).continuousAt h1
  have key : ∀ (y z : M') (L L' : E →L[ℝ] E') (C : E' ≃ₗ[ℝ] E'),
      _root_.Orientation.map _ C (o'.toFun y) = o'.toFun z → (∀ v : E, L' v = C (L v)) →
      (CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun z) L' ↔
        CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun y) L) := by
    intro y z L L' C hC hL
    have hC' : _root_.Orientation.map _ C.symm (o'.toFun z) = o'.toFun y :=
      (Equiv.symm_apply_eq (_root_.Orientation.map _ C)).2 hC.symm
    constructor
    · intro h
      exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) C
        (by rw [_root_.Orientation.map_refl]; rfl) hC h (fun v => hL v)
    · intro h
      exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) C.symm
        (by rw [_root_.Orientation.map_refl]; rfl) hC' h
        (fun v => C.eq_symm_apply.2 (hL v).symm)
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [eventually_exists_equiv hD hb₀, h5, h7] with t ht ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v : E, D t v = B' (mfderiv I I' (f t) x₀ v) := fun v =>
    (hDt t ht5 v).trans (hB' (mfderiv I I' (f t) x₀ v)).symm
  have hb : Function.Bijective (D t) :=
    ⟨fun v w h => (hbij t).1 (B'.injective ((hDx v).symm.trans (h.trans (hDx w)))), fun w => by
      obtain ⟨v, hv⟩ := (hbij t).2 (B'.symm w)
      exact ⟨v, (hDx v).trans ((congrArg (fun u : E' => B' u) hv).trans
        (B'.apply_symm_apply w))⟩⟩
  obtain ⟨B, hBdet, hB⟩ := ht hb
  have hBo : _root_.Orientation.map _ B (o'.toFun (f t₀ x₀)) = o'.toFun (f t₀ x₀) :=
    (_root_.Orientation.map_eq_iff_det_pos _ B (by simp)).2 hBdet
  exact (key (f t₀ x₀) (f t₀ x₀) (mfderiv I I' (f t₀) x₀) (D t) B hBo
    (fun v => (hB v).trans (congrArg (fun u : E' => B u) (hD₀ v)))).symm.trans
    (key (f t x₀) (f t₀ x₀) (mfderiv I I' (f t) x₀) (D t) B' hB'o hDx)

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem preservesAt_of_family [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have ev := eventually_preservesAt_iff (o := o) (o' := o') hf hbij
  have h1 : IsOpen {s : ℝ | o.PreservesAt o' (f s) x₀} := isOpen_iff_mem_nhds.2 fun s hs => by
    filter_upwards [ev s] with r h using h.1 hs
  have h2 : IsOpen {s : ℝ | o.PreservesAt o' (f s) x₀}ᶜ := isOpen_iff_mem_nhds.2 fun s hs => by
    filter_upwards [ev s] with r h using fun hr => hs (h.2 hr)
  have hS : IsClopen {s : ℝ | o.PreservesAt o' (f s) x₀} := ⟨isOpen_compl_iff.1 h2, h1⟩
  exact Set.eq_univ_iff_forall.1 (hS.eq_univ ⟨t₀, h₀⟩) t

end Manifold

namespace Lasagna

universe v w

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The end of an isotopy of the sphere from the identity preserves the orientation. -/
theorem preserves_of_isotopicRefl {Ξ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : Manifold.IsSmoothlyIsotopicRefl Ξ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ := by
  obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_family
  intro x
  rw [← show (fun y => ψ 1 y) = ⇑Ξ from funext h1]
  refine Manifold.preservesAt_of_family (f := fun s => ⇑(ψ s)) (t₀ := 0)
    (fun s => (hψ.of_le (by simp)).contMDiffAt)
    (fun s => ((ψ s).mfderivToContinuousLinearEquiv (by simp) x).bijective) ?_ 1
  rw [show ⇑(ψ 0) = id from funext h0]
  exact Manifold.Orientation.Preserves.id _ x

/-- A family of diffeomorphisms of the sphere from the identity gives a positive diffeomorphism
of `ℝ⁴`, its radial extension. -/
theorem exists_radialDiffeomorph (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {ψ : ℝ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ψ p.1 p.2)
    (h0 : ∀ y, ψ 0 y = y) :
    ∃ Φ : (EuclideanSpace ℝ (Fin 4)) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ (EuclideanSpace ℝ (Fin 4)),
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ ∧
        ∀ x, Φ x = Knot.radialExtension v (fun s => ψ s) x := by
  have hinv : ∀ s y, (ψ s).symm (ψ s y) = y := fun s y => (ψ s).symm_apply_apply y
  have hinv' : ∀ s y, ψ s ((ψ s).symm y) = y := fun s y => (ψ s).apply_symm_apply y
  have hs : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ ((ψ s).symm : _ → _) := fun s => (ψ s).symm.contMDiff
  set F := Knot.radialExtension v (fun s => ψ s) with hF
  set G := Knot.radialExtension v (fun s => (ψ s).symm) with hG
  have hFs : ContDiff ℝ ∞ F := Knot.contDiff_radialExtension _ _ hψ h0
  have hGs : ContDiff ℝ ∞ G :=
    Knot.contDiff_radialExtension_symm _ _ (fun s => (ψ s).symm) hψ h0 hs hinv hinv'
  have hl : Function.LeftInverse G F :=
    Knot.radialExtension_leftInverse v (fun s => ψ s) (fun s => (ψ s).symm) hinv
  have hr : Function.RightInverse G F :=
    Knot.radialExtension_leftInverse v (fun s => (ψ s).symm) (fun s => ψ s) hinv'
  obtain ⟨Φ, hΦF⟩ : ∃ Φ : (EuclideanSpace ℝ (Fin 4)) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ (EuclideanSpace ℝ (Fin 4)),
      ⇑Φ = F :=
    ⟨{ toFun := F
       invFun := G
       left_inv := hl
       right_inv := hr
       contMDiff_toFun := hFs.contMDiff
       contMDiff_invFun := hGs.contMDiff }, rfl⟩
  refine ⟨Φ, ?_, fun x => congrFun hΦF x⟩
  have hne : ∀ x, (fderiv ℝ F x).det ≠ 0 := fun x => by
    obtain ⟨f', hf'⟩ := Knot.exists_equiv_hasFDerivAt_radialExtension v (fun s => ψ s)
      (fun s => (ψ s).symm) hψ h0 hs hinv x
    rw [hf'.fderiv]
    exact (LinearEquiv.isUnit_det' f'.toLinearEquiv).ne_zero
  have hc : Continuous fun x => (fderiv ℝ F x).det :=
    ContinuousLinearMap.continuous_det.comp (hFs.continuous_fderiv (by simp))
  have hd0 : (fderiv ℝ F 0).det = 1 := by
    have : F =ᶠ[𝓝 0] id := by
      filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) (show (0 : ℝ) < 1 / 4
          by norm_num)] with y hy
      exact Knot.radialExtension_of_norm_le _ _ h0 (mem_closedBall_zero_iff.1 hy)
    rw [this.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  intro x
  suffices hx : 0 < (fderiv ℝ F x).det by
    rw [hΦF, Manifold.Orientation.euclidean]
    exact Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hx
  by_contra hx
  obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ 0)
    hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hx, by rw [hd0]; exact zero_le_one⟩)
  exact hne y hy

/-- The end of an isotopy of the sphere from the identity extends to a norm preserving positive
diffeomorphism of `ℝ⁴` that is radial outside radius `1/2`. -/
theorem exists_shellExtension {Ξ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : Manifold.IsSmoothlyIsotopicRefl Ξ) :
      ∃ Φ : (EuclideanSpace ℝ (Fin 4)) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ (EuclideanSpace ℝ (Fin 4)),
        (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ ∧
          (∀ x, ‖Φ x‖ = ‖x‖) ∧
          ∀ (p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (ρ : ℝ), 1 / 2 ≤ ρ → Φ (ρ • (p :
              EuclideanSpace ℝ (Fin 4))) = ρ • (Ξ p : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_family
  set v : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨Φ, hΦo, hΦ⟩ := exists_radialDiffeomorph v hψ h0
  refine ⟨Φ, hΦo, fun x => by rw [hΦ]; exact Knot.norm_radialExtension v _ x, fun p ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  rw [hΦ]
  have hn : ‖ρ • (p : EuclideanSpace ℝ (Fin 4))‖ = ρ := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ0.le]
  rw [Knot.radialExtension, hn, Knot.radialTime_of_ge hρ,
    Manifold.SphereCone.radial_smul v hρ0, h1]

theorem norm_strandPoint_lt_one {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} (a : Strand k) :
    ‖a.point‖ < 1 := by
  have h : ∀ j : ℕ, ‖(copyRadius j : ℂ)‖ < 1 := fun j => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Strand.copyRadius_pos j).le, copyRadius,
      div_lt_one (by positivity)]
    linarith
  obtain ⟨i, x | x⟩ := a
  · exact h _
  · simpa [Strand.point] using h x

variable {m : ℕ} {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T :
    Knot.Tube L} {T' : Knot.Tube L'}
  {Ξ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (sphere (0 : EuclideanSpace ℝ
      (Fin 4)) 1)}

/-- The fields of carried tubes in the open discs are carried. -/
theorem tangentMap_parallelField
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w)) {p : ℂ} (hp : ‖p‖ < 1)
    (u : ℂ) (i : Fin m) (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) Ξ (T.parallelField p u i t) = T'.parallelField p u i t := by
  have e : (Ξ ∘ T i : ℝ × ℂ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =ᶠ[𝓝 (t, p)] T' i := by
    have : {q : ℝ × ℂ | ‖q.2‖ < 1} ∈ 𝓝 (t, p) :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp
    filter_upwards [this] with q hq using hT i q.1 q.2 (le_of_lt hq)
  rw [Knot.Tube.parallelField, Knot.Tube.parallelField,
    ← tangentMap_comp_at _ (Ξ.mdifferentiable (by simp) _)
      ((T.contMDiff i).mdifferentiable (by simp) _)]
  exact Bundle.TotalSpace.ext e.self_of_nhds
    (heq_of_eq (DFunLike.congr_fun e.mfderiv_eq ((0 : ℝ), u)))

/-- The strands of carried tubes are carried. -/
theorem comp_strandCurve (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w))
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (a : Strand k) :
    (Ξ ∘ strandCurve T a : ℝ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = strandCurve T' a :=
  funext fun _ => hT _ _ _ (norm_strandPoint_lt_one a).le

/-- The cables of carried tubes are carried. -/
theorem isMappedTo_cable (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w))
    (k : (Fin m → ℕ) × (Fin m → ℕ)) : (cable T k).IsMappedTo Ξ (cable T' k) := by
  have key : ∀ (a : Strand k) (t c : ℝ), tangentMap (𝓡 3) (𝓡 3) Ξ
      ⟨strandCurve T a t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) t (1 : ℝ)⟩ =
      ⟨strandCurve T' a t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T' a) t (1 : ℝ)⟩ := by
    intro a t c
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) t :=
      ((T.contMDiff a.1).mdifferentiable (by simp) _).comp t
        ((differentiableAt_id.const_mul a.direction).mdifferentiableAt.prodMk
            mdifferentiableAt_const)
    have e : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T' a) t =
        (mfderiv (𝓡 3) (𝓡 3) Ξ (strandCurve T a t)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) t) := by
      rw [← comp_strandCurve hT a]
      exact mfderiv_comp t (Ξ.mdifferentiable (by simp) _) hd
    refine Bundle.TotalSpace.ext (congrFun (comp_strandCurve hT a) t) (heq_of_eq ?_)
    rw [e]
    exact map_smul _ _ _
  constructor
  · ext v
    constructor
    · rintro ⟨_, ⟨a, t, c, hc, rfl⟩, rfl⟩
      exact ⟨a, t, c, hc, key a t c⟩
    · rintro ⟨a, t, c, hc, rfl⟩
      exact ⟨_, ⟨a, t, c, hc, rfl⟩, key a t c⟩
  · ext v
    constructor
    · rintro ⟨_, ⟨a, t, rfl⟩, rfl⟩
      exact ⟨a, t, tangentMap_parallelField hT (norm_strandPoint_lt_one a) _ _ _⟩
    · rintro ⟨a, t, rfl⟩
      exact ⟨_, ⟨a, t, rfl⟩, tangentMap_parallelField hT (norm_strandPoint_lt_one a) _ _ _⟩

section Shell

variable {Φ : (EuclideanSpace ℝ (Fin 4)) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ (EuclideanSpace ℝ (Fin 4))}

/-- A radial extension carries radially moved vectors to radially moved vectors. -/
theorem tangentMap_radialField
    (hΦ : ∀ (p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (ρ : ℝ), 1 / 2 ≤ ρ → Φ (ρ • (p :
        EuclideanSpace ℝ (Fin 4))) = ρ • (Ξ p : EuclideanSpace ℝ (Fin 4))) {ρ : ℝ}
    (hρ : 1 / 2 ≤ ρ) (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    tangentMap (𝓡 4) (𝓡 4) Φ (radialField ρ v) = radialField ρ (tangentMap (𝓡 3) (𝓡 3) Ξ v) := by
  have hc : MDifferentiable (𝓡 3) (𝓡 4) (fun q : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => (q
      : EuclideanSpace ℝ (Fin 4))) :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)
  have hs : MDifferentiable (𝓡 4) (𝓡 4) (fun q : (EuclideanSpace ℝ (Fin 4)) => ρ • q) :=
    (differentiable_id.const_smul ρ).mdifferentiable
  unfold radialField
  rw [← tangentMap_comp_at _ (hs _) (hc _), ← tangentMap_comp_at _ (Φ.mdifferentiable (by simp) _)
      ((hs _).comp _ (hc _)), ← tangentMap_comp_at _ (hs _) (hc _),
    ← tangentMap_comp_at _ ((hs _).comp _ (hc _)) (Ξ.mdifferentiable (by simp) _)]
  exact congrArg (fun f => tangentMap (𝓡 3) (𝓡 4) f v) (funext fun q => hΦ q ρ hρ)

/-- The inverse of a radial extension. -/
theorem shellExtension_symm_smul (hΦ : ∀ (p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (ρ : ℝ),
    1 / 2 ≤ ρ → Φ (ρ • (p : EuclideanSpace ℝ (Fin 4))) = ρ • (Ξ p : EuclideanSpace ℝ (Fin 4)))
    (p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) : Φ.symm (ρ • (Ξ p :
        EuclideanSpace ℝ (Fin 4))) = ρ • (p : EuclideanSpace ℝ (Fin 4)) := by
  rw [← hΦ p ρ hρ, Φ.symm_apply_apply]

/-- The inverse of a radial extension moves outward vectors outwards. -/
theorem inner_fderiv_symm (hn : ∀ x, ‖Φ x‖ = ‖x‖) (x v : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ (fderiv ℝ Φ.symm x v) (Φ.symm x) = inner ℝ v x := by
  have hd : DifferentiableAt ℝ Φ.symm x :=
    mdifferentiableAt_iff_differentiableAt.1 (Φ.symm.mdifferentiable (by simp) x)
  have h1 := hd.hasFDerivAt.norm_sq
  have h2 : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 4)) => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have e : (fun y => ‖Φ.symm y‖ ^ 2) = fun y : (EuclideanSpace ℝ (Fin 4)) => ‖y‖ ^ 2 := funext
      fun y => by
    rw [← hn (Φ.symm y), Φ.apply_symm_apply]
  rw [e] at h1
  have := congrArg (fun f : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ => f v) (h1.unique h2)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul] at this
  push_cast at this
  rw [real_inner_comm, real_inner_comm x v]
  linarith

/-- The pull-back of a crossing of a sphere about the centre, by a norm preserving map that is
radial on this sphere. -/
theorem Surface.Crosses.symm_push_sphere {ρ : ℝ} (hρ0 : 0 < ρ)
    (hΦ : ∀ p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ (ρ • (p :
        EuclideanSpace ℝ (Fin 4))) = ρ • (Ξ p : EuclideanSpace ℝ (Fin 4)))
    (hn : ∀ x, ‖Φ x‖ = ‖x‖)
    {S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))} {B : Ball (Manifold.Orientation.euclidean 4)}
    (hB : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, B.toFun p = ρ • p) {K K' : SphereLink}
    (hK : K.IsMappedTo Ξ K') (h : S.Crosses B K') : (S.push Φ.symm).Crosses B K := by
  have hinv : ∀ q : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Φ.symm (ρ • (Ξ q : EuclideanSpace ℝ (Fin 4))) = ρ • (q : EuclideanSpace ℝ (Fin 4)) :=
    fun q => by rw [← hΦ q, Φ.symm_apply_apply]
  have hbs : B.sphereMap = fun q : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => ρ • (q :
      EuclideanSpace ℝ (Fin 4)) :=
    funext fun q => hB q (sphere_subset_closedBall q.2)
  have hcomp : ∀ q, Φ.symm (B.sphereMap (Ξ q)) = B.sphereMap q := fun q => by
    simp only [hbs, hinv q]
  have ht : ∀ v, tangentMap (𝓡 4) (𝓡 4) Φ.symm
      (tangentMap (𝓡 3) (𝓡 4) B.sphereMap (tangentMap (𝓡 3) (𝓡 3) Ξ v)) =
        tangentMap (𝓡 3) (𝓡 4) B.sphereMap v := fun v => by
    rw [← tangentMap_comp_at v (B.mdifferentiableAt_sphereMap _) (Ξ.mdifferentiable (by simp) _),
      ← tangentMap_comp_at v (Φ.symm.mdifferentiable (by simp) _)
        ((B.mdifferentiableAt_sphereMap _).comp _ (Ξ.mdifferentiable (by simp) _))]
    exact congrArg (fun f => tangentMap (𝓡 3) (𝓡 4) f v) (funext hcomp)
  have hbf : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      fderiv ℝ B.toFun p = ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := fun p hp => by
    have hu : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) p :=
      uniqueDiffOn_convex (convex_closedBall _ _)
        ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ p hp
    have h1 := (mdifferentiableAt_iff_differentiableAt.1
      (B.mdifferentiableAt_toFun hp)).hasFDerivAt.hasFDerivWithinAt (s := closedBall (0 :
          EuclideanSpace ℝ (Fin 4)) 1)
    exact hu.eq h1 (((hasFDerivAt_id p).const_smul ρ).hasFDerivWithinAt.congr hB (hB p hp))
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · change Φ.symm '' S.carrier ∩ _ = _
    have hr : range B.sphereMap = Φ.symm '' range B.sphereMap := by
      rw [← range_comp]
      refine Subset.antisymm (range_subset_iff.2 fun q => ⟨Ξ q, hcomp q⟩)
        (range_subset_iff.2 fun q => ⟨Ξ.symm q, ?_⟩)
      rw [← hcomp, Ξ.apply_symm_apply]
      rfl
    rw [hr, ← image_inter (f := ⇑Φ.symm) Φ.symm.injective, h.1,
      OrientedFramedLink.carrier_eq_image hK, image_image, image_image]
    exact image_congr fun q _ => hcomp q
  · obtain ⟨a, ha, hfr⟩ := h.2.1 _ (hK.1 ▸ mem_image_of_mem _ hv)
    set q : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Ξ v.proj
    refine ⟨fderiv ℝ Φ.symm (ρ • (q : EuclideanSpace ℝ (Fin 4))) a, ?_,
      ⟨_, hfr, Prod.ext (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)) (ht v)⟩⟩
    · have e := inner_fderiv_symm hn (ρ • (q : EuclideanSpace ℝ (Fin 4))) a
      rw [hinv _, real_inner_smul_right, real_inner_smul_right] at e
      rw [mul_left_cancel₀ hρ0.ne' e]
      exact ha
    · exact hcomp v.proj
    · show mfderiv (𝓡 4) (𝓡 4) Φ.symm (B.toFun q) (mfderiv (𝓡 4) (𝓡 4) B.toFun q a) =
        mfderiv (𝓡 4) (𝓡 4) B.toFun v.proj _
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, mfderiv_eq_fderiv,
        hB q (sphere_subset_closedBall q.2), hbf q (sphere_subset_closedBall q.2),
        hbf v.proj (sphere_subset_closedBall v.proj.2)]
      exact (fderiv ℝ Φ.symm (ρ • (q : EuclideanSpace ℝ (Fin 4)))).map_smul ρ a
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, h.2.2 (mem_image_of_mem _ (hK.2 ▸ mem_image_of_mem _ hv)), ht v⟩

/-- The pull-back of a crossing of a sphere about the centre of radius at least `1/2`. -/
theorem Surface.Crosses.symm_push
    (hΦ : ∀ (p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (ρ : ℝ), 1 / 2 ≤ ρ → Φ (ρ • (p :
        EuclideanSpace ℝ (Fin 4))) = ρ • (Ξ p : EuclideanSpace ℝ (Fin 4)))
    (hn : ∀ x, ‖Φ x‖ = ‖x‖) {ρ : ℝ} (hρ : 1 / 2 ≤ ρ)
    {S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))} {B : Ball (Manifold.Orientation.euclidean 4)}
    (hB : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, B.toFun p = ρ • p) {K K' : SphereLink}
    (hK : K.IsMappedTo Ξ K') (h : S.Crosses B K') : (S.push Φ.symm).Crosses B K :=
  symm_push_sphere (by linarith) (fun p => hΦ p ρ hρ) hn hB hK h

variable {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **Braid cobordisms of carried tubes are carried.** -/
theorem Diagram.IsBraid.exists_carried
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w))
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    (hΦ : ∀ (p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (ρ : ℝ), 1 / 2 ≤ ρ → Φ (ρ • (p :
        EuclideanSpace ℝ (Fin 4))) = ρ • (Ξ p : EuclideanSpace ℝ (Fin 4)))
    (hn : ∀ x, ‖Φ x‖ = ‖x‖) {b : CableBraid k}
    {E' : Diagram (fun _ : Unit => cable T' k) (cable T' k)} (hE : E'.IsBraid T' b) :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T k), E.IsBraid T b ∧
      IsCarriedTo Φ (Equiv.refl Unit) (fun _ => Ξ) E.ball (fun _ : Unit => cable T k) E.surface
        E'.ball (fun _ : Unit => cable T' k) E'.surface := by
  have hK := isMappedTo_cable hT k
  have hn' : ∀ x, ‖Φ.symm x‖ = ‖x‖ := fun x => by rw [← hn (Φ.symm x), Φ.apply_symm_apply]
  have hbs : (E'.ball ()).sphereMap = fun q : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => (1 / 2
      : ℝ) • (q : EuclideanSpace ℝ (Fin 4)) :=
    funext fun q => hE.1 q (sphere_subset_closedBall q.2)
  have himg : (E'.ball ()).image = closedBall 0 (1 / 2) := by
    rw [Ball.image, image_congr hE.1, image_smul,
      smul_closedBall (1 / 2 : ℝ) (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one]
    norm_num
  have himg' : Φ.symm '' (E'.ball ()).image = (E'.ball ()).image := by
    rw [himg]
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx => ⟨Φ x, ?_, by simp⟩
    · simpa [mem_closedBall_zero_iff, hn'] using hx
    · simpa [mem_closedBall_zero_iff, hn] using hx
  have hcar : ∀ ρ : ℝ, 1 / 2 ≤ ρ → Φ.symm '' ((fun q : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      => ρ • (q : EuclideanSpace ℝ (Fin 4))) '' (cable T' k).carrier) =
      (fun q : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => ρ • (q : EuclideanSpace ℝ (Fin 4)))
          '' (cable T k).carrier := fun ρ hρ => by
    rw [OrientedFramedLink.carrier_eq_image hK, image_image, image_image]
    exact image_congr fun q _ => shellExtension_symm_smul hΦ q hρ
  let E : Diagram (fun _ : Unit => cable T k) (cable T k) :=
    { ball := E'.ball
      surface := E'.surface.push Φ.symm
      disjoint' := fun i j h => absurd (Subsingleton.elim i j) h
      inter_image' := fun u => by
        change Φ.symm '' E'.surface.carrier ∩ (E'.ball ()).image = _
        rw [← himg', ← image_inter (f := ⇑Φ.symm) Φ.symm.injective, E'.inter_image' (), hbs]
        exact hcar _ le_rfl
      crosses' := fun u => (E'.crosses' ()).symm_push hΦ hn le_rfl hE.1 hK
      image_subset' := E'.image_subset'
      carrier_subset' := by
        rintro _ ⟨x, hx, rfl⟩
        simpa [mem_closedBall_zero_iff, hn'] using E'.carrier_subset' hx
      crosses_standard' := E'.crosses_standard'.symm_push hΦ hn (ρ := 1) (by norm_num)
        (fun p _ => (one_smul ℝ p).symm) hK
      boundary_eq' := by
        change Φ.symm '' E'.surface.boundary = _
        have hss : Ball.standard.sphereMap = fun q : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
            (1 : ℝ) • (q : EuclideanSpace ℝ (Fin 4)) :=
          funext fun q => (one_smul ℝ (q : EuclideanSpace ℝ (Fin 4))).symm
        have hU : ∀ K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), (⋃ u, (E'.ball
            u).sphereMap '' K) = (E'.ball ()).sphereMap '' K :=
          fun K => by
            show (⋃ _ : Unit, (E'.ball ()).sphereMap '' K) = _
            exact iUnion_const _
        rw [E'.boundary_eq', hU, hU, image_union, hbs, hss,
          hcar 1 (by norm_num), hcar (1 / 2) le_rfl] }
  refine ⟨E, ⟨hE.1, ?_, ?_⟩, ?_, ?_, ?_, fun u => ?_, fun u p => ?_, fun _ => hΞ, fun _ => hK⟩
  · change Φ.symm '' E'.surface.carrier = _
    rw [hE.2.1]
    ext x
    constructor
    · rintro ⟨_, ⟨a, t, ρ, hρ, rfl⟩, rfl⟩
      exact ⟨a, t, ρ, hρ, by rw [← hT _ _ _ (b.isBraidPath.2.2.1 a ρ hρ).le,
          shellExtension_symm_smul hΦ _ hρ.1]⟩
    · rintro ⟨a, t, ρ, hρ, rfl⟩
      exact ⟨_, ⟨a, t, ρ, hρ, rfl⟩,
        by rw [← hT _ _ _ (b.isBraidPath.2.2.1 a ρ hρ).le, shellExtension_symm_smul hΦ _ hρ.1]⟩
  · change tangentMap (𝓡 4) (𝓡 4) Φ.symm '' E'.surface.normal = _
    rw [hE.2.2]
    have key : ∀ (a : Strand k) (t ρ : ℝ), ρ ∈ Icc (1 / 2 : ℝ) 1 → tangentMap (𝓡 4) (𝓡 4) Φ.symm
        (radialField ρ (T'.parallelField (b.path a ρ) Complex.I a.1 t)) =
          radialField ρ (T.parallelField (b.path a ρ) Complex.I a.1 t) := fun a t ρ hρ => by
      rw [← tangentMap_parallelField hT (b.isBraidPath.2.2.1 a ρ hρ),
        ← tangentMap_radialField hΦ hρ.1, tangentMap_symm_tangentMap]
    ext x
    constructor
    · rintro ⟨_, ⟨a, t, ρ, hρ, rfl⟩, rfl⟩
      exact ⟨a, t, ρ, hρ, key a t ρ hρ⟩
    · rintro ⟨a, t, ρ, hρ, rfl⟩
      exact ⟨_, ⟨a, t, ρ, hρ, rfl⟩, key a t ρ hρ⟩
  · change Φ '' (Φ.symm '' E'.surface.carrier) = _
    rw [image_image]
    simp
  · change Prod.map _ _ '' (Prod.map _ _ '' E'.surface.frames) = _
    rw [image_image]
    refine (image_congr fun p _ => ?_).trans (image_id _)
    exact Prod.ext (tangentMap_symm_tangentMap Φ.symm p.1) (tangentMap_symm_tangentMap Φ.symm p.2)
  · change _ '' (_ '' E'.surface.normal) = _
    rw [image_image]
    exact (image_congr fun p _ => tangentMap_symm_tangentMap Φ.symm p).trans (image_id _)
  · change Φ '' (E'.ball ()).image = _
    conv_lhs => rw [← himg', image_image]
    simp
  · show Φ ((E'.ball ()).sphereMap p) = (E'.ball ()).sphereMap (Ξ p)
    rw [hbs]
    exact hΦ p _ le_rfl

end Shell

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- Factorisation passes along an isotopy of tubes. -/
theorem FactorsThroughSymmetricGroups.of_isotopic
    (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w))
    (h : A.FactorsThroughSymmetricGroups T k) : A.FactorsThroughSymmetricGroups T' k := by
  obtain ⟨act, hact⟩ := h
  have hΞ := preserves_of_isotopicRefl hi
  obtain ⟨Φ, hΦo, hn, hΦ⟩ := exists_shellExtension hi
  let τ := A.transport Ξ hΞ (cable T k) (cable T' k) (isMappedTo_cable hT k)
  refine ⟨{ toFun := fun σ d => (τ d).symm.trans ((act σ d).trans (τ d))
            map_one' := ?_
            map_mul' := fun σ σ' => ?_ }, fun b E' hE d v => ?_⟩
  · funext d
    ext x
    simp
  · funext d
    ext x
    simp
  obtain ⟨E, hE', hc⟩ := hE.exists_carried hT hΞ hΦ hn
  have hball : Φ '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 = closedBall 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx =>
      ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
    · simpa [mem_closedBall_zero_iff, hn] using hx
    · rw [mem_closedBall_zero_iff, ← hn, Φ.apply_symm_apply]
      exact mem_closedBall_zero_iff.1 hx
  have key := A.evaluate_natural' E E' Φ (Equiv.refl Unit) (fun _ => Ξ) Ξ hc hΦo hball
    (fun p => by simpa using hΦ p 1 (by norm_num)) hΞ (isMappedTo_cable hT k)
    (fun _ => d) (fun _ => d) (fun _ => (τ d).symm v) (fun _ => v)
    (fun _ => by simp [τ])
  rw [koszulSign_of_subsingleton, Units.val_one, one_smul] at key
  refine key.trans ?_
  have e := congrArg (DirectSum.map fun p => (τ p).toLinearMap.toAddMonoidHom)
    (hact b E hE' d ((τ d).symm v))
  rw [DirectSum.map_of, DirectSum.map_of] at e
  exact e

/-- **Factorisation does not change along an isotopy of tubes.** -/
theorem factorsThroughSymmetricGroups_iff_of_isotopic
    (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w)) :
    A.FactorsThroughSymmetricGroups T k ↔ A.FactorsThroughSymmetricGroups T' k :=
  ⟨.of_isotopic A hi hT, .of_isotopic A hi.symm fun i t w hw => by
    rw [← hT i t w hw, Ξ.symm_apply_apply]⟩

end Theory

end Lasagna

end
