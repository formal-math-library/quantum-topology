/-
Zeros of a family of functions on a four-manifold for generic parameters.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularParameters

/-!
# Sard's theorem with parameters

A family of functions on a four-manifold with values in the quaternions which is transverse to zero
has non-degenerate zeros for generic parameters.

## Main results

* `FurtherProofs.PropertyP.exists_isGδ_isRegularAt`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

/-- **Sard's theorem with parameters**: if a family of functions on a four-manifold is transverse to
zero, then the zeros are regular for generic parameters. -/
theorem exists_isGδ_isRegularAt [SigmaCompactSpace M] (hE : finrank ℝ E = 4) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {v : P → M → ℍ[ℝ]}
    (hv : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z : P × M => v z.1 z.2) {U : Set P}
    (hs : ∀ c ∈ U, ∀ x, v c x = 0 → Function.Surjective (fderiv ℝ (fun c => v c x) c)) :
    ∃ S : Set P, IsGδ S ∧ Dense S ∧ ∀ c ∈ S ∩ U, ∀ x, IsRegularAt I (v c) x := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  refine (exists_isGδ_regular_parameters (X := E) (Z := ℍ[ℝ]) le_rfl
    (continuous_fst (X := P) (Y := M)) (C := {s | s.1 ∈ U ∧ ¬ IsRegularAt I (v s.1) s.2})
    ?_).imp fun S hS => ⟨hS.1, hS.2.1, fun c hc x => by_contra fun hx =>
      hS.2.2 (c, x) hc.1 ⟨hc.2, hx⟩⟩
  rintro ⟨c, x⟩ ⟨hc, hx⟩
  have hx0 : v c x = 0 := (Classical.not_imp.1 hx).1
  -- the family in a chart
  let φ := extChartAt I x
  let g : E → M := fun u => φ.symm (φ x + u)
  let F : E × P → ℍ[ℝ] := fun z => v z.2 (g z.1)
  let W : Set (E × P) := {z | φ x + z.1 ∈ φ.target}
  have hW : IsOpen W := (isOpen_extChartAt_target x).preimage (by fun_prop)
  have hg : ∀ u, φ x + u ∈ φ.target → ContMDiffAt 𝓘(ℝ, E) I ∞ g u := fun u hu =>
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hu)).comp u
        (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
  have hF : ∀ z ∈ W, ContDiffAt ℝ ∞ F z := fun z hz =>
    contMDiffAt_iff_contDiffAt.1 ((hv (z.2, g z.1)).comp z
      (contDiff_snd.contMDiff.contMDiffAt.prodMk
        ((hg z.1 hz).comp z contDiff_fst.contMDiff.contMDiffAt)))
  have hFd : ∀ z ∈ W, HasFDerivAt F (fderiv ℝ F z) z := fun z hz =>
    ((hF z hz).differentiableAt (by simp)).hasFDerivAt
  have hgx : ∀ y ∈ φ.source, g (φ y - φ x) = y := fun y hy => by
    simp only [g, add_sub_cancel, φ.left_inv hy]
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  have h0 : ((0 : E), c) ∈ W := by
    simpa [W] using φ.map_source hxs
  have hg0 : g 0 = x := by
    simpa using hgx x hxs
  -- at a degenerate zero the derivative along the manifold is not onto
  have hns : ∀ (u : E) (c' : P), (u, c') ∈ W → ¬ IsRegularAt I (v c') (g u) →
      ¬ Function.Surjective ((fderiv ℝ F (u, c')).comp (.inl ℝ E P)) := fun u c' hz hr hsurj => by
    have h1 : fderiv ℝ (v c' ∘ g) u = (fderiv ℝ F (u, c')).comp (.inl ℝ E P) :=
      (HasFDerivAt.comp (g := F) u (hFd _ hz) (hasFDerivAt_prodMk_left u c')).fderiv
    have h2 := mfderiv_comp u (g := v c') (f := g) (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, ℍ[ℝ]))
      (((hv (c', g u)).comp (g u) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
        (by simp)) ((hg u hz).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, h1] at h2
    rw [h2] at hsurj
    have h3 : Function.Surjective (mfderiv I 𝓘(ℝ, ℍ[ℝ]) (v c') (g u)) := fun y =>
      (hsurj y).imp' _ fun _ => id
    exact hr fun _ => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv I 𝓘(ℝ, ℍ[ℝ]) (v c') (g u)).toLinearMap)
      (hE.trans Quaternion.finrank_eq_four.symm)).2 h3
  refine ⟨W, F, hW, fun z hz => ((hF z hz).of_le (by simp)).contDiffWithinAt, h0,
    (congrArg (v c) hg0).trans hx0, fun y => ?_, ?_, ?_, fun N hN => ?_⟩
  · have h1 := HasFDerivAt.comp (g := F) c (hFd _ h0) (hasFDerivAt_prodMk_right (0 : E) c)
    rw [show F ∘ (fun c => ((0 : E), c)) = fun c => v c x from
      funext fun c => congrArg (v c) hg0] at h1
    obtain ⟨w, hw⟩ := hs c hc x hx0 y
    exact ⟨(0, w), (DFunLike.congr_fun h1.fderiv w).symm.trans hw⟩
  · exact FloerAnalysis.isFredholm_of_semiFredholm inferInstance
      (Submodule.closed_of_finiteDimensional _) inferInstance
  · rw [LinearMap.index_eq_of_finiteDimensional, hE, Quaternion.finrank_eq_four]
    simp
  · have h1 : Tendsto (fun s : P × M => φ s.2 - φ x) (𝓝 (c, x)) (𝓝 0) := by
      rw [← sub_self (φ x)]
      exact ((continuousAt_extChartAt x).comp (x := (c, x)) continuousAt_snd).tendsto.sub_const _
    filter_upwards [h1.eventually_mem hN, continuousAt_snd.eventually_mem
      ((isOpen_extChartAt_source (I := I) x).mem_nhds hxs)] with s hsN hsx hsC
    have h2 := hgx s.2 hsx
    have h3 : (φ s.2 - φ x, s.1) ∈ W := by
      simpa [W] using φ.map_source hsx
    exact ⟨_, hsN, (congrArg (v s.1) h2).trans (Classical.not_imp.1 hsC.2).1,
      hns _ _ h3 (h2.symm ▸ hsC.2)⟩

end FurtherProofs.PropertyP
