/-
Charts along an orbit.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.PLAlexander.PlanarTwist
import Canon.Lemmas.FurtherProofs.TautFoliation.Discs.Proofs.VerticalChart
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.SteepChartExists

/-!
# Flow charts along an arc of an orbit

An arc of an orbit without double points lies in a chart in which the field is vertical.  The
horizontal plane at its starting point may be prescribed, as the kernel of a form that does not
vanish on the field.

## Main results

* `FurtherProofs.TautFoliation.exists_flowChart_arc`
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics
open PolyLink (translateDiffeo)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A linear isomorphism that takes the last vector to a vector on which a form does not vanish, and
the horizontal plane to the kernel of the form. -/
theorem exists_linearEquiv_kernel_of_ne {a : Space [⋀^Fin 1]→L[ℝ] ℝ} {v : Space} (hv : a ![v] ≠ 0) :
    ∃ A : (Plane × ℝ) ≃L[ℝ] Space, A (0, 1) = v ∧ ∀ p : Plane × ℝ, a ![A p] = p.2 * a ![v] := by
  obtain h | h := hv.lt_or_gt
  · obtain ⟨A, hA, hA'⟩ := exists_linearEquiv_kernel (a := -a) (v := v) (by simpa using h)
    exact ⟨A, hA, fun p => by simpa using hA' p⟩
  · exact exists_linearEquiv_kernel h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → Space} {φ : ℝ → M → M}

/-- If the flow is a local diffeomorphism near a point of a slice, then it is one along the orbit
of this point. -/
theorem isLocalDiffeomorphAt_flow (hφ : IsFlowOf φ X) {σ : Plane → M}
    (h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun q => φ (splitHeight q).2 (σ (splitHeight q).1)) 0) (t : ℝ) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun q => φ (splitHeight q).2 (σ (splitHeight q).1))
      (EuclideanSpace.single 2 t) := by
  have h' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun q => φ (splitHeight q).2 (σ (splitHeight q).1))
      (translateDiffeo (EuclideanSpace.single 2 t) (EuclideanSpace.single 2 t)) := by
    rwa [show translateDiffeo (EuclideanSpace.single 2 t) (EuclideanSpace.single 2 t) = 0 from
      sub_self _]
  refine ((((translateDiffeo _).isLocalDiffeomorph _).comp (K := 𝓡 3) (P := M) h').comp
    (K := 𝓡 3) (P := M) (hφ.isLocalDiffeomorph_time t _)).congr_of_eventuallyEq
      (.of_forall fun q => ?_)
  have h₁ : splitHeight (q - EuclideanSpace.single 2 t) =
      ((splitHeight q).1, -t + (splitHeight q).2) := by
    rw [← splitHeight_add_smul]
    congr 1
    ext i
    fin_cases i <;> simp [sub_eq_add_neg]
  change φ _ _ = φ t (φ (splitHeight (q - EuclideanSpace.single 2 t)).2
    (σ (splitHeight (q - EuclideanSpace.single 2 t)).1))
  rw [h₁, ← hφ.map_add, add_neg_cancel_left]

variable [T2Space M]

/-- **A flow chart along an embedded arc** of an orbit.  Its bottom slice is tangent at the starting
point to the kernel of `l`. -/
theorem exists_flowChart_arc (hφ : IsFlowOf φ X) {x : M} {T : ℝ} (hT : 0 ≤ T)
    (hinj : InjOn (fun s => φ s x) (Icc 0 T)) (hlX : l x ![X x] ≠ 0) :
    ∃ χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M,
      (∀ y ∈ χ.source, differential (𝓡 3) (𝓡 3) χ y (X y) = EuclideanSpace.single 2 1) ∧
      (∀ t ∈ Icc 0 T, φ t x ∈ χ.source ∧ χ (φ t x) = EuclideanSpace.single 2 t) ∧
      ∀ w : Space, l x ![w] = l x ![X x] * differential (𝓡 3) (𝓡 3) χ x w 2 := by
  obtain ⟨A, hA, hAl⟩ := exists_linearEquiv_kernel_of_ne hlX
  obtain ⟨e, σ, he0, hex, heσ, hed⟩ :=
    Manifold.exists_flowBox_of_equiv hφ.contMDiff hφ.map_zero hφ.isIntegralCurve hA
  -- the parametrisation by the flow
  let F : Space → M := fun q => φ (splitHeight q).2 (σ (splitHeight q).1)
  have heF : (fun q => e (splitHeight q)) =ᶠ[𝓝 0] F := by
    have h : ∀ᶠ q in 𝓝 (0 : Space), splitHeight q ∈ e.source :=
      splitHeight.continuous.continuousAt.eventually
        (e.open_source.mem_nhds ((map_zero splitHeight).symm ▸ he0))
    filter_upwards [h] with q hq using heσ _ hq
  have hF₀ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F 0 :=
    ((splitHeight.toDiffeomorph.isLocalDiffeomorph 0).comp (K := 𝓡 3) (P := M)
      (PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ e
        ((map_zero splitHeight).symm ▸ he0))).congr_of_eventuallyEq heF.symm
  have hσ : σ 0 = x := by
    have h := heσ 0 he0
    rwa [hex, Prod.snd_zero, hφ.map_zero, Prod.fst_zero, eq_comm] at h
  have hF (t : ℝ) : F (EuclideanSpace.single 2 t) = φ t x := by
    have h : splitHeight (EuclideanSpace.single 2 t) = (0, t) :=
      Prod.ext (by ext i; fin_cases i <;> simp [splitHeight]) (by simp [splitHeight])
    change φ (splitHeight _).2 (σ (splitHeight _).1) = _
    rw [h, hσ]
  have hl (t : ℝ) := isLocalDiffeomorphAt_flow hφ hF₀ t
  -- the flow is injective near the arc
  obtain ⟨U, hU, hSU, hUi⟩ := InjOn.exists_isOpen_superset (f := F)
    (s := EuclideanSpace.single (2 : Fin 3) '' Icc (0 : ℝ) T) (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h
      rw [hF, hF] at h
      rw [hinj hs ht h])
    (isCompact_Icc.image ((PiLp.continuous_toLp 2 _).comp
      (continuous_single (A := fun _ : Fin 3 => ℝ) 2))) (by
      rintro _ ⟨t, -, rfl⟩
      exact (hl t).contMDiffAt.continuousAt)
    (by
      rintro _ ⟨t, -, rfl⟩
      obtain ⟨Φ, h₁, h₂⟩ := hl t
      exact ⟨Φ.source, Φ.open_source.mem_nhds h₁, Φ.toPartialEquiv.injOn.congr h₂.symm⟩)
  have hW : IsOpen {q | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F q} :=
    isOpen_iff_mem_nhds.2 fun p ⟨Φ, hx, hΦ⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨K, hKs, -, hKF, hK, hK'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn (hU.inter hW)
    (hUi.mono inter_subset_left) fun q hq => hq.2
  have hs {t : ℝ} (ht : t ∈ Icc 0 T) : EuclideanSpace.single 2 t ∈ K.source :=
    hKs ▸ ⟨hSU ⟨t, ht, rfl⟩, hl t⟩
  have hKt (t : ℝ) : K (EuclideanSpace.single 2 t) = φ t x := (congrFun hKF _).trans (hF t)
  have hc : K.symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    K.symm.mem_maximalAtlas_of_contMDiffOn hK' hK
  refine ⟨K.symm, hc, fun y hy => ?_, fun t ht => ⟨hKt t ▸ K.map_source (hs ht),
    hKt t ▸ K.left_inv (hs ht)⟩, fun w => ?_⟩
  · refine differential_eq_single hφ hc hy ?_
    have hp : K.symm y ∈ K.source := K.map_target hy
    have h₁ : ContinuousAt (fun s : ℝ => K.symm y + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        0 := by fun_prop
    filter_upwards [h₁.eventually (K.open_source.mem_nhds (by simpa using hp))] with s hs
    have h₂ : φ s y = K (K.symm y + s • EuclideanSpace.single 2 1) := by
      rw [← K.right_inv hy, K.left_inv hp, hKF]
      change _ = φ (splitHeight _).2 (σ (splitHeight _).1)
      rw [splitHeight_add_smul, hφ.map_add]
    rw [h₂, K.left_inv hs]
  · obtain ⟨q, rfl⟩ := (splitHeight.trans A).surjective w
    have hs₀ : EuclideanSpace.single (2 : Fin 3) (0 : ℝ) = 0 := by ext i; fin_cases i <;> simp
    have h₀ : (0 : Space) ∈ K.source := hs₀ ▸ hs (left_mem_Icc.2 hT)
    have h₁ : K 0 = x := hs₀ ▸ (hKt 0).trans (hφ.map_zero x)
    have h₂ : HasMFDerivAt (𝓡 3) (𝓡 3) K 0 (splitHeight.trans A : Space →L[ℝ] Space) := by
      have h₄ : HasMFDerivAt 𝓘(ℝ, Plane × ℝ) (𝓡 3) e (splitHeight 0)
          (A : Plane × ℝ →L[ℝ] Space) := by
        rw [map_zero, ← hed]
        exact (e.mdifferentiableAt (by simp) he0).hasMFDerivAt
      refine (h₄.comp 0 splitHeight.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq ?_
      rw [hKF]
      exact heF.symm
    have h₃ : differential (𝓡 3) (𝓡 3) K.symm x (splitHeight.trans A q) = q := by
      have h₄ := ((mdifferentiable_chart hc).mdifferentiableAt
        (h₁ ▸ K.map_source h₀)).hasMFDerivAt
      rw [← h₁] at h₄ ⊢
      have h₅ := (h₄.comp 0 h₂).congr_of_eventuallyEq
        (eventually_of_mem (K.open_source.mem_nhds h₀) fun z hz => (K.left_inv hz).symm)
      exact DFunLike.congr_fun (hasMFDerivAt_unique h₅ (hasMFDerivAt_id 0)) q
    rw [h₃, mul_comm]
    exact hAl (splitHeight q)

end FurtherProofs.TautFoliation

end
