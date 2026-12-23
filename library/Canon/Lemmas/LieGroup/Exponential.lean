/-
The one-parameter subgroups of a compact Lie group and an equivariant logarithm near the identity.
-/
import Canon.Lemmas.Gauge.AdjointDeriv
import Canon.Lemmas.Manifold.GroupODE
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The exponential map of a compact Lie group

The one-parameter subgroups `t ↦ exp (t X)` of a compact Lie group form a smooth map of `t` and
`X`.  The exponential map has a smooth inverse on a neighbourhood of the identity that is closed
under conjugation, and this logarithm is equivariant.

## Main results

* `LieGroup.exists_oneParameterSubgroups`: the one-parameter subgroups.
* `LieGroup.exists_equivariant_logarithm`: the logarithm near the identity.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The one-parameter subgroups `t ↦ exp (t X)` of a compact Lie group. -/
theorem exists_oneParameterSubgroups :
    ∃ e : ℝ × E → G, ContMDiff 𝓘(ℝ, ℝ × E) I ∞ e ∧ (∀ X, e (0, X) = 1) ∧
      (∀ t X, e (t, X) = e (1, t • X)) ∧
      (∀ X, (mfderiv 𝓘(ℝ, ℝ) I (fun t => e (t, X)) 0 (1 : ℝ) : E) = X) ∧
      ∀ (h : G) (t : ℝ) (X : E), h * e (t, X) * h⁻¹ = e (t, adjoint I G h X) := by
  obtain ⟨e, hes, he0, hed, heu⟩ := exists_rightLogDeriv_solution (I := I) (G := G)
    (fun h => (boundarylessManifold I G).isInteriorPoint' h)
    (a := fun z : ℝ × E => z.2) contDiff_snd
  have huniq : ∀ (γ : ℝ → G) (X : E), γ 0 = 1 → (∀ t, HasRightLogDerivAt I γ X t) →
      ∀ t, γ t = e (t, X) := fun γ X h0 h t => by
    rw [heu γ (-(|t| + 1)) (|t| + 1) X ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      (fun u _ => h u) t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, h0, mul_one]
  refine ⟨e, hes, he0, fun r X => ?_, fun X => ?_, fun h t X => ?_⟩
  · refine Eq.trans (by simp) (huniq (fun t => e (t * r, X)) (r • X) (by simp [he0])
      (fun t => ?_) 1)
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => e (s, X)) (t * r) _ := hed (t * r) X
    have hl : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u * r) t _ :=
      ((hasFDerivAt_id t).mul_const r).hasMFDerivAt
    refine (hd.comp t hl).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    let L : E →L[ℝ] E := mfderiv I I (fun k : G => k * e (t * r, X)) 1
    show (r • (1 : ℝ)) • L X = (1 : ℝ) • L (r • X)
    rw [map_smul, smul_eq_mul, mul_one, one_smul]
  · have hd : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => e (s, X)) 0 _ := hed 0 X
    rw [hd.mfderiv]
    show (1 : ℝ) • @id E (rightTranslate I (e (0, X)) X) = X
    rw [one_smul, he0, rightTranslate, show (fun k : G => k * 1) = id from funext mul_one,
      mfderiv_id]
    rfl
  · let F : G → G := fun k => h * k * h⁻¹
    have hF : ContMDiff I I ∞ F := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    refine huniq (fun s => F (e (s, X))) (adjoint I G h X) (by simp [F, he0]) (fun t => ?_) t
    have hR : ∀ b x : G, MDifferentiableAt I I (fun k : G => k * b) x := fun b x =>
      mdifferentiableAt_mul_right b x
    have e1 := mfderiv_comp_apply_of_eq (g := F) (f := fun k : G => k * e (t, X)) (1 : G)
      (hF.mdifferentiableAt (by simp)) (hR _ _) (one_mul _) X
    have e2 := mfderiv_comp_apply_of_eq (g := fun k : G => k * F (e (t, X))) (f := F) (1 : G)
      (hR _ (1 : G)) (hF.mdifferentiableAt (by simp)) (by simp [F]) X
    rw [show F ∘ (fun k : G => k * e (t, X)) = (fun k : G => k * F (e (t, X))) ∘ F from
      funext fun k => by simp only [F, Function.comp_apply]; group] at e1
    refine ((hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hed t X)).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
    let L : E →L[ℝ] E := mfderiv I I F (e (t, X))
    show L ((1 : ℝ) • @id E (rightTranslate I (e (t, X)) X)) =
      (1 : ℝ) • @id E (rightTranslate I (F (e (t, X))) (adjoint I G h X))
    rw [one_smul, one_smul]
    exact e1.symm.trans e2

/-- **The logarithm near the identity.**  On a neighbourhood `U` of the identity of a compact Lie
group, closed under conjugation, the exponential map `X ↦ e (1, X)` has a smooth inverse, which
turns conjugation by `h` into the adjoint action of `h`. -/
theorem exists_equivariant_logarithm :
    ∃ (e : ℝ × E → G) (U : Set G) (log : G → E), ContMDiff 𝓘(ℝ, ℝ × E) I ∞ e ∧
      (∀ X, e (0, X) = 1) ∧ (∀ (h : G) t X, h * e (t, X) * h⁻¹ = e (t, adjoint I G h X)) ∧
      IsOpen U ∧ 1 ∈ U ∧ ContMDiffOn I 𝓘(ℝ, E) ∞ log U ∧
      ∀ g ∈ U, e (1, log g) = g ∧ ∀ h : G, log (h * g * h⁻¹) = adjoint I G h (log g) := by
  obtain ⟨e, hes, he0, hesc, hed, heh⟩ := exists_oneParameterSubgroups I G
  let F : E → G := fun X => e (1, X)
  have hF : ContMDiff 𝓘(ℝ, E) I ∞ F := hes.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hF0 : F 0 = 1 := by simpa [he0] using (hesc 0 0).symm
  have hid : ∀ X : E, (mfderiv 𝓘(ℝ, E) I F 0 X : E) = X := fun X => by
    have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => r • X) 0
        (ContinuousLinearMap.toSpanSingleton ℝ X) :=
      (ContinuousLinearMap.toSpanSingleton ℝ X).hasFDerivAt.hasMFDerivAt
    have h1 := mfderiv_comp_apply_of_eq (g := F) (f := fun r : ℝ => r • X) (0 : ℝ)
      (hF.mdifferentiableAt (by simp)) hline.mdifferentiableAt (zero_smul ℝ X) (1 : ℝ)
    rw [show F ∘ (fun r : ℝ => r • X) = fun r => e (r, X) from
      funext fun r => (hesc r X).symm, hline.mfderiv] at h1
    have h2 : (ContinuousLinearMap.toSpanSingleton ℝ X : ℝ →L[ℝ] E) (1 : ℝ) = X := by simp
    exact (congrArg (fun Y : E => (mfderiv 𝓘(ℝ, E) I F 0 Y : E)) h2).symm.trans
      (h1.symm.trans (hed X))
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ F 0 :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun _ => hF.contMDiffAt)
      ⟨fun X Y h => (hid X).symm.trans (h.trans (hid Y)), fun X => ⟨X, hid X⟩⟩
  obtain ⟨Φ, hΦ0, hΦ⟩ := hloc
  have hAd : Continuous fun z : E × G => @id E (adjoint I G z.2 z.1) :=
    (contMDiff_adjoint_apply I (G := G)).continuous.comp continuous_swap
  let V : Set E := {X | ∀ h : G, @id E (adjoint I G h X) ∈ Φ.source}
  have hVo : IsOpen V := isOpen_iff_mem_nhds.2 fun X hX =>
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := X) fun h _ =>
      hAd.continuousAt.eventually (Φ.open_source.mem_nhds (hX h))).mono fun Y hY h => hY h trivial
  have hVs : V ⊆ Φ.source := fun X hX => by
    have h1 : (mfderiv I I (fun g : G => 1 * g * 1⁻¹) 1 X : E) ∈ Φ.source := hX 1
    rwa [show (fun g : G => 1 * g * 1⁻¹) = id from funext fun g => by simp, mfderiv_id] at h1
  refine ⟨e, Φ '' V, Φ.symm, hes, he0, heh, ?_, ?_, ?_, ?_⟩
  · exact Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hVo hVs
  · exact ⟨0, fun h => (map_zero (adjoint I G h)).symm ▸ hΦ0, (hΦ hΦ0).symm.trans hF0⟩
  · exact Φ.contMDiffOn_invFun.mono (image_subset_iff.2 fun X hX => Φ.map_source (hVs hX))
  · rintro _ ⟨X, hX, rfl⟩
    have hl : ∀ Y ∈ Φ.source, Φ.symm (Φ Y) = Y := fun Y hY => Φ.left_inv hY
    refine ⟨?_, fun h => ?_⟩
    · rw [hl X (hVs hX)]
      exact hΦ (hVs hX)
    · rw [hl X (hVs hX), ← hΦ (hVs hX)]
      show Φ.symm (h * e (1, X) * h⁻¹) = _
      rw [heh]
      exact (congrArg Φ.symm (hΦ (hX h))).trans (hl _ (hX h))

end LieGroup
