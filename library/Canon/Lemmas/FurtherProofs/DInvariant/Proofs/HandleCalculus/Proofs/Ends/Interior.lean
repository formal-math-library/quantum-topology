import Canon.Bordism.Category
import Canon.Bridge.Proofs.Heegaard.Tunnel.GluedCut
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Bridge.Proofs.Sutured.EndFlow.InteriorModel

/-!
# The interior of a bordism has standard ends

The interior of a bordism is a manifold without boundary.  An adapted Morse function composed
with `s ↦ log s - log (1 - s)` is a proper Morse function on it, so it gives standard ends.  All
collared heights of the bordism agree near the two ends, so for the ends of one of them every
adapted collared height gives a tame Morse function.  The standard field is the coordinate field
of `log s - log (1 - s)` on the two collars, so it is determined near the ends and is carried
along by every diffeomorphism which respects the collars.

## Main results

* `FurtherProofs.DInvariant.HandleCalculus.isNondegenerateCriticalPoint_comp_of_deriv_ne_zero`:
  post-composition;
* `FurtherProofs.DInvariant.BordismB.exists_interior`: the interior as a manifold charted over `ℝ
  ^ (m + 1)`; -/

noncomputable section

open Set Filter Function Topology Canon

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.HandleCalculus

/-- The coordinate `log s - log (1 - s)` of the open unit interval. -/
def endCoord (s : ℝ) : ℝ := Real.log s - Real.log (1 - s)

/-- The coordinate of the interval is smooth. -/
theorem contDiffOn_endCoord : ContDiffOn ℝ ∞ endCoord (Ioo 0 1) :=
  (contDiff_id.contDiffOn.log fun _ hs => hs.1.ne').sub
    ((contDiff_const.sub contDiff_id).contDiffOn.log fun _ hs => (sub_pos.2 hs.2).ne')

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {f : X → ℝ} {g : ℝ → ℝ} {x : X}

/-- Composing with a function of non-zero derivative keeps the critical points. -/
theorem isCriticalPoint_comp_of_deriv_ne_zero (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hg : DifferentiableAt ℝ g (f x)) (h' : deriv g (f x) ≠ 0) :
    IsCriticalPoint I (g ∘ f) x ↔ IsCriticalPoint I f x := by
  have h : mfderiv I 𝓘(ℝ, ℝ) (g ∘ f) x =
      (fderiv ℝ g (f x)).comp (mfderiv I 𝓘(ℝ, ℝ) f x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x hg.mdifferentiableAt hf
  refine ⟨fun hc => ⟨hf, ?_⟩, fun hc => ⟨hg.mdifferentiableAt.comp x hf, ?_⟩⟩
  · have hw : ∀ w : ℝ, fderiv ℝ g (f x) w = 0 → w = 0 := fun w hw => by
      rw [fderiv_eq_smul_deriv, smul_eq_mul] at hw
      exact (mul_eq_zero.1 hw).resolve_right h'
    exact ContinuousLinearMap.ext fun v =>
      hw _ ((DFunLike.congr_fun h v).symm.trans (DFunLike.congr_fun hc.2 v))
  · rw [h, hc.2]
    exact ContinuousLinearMap.comp_zero _

/-- Composing with a function of non-zero derivative keeps the non-degeneracy. -/
theorem isNondegenerateCriticalPoint_comp_of_deriv_ne_zero
    (hg : ContDiffAt ℝ 2 g (f x)) (h' : deriv g (f x) ≠ 0)
    (hx : IsNondegenerateCriticalPoint I f x) :
    IsNondegenerateCriticalPoint I (g ∘ f) x := by
  obtain ⟨hi, hf, hc, hnd⟩ := hx
  refine ⟨hi, hg.contMDiffAt.comp x hf, (isCriticalPoint_comp_of_deriv_ne_zero
    (hf.mdifferentiableAt (by simp)) (hg.differentiableAt (by simp)) h').2 hc, fun u hu => ?_⟩
  set φ := f ∘ (extChartAt I x).symm
  set p := extChartAt I x x
  have hφp : φ p = f x := by simp [φ, p]
  have hφ : ContDiffAt ℝ 2 φ p := by
    have h := (contMDiffAt_iff.1 hf).2
    simp only [extChartAt_self_eq] at h
    exact h.contDiffAt (range_mem_nhds_isInteriorPoint hi)
  have h0 : fderiv ℝ φ p = 0 :=
    (isCriticalPoint_iff_fderiv_eq_zero hi (hf.mdifferentiableAt (by simp))).1 hc
  have hev : fderiv ℝ (g ∘ φ) =ᶠ[𝓝 p] fun y => deriv g (φ y) • fderiv ℝ φ y := by
    filter_upwards [hφ.eventually (by simp),
      hφ.continuousAt.eventually (hφp ▸ hg.eventually (by simp))] with y hy hgy
    refine (fderiv_comp y (hgy.differentiableAt (by simp)) (hy.differentiableAt (by simp))).trans ?_
    ext v
    rw [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_apply, smul_eq_mul, smul_eq_mul,
      mul_comm]
  have hdg : DifferentiableAt ℝ (fun y => deriv g (φ y)) p :=
    ((((hφp ▸ hg : ContDiffAt ℝ 2 g (φ p)).fderiv_right (m := 1) le_rfl).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).comp p (hφ.of_le one_le_two)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  refine hnd u fun v => ?_
  have huv := hu v
  simp only [chartHessian, Function.comp_assoc] at huv ⊢
  change fderiv ℝ (fderiv ℝ (g ∘ φ)) p u v = 0 at huv
  rw [hev.fderiv_eq, fderiv_fun_smul hdg hd2, h0] at huv
  simp [hφp, h'] at huv
  exact huv

end FurtherProofs.DInvariant.HandleCalculus

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

open HandleCalculus

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} (W : BordismB M N)

/-- **The interior.**  The interior of a bordism is a σ-compact manifold charted over
`ℝ ^ (m + 1)`. -/
theorem exists_interior : ∃ (U : Type) (_ : TopologicalSpace U) (_ : T2Space U)
    (_ : SigmaCompactSpace U) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U)
    (_ : IsManifold (𝓡 (m + 1)) ∞ U) (ι : U → W.carrier),
    IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι ∧ IsOpenEmbedding ι ∧
      range ι = (𝓡∂ (m + 1)).interior W.carrier := by
  obtain ⟨U, _, _, _, _, ι, hι, he, hr⟩ := exists_interiorManifold (𝓡∂ (m + 1)) W.carrier
  have : SecondCountableTopology (EuclideanHalfSpace (m + 1)) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ x 0})
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (m + 1)) W.carrier
  have := he.toIsEmbedding.secondCountableTopology
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 (m + 1)) (M := U)
  exact ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, hι, he,
    hr⟩

variable {W} {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U]
  [IsManifold (𝓡 (m + 1)) ∞ U] {ι : U → W.carrier}

/-- The coordinate of the interval reflected. -/
theorem endCoord_one_sub (s : ℝ) : endCoord (1 - s) = -endCoord s := by
  rw [endCoord, endCoord, sub_sub_cancel, neg_sub]

/-- The logistic function inverts the coordinate of the interval. -/
theorem endCoord_sigmoid (t : ℝ) : endCoord (Real.sigmoid t) = t := by
  have h : 1 - Real.sigmoid t = Real.exp (-t) * Real.sigmoid t := by
    rw [Real.sigmoid_def]
    field_simp
    ring
  rw [endCoord, h, Real.log_mul (Real.exp_pos _).ne' (Real.sigmoid_pos t).ne', Real.log_exp]
  ring

/-- The coordinate of the interval inverts the logistic function. -/
theorem sigmoid_endCoord {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : Real.sigmoid (endCoord s) = s := by
  rw [Real.sigmoid_def, endCoord, neg_sub, Real.exp_sub, Real.exp_log (sub_pos.2 hs.2),
    Real.exp_log hs.1, one_add_div hs.1.ne', add_sub_cancel, inv_div, div_one]

/-- The unit field of the line, on the product with a manifold, is smooth. -/
theorem contMDiff_lineField (L : Type) [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L] :
    ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)).tangent ∞
      fun q : ℝ × L => (⟨q, ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))⟩ :
        TangentBundle (𝓘(ℝ).prod (𝓡 m)) (ℝ × L)) := by
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ => (1 : ℝ))).2 contDiff_const
  exact contMDiff_equivTangentBundleProd_symm.comp ((h1.comp contMDiff_fst).prodMk
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 m) : L → Type _)).comp contMDiff_snd))

/-- The pullback of the unit field of the line along a local diffeomorphism: it is smooth, goes
to the unit field, and a function which is the first coordinate increases along it at rate
one. -/
theorem mpullback_lineField {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L] {ρ : U → ℝ × L}
    {h : U → ℝ} {u : U} (hρ : IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ∞ ρ u)
    (hh : h =ᶠ[𝓝 u] fun v => (ρ v).1) :
    ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)).tangent ∞ (fun v =>
        (⟨v, VectorField.mpullback (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ
          (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) v⟩ :
            TangentBundle (𝓡 (m + 1)) U)) u ∧
      mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u
        (VectorField.mpullback (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ
          (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) u) = ((1 : ℝ), 0) ∧
      differential (𝓡 (m + 1)) 𝓘(ℝ, ℝ) h u
        (VectorField.mpullback (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ
          (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) u) = 1 := by
  have hinv : (mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u).IsInvertible :=
    ⟨hρ.mfderivToContinuousLinearEquiv (by simp),
      IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hρ (by simp)⟩
  have happ : mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ u
        (VectorField.mpullback (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ
          (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) u) = ((1 : ℝ), 0) :=
    hinv.self_apply_inverse _
  refine ⟨?_, happ, ?_⟩
  · have h1 : ContMDiffWithinAt (𝓘(ℝ).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)).tangent ∞
        (fun q : ℝ × L => (⟨q, ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))⟩ :
          TangentBundle (𝓘(ℝ).prod (𝓡 m)) (ℝ × L))) univ (ρ u) :=
      (contMDiff_lineField L _).contMDiffWithinAt
    have h2 := ContMDiffWithinAt.mpullback_vectorField_preimage h1 hρ.contMDiffAt hinv (by simp)
    rw [preimage_univ] at h2
    exact h2
  · rw [differential, hh.mfderiv_eq]
    have hd := hρ.mdifferentiableAt (by simp)
    rw [show (fun v => (ρ v).1) = Prod.fst ∘ ρ from rfl,
      mfderiv_comp u mdifferentiableAt_fst hd, mfderiv_fst]
    exact congrArg Prod.fst happ

end FurtherProofs.DInvariant.BordismB

end
