/-
The Laplace equation for a connection whose covariant derivative bounds functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.KernelFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Gain
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.StrongSolution

/-!
# Solutions of the Laplace equation

Let `A` be a connection whose covariant derivative bounds the twisted test functions in `L²`.  The
Laplace equation with a twisted test function on the right has a weak solution by the Riesz
representation.  It is smooth: its covariant derivative solves an elliptic equation of first order,
whose right side has as many derivatives as the solution.

## Main results

* `FurtherProofs.PropertyP.IsCovariantJet.exists_contMDiff`: weak solutions are smooth.
* `FurtherProofs.PropertyP.HasGap.exists_covLaplacian_eq`: smooth solutions with finite energy.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}
  {C : ℝ≥0} {r : M → ℍ[ℝ]} {τ : M → ℝ}

/-- The bracket with a smooth function preserves the local classes. -/
private theorem memLoc_lie {k : ℕ} {a f : M → ℍ[ℝ]} (ha : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ a)
    (hf : MemLocFrameL2Sobolev he k f) : MemLocFrameL2Sobolev he k fun x => ⁅a x, f x⁆ :=
  hf.clm_field (A := fun x => ContinuousLinearMap.mul ℝ ℍ[ℝ] (a x) -
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (a x))
    (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp_contMDiff ha).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.comp_contMDiff ha))

/-- A form is of a local class if its components are. -/
private theorem memLoc_form {k : ℕ} {f : M → FormSpace}
    (hf : ∀ i, MemLocFrameL2Sobolev he k fun x => f x i) : MemLocFrameL2Sobolev he k f := by
  refine (memLocFrameL2Sobolev_sum Finset.univ fun i _ => (hf i).clm_comp
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℍ[ℝ]) i)).congr_ae (ae_of_all _ fun x => ?_)
  ext j : 1
  simp [Finset.sum_apply]

/-- Inner products with continuous functions with compact support. -/
private theorem integrable_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {f g : M → V} (hf : MemLocFrameL2Sobolev he 0 f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : Integrable (fun x => ⟪f x, g x⟫) (frameVolume e) :=
  have := isLocallyFiniteMeasure_frameVolume he
  ((convergesLocally_const hf.locallyIntegrable).tendsto_integral (L := fun x => innerSL ℝ (g x))
    ((innerSL ℝ).continuous.comp hg) (hgc.comp_left (map_zero _))).1.congr
      (ae_of_all _ fun _ => real_inner_comm _ _)

/-- The equation of first order for the covariant derivative of a weak solution. -/
private theorem isWeakSolution_deriv {η : M → ℍ[ℝ]} {ζ : M → FormSpace}
    (h : IsCovariantJet he q A η ζ) (hA : IsConnection I q A) (hr : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ r)
    (hη : MemLocFrameL2Sobolev he 0 η) (hζ : MemLocFrameL2Sobolev he 0 ζ)
    (hdiv : ∀ ψ : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → HasCompactSupport ψ →
      ∫ x, ⟪ζ x, covForm e A ψ x⟫ ∂frameVolume e = -∫ x, ⟪r x, ψ x⟫ ∂frameVolume e) :
    IsWeakSolution he deformationSymbol ζ fun x =>
      (WithLp.toLp 2 (Fin.cons (r x) fun i => ⁅selfDualCurvature he A i x, η x⁆) : FormSpace) -
        deformationPotential he A x (ζ x) := fun ψ hψ hψc => by
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := frameVolume e
  set p : FormSpace →L[ℝ] ℍ[ℝ] := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0
  have hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ψ x 0 := p.contDiff.comp_contMDiff hψ
  have hpc : HasCompactSupport fun x => ψ x 0 := hψc.comp_left (g := fun a : FormSpace => a 0) rfl
  have h1 := isWeakSolution_covDeriv (fun i => (hA i).1) h.isLocalJet ψ hψ hψc
  have h2 := hdiv _ hp hpc
  have e1 : ∀ x, ⟪(WithLp.toLp 2 (Fin.cons (r x) fun i => ⁅selfDualCurvature he A i x, η x⁆) :
        FormSpace) - deformationPotential he A x (ζ x), ψ x⟫ =
      ⟪(WithLp.toLp 2 (Fin.cons 0 fun i => ⁅selfDualCurvature he A i x, η x⁆) : FormSpace) -
        selfDualPart (deformationPotential he A x (ζ x)), ψ x⟫ +
        (⟪r x, ψ x 0⟫ - ⟪deformationPotential he A x (ζ x) 0, ψ x 0⟫) := fun x => by
    rw [inner_eq_add_selfDualPart, map_sub, ← inner_sub_left, add_comm]
    rfl
  have e2 : ∀ x, ∑ k, ⟪deformationSymbol k (ζ x), frameDeriv e k ψ x +
        frameDivergence he k x • ψ x⟫ =
      ∑ k, ⟪(selfDualPart ∘L deformationSymbol k) (ζ x), frameDeriv e k ψ x +
        frameDivergence he k x • ψ x⟫ + (⟪ζ x, covForm e A (fun x => ψ x 0) x⟫ +
          ⟪deformationPotential he A x (ζ x) 0, ψ x 0⟫) := fun x => by
    have h3 : ∀ k, frameDeriv e k (fun y => ψ y 0) x = frameDeriv e k ψ x 0 := fun k =>
      frameDeriv_clm_apply e k p (hψ.mdifferentiableAt (by simp))
    rw [PiLp.inner_apply, deformationPotential_apply_zero, sum_inner, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (inner_eq_add_selfDualPart _ _).trans ((add_comm _ _).trans (congrArg₂ _ rfl ?_))
    rw [covForm_apply, h3, PiLp.add_apply, PiLp.smul_apply, deformationSymbol_apply_zero,
      inner_add_right, inner_add_right, inner_add_left, inner_lie_left ((hA k).2.1 x),
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hP := hζ.clm_field (contMDiff_deformationPotential he fun i => (hA i).1)
  have i1 := integrable_inner ((memLoc_form (f := fun x => (WithLp.toLp 2 (Fin.cons 0 fun i =>
    ⁅selfDualCurvature he A i x, η x⁆) : FormSpace)) (Fin.cases
      (memLocFrameL2Sobolev_of_contMDiff he 0 contMDiff_const) fun i => memLoc_lie
        ((contMDiff_curvature he (fun i => (hA i).1) _ _).add
          (contMDiff_curvature he (fun i => (hA i).1) _ _)) hη)).sub (hP.clm_comp selfDualPart))
            hψ.continuous hψc
  have i2 := integrable_inner (memLocFrameL2Sobolev_of_contMDiff he 0 hr) hp.continuous hpc
  have i3 : Integrable (fun x => ⟪deformationPotential he A x (ζ x) 0, ψ x 0⟫) μ :=
    integrable_inner (hP.clm_comp p) hp.continuous hpc
  have i4 : Integrable (fun x => ∑ k, ⟪(selfDualPart ∘L deformationSymbol k) (ζ x),
      frameDeriv e k ψ x + frameDivergence he k x • ψ x⟫) μ :=
    integrable_finsetSum Finset.univ fun k _ => integrable_inner
      (hζ.clm_comp (selfDualPart ∘L deformationSymbol k)) ((continuous_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous hψ (by simp)).add
          ((continuous_frameDivergence he k).smul hψ.continuous))
      (HasCompactSupport.intro hψc fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e k hx,
          smul_zero, add_zero])
  have i5 := integrable_inner hζ (continuous_covForm he (fun i => (hA i).1.continuous) hp)
    (hasCompactSupport_covForm A hpc)
  have i6 : Integrable (fun x => ⟪r x, ψ x 0⟫ - ⟪deformationPotential he A x (ζ x) 0, ψ x 0⟫) μ :=
    i2.sub i3
  simp only [e1, e2]
  rw [integral_add i1 i6, integral_sub i2 i3, integral_add i4 (i5.fun_add i3),
    integral_add i5 i3, h1, h2]
  ring

/-- **Weak solutions of the Laplace equation are smooth.** -/
theorem IsCovariantJet.exists_contMDiff {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hτ : IsExhaustion e τ)
    {η : M → ℍ[ℝ]} {ζ : M → FormSpace}
    (h : IsCovariantJet he q A η ζ) (hA : IsConnection I q A) (hr : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ r)
    (hdiv : ∀ ψ : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → HasCompactSupport ψ →
      ∫ x, ⟪ζ x, covForm e A ψ x⟫ ∂frameVolume e = -∫ x, ⟪r x, ψ x⟫ ∂frameVolume e) :
    ∃ f : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f ∧ η =ᵐ[frameVolume e] f := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨η, fun x => hM.elim x, ae_eq_refl _⟩
  have hE : Module.finrank ℝ E = 4 := by
    have h1 := Module.finrank_eq_card_basis (he.toBasisAt (mem_univ x₀))
    rwa [Fintype.card_fin] at h1
  have hA' := fun i => (hA i).1
  have hη : MemLocFrameL2Sobolev he 0 η := fun θ hθ hθc =>
    memLp_smul_of_restrict (fun K _ => h.memLp.restrict K) hθ.continuous hθc
  have hζ : MemLocFrameL2Sobolev he 0 ζ := fun θ hθ hθc =>
    memLp_smul_of_restrict (fun K _ => h.memLp_deriv.restrict K) hθ.continuous hθc
  have key : ∀ k, MemLocFrameL2Sobolev he k η ∧ MemLocFrameL2Sobolev he k ζ := fun k => by
    induction k with
    | zero => exact ⟨hη, hζ⟩
    | succ k ih =>
      refine ⟨MemLocFrameL2Sobolev.succ_of_isWeakFrameDeriv hη hη.locallyIntegrable
        h.isLocalJet.isWeakFrameDeriv fun i => (ih.2.clm_comp (PiLp.proj (𝕜 := ℝ) 2
          (fun _ : Fin 4 => ℍ[ℝ]) i)).sub (memLoc_lie (hA' i) ih.1), ?_⟩
      have h0 : ∀ k, MemLocFrameL2Sobolev he k fun _ : M => (0 : FormSpace) := fun k =>
        memLocFrameL2Sobolev_of_contMDiff he k contMDiff_const
      refine memLocFrameL2Sobolev_succ_of_isWeakSolution hE (Z := fun _ => 0) (B := 0)
        (v := fun _ => 0) (γ := deformationSymbol) contMDiff_const
        (memLocFrameL2Sobolev_one_of_forall (fun f g hf hg hfg => ?_) (h0 0)) (h0 _) hζ
        ((memLoc_form (f := fun x => (WithLp.toLp 2 (Fin.cons (r x) fun i =>
          ⁅selfDualCurvature he A i x, η x⁆) : FormSpace)) (Fin.cases
            (memLocFrameL2Sobolev_of_contMDiff he _ hr) fun i => memLoc_lie
              ((contMDiff_curvature he hA' _ _).add (contMDiff_curvature he hA' _ _)) ih.1)).sub
          (ih.2.clm_field (contMDiff_deformationPotential he hA'))) ?_
      · obtain ⟨J, hJ, -⟩ := IsWeakSolution.exists_jet hτ isDiracSymbol_deformationSymbol
          hN (hfg.congr (ae_eq_refl _)
            (ae_of_all _ fun x => sub_zero (g x))) hf hg
        exact ⟨hf, fun i x => (J.1 x).2 i, fun i => ⟨(J.2 i).congr
          ((SeibergWitten.coeFn_jetValue he J).symm.trans hJ) (ae_eq_refl _),
            ((ContinuousLinearMap.proj i : (Fin 4 → FormSpace) →L[ℝ] FormSpace).comp
              (ContinuousLinearMap.snd ℝ FormSpace (Fin 4 → FormSpace))).comp_memLp'
                (Lp.memLp J.1)⟩⟩
      · exact (isWeakSolution_deriv h hA hr hη hζ hdiv).congr (ae_eq_refl _)
          (ae_of_all _ fun x => by simp)
  exact exists_contMDiff_ae_eq_of_forall_memLocFrameL2Sobolev he fun k => (key k).1

variable [Fintype G]

/-- **Weak solutions of the Laplace equation.** -/
theorem HasGap.exists_isCovariantJet (hC : HasGap (I := I) e q A C) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (hA : IsConnection I q A) (hr : MemLp r 2 (frameVolume e)) :
    ∃ (η : M → ℍ[ℝ]) (ζ : M → FormSpace), IsCovariantJet he q A η ζ ∧ ∀ φ, IsTwistedTest I q φ →
      ∫ x, ⟪ζ x, covForm e A φ x⟫ ∂frameVolume e = -∫ x, ⟪r x, φ x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := frameVolume e
  have h1 : ∀ {φ : M → ℍ[ℝ]}, IsTwistedTest I q φ → MemLp φ 2 μ := fun hφ =>
    hφ.contMDiff.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport
  have h2 : ∀ {φ : M → ℍ[ℝ]}, IsTwistedTest I q φ → MemLp (covForm e A φ) 2 μ := fun hφ =>
    memLp_covForm he (fun i => (hA i).1.continuous) hφ.contMDiff hφ.hasCompactSupport 2
  let S : Submodule ℝ (M → ℍ[ℝ]) :=
    { carrier := {φ | IsTwistedTest I q φ}
      add_mem' := fun h h' => h.add h'
      zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero, fun _ => rfl, isTwisted_zero⟩
      smul_mem' := fun c _ h => h.smul c }
  let V : S →ₗ[ℝ] Lp ℍ[ℝ] 2 μ :=
    { toFun := fun φ => (h1 φ.2).toLp φ
      map_add' := fun φ ψ => MemLp.toLp_add (h1 φ.2) (h1 ψ.2)
      map_smul' := fun c φ => MemLp.toLp_const_smul c (h1 φ.2) }
  let D : S →ₗ[ℝ] Lp FormSpace 2 μ :=
    { toFun := fun φ => (h2 φ.2).toLp (covForm e A φ)
      map_add' := fun φ ψ => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_eq (covForm_add A φ.2.contMDiff ψ.2.contMDiff))
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_eq (covForm_smul A φ.2.contMDiff c)) }
  have h3 : ∃ K : ℝ, ∀ φ, ‖(innerₛₗ ℝ (-hr.toLp r) ∘ₗ V) φ‖ ≤ K * ‖D φ‖ := by
    refine ⟨‖-hr.toLp r‖ * C, fun φ =>
      (norm_inner_le_norm (𝕜 := ℝ) (-hr.toLp r) (V φ)).trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (h2 φ.2).eLpNorm_ne_top)
      (hC φ φ.2)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h4
    rwa [← Lp.norm_toLp _ (h1 φ.2), ← Lp.norm_toLp _ (h2 φ.2)] at h4
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq _ ((innerₛₗ ℝ (-hr.toLp r) ∘ₗ V).compLeftInverse D)
  set b := (InnerProductSpace.toDual ℝ (Lp FormSpace 2 μ)).symm g
  obtain ⟨η, ζ, hη, -, hζ, -⟩ := exists_covariantProjection ht he hA hC (Lp.memLp b)
  refine ⟨η, ζ, hη, fun φ hφ => ?_⟩
  have h4 : ⟪b, D ⟨φ, hφ⟩⟫ = -⟪hr.toLp r, V ⟨φ, hφ⟩⟫ := by
    rw [InnerProductSpace.toDual_symm_apply, ← inner_neg_left]
    exact (hg ⟨_, _, rfl⟩).trans (LinearMap.compLeftInverse_apply_of_bdd _ _ h3 _ _ rfl)
  have h5 := hζ φ hφ
  simp only [inner_sub_left] at h5
  rw [integral_sub (integrable_inner_of_memLp (Lp.memLp b) (h2 hφ))
    (integrable_inner_of_memLp hη.memLp_deriv (h2 hφ)), sub_eq_zero] at h5
  rw [← h5]
  rw [L2.inner_def, L2.inner_def] at h4
  refine Eq.trans (integral_congr_ae ?_) (h4.trans (congrArg _ (integral_congr_ae ?_)))
  · filter_upwards [(h2 hφ).coeFn_toLp] with x hx
    exact congrArg _ hx.symm
  · filter_upwards [hr.coeFn_toLp, (h1 hφ).coeFn_toLp] with x hx hx'
    exact congrArg₂ _ hx hx'

/-- The equation for the twisted test functions is the one for all test functions. -/
theorem IsTwist.integral_inner_covForm_eq (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsConnection I q A) {ζ : M → FormSpace} (hζ : IsCarried (twistForm q) imaginaryForms ζ)
    (hζ2 : MemLp ζ 2 (frameVolume e)) (hr : IsTwistedTest I q r)
    (h : ∀ φ, IsTwistedTest I q φ →
      ∫ x, ⟪ζ x, covForm e A φ x⟫ ∂frameVolume e = -∫ x, ⟪r x, φ x⟫ ∂frameVolume e)
    {ψ : M → ℍ[ℝ]} (hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ⟪ζ x, covForm e A ψ x⟫ ∂frameVolume e = -∫ x, ⟪r x, ψ x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hi := ht.isIsometricAction_twistValue
  have hav := average_starProjection (M := M) hi ψ
  have hcar := isCarried_twistAverage (M := M) hi ψ
  have hφ : IsTwistedTest I q (twistAverage (twistValue q) (ℝ ∙ (1 : ℍ[ℝ]))ᗮ ψ) :=
    ⟨hav ▸ ht.contMDiff_average hψ, hav ▸ ht.hasCompactSupport_average hψc,
      fun x => mem_orthogonal_one.1 (hcar.mem x), hcar.smul⟩
  have key : ∀ {f w : M → ℍ[ℝ]}, IsCarried (twistValue q) (ℝ ∙ (1 : ℍ[ℝ]))ᗮ w →
      MemLp f 2 (frameVolume e) → MemLp w 2 (frameVolume e) →
      ∫ x, ⟪w x, twistAverage (twistValue q) (ℝ ∙ (1 : ℍ[ℝ]))ᗮ f x⟫ ∂frameVolume e =
        ∫ x, ⟪w x, f x⟫ ∂frameVolume e := fun hw hf hw2 => by
    simpa only [real_inner_comm] using
      ht.integral_inner_twistAverage hi hw (integrable_inner_of_memLp hf hw2)
  have hsum : ∀ {φ : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ → HasCompactSupport φ →
      ∫ x, ⟪ζ x, covForm e A φ x⟫ ∂frameVolume e =
        ∑ i, ∫ x, ⟪ζ x i, covDeriv e A φ i x⟫ ∂frameVolume e := fun hφ hφc => by
    simp only [PiLp.inner_apply]
    exact integral_finsetSum _ fun i _ => integrable_inner_of_memLp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp_memLp' hζ2)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp_memLp'
        (memLp_covForm he (fun i => (hA i).1.continuous) hφ hφc 2))
  have h1 := h _ hφ
  rw [hsum hφ.contMDiff hφ.hasCompactSupport, key ⟨fun x => mem_orthogonal_one.2 (hr.re_eq_zero x),
    hr.isTwisted⟩ (hψ.continuous.memLp_of_hasCompactSupport hψc)
      (hr.contMDiff.continuous.memLp_of_hasCompactSupport hr.hasCompactSupport)] at h1
  rw [← h1, hsum hψ hψc]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ht.covDeriv_twistAverage (fun i => (hA i).2.2) hψ]
  refine (key ⟨fun x => mem_orthogonal_one.2 (hζ.mem x i), fun g x => ?_⟩ ?_ ?_).symm
  · exact congrArg (fun a : FormSpace => a i) (hζ.smul g x)
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp_memLp'
      (memLp_covForm he (fun i => (hA i).1.continuous) hψ hψc 2)
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp_memLp' hζ2

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- The covariant divergence of a smooth form is smooth. -/
theorem contMDiff_covDivergence (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) {a : Fin 4 → M → ℍ[ℝ]}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (covDivergence he A a) := by
  have := FiniteDimensional.complete ℝ E
  refine ContMDiff.sum fun i _ => ((contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i) (ha i)).add ?_).add
      ((contDiff_mul.comp_contMDiff ((hA i).prodMk_space (ha i))).sub
        (contDiff_mul.comp_contMDiff ((ha i).prodMk_space (hA i))))
  simp only [frameDivergence]
  exact (ContMDiff.sum fun k _ => contMDiff_structureFunction he _ _ _).smul (ha i)

omit [Fintype G] in
/-- The covariant divergence by parts. -/
theorem integral_inner_covDivergence (hA : IsConnection I q A) {a : Fin 4 → M → ℍ[ℝ]}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) {ψ : M → ℍ[ℝ]} (hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
    (hψc : HasCompactSupport ψ) : ∫ x, ⟪covDivergence he A a x, ψ x⟫ ∂frameVolume e =
      -∫ x, ∑ i, ⟪a i x, covDeriv e A ψ i x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hX : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => ⟪a i x, ψ x⟫ := fun i =>
    (contDiff_inner (𝕜 := ℝ)).comp_contMDiff ((ha i).prodMk_space hψ)
  have hXc : ∀ i, HasCompactSupport fun x => ⟪a i x, ψ x⟫ := fun i =>
    hψc.mono fun x hx h0 => hx (by simp [h0])
  have h1 : ∀ x, ⟪covDivergence he A a x, ψ x⟫ =
      ∑ i, (frameDeriv e i (fun y => ⟪a i y, ψ y⟫) x + frameDivergence he i x • ⟪a i x, ψ x⟫) -
        ∑ i, ⟪a i x, covDeriv e A ψ i x⟫ := fun x => by
    rw [covDivergence, sum_inner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frameDeriv_fun_inner ((hA i).2.1 x) ((ha i).mdifferentiableAt (by simp))
      (hψ.mdifferentiableAt (by simp)), covDeriv, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, smul_eq_mul]
    ring
  have i1 := fun i => integrable_frameDeriv_add_frameDivergence_smul he i
    ((hX i).of_le (by simp)) (hXc i)
  have i2 : ∀ i, Integrable (fun x => ⟪a i x, covDeriv e A ψ i x⟫) (frameVolume e) := fun i =>
    ((ha i).continuous.inner (contMDiff_covDeriv he (fun i => (hA i).1) hψ
      i).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_covDeriv (e := e) A hψc i).mono fun x hx h0 => hx (by simp [h0]))
  simp only [h1]
  rw [integral_sub (integrable_finsetSum _ fun i _ => i1 i)
    (integrable_finsetSum _ fun i _ => i2 i), integral_finsetSum _ fun i _ => i1 i,
    Finset.sum_eq_zero fun i _ => integral_frameDeriv_add_frameDivergence_smul he i
      ((hX i).of_le (by simp)) (hXc i), zero_sub]

/-- **The Laplace equation** with a test function on the right has a smooth solution with finite
energy. -/
theorem HasGap.exists_covLaplacian_eq (hC : HasGap (I := I) e q A C) (ht : IsTwist e q)
    {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hτ : IsExhaustion e τ)
    (hA : IsConnection I q A) (hr : IsTwistedTest I q r) :
    ∃ f : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f ∧ (∀ x, (f x).re = 0) ∧ IsTwisted q f ∧
      MemLp f 2 (frameVolume e) ∧ MemLp (covForm e A f) 2 (frameVolume e) ∧
      ∀ x, covLaplacian he A f x = r x := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨η, ζ, h, hζ⟩ := hC.exists_isCovariantJet ht he hA
    (hr.contMDiff.continuous.memLp_of_hasCompactSupport hr.hasCompactSupport)
  have hdiv : ∀ ψ : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → HasCompactSupport ψ →
      ∫ x, ⟪ζ x, covForm e A ψ x⟫ ∂frameVolume e = -∫ x, ⟪r x, ψ x⟫ ∂frameVolume e :=
    fun ψ hψ hψc => ht.integral_inner_covForm_eq he hA h.isCarried h.memLp_deriv hr hζ hψ hψc
  obtain ⟨f, hf, hηf⟩ := h.exists_contMDiff hN hτ hA hr.contMDiff hdiv
  have hζf : ζ =ᵐ[frameVolume e] covForm e A f := by
    have h1 : ∀ i, ∀ᵐ x ∂frameVolume e, ζ x i = covForm e A f x i := fun i => by
      filter_upwards [((h.isLocalJet.isWeakFrameDeriv i).congr hηf (ae_eq_refl _)).ae_eq
        (isWeakFrameDeriv_frameDeriv he i (hf.of_le (by simp))), hηf] with x h1 h2
      rw [covForm_apply, ← h1, h2, sub_add_cancel]
    filter_upwards [ae_all_iff.2 h1] with x hx
    ext i : 1
    exact hx i
  refine ⟨f, hf, congrFun ((Continuous.ae_eq_iff_eq (frameVolume e)
    (realPart.continuous.comp hf.continuous) continuous_const).1 ?_), fun g => congrFun
      ((Continuous.ae_eq_iff_eq (frameVolume e) (hf.continuous.comp
        (ht.contMDiff_smul g).continuous) ((twistValue q g).continuous.comp hf.continuous)).1 ?_),
    h.memLp.ae_eq hηf, h.memLp_deriv.ae_eq hζf, ?_⟩
  · filter_upwards [hηf] with x hx
    exact (congrArg _ hx.symm).trans (h.re_eq_zero x)
  · filter_upwards [hηf, (ht.measurePreserving g).quasiMeasurePreserving.ae hηf] with x hx hgx
    exact hgx.symm.trans ((h.isTwisted g x).trans (by rw [hx]; rfl))
  · have hD := contMDiff_covDeriv he (fun i => (hA i).1) hf
    have hL := (contMDiff_covDivergence he (fun i => (hA i).1) hD).continuous
    refine congrFun ((Continuous.ae_eq_iff_eq (frameVolume e) hL hr.contMDiff.continuous).1
      (ae_eq_of_integral_contMDiff_smul_eq I hL.locallyIntegrable
        hr.contMDiff.continuous.locallyIntegrable fun θ hθ hθc => ext_inner_left ℝ fun w => ?_))
    have key : ∀ {u : M → ℍ[ℝ]}, Continuous u → ⟪w, ∫ x, θ x • u x ∂frameVolume e⟫ =
        ∫ x, ⟪u x, θ x • w⟫ ∂frameVolume e := fun hu => by
      rw [← integral_inner (hu.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        hθ.continuous hθc)]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [real_inner_smul_right, real_inner_comm])
    have hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => θ x • w := hθ.smul contMDiff_const
    rw [key hL, key hr.contMDiff.continuous, integral_inner_covDivergence hA hD hw hθc.smul_right,
      neg_eq_iff_eq_neg, ← hdiv _ hw hθc.smul_right]
    refine integral_congr_ae ?_
    filter_upwards [hζf] with x hx
    rw [hx, PiLp.inner_apply]
    rfl

end FurtherProofs.PropertyP
