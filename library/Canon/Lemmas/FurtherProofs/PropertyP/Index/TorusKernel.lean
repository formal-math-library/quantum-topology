import Canon.Lemmas.Manifold.SobolevEmbedding.WeakPrimitive
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.SplitField
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TorusSlices

/-!
# The slices of torus ends have no harmonic forms

If the fields of a frame of a closed three-manifold commute, the forms in the kernel of the operator
on the slices have no derivative.  On the tori of torus ends they are constant, and the twist has no
invariants: the operator has no kernel.

## Main results

* `FurtherProofs.PropertyP.jetDeriv_eq_zero_of_sliceOperator_eq_zero`
* `FurtherProofs.PropertyP.TorusSlices.injective_sliceOperator`
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The symbol in the directions of the slices is of Dirac type. -/
theorem isDiracSymbol_sliceSymbol : IsDiracSymbol sliceSymbol where
  inner_add_inner i j p q := by
    refine (isDiracSymbol_deformationSymbol.inner_add_inner i.succ j.succ p q).trans ?_
    simp only [Fin.succ_inj]
  surjective i := isDiracSymbol_deformationSymbol.surjective i.succ

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace I y} {hf : IsLocalFrameOn I E ∞ f univ}

/-- **The kernel** of the operator on slices whose frame consists of commuting fields has no
derivative. -/
theorem jetDeriv_eq_zero_of_sliceOperator_eq_zero (ht : IsTwist f q)
    (hs : ∀ i j k y, structureFunction hf i j k y = 0)
    {J : TwistedJets (twistForm q) imaginaryForms hf} (hJ : sliceOperator ht hf J = 0) (i : Fin 3) :
    jetDeriv hf FormSpace i J.1 = 0 := by
  have h0 : ∀ y a, (halfField hf sliceSymbol y + sliceField hf y) a = 0 := fun y a => by
    rw [sliceField, add_sub_cancel, deformationPotential_cylinderFrame hf]
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [hs, frameDivergence]
  have hd : ∀ i y, frameDivergence hf i y = 0 := fun i y => Finset.sum_eq_zero fun j _ => hs j i j y
  have hi : IsSplitField hf sliceSymbol (fun _ => 0) i := ⟨hs i, contMDiff_const, fun y =>
    frameDeriv_fun_const _ _ _ _, fun y u v => by
      rw [Finset.sum_eq_zero fun j _ => by rw [hd, zero_mul]]
      show ⟪sliceSymbol i u, (0 : FormSpace)⟫ - ⟪sliceSymbol i v, (0 : FormSpace)⟫ = 0
      rw [inner_zero_right, inner_zero_right, sub_zero]⟩
  have hB : MemLp (fun _ : N => (0 : FormSpace →L[ℝ] FormSpace)) ⊤ (frameVolume f) :=
    memLp_top_const (0 : FormSpace →L[ℝ] FormSpace)
  have h1 : diracOperator hf sliceSymbol (fieldMulL (frameVolume f) _ hB) J.1 = 0 := by
    refine Lp.ext ?_
    rw [diracOperator_eq_add]
    filter_upwards [coeFn_diracOperator_zero (γ := sliceSymbol) J.1,
      coeFn_sliceOperator_jet ht hf J,
      coeFn_fieldMulL hB (jetValue hf FormSpace J.1),
      Lp.coeFn_add (diracOperator hf sliceSymbol 0 J.1)
        (fieldMulL (frameVolume f) _ hB (jetValue hf FormSpace J.1)),
      Lp.coeFn_zero FormSpace 2 (frameVolume f)] with y a1 a2 a3 a4 a5
    rw [a4, Pi.add_apply, a1, a3]
    rw [h0, add_zero, hJ] at a2
    exact (add_zero _).trans a2.symm
  have hτ : IsExhaustion (I := I) f fun _ => 0 :=
    ⟨contMDiff_const, fun R => isCompact_univ.of_isClosed_subset (isClosed_le continuous_const
      continuous_const) (subset_univ _), 0, fun x i => by simp [frameDeriv_fun_const]⟩
  exact norm_le_zero_iff.1 ((hi.norm_jetDeriv_le hτ isDiracSymbol_sliceSymbol hB J.1).trans_eq
      (by rw [h1, norm_zero]))

end Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {κ : Type}
  {Φ : κ → TorusEnd e G} {q : G → ℍ[ℝ]}

namespace TorusSlices

/-- Functions without derivative are constant on the tori. -/
theorem apply_smul_of_frameDeriv_eq_zero {u : TorusSlices Φ → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u)
    (h : ∀ i y, frameDeriv (frame Φ) i u y = 0) (g : G) (y : TorusSlices Φ) : u (g • y) = u y := by
  obtain ⟨k, x, rfl⟩ := exists_point_eq y
  have h1 : ∀ x, HasFDerivAt (u ∘ point Φ k) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x := fun x => by
    have h2 := ((hu (point Φ k x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((isLocalDiffeomorph_point (Φ := Φ) k x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := hasMFDerivAt_iff_hasFDerivAt.1 h2
    refine h3.congr_fderiv (ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin 3)).ext
      fun i => ?_))
    rw [Pi.basisFun_apply]
    have h4 := congrArg (mfderiv (𝓡 3) 𝓘(ℝ) u (point Φ k x)) (mfderiv_point k x i)
    refine h4.trans ((map_smul _ _ _).trans ((congrArg ((Φ k).length i • ·) (h i _)).trans ?_))
    exact smul_zero (A := ℝ) ((Φ k).length i)
  rw [smul_point]
  exact is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x => (h1 x).differentiableAt)
    (fun x => (h1 x).fderiv) _ _

variable [Finite κ]

/-- Functions of class `L²_1` without derivative are constant on the tori. -/
theorem jet_smul_eq (ht : IsTwist e q)
    {J : ↥(frameSobolevJets FormSpace (isLocalFrameOn_frame (Φ := Φ)))}
    (h : ∀ i, jetDeriv isLocalFrameOn_frame FormSpace i J = 0) (g : G) :
    ∀ᵐ y ∂frameVolume (frame Φ), (J.1 (g • y)).1 = (J.1 y).1 := by
  let b := stdOrthonormalBasis ℝ FormSpace
  have h1 : ∀ m, ∀ᵐ y ∂frameVolume (frame Φ),
      innerSL ℝ (b m) (J.1 (g • y)).1 = innerSL ℝ (b m) (J.1 y).1 := fun m => by
    have h2 : ∀ i, IsWeakFrameDeriv isLocalFrameOn_frame i
        (fun y => innerSL ℝ (b m) (J.1 y).1) fun _ => 0 := fun i => by
      refine ((J.2 i).clm_comp (innerSL ℝ (b m))).congr (ae_eq_refl _) ?_
      filter_upwards [coeFn_jetDeriv (he := isLocalFrameOn_frame) i J, Lp.coeFn_zero FormSpace 2
        (frameVolume (frame Φ))] with y h3 h4
      rw [← h3, h i, h4]
      exact map_zero _
    have h3 : MemLp (fun y => innerSL ℝ (b m) (J.1 y).1) 2 (frameVolume (frame Φ)) :=
      ((innerSL ℝ (b m)).comp (ContinuousLinearMap.fst ℝ FormSpace (Fin 3 → FormSpace))).comp_memLp'
        (Lp.memLp J.1)
    obtain ⟨u, hu, hu', hd⟩ := exists_contMDiff_ae_eq_of_isWeakFrameDeriv h3
      (fun _ => contMDiff_const) h2
    filter_upwards [hu', ((isTwist ht).measurePreserving g).quasiMeasurePreserving.ae_eq_comp hu']
      with y h4 h5
    exact h5.trans ((apply_smul_of_frameDeriv_eq_zero hu hd g y).trans h4.symm)
  filter_upwards [ae_all_iff.2 h1] with y hy
  exact b.repr.injective (WithLp.ofLp_injective 2 (funext fun m => by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact hy m))

variable [Fintype G]

/-- **The operator on the slices of torus ends has no kernel.** -/
theorem injective_sliceOperator (ht : IsTwist e q) (hq : HasNoInvariants q) :
    Function.Injective (sliceOperator (isTwist ht) (isLocalFrameOn_frame (Φ := Φ))) := by
  refine (injective_iff_map_eq_zero _).2 fun J hJ => ?_
  have h1 := jetDeriv_eq_zero_of_sliceOperator_eq_zero (isTwist ht) structureFunction_frame hJ
  have h2 := (mem_twistedLp_iff fun g =>
    ((isTwist ht).measurePreserving g).quasiMeasurePreserving).1 J.2
  refine Subtype.ext (Subtype.ext (Lp.ext ?_))
  filter_upwards [h2.1, ae_all_iff.2 h2.2, ae_all_iff.2 fun i => coeFn_jetDeriv i J.1,
    ae_all_iff.2 (jet_smul_eq ht h1), Lp.coeFn_zero FormSpace 2 (frameVolume (frame Φ)),
    Lp.coeFn_zero (FormSpace × (Fin 3 → FormSpace)) 2 (frameVolume (frame Φ))]
    with y h3 h4 h5 h6 h7 h8
  refine Eq.trans (Prod.ext ?_ (funext fun i => ?_)) h8.symm
  · refine PiLp.ext fun i => hq _ (mem_imaginaryForms.1 (mem_jetSubspace.1 h3).1 i) fun g => ?_
    have h9 : twistForm q g (J.1.1 y).1 = (J.1.1 y).1 :=
      (congrArg Prod.fst (h4 g)).symm.trans (h6 g)
    have h10 := congrArg (fun a : FormSpace => a i) h9
    exact (mul_inv_eq_iff_eq_mul₀ (ht.ne_zero g)).1 h10
  · rw [← h5, h1, h7]
    rfl

end TorusSlices

end FurtherProofs.PropertyP
