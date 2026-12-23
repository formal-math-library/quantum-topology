/-
The first factor of a product is a crossed section.
-/
import Canon.Lemmas.Gauge.MaurerCartanSmooth
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Corners
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedSection
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.FlatProduct
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ProductDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ProductStructure

/-!
# Factors as crossed sections

Let two subsets of a product be products, to the first order along a fibre, with two real forms of
the tangent space of the second factor.  If the one real form is the other one turned by constant
angles, the fibre is a crossed section.  A strip in the fibre is in the product the pair with a
constant strip, and its linearised equation is the sum of the two.

## Main definitions

* `SeidelSmith.restingRep`: the constant strip with a frame that turns.

## Main results

* `SeidelSmith.isCrossedSection_fibreInclusion`: the fibres are crossed sections.
* `SeidelSmith.isLinearization_crossedRep_fibreInclusion`: the linearised equations of their strips.
* `SeidelSmith.isCrossedSection_prod`, `SeidelSmith.isLinearization_crossedRep_prod`: the product
  with `ℂ^n`, its imaginary and its real vectors.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]

/-! ### Tangent vectors -/

/-- The tangent vectors of a real subspace of `ℂ^n` are its vectors. -/
theorem tangentVectors_subspace (S : Submodule ℝ (Fin n → ℂ)) {x : Fin n → ℂ} (hx : x ∈ S) :
    tangentVectors (d := n) (S : Set (Fin n → ℂ)) x = S := by
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨c, hc, hcS, -, rfl⟩
    have hd : HasDerivAt c (fderiv ℝ c 0 1) 0 :=
      ((contMDiff_iff_contDiff.1 hc).differentiable (by simp) 0).hasFDerivAt.hasDerivAt
    have h : fderiv ℝ c 0 1 ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope
      (.of_forall fun t => S.smul_mem _ (S.sub_mem (hcS ⟨t, rfl⟩) (hcS ⟨0, rfl⟩)))
    rwa [← mfderiv_eq_fderiv] at h
  · refine ⟨fun t : ℝ => x + t • v, contMDiff_iff_contDiff.2 (by fun_prop), ?_, by simp, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact S.add_mem hx (S.smul_mem t hv)
    · have h : HasFDerivAt (fun t : ℝ => x + t • v) ((1 : ℝ →L[ℝ] ℝ).smulRight v) 0 :=
        ((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact (DFunLike.congr_fun h.hasMFDerivAt.mfderiv (1 : ℝ)).trans (one_smul ℝ v)

/-- The tangent vectors of the real vectors of `ℂ^n`. -/
theorem tangentVectors_realVectors {x : Fin n → ℂ} (hx : x ∈ realVectors n) :
    tangentVectors (realVectors n) x = realVectors n :=
  tangentVectors_subspace (CR.realSubspace n) hx

/-- The tangent vectors of the imaginary vectors of `ℂ^n`. -/
theorem tangentVectors_imaginaryVectors {x : Fin n → ℂ} (hx : x ∈ imaginaryVectors n) :
    tangentVectors (imaginaryVectors n) x = imaginaryVectors n :=
  tangentVectors_subspace ((CR.realSubspace n).comap
    (Complex.I • (LinearMap.id : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)))) hx

/-! ### The crossed sections -/

/-- The tangent vectors at a point depend smoothly on their coordinates. -/
theorem contMDiff_tangentAt [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] (ζ : B) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ).tangent ∞ fun w : Fin n → ℂ =>
      (⟨ζ, w⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) B) := fun _ =>
  have : IsManifold 𝓘(ℝ, Fin n → ℂ) 1 B := IsManifold.of_le (n := ∞) (by simp)
  Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_const, contMDiffAt_id.congr_of_eventuallyEq
    (.of_forall fun _ => TangentBundle.trivializationAt_snd_of_proj_eq _ _ rfl)⟩

/-- The derivative of the inclusion of a fibre. -/
theorem hasMFDerivAt_fibreInclusion (ζ : B) (m : M) :
    HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + n) → ℂ) (fibreInclusion ζ) m
      (joinSplitting d n).inl :=
  (hasMFDerivAt_toJoined (d := d) (n := n) (m, ζ)).comp m
    ((hasMFDerivAt_id m).prodMk (hasMFDerivAt_const ζ m))

/-- The frame of the product along a fibre. -/
theorem crossedFrame_fibreInclusion (W : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (ζ : B) (m : M) :
    crossedFrame (joinSplitting d n) (fibreInclusion ζ) (fun _ => (joinSplitting d n).inr.comp W)
      m = blockMap (joinSplitting d n) 1 W := by
  unfold crossedFrame
  rw [(hasMFDerivAt_fibreInclusion ζ m).mfderiv]
  rfl

omit [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] in
/-- Pairs of vectors as images of a block diagonal map. -/
theorem image_joinEquiv_prod (S : Set (Fin d → ℂ)) (B : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (R : Set (Fin n → ℂ)) : joinEquiv d n '' (S ×ˢ (B '' R)) = blockMap (joinSplitting d n) 1 B ''
      {u | (joinSplitting d n).fst u ∈ S ∧ (joinSplitting d n).snd u ∈ R} := by
  ext w
  constructor
  · rintro ⟨⟨v, _⟩, ⟨hv, r, hr, rfl⟩, rfl⟩
    have h := (joinEquiv d n).symm_apply_apply (v, r)
    exact ⟨joinEquiv d n (v, r), ⟨(congrArg (fun q => q.1 ∈ S) h).mpr hv,
      (congrArg (fun q => q.2 ∈ R) h).mpr hr⟩, blockMap_join _ _ _⟩
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    exact ⟨((joinSplitting d n).fst u, B ((joinSplitting d n).snd u)),
      ⟨h1, mem_image_of_mem _ h2⟩, (blockMap_eq_join 1 B u).symm⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] {c : Fin n → ℝ}
  {W : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}

/-- **Fibres along which two subsets are products to the first order are crossed sections.** -/
theorem isCrossedSection_fibreInclusion (hc : IsGeneric c) (hW : IsUnit W)
    (hi : ∀ w, W (Complex.I • w) = Complex.I • W w) {ζ : B}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {J : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m, J s (m, ζ) =
      (blockMap (joinSplitting d n) (J' s m) (Gauge.mulI n) :
        (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ))
    {Aα Aβ : Set M} {Tα Tβ : Set (M × B)} (hα : MapsTo (fibreInclusion ζ) Aα Tα)
    (hβ : MapsTo (fibreInclusion ζ) Aβ Tβ)
    (hα' : ∀ m ∈ Aα, tangentVectors Tα (m, ζ) =
      joinEquiv d n '' (tangentVectors Aα m ×ˢ (W '' (TR.endRotation c 1 '' realVectors n))))
    (hβ' : ∀ m ∈ Aβ, tangentVectors Tβ (m, ζ) =
      joinEquiv d n '' (tangentVectors Aβ m ×ˢ (W '' realVectors n))) :
    IsCrossedSection (joinSplitting d n) c (fibreInclusion ζ)
      (fun _ => (joinSplitting d n).inr.comp W) J' J Aα Aβ Tα Tβ where
  contMDiff := contMDiff_toJoined.comp (contMDiff_id.prodMk contMDiff_const)
  contMDiff_normal := by
    have h1 : ContMDiff (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        fun a : M × (Fin n → ℂ) => (⟨a.1, 0⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (M := M))).comp contMDiff_fst
    exact contMDiff_joinTangent.comp (h1.prodMk ((contMDiff_tangentAt ζ).comp
      (W.contMDiff.comp contMDiff_snd)))
  isUnit m := by
    rw [crossedFrame_fibreInclusion]
    exact (inverse_blockMap isUnit_one hW).1
  isGeneric := hc
  mapsTo_fst := hα
  mapsTo_snd := hβ
  intertwinesPaths s hs m v := by
    have h := DFunLike.congr_fun (hJ s hs m) ((joinSplitting d n).inl v)
    rw [(hasMFDerivAt_fibreInclusion ζ m).mfderiv]
    exact (h.trans (blockMap_inl _ _ _ v)).symm
  normal_smul_I s hs m w := by
    have h := DFunLike.congr_fun (hJ s hs m) ((joinSplitting d n).inr (W w))
    exact (congrArg (joinSplitting d n).inr (hi w)).trans (h.trans (blockMap_inr _ _ _ _)).symm
  tangent_fst m hm := by
    rw [crossedFrame_fibreInclusion, ← image_joinEquiv_prod]
    exact hα' m hm
  tangent_snd m hm := by
    rw [crossedFrame_fibreInclusion, ← image_joinEquiv_prod]
    exact hβ' m hm

/-! ### The linearised equation -/

omit [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] in
variable (c W) in
/-- The constant strip at a point, with a frame that turns by the angles. -/
def restingRep (ζ : B) : StripRep n B :=
  (fun _ => ζ, fun p => W.comp (TR.endRotation c p.1),
    fun p => (TR.endRotation c (-p.1)).comp (Ring.inverse W), fun _ => diagI c)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] in
/-- A strip in a fibre is in the product the pair with the constant strip. -/
theorem crossedRep_fibreInclusion (hW : IsUnit W) (ζ : B) (r : StripRep d M) :
    crossedRep (joinSplitting d n) c (fibreInclusion ζ) (fun _ => (joinSplitting d n).inr.comp W)
      r = prodRep r (restingRep c W ζ) := by
  refine Prod.ext rfl (Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) rfl))
  · refine (congrArg (fun B : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ => B * _)
      (crossedFrame_fibreInclusion W ζ (r.map p))).trans (blockMap_mul _ _ _ _ _)
  · have h := (congrArg Ring.inverse (crossedFrame_fibreInclusion W ζ (r.map p))).trans
      (inverse_blockMap (d := d) (n := n) isUnit_one hW).2
    rw [Ring.inverse_one] at h
    refine (congrArg (fun B : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
      blockMap (joinSplitting d n) (r.coframe p) _ * B) h).trans ?_
    rw [blockMap_mul, mul_one]
    rfl

omit [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] in
/-- The frame of the constant strip has the coframe as inverse. -/
theorem frame_comp_coframe_restingRep (hW : IsUnit W) (ζ : B) (p : ℝ × ℝ) :
    ((restingRep c W ζ).frame p).comp ((restingRep c W ζ).coframe p) = ContinuousLinearMap.id ℝ _ ∧
      ((restingRep c W ζ).coframe p).comp ((restingRep c W ζ).frame p) =
        ContinuousLinearMap.id ℝ _ := by
  have hR : ∀ s, TR.endRotation c (-s) * TR.endRotation c s = 1 := fun s =>
    ContinuousLinearMap.ext fun v => TR.endRotation_neg_apply _ s v
  have hR' : TR.endRotation c p.1 * TR.endRotation c (-p.1) = 1 := by simpa using hR (-p.1)
  constructor
  · change W * TR.endRotation c p.1 * (TR.endRotation c (-p.1) * Ring.inverse W) = 1
    rw [mul_assoc, ← mul_assoc (TR.endRotation c p.1), hR', one_mul, Ring.mul_inverse_cancel _ hW]
  · change TR.endRotation c (-p.1) * Ring.inverse W * (W * TR.endRotation c p.1) = 1
    rw [mul_assoc, ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ hW, one_mul, hR]

/-- The constant strip is a strip between subsets with the tangent spaces of the frame. -/
theorem isOver_restingRep (hW : IsUnit W) {ζ : B} {Sα Sβ : Set B}
    (hα : tangentVectors Sα ζ = W '' (TR.endRotation c 1 '' realVectors n))
    (hβ : tangentVectors Sβ ζ = W '' realVectors n)
    (h : IsWhitneyDisk Sα Sβ ζ ζ (ContinuousMap.const _ ζ)) :
    (restingRep c W ζ).IsOver (Quot.mk _ ⟨_, h⟩ : WhitneyClass Sα Sβ ζ ζ) := by
  have hsm : ContDiff ℝ ∞ (TR.endRotation c) := TR.contDiff_endRotation (n := ⊤) _
  have hc := frame_comp_coframe_restingRep (c := c) hW ζ
  have hl : ∀ s, IsUnit (W * TR.endRotation c s) := fun s =>
    (Units.mk _ _ (hc (s, 0)).1 (hc (s, 0)).2).isUnit
  have hend : ∀ σ, (restingRep c W ζ).HasEnd ζ σ := fun σ => by
    refine hasEnd_of_endLimits (R := 0) (l := fun s => W * TR.endRotation c s)
      (fun p _ _ => mem_extChartAt_source _) (fun s _ => hl s)
      (.const (extChartAt 𝓘(ℝ, Fin n → ℂ) ζ ζ) σ)
      ((EndLimit.of_fst (contDiff_const.mul hsm).contDiffOn σ).congr (T₀ := 0) fun p _ _ => ?_)
      ((EndLimit.const (diagI _) σ).congr_limit fun s hs => ?_)
    · exact (congrArg (fun B : (Fin n → ℂ) →L[ℝ] Fin n → ℂ =>
        B.comp ((restingRep c W ζ).frame p)) (mfderiv_extChartAt_self (x := ζ))).trans
          (ContinuousLinearMap.id_comp _)
    · have h1 := ((TR.hasDerivAt_endRotation c s).const_mul
        W).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
      refine (congrArg (Ring.inverse (W * TR.endRotation c s) * ·) h1).trans ?_
      change _ * (W * (TR.endRotation c s * diagI _)) = _
      rw [← mul_assoc W, ← mul_assoc, Ring.inverse_mul_cancel _ (hl s), one_mul]
  refine ⟨⟨_, h, rfl, fun p _ => ?_⟩, fun p _ => hc p, ?_, contDiffOn_const, fun t => ⟨?_, ?_⟩,
    hend _, hend _⟩
  · unfold diskExtension
    split_ifs <;> rfl
  · exact ((contMDiff_tangentAt ζ).comp (f := fun a : (ℝ × ℝ) × (Fin n → ℂ) =>
      W (TR.endRotation c a.1.1 a.2)) (ContDiff.contMDiff (W.contDiff.comp
        ((hsm.comp (contDiff_fst.comp contDiff_fst)).clm_apply contDiff_snd)))).contMDiffOn
  · exact (image_comp W (TR.endRotation c 1) _).trans hα.symm
  · refine Eq.trans ?_ hβ.symm
    change (W.comp (TR.endRotation c 0)) '' _ = _
    rw [show TR.endRotation c 0 = 1 from TR.endRotation_zero _]
    rfl

/-- The operator of the constant strip is the linearised equation. -/
theorem isLinearization_restingRep (hW : IsUnit W) (ζ : B) :
    (restingRep c W ζ).IsLinearization (complexStructurePath (d := n) B) := by
  intro ξ hξ p hp
  have hn : HeegaardFloer.strip ∈ 𝓝 p := prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2) Filter.univ_mem
  have hξp := ((hξ.1.2.1.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hf : ∀ p', (restingRep c W ζ).frameInChart ζ p' = W * TR.endRotation c p'.1 :=
    fun p' => (congrArg (fun B : (Fin n → ℂ) →L[ℝ] Fin n → ℂ =>
      B.comp ((restingRep c W ζ).frame p')) (mfderiv_extChartAt_self (x := ζ))).trans
        (ContinuousLinearMap.id_comp _)
  have hR : HasFDerivAt ((restingRep c W ζ).frameInChart ζ) ((ContinuousLinearMap.fst ℝ ℝ
      ℝ).smulRight (W * (TR.endRotation c p.1 * diagI c))) p := by
    have h1 := ((TR.hasDerivAt_endRotation c p.1).const_mul W).hasFDerivAt.comp p hasFDerivAt_fst
    exact (h1.congr_of_eventuallyEq (.of_forall hf)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have h1 := (hR.clm_apply hξp).fderiv
  have h2 : fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin n → ℂ) ζ ((restingRep c W ζ).map p')) p = 0 :=
    (hasFDerivAt_const (extChartAt 𝓘(ℝ, Fin n → ℂ) ζ ζ) p).fderiv
  have hop : (restingRep c W ζ).operator (complexStructurePath (d := n) B) ξ p =
      fderiv ℝ ξ p (1, 0) + (restingRep c W ζ).coframe p (Complex.I • (restingRep c W ζ).frame p
        (fderiv ℝ ξ p (0, 1))) + diagI c (ξ p) := by
    unfold StripRep.operator
    rw [if_pos (mem_of_mem_nhds hn), fderivWithin_of_mem_nhds hn]
    rfl
  have h3 : (restingRep c W ζ).frame p = W * TR.endRotation c p.1 := rfl
  have e1 : fderiv ℝ (fun p' => (restingRep c W ζ).frameInChart ζ p' (ξ p')) p (1, 0) =
      (restingRep c W ζ).frame p (fderiv ℝ ξ p (1, 0)) +
        (restingRep c W ζ).frame p (diagI c (ξ p)) := by
    rw [h1, hf, h3]
    simp
  have e2 : fderiv ℝ (fun p' => (restingRep c W ζ).frameInChart ζ p' (ξ p')) p (0, 1) =
      (restingRep c W ζ).frame p (fderiv ℝ ξ p (0, 1)) := by
    rw [h1, hf, h3]
    simp
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·) e1 (congrArg (Complex.I • ·) e2))
    ((congrArg _ (DFunLike.congr_fun h2 (0, 1))).trans (map_zero _))).symm
  have h4 := DFunLike.congr_fun (frame_comp_coframe_restingRep (c := c) hW ζ p).1
    (Complex.I • (restingRep c W ζ).frame p (fderiv ℝ ξ p (0, 1)))
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h4
  rw [hop, map_add, map_add, h4]
  abel

/-- **In the product the linearised equations of strips in a fibre are linearised equations.** -/
theorem isLinearization_crossedRep_fibreInclusion
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) (complexStructurePath (d := n) B)) (hW : IsUnit W)
    {ζ : B} {Sα Sβ : Set B} (hζ : ζ ∈ Sα) (hζ' : ζ ∈ Sβ)
    (hα : tangentVectors Sα ζ = W '' (TR.endRotation c 1 '' realVectors n))
    (hβ : tangentVectors Sβ ζ = W '' realVectors n) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {Tα Tβ : Set M} {x y : M}
    {φ : WhitneyClass Tα Tβ x y} {r : StripRep d M} (hr : r.IsOver φ) (hl : r.IsLinearization J) :
    (crossedRep (joinSplitting d n) c (fibreInclusion ζ) (fun _ => (joinSplitting d n).inr.comp W)
      r).IsLinearization (prodPath J (complexStructurePath (d := n) B)) := by
  rw [crossedRep_fibreInclusion hW]
  exact isLinearization_prodRep hr (isOver_restingRep hW hα hβ
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hζ, fun _ _ _ => hζ'⟩) hJ
    hI hl (isLinearization_restingRep hW ζ)

/-! ### The product with `ℂ^n` -/

/-- The rotation by the angles `-π/2` is multiplication by `-i`. -/
theorem endRotation_corner (n : ℕ) :
    TR.endRotation (fun _ : Fin n => -(Real.pi / 2)) 1 = -Gauge.mulI n := by
  ext v k
  simp [Complex.exp_neg, Complex.exp_pi_div_two_mul_I]

/-- The angles `-π/2` are generic. -/
theorem isGeneric_corner (n : ℕ) : IsGeneric fun _ : Fin n => -(Real.pi / 2) := fun k n hn => by
  have h1 : (-1 : ℝ) = 2 * n := by
    have := Real.pi_pos
    field_simp at hn
    linarith
  have h2 : (-1 : ℤ) = 2 * n := mod_cast h1
  omega

/-- The real vectors turned by the angles `-π/2`. -/
theorem image_endRotation_corner (n : ℕ) :
    TR.endRotation (fun _ : Fin n => -(Real.pi / 2)) 1 '' realVectors n = imaginaryVectors n := by
  rw [endRotation_corner]
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩ k
    simpa using hw k
  · exact fun hv => ⟨Complex.I • v, hv, by simp [smul_smul]⟩

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {Tα Tβ : Set M}

/-- **The manifold is a crossed section of its product with `ℂ^n`.** -/
theorem isCrossedSection_prod (n : ℕ) :
    IsCrossedSection (joinSplitting d n) (fun _ => -(Real.pi / 2)) (fibreInclusion 0)
      (fun _ => (joinSplitting d n).inr) J (flatProduct n J) Tα Tβ (Tα ×ˢ imaginaryVectors n)
      (Tβ ×ˢ realVectors n) := by
  have h0 : (0 : Fin n → ℂ) ∈ imaginaryVectors n := fun _ => by simp
  have h0' : (0 : Fin n → ℂ) ∈ realVectors n := fun _ => rfl
  have h (m : M) : tangentVectors (Tα ×ˢ imaginaryVectors n) (m, (0 : Fin n → ℂ)) =
      joinEquiv d n '' (tangentVectors Tα m ×ˢ ((1 : (Fin n → ℂ) →L[ℝ] Fin n → ℂ) ''
        (TR.endRotation (fun _ : Fin n => -(Real.pi / 2)) 1 '' realVectors n))) := by
    rw [tangentVectors_prod, image_endRotation_corner, tangentVectors_imaginaryVectors h0]
    exact congrArg (fun S => joinEquiv d n '' (tangentVectors Tα m ×ˢ S)) (image_id _).symm
  have h' (m : M) : tangentVectors (Tβ ×ˢ realVectors n) (m, (0 : Fin n → ℂ)) =
      joinEquiv d n '' (tangentVectors Tβ m ×ˢ ((1 : (Fin n → ℂ) →L[ℝ] Fin n → ℂ) ''
        realVectors n)) := by
    rw [tangentVectors_prod, tangentVectors_realVectors h0']
    exact congrArg (fun S => joinEquiv d n '' (tangentVectors Tβ m ×ˢ S)) (image_id _).symm
  have h₁ : MapsTo (fibreInclusion (0 : Fin n → ℂ)) Tα (Tα ×ˢ imaginaryVectors n) :=
    fun m hm => ⟨hm, h0⟩
  have h₂ : MapsTo (fibreInclusion (0 : Fin n → ℂ)) Tβ (Tβ ×ˢ realVectors n) :=
    fun m hm => ⟨hm, h0'⟩
  have h₃ := isCrossedSection_fibreInclusion (isGeneric_corner n) isUnit_one (fun _ => rfl)
    (J' := J) (J := flatProduct n J) (fun s _ m => prodPath_apply _ _ _ _) h₁ h₂ (fun m _ => h m)
    fun m _ => h' m
  have e : (joinSplitting d n).inr.comp (1 : (Fin n → ℂ) →L[ℝ] Fin n → ℂ) =
    (joinSplitting d n).inr := ContinuousLinearMap.comp_id _
  rwa [e] at h₃

/-- **Linearised equations in the manifold are linearised equations in the product.** -/
theorem isLinearization_crossedRep_prod (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {x y : M}
    {φ : WhitneyClass Tα Tβ x y} {r : StripRep d M} (hr : r.IsOver φ) (hlin : r.IsLinearization J)
    (n : ℕ) :
    (crossedRep (joinSplitting d n) (fun _ => -(Real.pi / 2)) (fibreInclusion 0)
      (fun _ => (joinSplitting d n).inr) r).IsLinearization (flatProduct n J) := by
  have h0 : (0 : Fin n → ℂ) ∈ imaginaryVectors n := fun _ => by simp
  have h0' : (0 : Fin n → ℂ) ∈ realVectors n := fun _ => rfl
  have h := isLinearization_crossedRep_fibreInclusion (W := (1 : (Fin n → ℂ) →L[ℝ] Fin n → ℂ))
    (c := fun _ => -(Real.pi / 2)) (PlaneModel.isAlmostComplexPath_smul_I n) isUnit_one h0 h0'
    (by
      rw [image_endRotation_corner]
      exact (tangentVectors_imaginaryVectors h0).trans (image_id _).symm)
    ((tangentVectors_realVectors h0').trans (image_id _).symm) hJ hr hlin
  have e : (joinSplitting d n).inr.comp (1 : (Fin n → ℂ) →L[ℝ] Fin n → ℂ) =
    (joinSplitting d n).inr := ContinuousLinearMap.comp_id _
  rwa [e] at h

end SeidelSmith
