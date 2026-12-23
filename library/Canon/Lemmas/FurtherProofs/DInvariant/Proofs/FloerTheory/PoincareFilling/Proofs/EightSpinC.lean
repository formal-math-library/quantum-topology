import Canon.Lemmas.Bordism.FundamentalCycleExists
import Canon.Lemmas.FloerTheory.PoincareFilling.Proofs.CalibrationSign
import Canon.Lemmas.FloerAnalysis.SpinCFour.Algebra
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InvolutiveCobordism.Proofs.SpinClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.FramedSpin
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.PositiveFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.SphereLineBundle

/-!
# The `Spin^c` structure of a framed four-manifold

A framing by `ℂ²` carries multiplication by `i` to an almost complex structure without punctures.
Its Chern class is zero, as the determinant of the framing trivialises the determinant line.  So
a framed filling of an integral homology sphere gives the one `Spin^c` structure of the boundary
the square zero.

## Main definitions

* `FloerTheory.Poincare.framingPair hA`: the pair of a framing.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Poincare.isChernClass_framingPair`: its Chern class is zero.
* `FurtherProofs.DInvariant.FloerTheory.Poincare.exists_restrictsTo_isChernSquare_zero`: the square
  zero on a framed filling. -/

open Set Module Bundle AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology
  Manifold3.EightResolution FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

open scoped Manifold ContDiff Topology Bundle

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Poincare

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {A : X → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ}
  (hA : Manifold.IsPositiveFraming oX Plane.standard A)

/-- The framing at a point as an equivalence. -/
def framingEquiv (x : X) : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ :=
  ((hA.1 x).choose.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℂ × ℂ)

/-- The equivalence is the framing. -/
theorem framingEquiv_apply (x : X) (v : TangentSpace (𝓡∂ 4) x) :
    framingEquiv hA x v = A x v :=
  (hA.1 x).choose_spec.1 v

/-- The structure that the framing carries to multiplication by `i`. -/
def framingStructure (x : X) : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x :=
  (framingEquiv hA x).symm.toContinuousLinearMap.comp
    ((Complex.I • ContinuousLinearMap.id ℝ (ℂ × ℂ)).comp (framingEquiv hA x).toContinuousLinearMap)

/-- The framing is complex linear. -/
theorem framingEquiv_framingStructure (x : X) (v : TangentSpace (𝓡∂ 4) x) :
    framingEquiv hA x (framingStructure hA x v) = Complex.I • framingEquiv hA x v :=
  (framingEquiv hA x).apply_symm_apply _

/-- The square of the structure is minus one. -/
theorem framingStructure_sq (x : X) (v : TangentSpace (𝓡∂ 4) x) :
    framingStructure hA x (framingStructure hA x v) = -v := by
  apply (framingEquiv hA x).injective
  rw [framingEquiv_framingStructure, framingEquiv_framingStructure, smul_smul, Complex.I_mul_I,
    neg_smul, one_smul, map_neg]

/-- A basis that a map to `ℂ²` takes to the standard one has the orientation that it takes to the
standard one. -/
theorem orientation_eq_of_map_eq_standard (T : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] ℂ × ℂ)
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))))
    (hTo : _root_.Orientation.reindex ℝ (ℂ × ℂ) (finCongr T.finrank_eq)
      (_root_.Orientation.map _ T o) = Plane.standard)
    (b : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (hb : ∀ i, T (b i) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map coordinates.symm.toLinearEquiv i) :
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o := by
  apply (_root_.Orientation.map _ T).injective
  apply (_root_.Orientation.reindex ℝ (ℂ × ℂ) (finCongr T.finrank_eq)).injective
  rw [hTo, ← Basis.orientation_map, ← Basis.orientation_reindex, Plane.standard]
  refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun k => ?_)
  simp [hb]

/-- The structure induces the orientation. -/
theorem inducesOrientationAt_framingStructure (x : X) :
    InducesOrientationAt oX x (framingStructure hA x) := by
  obtain ⟨T, hT, hTo⟩ := hA.1 x
  let B₀ : Basis (Fin 4) ℝ (ℂ × ℂ) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map coordinates.symm.toLinearEquiv
  let b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x) := B₀.map (framingEquiv hA x).symm.toLinearEquiv
  have hb : ∀ i, framingEquiv hA x (b i) = B₀ i := fun i =>
    (framingEquiv hA x).apply_symm_apply _
  have hI : ∀ i k, B₀ k = Complex.I • B₀ i → b k = framingStructure hA x (b i) := fun i k h =>
    (framingEquiv hA x).injective (by rw [framingEquiv_framingStructure, hb, hb, h])
  have hB : ∀ i, B₀ i = ![((1 : ℂ), (0 : ℂ)), (Complex.I, 0), (0, 1), (0, Complex.I)] i := fun i => by
    apply coordinates.injective
    ext k
    fin_cases i <;> fin_cases k <;> simp [B₀, coordinates_apply]
  rw [inducesOrientationAt_iff (framingStructure_sq hA x) b
    (hI 0 1 (by simp [hB])) (hI 2 3 (by simp [hB]))]
  exact orientation_eq_of_map_eq_standard T (oX.toFun x) hTo b fun i =>
    (hT _).trans ((framingEquiv_apply hA x _).symm.trans (hb i))

/-- The structure is continuous on the tangent bundle. -/
theorem continuous_framingStructure : Continuous fun p : TangentBundle (𝓡∂ 4) X =>
    (⟨p.1, framingStructure hA p.1 p.2⟩ : TangentBundle (𝓡∂ 4) X) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj _ _).continuousAt, ?_⟩
  set e := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4)) p₀.1 with he
  have hx₀ : p₀.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₀.1
  let M : X → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ := fun x =>
    (A x).comp (e.symmL ℝ x : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡∂ 4) x)
  have hMf : ∀ x ∈ e.baseSet, ∀ w : TangentSpace (𝓡∂ 4) x,
      M x (e ⟨x, w⟩).2 = A x w := fun x hx w => by
    refine congrArg (A x) ?_
    exact (e.symmL_apply hx _).trans (e.symm_apply_apply_mk hx w)
  have hMinv : ∀ x ∈ e.baseSet, (M x).IsInvertible := fun x hx =>
    ⟨((e.continuousLinearEquivAt ℝ x hx).symm.trans (framingEquiv hA x)),
      ContinuousLinearMap.ext fun v => (framingEquiv_apply hA x _).trans
        (congrArg (A x) (congrFun (e.symm_continuousLinearEquivAt_eq hx) v))⟩
  have hM : ContinuousAt M p₀.1 := continuousAt_clm_apply.2 fun v => by
    have h1 : ContinuousAt (fun x => (⟨x, e.symmL ℝ x v⟩ : TangentBundle (𝓡∂ 4) X)) p₀.1 := by
      have h := (e.toOpenPartialHomeomorph.continuousAt_symm
          (show (p₀.1, v) ∈ e.target by rw [e.target_eq]; exact ⟨hx₀, trivial⟩)).comp
        (f := fun x => (x, v)) (continuousAt_id.prodMk continuousAt_const)
      refine h.congr ?_
      filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
      rw [e.symmL_apply hx]
      exact (e.mk_symm hx v).symm
    exact hA.2.continuousAt.comp (f := fun x => (⟨x, e.symmL ℝ x v⟩ : TangentBundle (𝓡∂ 4) X)) h1
  obtain ⟨φ, hφ⟩ := hMinv _ hx₀
  have hinv : ContinuousAt (fun x => (M x).inverse) p₀.1 := by
    refine ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_ hM
    rw [← hφ]
    exact (contDiffAt_map_inverse (n := 0) φ).continuousAt
  have hcl : ContinuousAt
      (fun p : TangentBundle (𝓡∂ 4) X => (M p.1).inverse (Complex.I • A p.1 p.2)) p₀ :=
    (hinv.comp (f := fun p : TangentBundle (𝓡∂ 4) X => p.1)
      (FiberBundle.continuous_proj _ _).continuousAt).clm_apply
      (hA.2.const_smul Complex.I).continuousAt
  refine hcl.congr ?_
  filter_upwards [(e.open_baseSet.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
    (show p₀ ∈ TotalSpace.proj ⁻¹' e.baseSet from hx₀)] with p hp
  apply (hMinv _ hp).injective
  rw [(hMinv _ hp).self_apply_inverse, hMf _ hp, ← framingEquiv_apply hA, ← framingEquiv_apply hA,
    framingEquiv_framingStructure]

/-- The pair of a framing: multiplication by `i`, without punctures. -/
def framingPair : AlmostComplexPair oX where
  punctures := ∅
  isInterior := by simp
  J := framingStructure hA
  eq_zero := by simp
  isAlmostComplex :=
    ⟨((continuous_framingStructure hA).comp continuous_snd).continuousOn,
      fun _ _ x _ => ⟨framingStructure_sq hA x, inducesOrientationAt_framingStructure hA x⟩⟩

/-- The determinant of a pair of vectors in the framing. -/
def framingDet : C((framingPair hA).Pairs, Fin 1 → ℂ) :=
  ⟨fun p _ => (A p.1.proj p.1.2.1).1 * (A p.1.proj p.1.2.2).2 -
      (A p.1.proj p.1.2.1).2 * (A p.1.proj p.1.2.2).1, by
    have hsplit := (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) : X → Type) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) : X → Type)).continuous.comp
      (continuous_subtype_val : Continuous fun p : (framingPair hA).Pairs => p.1)
    have h1 : Continuous fun p : (framingPair hA).Pairs => A p.1.proj p.1.2.1 :=
      hA.2.comp (continuous_fst.comp hsplit)
    have h2 : Continuous fun p : (framingPair hA).Pairs => A p.1.proj p.1.2.2 :=
      hA.2.comp (continuous_snd.comp hsplit)
    fun_prop⟩

/-- On the fibre of a point the determinant is that of the frame of the framing. -/
theorem framingDet_comp_pairsAt (x : X) (hx : x ∉ (framingPair hA).punctures) :
    (framingDet hA).comp ((framingPair hA).pairsAt x hx) =
      AlmostComplexPair.determinant x (framingEquiv hA x) := by
  ext p i
  simp only [AlmostComplexPair.determinant, ContinuousMap.coe_mk, framingEquiv_apply]
  rfl

/-- Independent pairs have determinant not zero. -/
theorem mapsTo_framingDet :
    MapsTo (framingDet hA) (framingPair hA).independentPairs {0}ᶜ := fun p hp => by
  have h := (framingPair hA).mapsTo_determinant p.1.proj p.2 (framingEquiv hA p.1.proj)
    (framingEquiv_framingStructure hA _) (show p.1.2 ∈ _ from hp)
  rwa [← framingDet_comp_pairsAt hA p.1.proj p.2] at h

/-- Two complex frames change the determinant by one factor, other than zero. -/
theorem exists_det_factor (L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ))
    (hL : ∀ v, L (Complex.I • v) = Complex.I • L v) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ a b : ℂ × ℂ,
      (L a).1 * (L b).2 - (L a).2 * (L b).1 = k * (a.1 * b.2 - a.2 * b.1) := by
  have hsmul : ∀ (z : ℂ) (v : ℂ × ℂ), L (z • v) = z • L v := fun z v => by
    have e : ∀ w : ℂ × ℂ, z • w = z.re • w + z.im • (Complex.I • w) := fun w => by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    rw [e, e, map_add, map_smul, map_smul, hL]
  set u := L (1, 0) with hu
  set w := L (0, 1) with hw
  have key : ∀ a b : ℂ × ℂ, (L a).1 * (L b).2 - (L a).2 * (L b).1 =
      (u.1 * w.2 - u.2 * w.1) * (a.1 * b.2 - a.2 * b.1) := by
    have e : ∀ a : ℂ × ℂ, L a = a.1 • u + a.2 • w := fun a => by
      rw [hu, hw, ← hsmul, ← hsmul, ← map_add]
      congr 1
      ext <;> simp
    intro a b
    rw [e a, e b]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  refine ⟨_, fun h0 => ?_, key⟩
  have h1 := key (L.symm (1, 0)) (L.symm (0, 1))
  rw [L.apply_symm_apply, L.apply_symm_apply, h0, zero_mul] at h1
  simp at h1

/-- **The Chern class of a framing is zero.** -/
theorem isChernClass_framingPair : (framingPair hA).IsChernClass 0 := by
  refine ⟨relativeCohomology.map ℤ ℤ 2 (framingDet hA) (mapsTo_framingDet hA)
    (relativeCohomology.complexGenerator 1), fun x hx φ hφ => ?_, ?_⟩
  · have hL : ∀ v, ((framingEquiv hA x).symm.trans φ) (Complex.I • v) =
        Complex.I • ((framingEquiv hA x).symm.trans φ) v := fun v => by
      have e : (framingEquiv hA x).symm (Complex.I • v) =
          framingStructure hA x ((framingEquiv hA x).symm v) := by
        apply (framingEquiv hA x).injective
        rw [framingEquiv_framingStructure, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply]
      change φ ((framingEquiv hA x).symm (Complex.I • v)) = _
      rw [e]
      exact hφ _
    obtain ⟨k, hk, hdet⟩ := exists_det_factor _ hL
    have hd : ∀ p : TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x,
        (φ p.1).1 * (φ p.2).2 - (φ p.1).2 * (φ p.2).1 = k *
          ((framingEquiv hA x p.1).1 * (framingEquiv hA x p.2).2 -
            (framingEquiv hA x p.1).2 * (framingEquiv hA x p.2).1) := fun p => by
      simp [← hdet]
    have hm : MapsTo ((framingDet hA).comp ((framingPair hA).pairsAt x hx))
        ((framingPair hA).pairsAt x hx ⁻¹' (framingPair hA).independentPairs) {0}ᶜ :=
      (mapsTo_framingDet hA).comp (mapsTo_preimage _ _)
    rw [← LinearMap.comp_apply, ← relativeCohomology.map_comp ℤ ℤ 2 (framingDet hA)
      ((framingPair hA).pairsAt x hx) (mapsTo_framingDet hA) (mapsTo_preimage _ _) hm]
    refine LinearMap.congr_fun ?_ _
    refine relativeCohomology.map_eq_of_homotopy ℤ ℤ 2 hm _
      ⟨fun q _ => Complex.exp ((q.1 : ℝ) * Complex.log k) *
        ((framingEquiv hA x q.2.1).1 * (framingEquiv hA x q.2.2).2 -
          (framingEquiv hA x q.2.1).2 * (framingEquiv hA x q.2.2).1), by fun_prop⟩
      (fun p => ?_) (fun p => ?_) fun t p hp h0 => hm hp ?_
    · simp [framingDet_comp_pairsAt, AlmostComplexPair.determinant]
    · simp [AlmostComplexPair.determinant, Complex.exp_log hk, ← hd p]
    · rw [framingDet_comp_pairsAt]
      exact funext fun i => (mul_eq_zero.1 (congrFun h0 i)).resolve_left (Complex.exp_ne_zero _)
  · have hm : MapsTo ((framingDet hA).comp (framingPair hA).zeroPair) ∅ {0}ᶜ := mapsTo_empty _ _
    rw [map_zero, ← LinearMap.comp_apply, ← relativeCohomology.map_comp ℤ ℤ 2 (framingDet hA)
      (framingPair hA).zeroPair (mapsTo_framingDet hA) (mapsTo_empty _ _) hm]
    have hfac : (framingDet hA).comp (framingPair hA).zeroPair =
        ContinuousMap.const _ (0 : Fin 1 → ℂ) := by
      ext p i
      change (A p.1 0).1 * (A p.1 0).2 - (A p.1 0).2 * (A p.1 0).1 = 0
      simp
    exact (relativeCohomology.map_const_eq_zero ℤ two_ne_zero (0 : Fin 1 → ℂ)
      (relativeCohomology.complexGenerator 1)).symm.trans
      (by simp only [hfac])

/-- **A framed filling of an integral homology sphere gives the structure of the boundary the
square zero.** -/
theorem exists_restrictsTo_isChernSquare_zero {M N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier] (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier)
    (W : BordismB M N) {A : W.carrier → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ}
    (hA : Manifold.IsPositiveFraming W.orientation Plane.standard A)
    (t : Manifold.VectorFieldClass (𝓡 3) N.carrier) :
    ∃ s, RestrictsTo N.orientation W.outEnd s t ∧ IsChernSquare W.orientation s 0 := by
  obtain ⟨e, he⟩ := exists_isPositiveFrame N
  obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
  have hτ : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  refine ⟨(framingPair hA).spinC, ?_,
    ⟨framingPair hA, 0, 0, rfl, isChernClass_framingPair hA,
      ⟨0, 0, fun σ => by simp, Submodule.Quotient.mk_zero _, Submodule.Quotient.mk_zero _⟩,
      isCupSquare_zero_of_isFundamentalCycle hz⟩⟩
  refine ((isEndFrame_outEnd W (Manifold.halfLineMk 0) he).restrictsTo_iff
    (isBoundaryPiece_outEnd W hτ) (framingPair hA) t).2 ?_
  obtain ⟨w⟩ := (inferInstance : Nonempty N.carrier)
  obtain ⟨u⟩ := InvolutiveCobordism.nonempty_unique_spinClass ⟨N.carrier, N.orientation, w⟩ hN
  exact (u.uniq _).trans (u.uniq _).symm

end FurtherProofs.DInvariant.FloerTheory.Poincare

end
