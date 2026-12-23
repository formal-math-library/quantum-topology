/-
The complex structures of two points of Teichmüller space on the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.PullDz
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HiggsForm
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.MarkingPath
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentSum

/-!
# The complex structures of two points of Teichmüller space

Two points of Teichmüller space are related by an equivariant map `w` of the half-plane, and their
complex structures on the moduli space differ by an integral with the derivative `∂̄w`.  So the
derivative of the complex structures along a path is an integral with the velocity of the path.

## Main results

* `FurtherTheory.Faithful.IsTangentForm.formInner_rotation`
* `FurtherTheory.Faithful.IsTangentForm.hasDerivAt_rotation`
-/

open Complex Matrix MeasureTheory Set Filter Topology Function
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ρ : IrreducibleRep g n d} {ψ f e e' : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- The composite of a section with an equivariant map of the half-plane is a section. -/
theorem IsAffineSection.comp_map {c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    {P : ℂ → Matrix (Fin n) (Fin n) ℂ} (hP : IsAffineSection h' ρ c P) {w : ℂ → ℂ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet) (hm : MapsTo w upperHalfPlaneSet upperHalfPlaneSet)
    (hwe : ∀ x, ∀ z ∈ upperHalfPlaneSet, w (moebius (markedGenerator h x) z) =
      moebius (markedGenerator h' x) (w z)) : IsAffineSection h ρ c fun z => P (w z) :=
  ⟨hP.contDiffOn.comp hw hm, fun x z hz => by rw [hwe x z hz, hP.apply_moebius x _ (hm hz)]⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {v : EuclideanSpace ℝ (Fin (moduliDim g n))}

/-- The cocycle of the periods of the holomorphic form of a tangent vector. -/
theorem IsTangentForm.eq_of_period (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hf : IsAdjointDifferential h ρ f) (hv : IsTangentForm h ρ v f)
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} (hL : IsTangentMap ρ L)
    {c : ρ.tangentCocycles}
    (hc : ∀ x, c.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x))) :
    L c = v := by
  obtain ⟨P, hP, hPd, hPe⟩ := exists_cocyclePrimitive hh hf (X := 0)
    (c := fun x => c.1 (FreeGroup.of x)) fun x => by simp [hc]
  exact IsTangentForm.eq hg hh ⟨L, c, P, hL, rfl, ⟨hP, hPe⟩, hPd⟩ hv fun _ _ => rfl

/-- The holomorphic form of a tangent vector is the derivative of a skew-Hermitian map. -/
theorem IsTangentForm.exists_skew (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hf : IsAdjointDifferential h ρ f) (hv : IsTangentForm h ρ v f) :
    ∃ (L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))) (c : ρ.tangentCocycles)
      (P : ℂ → Matrix (Fin n) (Fin n) ℂ), IsTangentMap ρ L ∧ L c = v ∧
        IsAffineSection h ρ (fun x => c.1 (FreeGroup.of x)) P ∧
          ∀ z ∈ upperHalfPlaneSet, dz P z = f z ∧ dzbar P z = -star (f z) := by
  obtain ⟨L, -, -, hL, -⟩ := id hv
  obtain ⟨c, hc⟩ := exists_periodCocycle hg hh hf
  have hc' : ∀ x, c.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x)) :=
    fun x => by rw [hc, FreeGroup.map.of]; rfl
  obtain ⟨P, hP, -, -, hPd, hPe⟩ := exists_skewPrimitive hh hf
  refine ⟨L, c, fun z => matCLM n (P z), hL, hv.eq_of_period hg hh hf hL hc',
    ⟨((matCLM n).restrictScalars ℝ).contDiff.comp_contDiffOn hP, fun x z hz => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨A, hA⟩ := toVec.surjective (P z)
    have h1 : adjointRep ρ (PresentedGroup.of x) (toVec A) = _ := adjointRep_mk ρ (FreeGroup.of x) A
    rw [hPe x z hz, ← hA, h1, ← hc', ← map_add]
    exact (toVec.symm_apply_apply _).trans
      (congrArg (fun B => _ + _ * B * _) (toVec.symm_apply_apply A).symm)
  · have h1 := dz_clm (matCLM n) (differentiableAt_of_contDiffOn hP hz)
    rw [h1.1, h1.2, (hPd z hz).1, (hPd z hz).2, map_neg]
    exact ⟨toVec.symm_apply_apply _, congrArg Neg.neg (toVec.symm_apply_apply _)⟩

/-- **The complex structures of two points of Teichmüller space**: for the inner products with the
forms of the point `h` the complex structure of `h'` is the multiplication by `√-1` up to an
integral with `∂̄w`, for an equivariant map `w` of the half-plane. -/
theorem IsTangentForm.formInner_rotation {ι : RelatorGroup g →* SL(2, ℝ)} {χ : ℂ → ℝ} (hg : 2 ≤ g)
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) (hh' : IsTeichmullerPoint h') {J}
    (hJ : IsRotationBy (IsHarmonicPair h' hh' ρ.toModuli) J) {w : ℂ → ℂ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet) (hm : MapsTo w upperHalfPlaneSet upperHalfPlaneSet)
    (hwe : ∀ x, ∀ z ∈ upperHalfPlaneSet, w (moebius (markedGenerator h x) z) =
      moebius (markedGenerator h' x) (w z)) (hψ : IsAdjointDifferential h ρ ψ)
    (hf : IsAdjointDifferential h' ρ f) (hv : IsTangentForm h' ρ v f) (he : IsTangentForm h ρ v e)
    (he' : IsTangentForm h ρ (J v) e') : formInner χ ψ e' = I * formInner χ ψ e +
      2 * I * formInner χ ψ fun z => conj (dzbar w z) • star (f (w z)) := by
  obtain ⟨L, c, P, hL, hcv, hP, hPd⟩ := hv.exists_skew hg hh' hf
  obtain ⟨L', c', K, hL', hcv', hK, hKd⟩ := (hv.I_smul hg hh' hJ).exists_skew hg hh'
    (IsAdjointDifferential.const_smul hf I)
  have hPw := hP.comp_map hw hm hwe
  have h1 : IsTangentForm h ρ v (dz fun z => P (w z)) := ⟨L, c, _, hL, hcv, hPw, fun _ _ => rfl⟩
  have h2 : IsTangentForm h ρ (J v) (dz fun z => K (w z)) :=
    ⟨L', c', _, hL', hcv', hK.comp_map hw hm hwe, fun _ _ => rfl⟩
  have hc : ContinuousOn (fun z => conj (dzbar w z) • star (f (w z))) upperHalfPlaneSet :=
    (Complex.continuous_conj.comp_continuousOn
      (continuousOn_dz isOpen_upperHalfPlaneSet (hw.of_le (by norm_num))).2).smul
        ((differentiableOn_of_isAdjointDifferential hf).continuousOn.comp hw.continuousOn hm).star
  have hc' : ContinuousOn (fun z => I • dz (fun z => P (w z)) z) upperHalfPlaneSet :=
    h1.continuousOn.const_smul I
  rw [IsTangentForm.formInner_eq hι hp hχ hψ he h1, IsTangentForm.formInner_eq hι hp hχ hψ he' h2,
    ← formInner_smul, ← hχ.formInner_add_smul
      (differentiableOn_of_isAdjointDifferential hψ).continuousOn hc' hc]
  refine hχ.formInner_congr fun z hz => ?_
  have hwz := differentiableAt_of_contDiffOn hw hz
  rw [(dz_comp_map (hK.differentiableAt (hm hz)) hwz).1,
    (dz_comp_map (hP.differentiableAt (hm hz)) hwz).1, (hKd _ (hm hz)).1, (hKd _ (hm hz)).2,
    (hPd _ (hm hz)).1, (hPd _ (hm hz)).2, star_smul, show star I = -I from conj_I]
  module

/-- **The derivative of the complex structures** along a path in Teichmüller space. -/
theorem IsTangentForm.hasDerivAt_rotation {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {χ : ℂ → ℝ}
    (hg : 2 ≤ g) (hc : IsSmoothMarkingCurve c) (hχ : IsCutoff (markingHom (c 0)) χ)
    {J : ℝ → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : ∀ t, IsRotationBy (IsHarmonicPair (c t) (hc.1 t) ρ.toModuli) (J t))
    (hψ : IsAdjointDifferential (c 0) ρ ψ) {ℓ : EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    (hℓ : ∀ v e, IsTangentForm (c 0) ρ v e → ℓ v = formInner χ ψ e)
    (hf : IsAdjointDifferential (c 0) ρ f) (hv : IsTangentForm (c 0) ρ v f) :
    HasDerivAt (fun t => ℓ (J t v))
      (2 * I * formInner χ ψ fun z => beltramiVelocity c χ z • star (f z)) 0 := by
  obtain ⟨L, k, -, hL, rfl, -⟩ := id hv
  have hS : IsSurfaceFamily c (fun _ => ρ) univ :=
    ⟨isOpen_univ, fun t _ => hc.1 t, fun t _ x i j => (hc.2 x i j).contDiffAt,
      fun t _ => isSmoothFamilyAt_const _ _⟩
  obtain ⟨Ψ, hΨ, hΨ'⟩ := hS.exists_harmonicPrimitive hg (c := fun _ => k.1) (fun _ _ => k.2)
    fun _ _ w i j => contDiffAt_const
  have hp := isProperCocompact_markingHom hg (hc.1 0)
  have hι := markingHom_of hg (hc.1 0)
  have hw := contDiffOn_pathMap hg hc hχ
  set f' : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ := fun t z => matCLM n (dz (Ψ t) z)
  have hf' : ∀ t, IsAdjointDifferential (c t) ρ (f' t) ∧ IsTangentForm (c t) ρ (L k) (f' t) :=
    fun t => by
    have h1 := hΨ' t (mem_univ t)
    exact ⟨h1.isAdjointDifferential, L, k, fun z => matCLM n (Ψ t z), hL, rfl, h1.isAffineSection,
      fun z hz => (dz_clm (matCLM n) (differentiableAt_of_contDiffOn h1.contDiffOn hz)).1⟩
  obtain ⟨F, -, hF, -, -⟩ := IsTangentForm.exists_holomorphic hL hg (hc.1 0) (hJ 0)
  have h1 : ∀ t, ℓ (J t (L k)) = I * ℓ (L k) + 2 * I * formInner χ ψ fun z =>
      conj (dzbar (pathMap c χ t) z) • star (f' t (pathMap c χ t z)) := fun t => by
    rw [hℓ _ _ hv, hℓ _ _ (hF _)]
    exact IsTangentForm.formInner_rotation hg hι hp hχ (hc.1 t) (hJ t)
      (hw.comp (f := fun z => (t, z)) (by fun_prop) fun z hz => ⟨mem_univ t, hz⟩)
      (mapsTo_pathMap hg hc hχ t) (fun x z hz => by
        simpa using pathMap_moebius hg hc hχ t (FreeGroup.of x) hz) hψ (hf' t).1 (hf' t).2 hv (hF _)
  have hk1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => conj (dzbar (pathMap c χ p.1) p.2))
      (univ ×ˢ upperHalfPlaneSet) :=
    conjCLE.contDiff.comp_contDiffOn (contDiffOn_dz_param isOpen_univ hw).2
  have hk2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => inner ℂ (toVec (ψ p.2))
      (toVec (star (f' p.1 (pathMap c χ p.1 p.2))))) (univ ×ˢ upperHalfPlaneSet) :=
    let T := (toVecCLM n).restrictScalars ℝ
    ContDiffOn.inner ℂ (T.contDiff.comp_contDiffOn
      (((differentiableOn_of_isAdjointDifferential hψ).contDiffOn
        isOpen_upperHalfPlaneSet).restrict_scalars ℝ |>.comp contDiffOn_snd fun p hp => hp.2))
      ((T ∘L (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).toContinuousLinearMap ∘L
        (matCLM n).restrictScalars ℝ).contDiff.comp_contDiffOn
          ((contDiffOn_dz_param isOpen_univ hΨ).1.comp
            (f := fun p : ℝ × ℂ => (p.1, pathMap c χ p.1 p.2)) (contDiffOn_fst.prodMk hw)
              fun p hp => ⟨mem_univ _, mapsTo_pathMap hg hc hχ p.1 hp.2⟩))
  have h2 : ∀ t, (formInner χ ψ fun z => conj (dzbar (pathMap c χ t) z) •
      star (f' t (pathMap c χ t z))) = ∫ z, χ z • (conj (dzbar (pathMap c χ t) z) *
        inner ℂ (toVec (ψ z)) (toVec (star (f' t (pathMap c χ t z))))) := fun t => by
    simp only [formInner_eq_integral, map_smul, inner_smul_right]
  simp only [h1, h2]
  refine (((hasDerivAt_integral_cutoff (hk1.mul hk2) 0 hχ).const_mul (2 * I)).const_add
    (I * ℓ (L k))).congr_deriv (congrArg _ ?_)
  rw [formInner_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · have hd : ∀ {A : ℝ × ℂ → ℂ}, ContDiffOn ℝ ∞ A (univ ×ˢ upperHalfPlaneSet) →
        DifferentiableAt ℝ (fun t => A (t, z)) 0 := fun hA =>
      ((contDiffAt_param hA 0 hz).comp (0 : ℝ) (f := fun t => (t, z))
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have e1 : deriv (fun t => conj (dzbar (pathMap c χ t) z)) 0 = beltramiVelocity c χ z :=
      deriv.star
    have e2 : f' 0 z = f z := (hf' 0).2.eqOn hg (hc.1 0) hv
      (differentiableOn_of_isAdjointDifferential (hf' 0).1)
      (differentiableOn_of_isAdjointDifferential hf) hz
    refine congrArg (χ z • ·) ((deriv_fun_mul (hd hk1) (hd hk2)).trans ?_)
    rw [map_smul, inner_smul_right]
    beta_reduce
    rw [(dz_of_eq_self (fun z hz => pathMap_zero hg hc hχ hz) hz).2, e1, map_zero, zero_mul,
      add_zero, pathMap_zero hg hc hχ hz, e2]
  · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]

end FurtherTheory.Faithful

end
