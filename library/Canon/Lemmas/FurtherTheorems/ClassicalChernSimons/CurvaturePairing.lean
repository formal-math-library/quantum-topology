/-
The pairing of the curvature of a connection with the sections of the adjoint bundle.
-/
import Canon.ChernSimons.Classical.PrequantumBundle
import Canon.Lemmas.FurtherTheory.ChernSimons.GaugeFormula
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.TwoFormExact

/-!
# The curvature against the sections of the adjoint bundle

A section of the adjoint bundle is an equivariant function `ζ` on the total space.  The two-form
`⟨Ω, ζ⟩`, for the curvature `Ω` of a connection, is the pullback of a smooth two-form of the
surface.  If its integral vanishes for every `ζ` and the invariant form is nondegenerate, the
connection is flat.

## Main results

* `FurtherTheorems.ClassicalChernSimons.exists_curvaturePairing`
* `FurtherTheorems.ClassicalChernSimons.curvatureForm_eq_zero_of_forall`
-/

open Bundle MulOpposite Set ChernSimons
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

omit [IsTopologicalGroup G] in
/-- The curvature at translated points on tangent vectors with the same projections. -/
theorem curvatureForm_congr (A : P.Connection) (q : P.bundle.E) (g : G)
    {u v : TangentSpace P.IQ q} {u' v' : TangentSpace P.IQ (op g • q)}
    (hu : (mfderiv P.IQ (𝓡 2) P.bundle.proj q u : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv P.IQ (𝓡 2) P.bundle.proj (op g • q) u' : EuclideanSpace ℝ (Fin 2)))
    (hv : (mfderiv P.IQ (𝓡 2) P.bundle.proj q v : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv P.IQ (𝓡 2) P.bundle.proj (op g • q) v' : EuclideanSpace ℝ (Fin 2))) :
    LieGroup.curvatureForm I P.IQ A.1 (op g • q) u' v' =
      LieGroup.adjoint I G g⁻¹ (LieGroup.curvatureForm I P.IQ A.1 q u v) := by
  have hA : P.bundle.IsConnection I P.IQ P.isSmooth A.1 := A.2
  -- a vector is the translate of one with the same projection plus a vertical vector
  have hdec : ∀ (u : TangentSpace P.IQ q) (u' : TangentSpace P.IQ (op g • q)),
      (mfderiv P.IQ (𝓡 2) P.bundle.proj q u : EuclideanSpace ℝ (Fin 2)) =
        (mfderiv P.IQ (𝓡 2) P.bundle.proj (op g • q) u' : EuclideanSpace ℝ (Fin 2)) →
      ∃ ζ : GroupLieAlgebra I G, (u' : P.EQ) =
        @id P.EQ (mfderiv P.IQ P.IQ (fun r : P.bundle.E => op g • r) q u) +
          @id P.EQ (mfderiv I P.IQ (fun a : G => op a • (op g • q)) 1 ζ) := fun u u' h => by
    have hw := mfderiv_comp_apply_of_eq (g := P.bundle.proj)
      (f := fun r : P.bundle.E => op g • r) q
      (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
      ((P.isSmooth.contMDiff_smul.comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)) rfl u
    rw [show (P.bundle.proj ∘ fun r : P.bundle.E => op g • r) = P.bundle.proj from
      funext fun r => P.bundle.proj_smul _ _] at hw
    have h0 : mfderiv P.IQ (𝓡 2) P.bundle.proj (op g • q)
        (u' - mfderiv P.IQ P.IQ (fun r : P.bundle.E => op g • r) q u) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact h.symm.trans hw
    obtain ⟨ζ, hζ⟩ := SurfaceBundle.exists_eq_mfderiv_orbit (op g • q) h0
    exact ⟨ζ, sub_eq_iff_eq_add'.1 hζ.symm⟩
  have hadd : ∀ (a : P.EQ) (ζ : GroupLieAlgebra I G) (c : P.EQ),
      LieGroup.curvatureForm I P.IQ A.1 (op g • q)
        (a + @id P.EQ (mfderiv I P.IQ (fun a : G => op a • (op g • q)) 1 ζ)) c =
        LieGroup.curvatureForm I P.IQ A.1 (op g • q) a c := fun a ζ c => by
    rw [PrincipalBundle.curvatureForm_add_left]
    exact (congrArg (_ + ·) (hA.curvatureForm_vertical (op g • q) ζ c)).trans (add_zero _)
  obtain ⟨ζ, hζ⟩ := hdec u u' hu
  obtain ⟨η, hη⟩ := hdec v v' hv
  rw [← hA.curvatureForm_smul]
  refine (congrArg₂ (LieGroup.curvatureForm I P.IQ A.1 (op g • q)) hζ hη).trans
    ((hadd _ ζ _).trans ?_)
  refine (PrincipalBundle.curvatureForm_swap _ _ _).trans
    ((congrArg Neg.neg (hadd _ η _)).trans ?_)
  exact (PrincipalBundle.curvatureForm_swap _ _ _).symm

omit [IsTopologicalGroup G] in
/-- **The pairing of the curvature with a section of the adjoint bundle** is the pullback of a
smooth two-form of the surface. -/
theorem exists_curvaturePairing (pol : LieGroup.InvariantQuadraticForm I G) (A : P.Connection)
    {ζ : P.bundle.E → GroupLieAlgebra I G}
    (hζ : ContMDiff P.IQ 𝓘(ℝ, E) ∞ fun q => @id E (ζ q))
    (hζg : ∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q)) :
    ∃ β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 2) β ∧ ∀ (q : P.bundle.E) (u v : TangentSpace P.IQ q),
        β (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
            mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
          pol.1 ![LieGroup.curvatureForm I P.IQ A.1 q u v, ζ q] := by
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  have hA : P.bundle.IsConnection I P.IQ P.isSmooth A.1 := A.2
  obtain ⟨Φ, hΦ, hΦc⟩ := LieGroup.exists_curvatureTwoForm
    (LieGroup.isSmoothForm_oneForm hA.contMDiff)
  set B := invariantPairing pol with hB
  have hval : ∀ (q : P.bundle.E) (u : Fin 2 → TangentSpace P.IQ q),
      (B (@id E (ζ q))).compContinuousAlternatingMap (Φ q) u =
        B (ζ q) (LieGroup.curvatureForm I P.IQ A.1 q (u 0) (u 1)) := fun q u => by
    refine congrArg (B (ζ q)) (Eq.trans ?_ (hΦc q (u 0) (u 1)))
    exact congrArg (Φ q) (funext fun i => by fin_cases i <;> rfl)
  obtain ⟨β, hβ, hπ⟩ := exists_descendedForm
    (Manifold.IsSmoothForm.bilinear_comp B hζ hΦ) fun q g u u' hu => by
      rw [hval, hval, curvatureForm_congr A q g (hu 0) (hu 1), hζg g q]
      exact invariantPairing_adjoint pol g⁻¹ (ζ q) _
  refine ⟨β, hβ, fun q u v => ?_⟩
  have h := congrArg (fun T : P.EQ [⋀^Fin 2]→L[ℝ] ℝ => T ![u, v]) (congrFun hπ q)
  rw [invariantForm_comm pol]
  refine Eq.trans ?_ (h.trans (hval q ![u, v]))
  exact congrArg (β (P.bundle.proj q)) (funext fun i => by fin_cases i <;> rfl)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The adjoint bundle has a section with a given value at a point of the total space. -/
theorem exists_adjointSection (P : SurfaceBundle I G) (q₀ : P.bundle.E)
    (Z : GroupLieAlgebra I G) :
    ∃ ζ : P.bundle.E → GroupLieAlgebra I G,
      ContMDiff P.IQ 𝓘(ℝ, E) ∞ (fun q => @id E (ζ q)) ∧
      (∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q)) ∧ ζ q₀ = Z := by
  obtain ⟨e, hb, heq, hes, -⟩ := P.isSmooth.exists_trivialization (P.bundle.proj q₀)
  obtain ⟨χ, -, hχe⟩ := ((SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2)
    (P.bundle.proj q₀)).mem_iff).1 (e.open_baseSet.mem_nhds hb)
  set τ : P.bundle.E → G := fun q => (e q).2
  set Y : GroupLieAlgebra I G := LieGroup.adjoint I G (τ q₀) Z with hY
  have hτs : ContMDiffOn P.IQ I ∞ τ e.source := contMDiff_snd.comp_contMDiffOn hes
  let k (q : P.bundle.E) : E := χ (P.bundle.proj q) • @id E (LieGroup.adjoint I G (τ q)⁻¹ Y)
  refine ⟨k, fun q => ?_, fun g q => ?_, ?_⟩
  · by_cases hq : P.bundle.proj q ∈ tsupport χ
    · have hs : q ∈ e.source := e.mem_source.mpr (hχe hq)
      exact (χ.contMDiff.comp P.isSmooth.contMDiff_proj).contMDiffAt.smul
        (((LieGroup.contMDiff_adjoint_apply I).comp_contMDiffOn
          (hτs.inv.prodMk contMDiffOn_const)).contMDiffAt (e.open_source.mem_nhds hs))
    · refine (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [P.isSmooth.contMDiff_proj.continuous.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hq)] with r hr
      show χ (P.bundle.proj r) • _ = (0 : E)
      rw [image_eq_zero_of_notMem_tsupport hr, zero_smul]
  · show χ (P.bundle.proj (op g • q)) • @id E (LieGroup.adjoint I G (e (op g • q)).2⁻¹ Y) =
      (show E →L[ℝ] E from LieGroup.adjoint I G g⁻¹)
        (χ (P.bundle.proj q) • @id E (LieGroup.adjoint I G (e q).2⁻¹ Y))
    rw [map_smul, P.bundle.proj_smul]
    by_cases hq : P.bundle.proj q ∈ tsupport χ
    · rw [heq q (e.mem_source.mpr (hχe hq)) g, mul_inv_rev]
      exact congrArg (fun z : E => χ (P.bundle.proj q) • z) (LieGroup.adjoint_mul_apply I _ _ Y)
    · rw [image_eq_zero_of_notMem_tsupport hq, zero_smul, zero_smul]
  · show k q₀ = @id E Z
    simp only [k, χ.eq_one, one_smul]
    rw [hY, ← LieGroup.adjoint_mul_apply, inv_mul_cancel, LieGroup.adjoint,
      show (fun h : G => 1 * h * (1 : G)⁻¹) = id from funext fun h => by simp, mfderiv_id]
    rfl

omit [IsTopologicalGroup G] in
/-- **The zeros of the moment map are the flat connections.** If the integral of the pairing of the
curvature with each section of the adjoint bundle vanishes, and the invariant form is
nondegenerate, the curvature vanishes. -/
theorem curvatureForm_eq_zero_of_forall {pol : LieGroup.InvariantQuadraticForm I G}
    (hnd : IsNondegenerateForm pol) {A : P.Connection}
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2)
    (h : ∀ ζ : P.bundle.E → GroupLieAlgebra I G,
      ContMDiff P.IQ 𝓘(ℝ, E) ∞ (fun q => @id E (ζ q)) →
      (∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q)) →
      ∀ β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ,
        Manifold.IsSmoothForm (𝓡 2) β →
        (∀ (q : P.bundle.E) (u v : TangentSpace P.IQ q),
          β (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
              mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
            pol.1 ![LieGroup.curvatureForm I P.IQ A.1 q u v, ζ q]) →
        Manifold.chainIntegral (𝓡 2) β y.chain = 0)
    (q : P.bundle.E) (u v : TangentSpace P.IQ q) :
    LieGroup.curvatureForm I P.IQ A.1 q u v = 0 := by
  refine hnd _ fun Z => ?_
  obtain ⟨ζ, hζ, hζg, rfl⟩ := exists_adjointSection P q Z
  obtain ⟨β, hβ, hβv⟩ := exists_curvaturePairing pol A hζ hζg
  have hzero : β = 0 := by
    refine y.eq_zero_of_forall_chainIntegral_eq_zero hβ fun f hf => ?_
    have hsmul : Manifold.IsSmoothForm (𝓡 2) fun x => f x • β x :=
      Manifold.IsSmoothForm.bilinear_comp (ContinuousLinearMap.lsmul ℝ ℝ) hf hβ
    refine h (fun q => f (P.bundle.proj q) • ζ q)
      ((hf.comp P.isSmooth.contMDiff_proj).smul hζ :
        ContMDiff P.IQ 𝓘(ℝ, E) ∞ fun q => f (P.bundle.proj q) • @id E (ζ q)) (fun g q => ?_) _
      hsmul fun q u v => ?_
    · rw [P.bundle.proj_smul, hζg, map_smul]
    · rw [invariantForm_comm pol, invariantForm_smul, invariantForm_comm pol]
      exact congrArg (f (P.bundle.proj q) • ·) (hβv q u v)
  rw [← hβv q u v, hzero]
  rfl

end FurtherTheorems.ClassicalChernSimons
