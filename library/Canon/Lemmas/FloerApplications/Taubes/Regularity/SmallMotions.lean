/-
Small motions of a holomorphic curve and the fields that change its equation.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Cokernel
import Canon.Lemmas.FloerApplications.Taubes.Regularity.CriticalFamilies
import Canon.Lemmas.FloerApplications.Taubes.Regularity.StructureFields

/-!
# Small motions of a curve

A curve is moved by a function, by finitely many sections at its critical points and by a change of
the structure.  The motions that are considered are small, and the pairing of the function with a
fixed density is zero, so that translations are excluded.  There are finitely many changes of the
structure for which the changes of the equation span the cokernel of its linear part.

## Main definitions

* `FarFloer.Taubes.IsSmallMotion`: small motions that are holomorphic up to an error.

## Main results

* `FarFloer.Taubes.IsTransverseFrame.exists_fields`: the changes of the structure.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- Two vectors, one after the other. -/
def appendMap (k q : ℕ) : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q) →L[ℝ]
    EuclideanSpace ℝ (Fin (k + q)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 (Fin.append p.1 p.2)
      map_add' := fun p p' => by
        ext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      map_smul' := fun c p => by
        ext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp }

theorem appendMap_castAdd {k q : ℕ} (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q))
    (i : Fin k) : appendMap k q p (Fin.castAdd q i) = p.1 i :=
  Fin.append_left _ _ i

theorem appendMap_natAdd {k q : ℕ} (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q))
    (i : Fin q) : appendMap k q p (Fin.natAdd k i) = p.2 i :=
  Fin.append_right _ _ i

theorem norm_le_norm_appendMap {k q : ℕ} (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q)) :
    ‖p.1‖ ≤ ‖appendMap k q p‖ ∧ ‖p.2‖ ≤ ‖appendMap k q p‖ := by
  have h : ‖appendMap k q p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, appendMap_castAdd, appendMap_natAdd]
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖p.2‖]) (norm_nonneg _) |>.2,
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖p.1‖]) (norm_nonneg _) |>.2⟩

section Functions

variable {M : Type u} {v : Parametrisation M} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {f : v.Domain → ℂ} {z : v.Domain}

theorem jetSize_nonneg (X f : v.Domain → ℂ) (z : v.Domain) : 0 ≤ jetSize X f z := by
  unfold jetSize
  positivity

theorem mfderiv_smul_apply (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (c : ℝ) (a : ℂ) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c • f) z) a =
      c • (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) a :=
  congrArg (fun L : ℂ →L[ℝ] ℂ => L a) (const_smul_mfderiv hf c)

theorem jetSize_smul (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (c : ℝ) :
    jetSize X (c • f) z = |c| * jetSize X f z := by
  refine (congrArg₂ (fun a b => ‖c • f z‖ + ‖a‖ + ‖b‖) (mfderiv_smul_apply hf c _)
    (mfderiv_smul_apply hf c _)).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, ← mul_add, ← mul_add]
  rfl

theorem surfaceOperator_smul_apply (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (c : ℝ) :
    surfaceOperator v X T (c • f) z = c • surfaceOperator v X T f z := by
  by_cases hz : z ∈ v.punctures
  · simp [surfaceOperator, hz]
  · simp only [surfaceOperator, hz, if_false]
    refine (congrArg₂ (fun a b => a + I * b + T z (c • f z)) (mfderiv_smul_apply hf c _)
      (mfderiv_smul_apply hf c _)).trans ?_
    rw [map_smul, mul_smul_comm, ← smul_add, ← smul_add]

end Functions

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

section Structure

variable {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {v : Parametrisation M} {X : v.Domain → ℂ}

/-- The change of the equation has its support in that of the section. -/
theorem tsupport_sectionVariation_subset (e : v.Domain → ℝ × Space) (X : v.Domain → ℂ)
    (η : v.Domain → ℝ × Space) : tsupport (sectionVariation α J v e X η) ⊆ tsupport η := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport η)
  by_contra h
  refine hz ?_
  rw [sectionVariation, linearisedEquation_eq_zero (notMem_tsupport_iff_eventuallyEq.1 h)]
  exact normalQuotient_zero

theorem IsNearlyHolomorphic.mono {b b' : v.Domain → ℝ} (h : IsNearlyHolomorphic α J v X b)
    (hb : ∀ z ∈ immersedPart v, b z ≤ b' z) : IsNearlyHolomorphic α J v X b' := fun z hz =>
  (h z hz).imp fun _ ha => ha.trans (hb z hz)

end Structure

variable {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {k : ℕ}

variable (α J v e X) in
/-- The function `h` with pairing zero and the numbers `κ` give a small motion of the curve `v`, at
most `δ w`, that is holomorphic for the structure `J'` up to an error `b w`. -/
structure IsSmallMotion (τ : Fin k → v.Domain → ℝ × Space) (E : TangentBundle (𝓡 3) M → M)
    (z₀ : v.Domain) (θ : ℂ → ℂ) (w : v.Domain → ℝ) (δ : ℝ) (J' : EndomorphismField (𝓡 3) M) (b : ℝ)
    (h : v.Domain → ℂ) (κ : EuclideanSpace ℝ (Fin k)) : Prop where
  isSmallFunction : IsSmallFunction α J.1 v (δ • w) h
  norm_le : ‖κ‖ ≤ δ
  chartPairing_eq : chartPairing z₀ θ h = 0
  isNearlyHolomorphic : IsNearlyHolomorphic α J' (moved E v (motion α J.1 v e τ h κ)) X (b • w)

/-- There are finitely many fields of endomorphisms for which the changes of the equation of `v`
span the cokernel of its operator. -/
theorem IsTransverseFrame.exists_fields [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hv : IsTransverseFrame α J.1 v σ l e X T A)
    (h0 : ¬ IsOrbitCylinder α v) :
    ∃ (q : ℕ) (B : Fin q → EndomorphismField (𝓡 3) M) (Y : Fin q → v.Domain → ℂ),
      (∀ i, IsStructureField α (B i)) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Y i) ∧ tsupport (Y i) ⊆ v.interior) ∧
      (∀ i, ∀ z ∈ v.interior, structureVariation α J.1 v e X (B i) z = Y i z) ∧
      ∀ g ∈ surfaceFields v σ, ∃ f ∈ surfaceFields v σ, ∃ c : Fin q → ℝ,
        ∀ z, surfaceOperator v X T f z + ∑ i, c i • Y i z = g z := by
  have hvJ := hv.isCurve
  have := hvJ.1
  have := hvJ.2.1
  have := hvJ.2.2.1
  have := hvJ.2.2.2.1
  obtain ⟨V, hV, hVo, hV0, hB⟩ := hv.exists_forall_structureVariation_eq hα hn h0
  obtain ⟨q, Y, hY, hYs⟩ := exists_forall_eq_add_sum hv.isSurfaceField hv.isSurfacePotential
    hv.isNondegeneratePotential hVo hV0 fun _ hz => (hV hz).1
  choose B hB1 hB2 using fun i => hB (Y i) (hY i).1 (hY i).2
  exact ⟨q, B, Y, hB1, fun i => ⟨(hY i).1, (hY i).2.trans fun _ hz => (hV hz).1⟩, hB2, hYs⟩

end FarFloer.Taubes
