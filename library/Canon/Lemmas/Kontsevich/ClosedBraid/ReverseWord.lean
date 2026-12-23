/-
The weight of the framed Kontsevich integral as the trace of a word read backwards.
-/
import Canon.Lemmas.Kontsevich.ClosedBraid.KillingUnique

/-!
# The traces of a braid word and of the word read backwards

For every Drinfeld associator the weight of the framed Kontsevich integral of a framed closure of a
braid word is the trace of the operator of the braid times the coproduct of the inverse zigzag. So
it is also the trace of the matrices of the word read backwards, in the normalisation of the Killing
form, and the two traces agree.

## Main results

* `Kontsevich.lieWeightSeries_framedLinkIntegral_eq_trace`.
* `Kontsevich.ofPowerSeries_lieWeightSeries_framedLinkIntegral_eq_trace_reverse`.
* `QuantumInvariant.IsKillingWordValue.of_reverse`.
-/

open scoped TensorProduct Manifold
open UniversalEnvelopingAlgebra Braid Braid.BraidGroup StrandChord QuantumGroup

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Kontsevich

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {N : ℕ} {b : Module.Basis (Fin N) ℂ g}

/-- The weight of the framed integral of a framed closure of a braid word is the trace of the
operator of the braid times the coproduct of the inverse zigzag, for every Drinfeld associator. -/
theorem lieWeightSeries_framedLinkIntegral_eq_trace
    (hx : Raw.IsInvariantFamily ℂ fun a => UniversalEnvelopingAlgebra.ι ℂ (b a))
    {φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : ℂ) φ)
    (B : LinearMap.BilinForm ℂ g) (hB : B.lieInvariant g)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    {e : Fin m → ReshetikhinTuraev.Component w} (he : Braid.IsFramedClosure w L.toSphere e) :
    ChordDiagram.lieWeightSeries B hB b hb ρ m (framedLinkIntegral L) =
      PowerSeries.mapCoeffs (LinearMap.trace ℂ (⨂[ℂ] (_ : Fin n), V))
        (PowerSeries.map (tensorEnd (lift ℂ ρ)).toRingHom
            (PowerSeries.map (lift ℂ (legSumOn ℂ g (Fin n) Finset.univ)).toRingHom
              (zigzagSeries hx (CompletedChordAlgebra.evalChords ℂ 1 φ))) *
          CompletedChordAlgebra.weightOperator hx (lift ℂ ρ)
            (braidRep (isAssociator_evalChords hφ) n (BraidGroup.mk n (FreeGroup.mk w)))) := by
  obtain ⟨f, C, hC, hL, -, hw⟩ := L.exists_isClosedBraidFrom_of_isFramedClosure he
  obtain ⟨comp, o, ho, hnd, hf, hcyc⟩ := Braid.exists_cycleLists hC.1
  ext d
  rw [← coeff_trace_closedBraid hx (lift ℂ ρ) B hB hb ρ (fun z => lift_ι_apply ℂ ρ z)
      (isAssociator_evalChords hφ) _ ho hnd (fun i h => by simpa [h] using hf i)
      (fun i => by rw [← hcyc i, strandPerm_eq_toPerm_inv]; rfl),
    ← framedLinkIntegral_eq_closures_evalChords kzAssociator_isAssociator hφ hC L hL hw ho hnd hf
      hcyc d]
  exact PowerSeries.coeff_mk d fun d =>
    ChordDiagram.lieWeightSystem B hB b hb ρ m ((framedLinkIntegral L).term d)

end Kontsevich

open QuantumInvariant QuantumInvariant.IsKillingWordValue

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {m r : ℕ} {𝔥 : LieSubalgebra ℂ g} (b : LieAlgebra.Basis (Fin r) 𝔥)
  (C : CartanDatum (Fin r)) (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType)
  (hC' : C.IsIndecomposable) (w₀ : List (Fin r)) (hw₀ : C.IsLongestWord w₀) (i : Fin r)
  (ψ : UhB ℂ C (UhB.killingParameter b C i) ≃ₐ[PowerSeries ℂ]
    Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)) (hψ : IsKillingLinkValue.IsLift b ψ)
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w}

include hψ

/-- **The weight of the framed integral is the trace of the word read backwards**: the trace, over
the tensor power of the module of a representation, of the balanced element on every strand times
the braidings along the word read backwards. -/
theorem Kontsevich.ofPowerSeries_lieWeightSeries_framedLinkIntegral_eq_trace_reverse {N : ℕ}
    {o : Module.Basis (Fin N) ℂ g}
    (ho : ∀ i j, killingForm ℂ g (o i) (o j) = if i = j then 1 else 0)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (hw : Braid.IsFramedClosure w L.toSphere e) :
    HahnSeries.ofPowerSeries ℤ ℂ (ChordDiagram.lieWeightSeries (killingForm ℂ g)
        (LieModule.traceForm_lieInvariant ℂ g g) o ho ρ m (framedLinkIntegral L)) =
      (IsLinkValue.powOp (actionMatrix ρ ψ (UhB.rootK ℂ C (UhB.killingParameter b C i)
          (-C.twoRho) : UhB ℂ C (UhB.killingParameter b C i))) *
        IsLinkValue.wordOp
          (braidingMatrix ρ ψ (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1) w.reverse :
        Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
          (LaurentSeries ℂ)).trace := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one
  have hB := LieModule.traceForm_lieInvariant ℂ g g
  have hfam : Raw.IsInvariantFamily ℂ fun a => UniversalEnvelopingAlgebra.ι ℂ (o a) :=
    Raw.isInvariantFamily_orthonormal (killingForm ℂ g) hB o ho (UniversalEnvelopingAlgebra.ι ℂ)
  obtain ⟨v, hv0, hεv, hv, hx⟩ := exists_series_trace_colour_weightOperator o ho hfam hφ ρ
    (p := fun _ : Fin 1 => 1) ⟨⟨fun _ => IsIdempotentElem.one,
      fun i j h => absurd (Subsingleton.elim i j) h⟩, by simp⟩ (fun _ _ => Commute.one_right _)
    b C hb hC hC' w₀ hw₀ i ψ hψ
  have hτ := UhB.isSymmInvariantTensor_sum_tmul_self o ho
  have hW : ∀ i, PowerSeries.coeff i (CompletedChordAlgebra.lieWeightSeries ℂ hfam
      (CompletedChordAlgebra.evalChords ℂ 1 φ)) ∈ invariants ℂ g 3 := fun i => by
    rw [CompletedChordAlgebra.lieWeightSeries_evalChords]
    exact (Associator.IsDrinfeldAssociator.isAlgAssociator_eval hφ hτ).invariant i
  have h := hx n (fun _ => 0) w.reverse
  rw [List.reverse_reverse] at h
  rw [lieWeightSeries_framedLinkIntegral_eq_trace hfam hφ _ hB ho ρ L hw,
    mapCoeffs_trace_eq_of_coil hfam (killingForm ℂ g) hB ho hτ.2
      (LieAlgebra.IsSimple.span_lie_eq_top ℂ g) (isAssociator_evalChords hφ) hW v hv0 hεv hv
      (lift ℂ ρ) _]
  simpa [colourEnd_one] using h

/-- The trace of a braid word read backwards is a value of the closure of the word. -/
theorem QuantumInvariant.IsKillingWordValue.of_reverse
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hw : Braid.IsFramedClosure w L e) {x : PowerSeries ℂ} (hx : HahnSeries.ofPowerSeries ℤ ℂ x =
      (IsLinkValue.powOp (actionMatrix ρ ψ (UhB.rootK ℂ C (UhB.killingParameter b C i)
          (-C.twoRho) : UhB ℂ C (UhB.killingParameter b C i))) *
        IsLinkValue.wordOp
          (braidingMatrix ρ ψ (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1) w.reverse :
        Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
          (LaurentSeries ℂ)).trace) :
    IsKillingWordValue ρ L x := by
  have : LieAlgebra.IsKilling ℂ g := b.isKilling C hb hC
  obtain ⟨o, ho⟩ := LinearMap.BilinForm.exists_orthonormal_basis
    (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g) (LieModule.traceForm_isSymm ℂ g g)
  obtain ⟨y, hy⟩ := exists_ofPowerSeries_trace_eq ρ ψ hC w₀ w
    (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) : UhB ℂ C (UhB.killingParameter b C i))
  obtain ⟨f, L₀, h1, h2, h3, h4⟩ := id hw
  let L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m := ⟨L₀, L.framing⟩
  have hw' : Braid.IsFramedClosure w L'.toSphere e :=
    ⟨f, L₀, h1, Knot.Link.IsotopicB.refl _, h3, h4⟩
  have hxy : x = y := by
    rw [← Kontsevich.lieWeightSeries_framedLinkIntegral_eq_of_isKillingWordValue o ho ρ L'
      ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, ψ, hψ, n, w, e, hw', hy⟩]
    exact HahnSeries.ofPowerSeries_injective (hx.trans
      (Kontsevich.ofPowerSeries_lieWeightSeries_framedLinkIntegral_eq_trace_reverse ρ b C hb hC hC'
        w₀ hw₀ i ψ hψ ho L' hw').symm)
  exact ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, ψ, hψ, n, w, e, hw, hxy ▸ hy⟩

end
