/-
The weight of the framed Kontsevich integral with one representation for every component.
-/
import Canon.Lemmas.Kontsevich.ClosedBraid.KillingValue
import Canon.Lemmas.QuantumInvariant.PermTensor
import Canon.Lemmas.StrandChord.LieWeight.ColourTrace
import Mathlib.RingTheory.Idempotents

/-!
# The coloured weight of the framed integral and the traces of a braid word

A representation of a simple Lie algebra with complete orthogonal idempotents commuting with it
holds one representation for every colour.  A functional on chord diagrams with the coloured state
sums of the components gives the framed Kontsevich integral of a framed closure of a braid word
the trace, over the tensor power, of the colours of the strands times the balanced element and
the braidings along the word.

## Main results

* `LieAlgebra.IsSimple.exists_lieEquiv_forall_trace_idempotent_eq`: an automorphism that reverses
  the traces against every idempotent commuting with a representation.
* `Kontsevich.ofPowerSeries_colouredWeight_framedLinkIntegral_eq_trace`.
-/

open scoped TensorProduct Manifold
open UniversalEnvelopingAlgebra Braid Braid.BraidGroup StrandChord ChordDiagram QuantumGroup

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An automorphism of a simple Lie algebra over an algebraically closed field of characteristic
zero that reverses the trace of products in every representation does so against every idempotent
that commutes with the representation. -/
theorem LieAlgebra.IsSimple.exists_lieEquiv_forall_trace_idempotent_eq (g : Type) [LieRing g]
    [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] :
    ∃ θ : g ≃ₗ⁅ℂ⁆ g, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {P : Module.End ℂ V}, IsIdempotentElem P →
        (∀ x, Commute (ρ x) P) → ∀ l : List g,
          LinearMap.trace ℂ V (P * (l.map fun x => ρ (θ x)).prod) =
            (-1) ^ l.length * LinearMap.trace ℂ V (P * (l.map ρ).reverse.prod) := by
  obtain ⟨θ, hθ⟩ := LieAlgebra.IsSimple.exists_lieEquiv_forall_trace_eq ℂ g
  refine ⟨θ, fun V _ _ _ ρ P hP hρP l => ?_⟩
  set π := P.rangeRestrict
  set e := (LinearMap.range P).subtype
  have hπe : π ∘ₗ e = LinearMap.id := LinearMap.ext fun v => Subtype.ext (by
    obtain ⟨u, hu⟩ := v.2
    change P v.1 = v.1
    rw [← hu, ← Module.End.mul_apply, hP.eq])
  have heπ : e ∘ₗ π = P := rfl
  have hmul : ∀ (a c : Module.End ℂ V), Commute a P →
      (π ∘ₗ a ∘ₗ e) * (π ∘ₗ c ∘ₗ e) = π ∘ₗ (a * c) ∘ₗ e := fun a c ha =>
    LinearMap.ext fun v => Subtype.ext (by
      show P (a (P (c v.1))) = P (a (c v.1))
      rw [← Module.End.mul_apply a, ha.eq, Module.End.mul_apply, ← Module.End.mul_apply P P,
        hP.eq])
  let ρ' : g →ₗ⁅ℂ⁆ Module.End ℂ (LinearMap.range P) :=
    { toFun := fun x => π ∘ₗ ρ x ∘ₗ e
      map_add' := fun x y => by rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := fun c x => by
        rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]
      map_lie' := fun {x y} => by
        rw [Ring.lie_def, hmul _ _ (hρP x), hmul _ _ (hρP y), ← LinearMap.comp_sub,
          ← LinearMap.sub_comp, ← Ring.lie_def, ← LieHom.map_lie] }
  rw [LinearMap.trace_mul_prod_eq_trace_prod_compress hπe heπ _ fun x => hρP (θ x),
    ← List.map_reverse,
    LinearMap.trace_mul_prod_eq_trace_prod_compress hπe heπ _ fun x => hρP x, List.map_reverse]
  exact hθ _ ρ' l

namespace Kontsevich

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {N : ℕ}

/-- **The coloured weight of the framed integral is the coloured trace of the word.**  For a
representation of a simple Lie algebra with complete orthogonal idempotents commuting with it, a
colour for every component and the data of an `U_h(g)`, a functional with the coloured state sums
gives the framed integral the trace of the colours of the strands times the balanced element on
every strand times the braidings along a word of which the link is a framed closure. -/
theorem ofPowerSeries_colouredWeight_framedLinkIntegral_eq_trace
    (bK : Module.Basis (Fin N) ℂ g)
    (hbK : ∀ i j, killingForm ℂ g (bK i) (bK j) = if i = j then 1 else 0)
    (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {J : Type} [Fintype J] {p : J → Module.End ℂ V}
    (hp : CompleteOrthogonalIdempotents p) (hρp : ∀ j x, Commute (ρ x) (p j))
    {m : ℕ} (κ : Fin m → J) (W : Space ℂ m →ₗ[ℂ] ℂ)
    (hW : ∀ (u : Fin m → List ℕ) (hu : IsCode u),
      W (Space.of ℂ (OnCircles.mk u hu)) = ∑ σ : ↥(flat u).toFinset → Fin N,
        ∏ c, LinearMap.trace ℂ V (p (κ c) * (stateOps bK ρ u σ c).prod))
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    {r : ℕ} {𝔥 : LieSubalgebra ℂ g} (b : LieAlgebra.Basis (Fin r) 𝔥) (C : CartanDatum (Fin r))
    (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (hC' : C.IsIndecomposable)
    (w₀ : List (Fin r)) (hw₀ : C.IsLongestWord w₀) (i : Fin r)
    (ψ : UhB ℂ C (UhB.killingParameter b C i) ≃ₐ[PowerSeries ℂ]
      Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
    (hψ : QuantumInvariant.IsKillingLinkValue.IsLift b ψ) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {e : Fin m → ReshetikhinTuraev.Component w} (hw : Braid.IsFramedClosure w L.toSphere e)
    {lab : Fin n → Fin m} (hlab : ∀ s, e (lab s) = ReshetikhinTuraev.Component.mk w s) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun d => W ((framedLinkIntegral L).term d)) =
      (SiteMatrix.permTensor (1 : Equiv.Perm (Fin n)) (fun s =>
          (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V) (p (κ (lab s)))).map
            (algebraMap ℂ (LaurentSeries ℂ))) *
        (QuantumInvariant.IsLinkValue.powOp (QuantumInvariant.IsKillingWordValue.actionMatrix ρ ψ
            (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) :
              UhB ℂ C (UhB.killingParameter b C i))) *
          QuantumInvariant.IsLinkValue.wordOp
            (QuantumInvariant.IsKillingWordValue.braidingMatrix ρ ψ
              (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1) w :
          Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
            (LaurentSeries ℂ))).trace := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one
  have hB := LieModule.traceForm_lieInvariant ℂ g g
  have hfam : Raw.IsInvariantFamily ℂ fun a => UniversalEnvelopingAlgebra.ι ℂ (bK a) :=
    Raw.isInvariantFamily_orthonormal (killingForm ℂ g) hB bK hbK (UniversalEnvelopingAlgebra.ι ℂ)
  have hρp' : ∀ a j, Commute (lift ℂ ρ a) (p j) := fun a j =>
    commute_algHom_of_forall _ (fun x => by rw [lift_ι_apply]; exact hρp j x) a
  obtain ⟨v, hv0, hεv, hv, hx⟩ :=
    QuantumInvariant.IsKillingWordValue.exists_series_trace_colour_weightOperator bK hbK hfam hφ ρ
      hp hρp' b C hb hC hC' w₀ hw₀ i ψ hψ
  have hτ := QuantumGroup.UhB.isSymmInvariantTensor_sum_tmul_self bK hbK
  have hW' : ∀ j, PowerSeries.coeff j (CompletedChordAlgebra.lieWeightSeries ℂ hfam
      (CompletedChordAlgebra.evalChords ℂ 1 φ)) ∈ invariants ℂ g 3 := fun j => by
    rw [CompletedChordAlgebra.lieWeightSeries_evalChords]
    exact (Associator.IsDrinfeldAssociator.isAlgAssociator_eval hφ hτ).invariant j
  obtain ⟨θ, hθ⟩ := LieAlgebra.IsSimple.exists_lieEquiv_forall_trace_idempotent_eq g
  rw [apply_framedLinkIntegral_eq_trace hfam kzAssociator_isAssociator hφ ρ
      (fun c => hp.idem (κ c)) (fun c a => hρp' a (κ c)) hW
      (fun ho hnd X => ChordAlgebra.apply_closures_reverse (killingForm ℂ g) bK hbK θ.toLieHom
        (fun y z => LieAlgebra.killingForm_of_equiv_apply θ y z) ρ
        (T := fun c => LinearMap.trace ℂ V ∘ₗ LinearMap.mulLeft ℂ (p (κ c)))
        (fun c l => hθ V ρ (hp.idem (κ c)) (hρp (κ c)) l) hW ho hnd X) L hw hlab,
    mapCoeffs_trace_mul_eq_of_coil hfam (killingForm ℂ g) hB hbK hτ.2
      (LieAlgebra.IsSimple.span_lie_eq_top ℂ g) (isAssociator_evalChords hφ) hW' v hv0 hεv hv
      (lift ℂ ρ) _ _ fun y =>
        (commute_colourEnd_tensorEnd _ (fun s a => hρp' a (κ (lab s))) y).symm,
    hx n (fun s => κ (lab s)) w, QuantumInvariant.IsKillingWordValue.operatorMatrix_C_colourEnd]

end Kontsevich

end
