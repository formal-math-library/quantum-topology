/-
Degrees of the critical connections of isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Degree

/-!
# Degrees on isomorphic bundles

Let two perturbations of the Chern-Simons functions of isomorphic bundles over a closed orbifold of
dimension three have the same values at corresponding connections.  Then the classes of critical
connections correspond, and the differences of their degrees are the same.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.exists_criticalClass_equiv`
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {F : QuaternionBundle N.frame}
  {Φ : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Critical connections of isomorphic bundles** and their degrees. -/
theorem exists_criticalClass_equiv (h : N.bundle.IsBundleMap F (.refl N.Slice) Φ 1 c)
    {S : SliceTerm F} (hS : ∀ a b, N.bundle.IsConnection a → F.IsConnection b →
      (∀ x, a x = formMap 1 (Φ x).symm (b x) + c x) → N.term.function a = S.function b) :
    ∃ e : S.CriticalClass ≃ N.CriticalClass, ∀ {ν : ℕ} {δ : N.CriticalClass → ZMod ν},
      N.IsIndexDegree δ → IsIndexDegree { N with bundle := F, term := S } (δ ∘ e) := by
  have ht := h.isTurn
  obtain ⟨G, h1, -, h2, -⟩ := h.exists_carry hS
  have h3 (b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
      S.IsCritical b ↔ N.term.IsCritical (ht.carry b) := by
    rw [← h2, (h1 (ht.carry b) b).2 fun x => ht.carry_apply b x]
  let e : S.CriticalClass ≃ N.CriticalClass :=
    Quotient.congr (ht.carry.subtypeEquiv h3) fun _ _ => ht.isGaugeEquivalent_carry.symm
  refine ⟨e, fun {ν δ} hδ s t A R C hA hb hC hk => ?_⟩
  obtain ⟨C', hC'⟩ := N.cylinder.isEndSystem.exists_isSobolevPiece_univ
  replace hC' := N.bundle.cylinder.imaginaryForms.isEmbedded hC'
  have hA₁ := ht.cylinder.isConnection_carry.2 hA
  have h4 (b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) {p : ℝ × N.Slice}
      (h : A p = liftForm (b p.2)) : ht.cylinder.carry A p = liftForm (ht.carry b p.2) := by
    refine PiLp.ext fun i => ?_
    rw [ht.cylinder.carry_apply, PiLp.add_apply, formMap_one_apply, h]
    refine Fin.cases ((add_zero _).trans (map_zero _)) (fun i => ?_) i
    exact congrArg (· + c p.2 i) (formMap_one_apply (Φ p.2).symm (b p.2) i).symm
  have h5 (k : Fin 1 ⊕ Fin 1) : (N.cylinder.toEnd k).IsConstantAfter (ht.cylinder.carry A)
      (limits (e s) (e t) k) R := by
    rcases k with k | k
    · obtain ⟨X, hX, h⟩ := hk (.inl k)
      exact ⟨⟨_, (h3 X.1).1 X.2⟩, congrArg e hX, fun τ y hτ => h4 X.1 (h τ y hτ)⟩
    · obtain ⟨X, hX, h⟩ := hk (.inr k)
      exact ⟨⟨_, (h3 X.1).1 X.2⟩, congrArg e hX, fun τ y hτ => h4 X.1 (h τ y hτ)⟩
  have h6 := N.cylinder.exists_norm_le hA₁ h5
  exact (congrArg Int.cast (h.index_carry hS hC' hC hA hb hA₁ h6)).symm.trans (hδ hA₁ h6 hC' h5)

end FurtherProofs.Orbifold.SliceDatum
