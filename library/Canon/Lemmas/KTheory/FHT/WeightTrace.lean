/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TorusWeight
import Canon.Lemmas.KTheory.FHT.WeylFormula
import Canon.Lemmas.Verlinde.AlcoveComplex.Ring

/-!
# The characters of highest weight representations on the maximal torus

In a simply connected compact form with a decomposition into simple factors, the trace at a point
`exp (∑ y_p 2 π i α_p^∨)` of the maximal torus of the representation whose highest weight has the
values `x` at the simple coroots is the value at `y` of the character of the tuple `x`, and every
tuple of dominant weights has such a representation.

## Main results

* `KTheory.ConjugationTwisting.IsAdaptedDecomposition.trace_eq_lift_tupleCharacter`: the trace.
* `KTheory.ConjugationTwisting.IsAdaptedDecomposition.exists_trace_eq_lift_tupleCharacter`: a
  representation with a given tuple.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup Verlinde.AlcoveComplex
open scoped Matrix.Norms.L2Operator Real

namespace KTheory.ConjugationTwisting

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  (C : ∀ j, CartanDatum (I j))

/-- The value of the character of a tuple at a point of the torus is the product of the values of
the Weyl characters of its entries. -/
theorem lift_torusWeight_tupleCharacter (x : ∀ j, I j → ℤ) (y : (Σ j, I j) → ℝ) :
    AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) (tupleCharacter C x) =
      ∏ j, ((C j).weylCharacter (x j)).coeff.sum fun z a =>
        (a : ℂ) * Complex.exp (∑ i, (z i : ℂ) * ((y ⟨j, i⟩ : ℂ) * (2 * π * Complex.I))) := by
  rw [tupleCharacter, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.lift_apply,
    AddMonoidAlgebra.coeff_mapDomain, Finsupp.sum_mapDomain_index]
  rotate_left
  · exact fun _ => zero_smul _ _
  · exact fun _ _ _ => add_smul _ _ _
  refine Finsupp.sum_congr fun z _ => ?_
  rw [zsmul_eq_mul]
  refine congrArg ((((C j).weylCharacter (x j)).coeff z : ℂ) * ·) ?_
  change (weightExp (fun p : Σ j, I j => Pi.single (M := fun j => I j → ℤ) j z p.1 p.2) y : ℂ) = _
  rw [weightExp, LieStrata.weightForm_apply, Circle.coe_exp]
  refine congrArg Complex.exp ?_
  rw [Fintype.sum_sigma, Fintype.sum_eq_single j fun j' hj => by simp [hj]]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.single_eq_same]; ring

namespace IsAdaptedDecomposition

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {C}
  {e : (Σ j, I j) ≃ ↥b.support} {x : ∀ j, I j → ℤ}

/-- **The character of a highest weight representation on the maximal torus.**  The trace at the
exponential of `∑ y_p 2 π i φ (α_p^∨)` of a representation of highest weight `x` is the value at
`y` of the character of the tuple `x`. -/
theorem trace_eq_lift_tupleCharacter [CompactSpace G] (h : IsAdaptedDecomposition G φ H b C e)
    (hx : ∀ j i, 0 ≤ x j i) {lam : Dual ℂ H}
    (hlam : ∀ j i, lam ((rootSystem H).coroot (e ⟨j, i⟩ : H.root)) = (x j i : ℂ)) {m : ℕ}
    {V : G →* Matrix (Fin m) (Fin m) ℂ}
    {V' : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype →* Matrix (Fin m) (Fin m) ℂ}
    (hV : ∀ (g : G) (g' : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype),
      (g' : Matrix n n ℂ) = ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) → V' g' = V g)
    (hV' : IsHighestWeightRepresentation H b φ V' lam) {g : G} {y : (Σ j, I j) → ℝ}
    (hg : toMatrix G g = NormedSpace.exp (∑ p, y p •
      ((2 * π * Complex.I : ℂ) • φ ((rootSystem H).coroot (e p : H.root) : H)))) :
    (V g).trace = AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) (tupleCharacter C x) := by
  obtain ⟨ρ, hexp, hmod⟩ := hV'.exists_highest
  obtain ⟨hρ, v, hv, hpos, hwt⟩ := hmod.exists_matrix
  let t : (Σ j, I j) → ℂ := fun p => (y p : ℂ) * (2 * π * Complex.I)
  let X : L := ((∑ p, t p • (rootSystem H).coroot (e p : H.root) : H) : L)
  have hX : φ X = ∑ p, y p •
      ((2 * π * Complex.I : ℂ) • φ ((rootSystem H).coroot (e p : H.root) : H)) := by
    simp only [X, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change φ (t p • (((rootSystem H).coroot (e p : H.root) : H) : L)) = _
    rw [map_smul, mul_smul, Complex.coe_smul]
  have hclosed : IsClosed (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype :
      Set (Matrix n n ℂ)) := by
    have hr : (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype : Set (Matrix n n ℂ)) =
        Set.range fun g : G => ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) :=
      Set.image_eq_range _ _
    rw [hr]
    exact (isCompact_range (continuous_subtype_val.comp continuous_subtype_val)).isClosed
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hclosed
  have hmem : φ X ∈ Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) :=
    (h𝔤 _).1 (hX ▸ 𝔤.sum_mem fun p _ => 𝔤.smul_mem _ ((h𝔤 _).2 (h.coroot_mem p)))
  have hirr : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ u, ∀ w ∈ W, (ρ u).mulVec w ∈ W) →
      W = ⊥ ∨ W = ⊤ := fun W hW => hmod.eq_bot_or_eq_top hW
  have hval : V g = NormedSpace.exp (ρ X) := by
    rw [← hV g ⟨_, hmem 1⟩ (by simp only [one_smul, hX]; exact hg.symm), hexp X hmem 1, one_smul]
  rw [hval, h.trace_exp_eq_prod (fun p => hlam p.1 p.2) hx hρ hirr hv hpos hwt t,
    lift_torusWeight_tupleCharacter]

/-- **Every tuple of dominant weights is a character on the maximal torus**: some continuous
representation has the character of the tuple as its trace there. -/
theorem exists_trace_eq_lift_tupleCharacter [CompactSpace G]
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
    (h : IsAdaptedDecomposition G φ H b C e) (hx : ∀ j i, 0 ≤ x j i) :
    ∃ (m : ℕ) (V : G →* Matrix (Fin m) (Fin m) ℂ), Continuous V ∧
      ∀ (g : G) (y : (Σ j, I j) → ℝ), toMatrix G g = NormedSpace.exp (∑ p, y p •
          ((2 * π * Complex.I : ℂ) • φ ((rootSystem H).coroot (e p : H.root) : H))) →
        (V g).trace = AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) (tupleCharacter C x) := by
  obtain ⟨ω, hω⟩ := exists_weightHom H e
  have hlam : ∀ p : Σ j, I j,
      ω (fun p => x p.1 p.2) ((rootSystem H).coroot (e p : H.root)) = (x p.1 p.2 : ℂ) :=
    fun p => hω _ p
  obtain ⟨m, ρ, hm, hρ, hirr, v, hv, hpos, hwt⟩ :=
    exists_irreducible_highest_matrix H (isDominantWeight hlam hx)
  obtain ⟨V', hV'⟩ := hG.exists_isHighestWeightRepresentation hm ρ hρ hirr hv hpos hwt
  let f : G →* G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype :=
    ((Matrix.unitaryGroup n ℂ).subtype.comp G.subtype).codRestrict _
      fun g => Submonoid.mem_map.2 ⟨g, g.2, rfl⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ⟨m, V'.comp f, hV'.continuous.comp hf, fun g y hg =>
    trace_eq_lift_tupleCharacter h hx (fun j i => hlam ⟨j, i⟩) (V := V'.comp f)
      (fun g' u hu => congrArg V' (Subtype.ext hu)) hV' hg⟩

end IsAdaptedDecomposition

end KTheory.ConjugationTwisting

end
