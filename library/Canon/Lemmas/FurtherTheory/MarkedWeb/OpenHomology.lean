import Canon.Lemmas.FurtherTheory.ColouredUnknot.Circle
import Canon.Lemmas.FurtherTheory.MarkedWeb.Homology

/-!
# The homology of a web without inner segments

In a web without inner segments the homology is taken at the origin of the ring of all segments.  If
no vertex has more than `N` strands, the entries of all rows vanish there, so every generator `e_S`
gives a class, and these classes form a basis.

## Main results

* `FurtherTheory.MarkedWeb.nonempty_homology_equiv_of_isEmpty`: the homology of such a web.
-/

open MvPolynomial FoamCat FoamCat.MarkedWeb

namespace FurtherTheory.MarkedWeb

variable {B : Type} {col : B → ℕ} (W : FoamCat.MarkedWeb B col) (k : Type) [CommRing k] (N : ℕ)

/-- In a web without inner segments the multiples of the boundary variables are the elements whose
coefficients have no constant terms. -/
theorem mem_boundaryMultiples_iff [IsEmpty W.Inner] (x : W.Space k) :
    x ∈ W.boundaryMultiples k ↔ ∀ S, constantCoeff (x S) = 0 := by
  have hv : ∀ v : W.BoundaryVar, W.boundaryInclusion k (X v) = X ⟨Sum.inl v.1, v.2⟩ :=
    fun v => rename_X _ _
  have hI : (idealOfVars W.BoundaryVar k).map (W.boundaryInclusion k) = idealOfVars W.Var k := by
    rw [idealOfVars, Ideal.map_span, idealOfVars]
    congr 1
    ext p
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨_, (hv v).symm⟩
    · rintro ⟨⟨s | s, i⟩, rfl⟩
      · exact ⟨_, ⟨⟨s, i⟩, rfl⟩, hv _⟩
      · exact (IsEmpty.false s).elim
  have hmem : ∀ p : MvPolynomial W.Var k, p ∈ idealOfVars W.Var k ↔ constantCoeff p = 0 :=
    fun p => by
      have h := mem_pow_idealOfVars_iff' (σ := W.Var) (R := k) 1 p
      rw [pow_one] at h
      rw [h, constantCoeff_eq]
      refine ⟨fun h => h 0 (by simp), fun h μ hμ => ?_⟩
      rwa [(Finsupp.degree_eq_zero_iff μ).1 (by omega)]
  rw [boundaryMultiples, hI, Submodule.restrictScalars_mem]
  constructor
  · intro hx S
    refine Submodule.smul_induction_on hx (fun p hp y _ => ?_) fun y z hy hz => ?_
    · rw [Finsupp.smul_apply, smul_eq_mul, map_mul, (hmem p).1 hp, zero_mul]
    · rw [Finsupp.add_apply, map_add, hy, hz, add_zero]
  · intro hx
    rw [← x.sum_single, Finsupp.sum]
    refine sum_mem fun S _ => ?_
    have h := Submodule.smul_mem_smul ((hmem _).2 (hx S))
      (Submodule.mem_top (R := MvPolynomial W.Var k) (x := (Finsupp.single S 1 : W.Space k)))
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h

variable {N}

/-- The differential of a web without inner segments and with at most `N` strands at every vertex
vanishes when the boundary variables are set to `0`. -/
theorem differential_mem_boundaryMultiples [IsEmpty W.Inner] (hN : ∀ v, W.size v ≤ N)
    (x : W.Space k) : W.differential k N x ∈ W.boundaryMultiples k := by
  have hR : ∀ r, constantCoeff (W.rowRight k r) = 0 := fun r =>
    (W.isWeightedHomogeneous_rowRight k r).coeff_eq_zero 0 (by rw [map_zero]; omega)
  have hL : ∀ r, constantCoeff (W.rowLeft k N r) = 0 := fun r =>
    (W.isWeightedHomogeneous_rowLeft k N r).coeff_eq_zero 0 (by
      have := (W.row r).2.isLt
      have := hN (W.row r).1
      rw [map_zero]
      omega)
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single S p =>
    rw [MarkedWeb.differential, Finsupp.linearCombination_single, Finset.smul_sum]
    refine sum_mem fun r _ => (mem_boundaryMultiples_iff W k _).2 fun T => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, map_mul, Finsupp.single_apply]
    split_ifs <;> simp [hL, hR]

/-- **The homology of a web without inner segments** and with at most `N` strands at every vertex
has the basis of the `e_S`. -/
theorem nonempty_homology_equiv_of_isEmpty [IsEmpty W.Inner] (hN : ∀ v, W.size v ≤ N)
    (ε : ZMod 2) (j : ℤ) : Nonempty ((W.piece k N).homology ε j ≃ₗ[k]
      ({S : Finset (Fin W.numRows) // (S.card : ZMod 2) = ε ∧ W.genDegree N S = j} →₀ k)) := by
  classical
  have hd := differential_mem_boundaryMultiples W k hN
  let f : W.Space k →ₗ[k] (Finset (Fin W.numRows) →₀ k) :=
    Finsupp.mapRange.linearMap (MvPolynomial.lcoeff k 0)
  have hf : ∀ x S, f x S = constantCoeff (x S) := fun x S => by simp [f, constantCoeff_eq]
  have hB : ∀ x, x ∈ W.boundaries k N ↔ f x = 0 := fun x => by
    have e : W.boundaries k N = W.boundaryMultiples k :=
      sup_eq_right.2 (by rintro _ ⟨y, rfl⟩; exact hd y)
    rw [e, mem_boundaryMultiples_iff, Finsupp.ext_iff]
    simp only [hf, Finsupp.zero_apply]
  obtain ⟨E⟩ := ColouredUnknot.nonempty_map_equiv (W.piece k N ε j ⊓ W.cycles k N)
    (W.boundaries k N) f fun x _ => hB x
  refine ⟨E.trans ((LinearEquiv.ofEq _ (Finsupp.supported k k
    {S | (S.card : ZMod 2) = ε ∧ W.genDegree N S = j}) (le_antisymm ?_ ?_)).trans
      (Finsupp.supportedEquivFinsupp _))⟩
  · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ S hS
    have hne : constantCoeff (x S) ≠ 0 := hf x S ▸ Finsupp.mem_support_iff.1 hS
    refine ⟨by_contra fun h => hne (by rw [(hx S).1 h, map_zero]), by_contra fun h => hne ?_⟩
    exact (hx S).2.coeff_eq_zero 0 (by rw [map_zero]; omega)
  · intro g hg
    refine ⟨g.mapRange C (map_zero _), ⟨fun S => ?_, hd _⟩, Finsupp.ext fun S => ?_⟩
    · rw [Finsupp.mapRange_apply]
      by_cases hS : g S = 0
      · rw [hS, map_zero]
        exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k _ _⟩
      · obtain ⟨h₁, h₂⟩ := hg (Finsupp.mem_support_iff.2 hS)
        exact ⟨fun h => absurd h₁ h, by rw [h₂, sub_self]; exact isWeightedHomogeneous_C _ _⟩
    · rw [hf, Finsupp.mapRange_apply, constantCoeff_C]

end FurtherTheory.MarkedWeb
