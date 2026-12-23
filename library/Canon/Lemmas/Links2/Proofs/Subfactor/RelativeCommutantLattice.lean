import Canon.Lemmas.LambdaLattice.CommutingSquares
import Canon.Lemmas.Links2.Proofs.Subfactor.TraceExpectation
import Canon.Lemmas.Subfactor.TowerLatticeIso
import Canon.Published2.RelativeCommutant.VerticalExpectation
import Canon.Subfactor.StandardInvariant
import Canon.Subfactor.Witnesses.RelativeCommutantLattice

/-!
# The lattice of relative commutants of a Jones tower

For a Jones tower `T` the proofs form a lattice of algebras inside the union of the relative
commutants `(T 0)' ∩ T j`. Its algebras are the official relative commutants `(T i)' ∩ T j`, its
horizontal expectations are the official trace-preserving ones and its vertical expectations the
official vertical ones, and the lattice is, up to isomorphism, the official standard invariant of
the inclusion.

## Main results

* `map_latticeAlg`: the algebras.
* `isTraceExpectation_iff_latticeCondR`: the horizontal expectations.
* `isVerticalExpectation_iff_latticeCondL`: the vertical expectations.
* `isStandardInvariant_iff_isomorphic_lattice`: the lattice.
-/

universe u v w

open Subfactor Subfactor.Tower

namespace Published2.Links.RelativeCommutantLattice

section Tower

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The algebra with the indices `i` and `j` in the proofs' lattice of a Jones tower, as a
subalgebra of the algebra that holds the tower, is the official relative commutant of the level
`i` in the level `j`. -/
theorem map_latticeAlg (h : IsAlgebraicJonesTower T e tr) (i j : ℕ) :
    (latticeAlg T i j).map (StarSubalgebra.subtype _) = relativeCommutant (T i) (T j) := by
  ext x
  rw [StarSubalgebra.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, relativeCommutant_le_iSup h i j hx⟩, hx, rfl⟩⟩

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The official trace-preserving conditional expectations of the relative commutant of the level
`i` in the level `j + 1` onto that in the level `j` are the maps that agree there with the
horizontal expectation of the proofs' lattice. -/
theorem isTraceExpectation_iff_latticeCondR (hJ : IsJonesTower N M T e tr) (i j : ℕ) (E : B → B) :
    IsTraceExpectation tr (relativeCommutant (T i) (T j)) (relativeCommutant (T i) (T (j + 1))) E ↔
      ∀ x : latticeAlg T i (j + 1),
        E (x : relativeCommutantUnion T) = (latticeCondR hJ i j x : relativeCommutantUnion T) := by
  have h := hJ.isAlgebraic
  have hE : IsTraceExpectation tr (relativeCommutant (T i) (T j))
      (relativeCommutant (T i) (T (j + 1))) (cexp T tr j) :=
    ⟨fun x hx => mem_relativeCommutant_of_le le_rfl (h.mono j) hx,
      fun x hx => ⟨cexp_mem_relativeCommutant_of_isJonesTower hJ i j hx, fun z hz =>
        tr_mul_cexp h (mem_of_mem_relativeCommutant hx) (mem_of_mem_relativeCommutant hz)⟩,
      fun a ha b hb => h.tr_mul_comm (j + 1) a (mem_of_mem_relativeCommutant ha) b
        (mem_of_mem_relativeCommutant hb),
      fun y hy hne => h.tr_star_mul_self_pos (j + 1) y (mem_of_mem_relativeCommutant hy) hne⟩
  rw [TraceExpectation.isTraceExpectation_iff_eqOn hE]
  exact ⟨fun hx x => hx x.2, fun hx x hxR =>
    hx ⟨⟨x, relativeCommutant_le_iSup h i (j + 1) hxR⟩, hxR⟩⟩

/-- For `i < j` the official vertical expectations of the relative commutant of the level `i` in the
level `j` are the maps that agree there with the vertical expectation of the proofs' lattice. -/
theorem isVerticalExpectation_iff_latticeCondL (hJ : IsJonesTower N M T e tr) {i j : ℕ}
    (hij : i < j) (E : B → B) : RelativeCommutant.IsVerticalExpectation N M T e tr i j E ↔
      ∀ x : latticeAlg T i j,
        E (x : relativeCommutantUnion T) = (latticeCondL hJ i j x : relativeCommutantUnion T) := by
  have h := hJ.isAlgebraic
  constructor
  · rintro ⟨-, -, n, a, b, ha, hb, hab, hE⟩ x
    have hx : ((x : relativeCommutantUnion T) : B) ∈ relativeCommutant (T i) (T j) := x.2
    rw [coe_latticeCondL, hE _ hx, lexp_apply h ⟨ha, hb, hab⟩ (mem_relativeCommutant_iff.1 hx).2]
  · intro hE
    obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt h i
    refine ⟨hJ, hij, n, a, b, hab.1, hab.2.1, hab.2.2, fun x hx => ?_⟩
    rw [← lexp_apply h hab (mem_relativeCommutant_iff.1 hx).2]
    exact hE ⟨⟨x, relativeCommutant_le_iSup h i j hx⟩, hx⟩

end Tower

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {B : Type (max u w)} [Ring B] [StarRing B] [Algebra ℂ B]
  [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- A λ-lattice of commuting squares is officially a standard invariant of the inclusion `N ⊆ M`
exactly when it is isomorphic to the proofs' lattice of a Jones tower of the inclusion. -/
theorem isStandardInvariant_iff_isomorphic_lattice (hJ : IsJonesTower N M T e tr) {𝔄 : Type u}
    [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (G : CommutingSquareLattice 𝔄) :
    IsStandardInvariant N M G ↔ G.Isomorphic (lattice hJ) := by
  constructor
  · rintro ⟨-, B₁, _, _, _, _, T₁, e₁, tr₁, hJ₁, φ, hφ⟩
    refine isomorphic_of_realisations hJ₁ hJ φ hφ (StarAlgEquiv.refl ℂ _)
      ⟨fun _ _ _ => Iff.rfl, fun _ => rfl, fun i j x _ hz => tr_lattice_condR_mul hJ i j x hz,
        fun i => ?_⟩
    obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt hJ.isAlgebraic i
    exact ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j x => lattice_condL hJ hab j x⟩
  · intro hG
    have hs := hG.isStandard (lattice_isStandard hJ)
    obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := hG
    refine ⟨hs, B, inferInstance, inferInstance, inferInstance, inferInstance, T, e, tr, hJ, φ,
      h₁, fun j => congrArg Subtype.val (h₂ j), fun i j x z hz => ?_, fun i => ?_⟩
    · rw [h₃ i j x ⟨φ x, (h₁ i (j + 1) x).1 x.2⟩ rfl]
      exact tr_lattice_condR_mul hJ i j _ hz
    · obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt hJ.isAlgebraic i
      refine ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j x => ?_⟩
      rw [h₄ i j x ⟨φ x, (h₁ i j x).1 x.2⟩ rfl]
      exact lattice_condL hJ hab j _

end Published2.Links.RelativeCommutantLattice
