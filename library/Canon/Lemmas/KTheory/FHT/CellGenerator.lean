/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellGroups
import Canon.Lemmas.KTheory.FHT.CharacterInjective
import Canon.Lemmas.KTheory.FHT.CoordinateWeights
import Canon.Lemmas.Lie.CompactStrata.TorusRepresentation

/-!
# The class of a cell over the Bott class as a class of the origin

For the untwisted sections over a coordinate space with trivial action the class over the Bott
class is the class of the origin of a virtual representation with constant character `1` or `-1`,
shifted to the whole space.  So a class over the Bott class times two sums of characters is one
combination of multiples of that class by products of the characters.  A representation with
commuting values is a sum of characters in the ring of representations.

## Main results

* `KTheory.exists_repClass_eq_sum_charClass`: a representation with commuting values.
* `KTheory.CompactOperatorBundle.exists_eq_coordClass_of_cellK_eq_bottClass`: the generator.
* `KTheory.CompactOperatorBundle.eq_sum_twistPart_coordClass`: the multiples by characters.
-/

open Topology Function Set
open scoped Matrix.Norms.Operator

noncomputable section

namespace KTheory

section Class

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The product of two continuous characters is continuous. -/
theorem continuous_character_mul {μ ν : G →* ℂ} (hν : Continuous ν) (hμ : Continuous μ) :
    Continuous (ν * μ : G →* ℂ) :=
  hν.mul hμ

/-- Multiplications by characters compose to that by the product. -/
theorem twistClass_twistClass {R : Type*} [Semiring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)}
    {μ ν : G →* ℂ} (hν : Continuous ν) (hμ : Continuous μ) (x : equivariantK0 σ) :
    twistClass hν (twistClass hμ x) = twistClass (continuous_character_mul hν hμ) x := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := (twistClass hν).comp (twistClass hμ))
    (ψ := twistClass (continuous_character_mul hν hμ)) fun P => ?_) x
  simp only [AddMonoidHom.comp_apply, twistClass_of]
  congr 1
  simp only [twistIdempotent]
  congr 1
  exact MonoidHom.ext fun g => smul_smul _ _ _

/-- **A representation with commuting values is a sum of characters.** -/
theorem exists_repClass_eq_sum_charClass [IsTopologicalGroup G] [CompactSpace G] {d : ℕ}
    (W : G →* Matrix (Fin d) (Fin d) ℂ) (hW : Continuous W) (hcomm : ∀ a b, Commute (W a) (W b)) :
    ∃ (χ : Fin d → (G →* ℂ)) (hχ : ∀ s, Continuous (χ s)),
      repClass W hW = ∑ s, charClass (χ s) (hχ s) ∧ ∀ g, (W g).trace = ∑ s, χ s g := by
  obtain ⟨χ, hχ, -, htr⟩ := LieStrata.exists_trace_eq_sum_hom W hW hcomm
  refine ⟨χ, hχ, ?_, htr⟩
  rw [← repClass_diagRep χ hχ]
  refine equivariantK0.eq_of_character_eq fun g => ?_
  simp only [repClass, equivariantK0.character_idemClass_one, htr, diagRep_apply,
    Matrix.trace_diagonal]

end Class

namespace CompactOperatorBundle

variable {K ι : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Fintype ι] [DecidableEq ι] {l : List ι} (hl : l.Nodup) (hmem : ∀ i, i ∈ l) {j m : ℕ}
  (hj : j + l.length = 2 * m)
  (hS : ∀ y : WithTrivialAction K (ι → ℝ), y ∈ coordBox (G := K) (axisBox (∅ : Finset ι) univ))
  {k : ℕ} (e : ((ι → ℝ) × EuclideanSpace ℝ (Fin j)) ≃L[ℝ] (Fin (2 * k) → ℝ))

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [Fintype ι] in
/-- Every point is in the whole coordinate space. -/
theorem mem_coordBox_axisBox_empty (y : WithTrivialAction K (ι → ℝ)) :
    y ∈ coordBox (G := K) (axisBox (∅ : Finset ι) univ) := fun i => by
  simp [axisBox]

/-- **The class over the Bott class comes from the origin with a sign as its character.** -/
theorem exists_eq_coordClass_of_cellK_eq_bottClass :
    ∃ (ε : ℤ) (z : (AlgAction.scalarMatrixAction K).k0), (ε = 1 ∨ ε = -1) ∧
      (∀ g, equivariantK0.character g (AlgAction.scalarClass K
        (z : equivariantK0 (AlgAction.scalarMatrixAction K).unitAction)) = (ε : ℂ)) ∧
      ∀ w, cellK K (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ)
          (coordBox (axisBox ∅ univ)) hS j w = bottClass K e →
        w = (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ).coordClass hl hmem hj z := by
  have hb := isBundleMapAlong_trivialTwisting K (⊥ : Subgroup K) (ι → ℝ)
  have hφ : Continuous (1 : K →* (⊥ : Subgroup K)) := continuous_const
  have hcard : l.length = ((∅ : Finset ι)ᶜ).card := by
    rw [Finset.compl_empty, ← List.toFinset_card_of_nodup hl]
    exact congrArg Finset.card (Finset.eq_univ_of_forall fun i => List.mem_toFinset.2 (hmem i))
  obtain ⟨ψ⟩ := (trivialTwisting (⊥ : Subgroup K) (WithTrivialAction (⊥ : Subgroup K) (ι → ℝ)) ℂ
    ).nonempty_axisBox_addEquiv_int (∅ : Finset ι) (j := j) ⟨m, by omega⟩
  obtain ⟨ε, z, hε, hz, hzc⟩ := hb.exists_coordPull_eq_coordClass hφ hl hmem hj ψ
  obtain ⟨w, hw, -⟩ := existsUnique_cellK_eq_bottClass K
    (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ) (coordBox (axisBox ∅ univ)) hS j e
  have huniq : ∀ w', cellK K (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ)
      (coordBox (axisBox ∅ univ)) hS j w' = bottClass K e → w' = w := fun w' hw' =>
    injective_cellK K _ _ hS j (hw'.trans hw.symm)
  rcases hb.eq_pullK_or_eq_neg_pullK_of_cellK_eq_bottClass hφ mem_coordBox_axisBox_empty hS
    (mapsTo_coordId _) (isProperMap_coordId _) j e ψ hw with h | h
  · exact ⟨ε, z, hε, hz, fun w' hw' => (huniq w' hw').trans (h.trans hzc)⟩
  · refine ⟨-ε, -z, hε.symm.imp (by omega) (by omega), fun g => ?_,
      fun w' hw' => (huniq w' hw').trans (h.trans ((congrArg Neg.neg hzc).trans
        (map_neg _ z).symm))⟩
    rw [AddSubgroup.coe_neg, map_neg, map_neg, hz, Int.cast_neg]

/-- **The classes over multiples of the Bott class by characters** are one combination of the
multiples of the generator by the products of the characters. -/
theorem eq_sum_twistPart_coordClass {z : (AlgAction.scalarMatrixAction K).k0}
    (hgen : ∀ w, cellK K (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ)
        (coordBox (axisBox ∅ univ)) hS j w = bottClass K e →
      w = (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ).coordClass hl hmem hj z)
    {A B : Type*} [Fintype A] [Fintype B] (a : A → ℤ) (χ : A → (K →* ℂ))
    (hχ : ∀ s, Continuous (χ s)) (b : B → ℤ) (ω : B → (K →* ℂ)) (hω : ∀ t, Continuous (ω t))
    {x : (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ).PartK
      (coordBox (axisBox ∅ univ)) j}
    (hx : cellK K (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ)
        (coordBox (axisBox ∅ univ)) hS j x =
      exteriorMul (WithTrivialAction K ((ι → ℝ) × EuclideanSpace ℝ (Fin j)))
        (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id)
        (exteriorMul (WithTrivialAction K ((ι → ℝ) × EuclideanSpace ℝ (Fin j)))
          (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) (bottClass K e)
          (∑ s, a s • charClass (χ s) (hχ s)))
        (∑ t, b t • charClass (ω t) (hω t))) :
    x = ∑ p : B × A, (b p.1 * a p.2) •
      twistPart (continuous_character_mul (hω p.1) (hχ p.2)) _ _ j
        ((trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ).coordClass hl hmem hj z) := by
  obtain ⟨w, hw, -⟩ := existsUnique_cellK_eq_bottClass K
    (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ) (coordBox (axisBox ∅ univ)) hS j e
  rw [eq_sum_of_cellK_eq_exteriorMul K _ _ hS j e a χ hχ b ω hω hw hx, Fintype.sum_prod_type,
    hgen w hw]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ =>
    congrArg _ (Subtype.ext (twistClass_twistClass (hω t) (hχ s) _))

end CompactOperatorBundle

end KTheory
