/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellTwist
import Canon.Lemmas.KTheory.FHT.TorusPart
import Canon.Lemmas.KTheory.FHT.WeightShift
import Canon.Lemmas.FurtherProofs.PushForward.RepUnits

/-!
# Representations of the maximal torus as combinations of characters

The representation ring of the maximal torus of a compact group is spanned by the classes of the
characters, and the class of a character acts on equivariant `K`-groups as the multiplication by
the character.

## Main results

* `KTheory.repAct_charClass`: the action of the class of a character.
* `KTheory.AlgAction.sum_twistK0_eq_zero`: a combination of characters that kills a class.
* `LieStrata.IsCompactFrame.exists_eq_sum_charClass`: the representation ring of the torus.
-/

open LieAlgebra LieStrata KTheory KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **The class of a character** acts as the multiplication by the character. -/
theorem repAct_charClass {R : Type*} [Semiring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)} {ν : G →* ℂ}
    (hν : Continuous ν) (z : equivariantK0 σ) :
    repAct (charClass ν hν) z = twistClass hν z := by
  have h : charClass ν hν = twistClass hν (repOne G) := by
    refine Eq.trans (congrArg equivariantK0.of ?_) (twistClass_of hν _).symm
    simp only [twistIdempotent, numbered]
    congr 1
    refine MonoidHom.ext fun g => ?_
    have h : diagRep (fun _ : Fin 1 => ν) g = ν g • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp [diagRep, Matrix.smul_one_eq_diagonal]
    exact congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M.submatrix _ _) h
  have h' : IsCommutingPair σ (1 : G →* (ℂ →ₐ[ℂ] ℂ)) σ (AlgHom.id ℂ R) (Algebra.ofId ℂ R) :=
    ⟨fun a b => (Algebra.commutes b a).symm, fun _ _ => rfl, fun g a => ((σ g).commutes a).symm⟩
  rw [h, repAct, k0Product_comm h', k0Product_twistClass,
    ← k0Product_comm h' (isCommutingPair_numbers σ)]
  exact congrArg _ (repAct_repOne z)

/-- The character of the class of a character. -/
theorem character_charClass {ν : G →* ℂ} (hν : Continuous ν) (g : G) :
    equivariantK0.character g (charClass ν hν) = ν g := by
  rw [charClass, repClass, equivariantK0.character_idemClass_one]
  simp [diagRep]

/-- If a combination of characters kills a class of rank zero, then so does the combination of the
multiplications by them. -/
theorem AlgAction.sum_twistK0_eq_zero {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {α : AlgAction G A} {ι : Type*} {m : ι →₀ ℤ}
    {ν : ι → G →* ℂ} (hν : ∀ i, Continuous (ν i)) {x : α.k0}
    (h : repAct (m.sum fun i c => c • charClass (ν i) (hν i)) x.1 = 0) :
    (m.sum fun i c => c • twistK0 (hν i) x) = 0 := by
  refine Subtype.ext (Eq.trans ?_ h)
  refine (map_finsuppSum α.k0.subtype m _).trans
    (Eq.trans ?_ (map_finsuppSum (repAct.flip x.1) m _).symm)
  refine Finsupp.sum_congr fun i _ => ?_
  exact (map_zsmul α.k0.subtype _ _).trans ((congrArg _ (repAct_charClass (hν i) x.1).symm).trans
    (map_zsmul (repAct.flip x.1) (m i) (charClass (ν i) (hν i))).symm)

end KTheory

namespace LieStrata.IsCompactFrame

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {n : Type*} [Fintype n] [DecidableEq n]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {b : LieAlgebra.Basis ι H} {τ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b τ)

include hF

/-- **The classes of representations of the torus** are combinations of those of the weights. -/
theorem exists_eq_sum_charClass :
    ∃ (ν : (ι → ℤ) → hF.torusGroup →* ℂ) (hν : ∀ μ, Continuous (ν μ)),
      (∀ μ (k : hF.torusGroup) z, (k : G) = hF.torusElement z → ν μ k = weightExp μ z) ∧
      ∀ r : equivariantK0 (1 : hF.torusGroup →* (ℂ →ₐ[ℂ] ℂ)), ∃ f : (ι → ℤ) →₀ ℤ,
        r = f.sum fun μ c => c • charClass (ν μ) (hν μ) := by
  choose ν hν hνz using KTheory.CompactOperatorBundle.exists_weightHom
    (inc := hF.torusGroup.subtype) hF.continuous_torusElement hF.torusElement_add
    hF.torusElement_intCast (fun z z' h => by
      choose m hm using hF.torusElement_eq_iff.1 h.symm
      exact ⟨m, funext fun i => by rw [Pi.add_apply, ← hm]; ring⟩) continuous_subtype_val
    Subtype.val_injective Subtype.range_coe_subtype
  refine ⟨ν, hν, hνz, fun r => ?_⟩
  let a : (ι → ℝ) → hF.torusGroup := fun z => ⟨hF.torusElement z, hF.torusElement_mem z⟩
  have hrep : ∀ {d : ℕ} (ρ : hF.torusGroup →* Matrix (Fin d) (Fin d) ℂ), Continuous ρ →
      ∃ f : (ι → ℤ) →₀ ℤ, ∀ z, (ρ (a z)).trace = weightSum f z := fun ρ hρ =>
    exists_trace_eq_weightSum (η := fun z => ρ (a z))
      (hρ.comp (hF.continuous_torusElement.subtype_mk _))
      (by rw [show a 0 = 1 from Subtype.ext hF.torusElement_zero, map_one])
      (fun v v' => by
        rw [show a (v + v') = a v * a v' from Subtype.ext (hF.torusElement_add v v'), map_mul])
      fun m hm => by
        choose m' hm' using hm
        rw [show a m = 1 from Subtype.ext (by rw [funext hm']; exact hF.torusElement_intCast _),
          map_one]
  obtain ⟨p, m, ρ, hρ, e, he, heq, π, hπ, rfl⟩ := exists_eq_idemClass_sub_free r
  obtain ⟨k, ρ', hρ', heqv, -⟩ := exists_idemEquiv_free (q := (1 : hF.torusGroup →* hF.torusGroup))
    (χ := fun _ => (1 : ℂ)) hρ he (intertwines_trivial_iff.1 heq)
  obtain ⟨f, hf⟩ := hrep ρ' hρ'
  obtain ⟨f', hf'⟩ := hrep π hπ
  refine ⟨f - f', equivariantK0.eq_of_character_eq fun t => ?_⟩
  obtain ⟨z, hz⟩ := t.2
  have ht : t = a z := Subtype.ext hz.symm
  have h₁ := congrArg (equivariantK0.character t)
    (idemClass_congr hρ hρ' he IsIdempotentElem.one heq intertwines_one heqv)
  have h₂ := (equivariantK0.character_idemClass_one hρ' t).trans
    ((congrArg (fun u => (ρ' u).trace) ht).trans (hf z))
  have h₃ := (equivariantK0.character_idemClass_one hπ t).trans
    ((congrArg (fun u => (π u).trace) ht).trans (hf' z))
  refine (map_sub _ _ _).trans ((congrArg₂ (· - ·) (h₁.trans h₂) h₃).trans
    ((weightSum_sub f f' z).symm.trans ?_))
  rw [weightSum, map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [map_zsmul, zsmul_eq_mul, character_charClass, ← coe_weightExp_eq_weightCharacter,
    hνz μ t z hz.symm]

end LieStrata.IsCompactFrame
