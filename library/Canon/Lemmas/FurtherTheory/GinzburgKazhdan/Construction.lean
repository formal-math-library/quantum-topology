/-
The construction of Ginzburg and Kazhdan.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.CotangentBracket
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Conjugation
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Contractions
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.Algebra
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Reductive
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Twist
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.Algebra
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.OneLeg

/-!
# The construction of Ginzburg and Kazhdan

The Hamiltonian algebras `balancedAlgebra hehf (Fin n)` of a connected group with semisimple Lie
algebra have the properties of the theorem of Ginzburg and Kazhdan, for every involution of the
group that is `-1` on a Cartan subalgebra: these involutions are conjugate to one that is `-1` on
the Kostant slice.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_hamiltonianAlgebras`: the properties.
-/

noncomputable section

open CategoryTheory BordismB RightComodule HopfAlgebra LieAlgebra ComplexAlgebraicGroup
open GarsideBaxter.MooreTachikawa

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

/-- The Hamiltonian algebras of Ginzburg and Kazhdan, numbered by their factors. -/
theorem exists_forall_eq_balancedAlgebra [Algebra.Smooth ℂ G.functions] [IsSemisimple ℂ G.LieAlg]
    {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f) :
    ∃ A : ∀ n : ℕ, HamiltonianAlgebra fun _ : Fin n ↦ G,
      ∀ n [NeZero n], A n = balancedAlgebra hehf (Fin n) :=
  ⟨fun
    | 0 => {
        carrier := (balancedAlgebra hehf (Fin 1)).carrier
        poisson := (balancedAlgebra hehf (Fin 1)).poisson
        action := fun i ↦ i.elim0
        act_comm := fun i ↦ i.elim0
        act_comoment := fun i ↦ i.elim0 }
    | n + 1 => balancedAlgebra hehf (Fin (n + 1)), @fun
    | 0, h => absurd rfl h.out
    | _ + 1, _ => rfl⟩

/-- **The theorem of Ginzburg and Kazhdan** for an involution of the group that is `-1` on a Cartan
subalgebra. -/
theorem exists_hamiltonianAlgebras [ConnectedSpace (PrimeSpectrum G.functions)]
    [Algebra.Smooth ℂ G.functions] [IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg}
    (hehf : IsPrincipalSl2Triple e h f) {θ : GroupInvolution G}
    (hθ : ∃ C : LieSubalgebra ℂ G.LieAlg, C.IsCartanSubalgebra ∧ ∀ x ∈ C, θ.lie x = -x)
    (k : Fin 2) :
    ∃ A : ∀ n : ℕ, HamiltonianAlgebra fun _ : Fin n ↦ G,
      (∀ n, 1 ≤ n → (A n).IsSymmetric) ∧
      (∃ u, (bundle hehf).IsIsomorphicAlong (A 1) u) ∧
      (∃ u, (twist θ (A 2) fun i ↦ decide (i = k)).IsCotangentAlong u) ∧
      (∀ m n, 1 ≤ m → 1 ≤ n → 3 ≤ m + n → ∀ (i : Fin m) (j : Fin n), ∃ u,
        HamiltonianAlgebra.IsGluingAlong (A m) (twist θ (A n) fun y ↦ decide (y = j))
          (A (m + n - 2)) i j u) ∧
      ((∀ n, 1 ≤ n → Algebra.FiniteType ℂ (A n).carrier) →
        (∀ n, 1 ≤ n → (A n).poisson.IsGenericallySymplecticNormalVariety ∧
          ringKrullDim (A n).carrier + ((n * rank ℂ G.LieAlg : ℕ) : ℕ∞) =
            ((n * Module.finrank ℂ G.LieAlg + 2 * rank ℂ G.LieAlg : ℕ) : ℕ∞)) ∧
        ∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
            fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G,
          HamiltonianAlgebra.IsFieldTheory Z False ∧
          (∀ {M N : ClosedOrientedManifold 1} (W : M ⟶ N), Algebra.FiniteType ℂ (Z W).carrier) ∧
          (∃ S u, HamiltonianAlgebra.IsCapValue Z S ∧ S.IsIsomorphicAlong (A 1) u) ∧
          (∃ u, (twist θ (A 2) fun i ↦ decide (i = k)).IsIsomorphicAlong (Z (𝟙 circle)) u) ∧
          HamiltonianAlgebra.IsPantsValue Z (A 3)) := by
  obtain ⟨μ, hμ⟩ := (isReductive_of_isSemisimple (k := ℂ)
    (H := G.functions)).exists_isNormalizedIntegral
  obtain ⟨θ₀, hconj, -, -, hf, hF, -, hslice⟩ := exists_groupInvolution_forall hehf
  obtain ⟨g, hg⟩ := hconj θ hθ
  let u : Unit ⊕ Unit ≃ Fin 2 := (finOneEquiv.symm.sumCongr finOneEquiv.symm).trans finSumFinEquiv
  obtain ⟨A, hA⟩ := exists_forall_eq_balancedAlgebra hehf
  have hsym : ∀ n, 1 ≤ n → (A n).IsSymmetric := fun n hn ↦ by
    have : NeZero n := ⟨by omega⟩
    exact hA n ▸ isSymmetric_balancedAlgebra (Fin n) hehf
  have hone : (bundle hehf).IsIsomorphicAlong (A 1) finOneEquiv.symm :=
    hA 1 ▸ isIsomorphicAlong_bundle hehf _
  obtain ⟨h₁, h₂, Z, hZ, hfin, hcap, hcyl, hpants⟩ := exists_isFieldTheory_of_conjugation hμ hg
    hsym (by
      rw [hA 2]
      exact isCotangent_balancedAlgebra hehf hf hF hslice (u := u) rfl) (fun m n hm hn hmn i j ↦ by
      have : NeZero m := ⟨by omega⟩
      have : NeZero n := ⟨by omega⟩
      have : NeZero (m + n - 2) := ⟨by omega⟩
      have v : {x // x ≠ i} ⊕ {y // y ≠ j} ≃ Fin (m + n - 2) := Fintype.equivFinOfCardEq (by
        simp only [ne_eq, Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_subtype_eq]
        omega)
      rw [hA m, hA n, hA (m + n - 2)]
      exact ⟨_, isJoinPairing_subtype v, isTwistedReduction_balancedAlgebra hehf hF hslice
        (hasContractions_kostantSlice hehf) hf (isJoinPairing_subtype v)⟩) k
  refine ⟨A, hsym, ⟨_, hone⟩, h₁, h₂, fun hA' ↦
    ⟨fun n hn ↦ ?_, Z, hZ, hfin hA', ⟨_, finOneEquiv.symm, hcap, isomorphic_refl _⟩, hcyl, hpants⟩⟩
  have : NeZero n := ⟨by omega⟩
  have h := hA' n hn
  rw [hA n] at h ⊢
  obtain ⟨h₃, h₄⟩ := isGenericallySymplecticNormalVariety_balancedAlgebra hehf h
  rw [Fintype.card_fin] at h₄
  exact ⟨h₃, h₄⟩

end FurtherTheory.GinzburgKazhdan
