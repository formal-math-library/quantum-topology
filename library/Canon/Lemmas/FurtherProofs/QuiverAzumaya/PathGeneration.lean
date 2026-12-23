/-
Frobenius images of paths through a simple representation, on a module.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrobeniusWord

/-!
# Frobenius images of paths on a module

A module of the algebra of a quiver on which some arrows have scalar Frobenius images, the matrices
of a simple representation: the images of the paths through these arrows lie in the sum of the
images of the words in all arrows.

* `FurtherProofs.QuiverAzumaya.range_frobenius_le`
-/

noncomputable section

open Matrix QuantumGroup SourceTargetQuiver

namespace FurtherProofs.QuiverAzumaya

section Block

variable {B : Type*} [Ring B] {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {r c : V}

/-- The rows of a matrix between two vertices times another one. -/
theorem block_mul_apply (P : Matrix (Fin (d r)) (Fin (d c)) B)
    (M : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B) (i : Fin (d r)) (y : Σ v, Fin (d v)) :
    (block P * M) ⟨r, i⟩ y = ∑ k, P i k * M ⟨c, k⟩ y := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine (Finset.sum_eq_single c (fun v _ hv => Finset.sum_eq_zero fun k _ => ?_)
    fun h => absurd (Finset.mem_univ c) h).trans ?_
  · simp [block, hv]
  · simp [block]

/-- The columns of a matrix times one between two vertices. -/
theorem mul_block_apply (P : Matrix (Fin (d r)) (Fin (d c)) B)
    (M : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B) (x : Σ v, Fin (d v)) (j : Fin (d c)) :
    (M * block P) x ⟨c, j⟩ = ∑ k, M x ⟨r, k⟩ * P k j := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine (Finset.sum_eq_single r (fun v _ hv => Finset.sum_eq_zero fun k _ => ?_)
    fun h => absurd (Finset.mem_univ r) h).trans ?_
  · simp [block, hv]
  · simp [block]

end Block

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {ℓ : ℕ} {q : ℂˣ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
  (hq : IsPrimitiveRoot (q : ℂ) ℓ) {F : Type*} [AddCommGroup F] [Module ℂ F]
  (ρ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] Module.End ℂ F)

/-- Let the Frobenius images of the arrows in `S` act by scalars.  If the words in these scalar
matrices from the target of `a` to the source of `b` span the elementary matrix `(i, j)`, then the
Frobenius image of the product of the entries of `a` and `b` at this place maps the module into the
sum of the images of the words. -/
theorem range_frobenius_le {a b : Q.I₁ ⊕ Q.I₁} {i₀ : Fin (d (Q.doubledSource a))}
    {j₀ : Fin (d (Q.doubledTarget b))} (ha : d (Q.doubledSource a) = 1)
    (hb : d (Q.doubledTarget b) = 1) {S : Set (Q.I₁ ⊕ Q.I₁)}
    {X : ∀ s, Matrix (Fin (d (Q.doubledSource s))) (Fin (d (Q.doubledTarget s))) ℂ}
    (hX : ∀ s ∈ S, ∀ i j,
      ρ (frobeniusEmbedding Q d hℓ hℓ1 hq (FramedCoordinateRing.gen ℂ Q d s i j)) = X s i j • 1)
    (i : Fin (d (Q.doubledTarget a))) (j : Fin (d (Q.doubledSource b)))
    (hs : Matrix.single i j (1 : ℂ) ∈ Submodule.span ℂ
      {Y : Matrix (Fin (d (Q.doubledTarget a))) (Fin (d (Q.doubledSource b))) ℂ |
        ∃ p : List (Q.I₁ ⊕ Q.I₁), (∀ s ∈ p, s ∈ S) ∧
          Y = Matrix.of fun i' j' => (p.map fun s => block (X s)).prod ⟨_, i'⟩ ⟨_, j'⟩}) :
    LinearMap.range (ρ (frobeniusEmbedding Q d hℓ hℓ1 hq (FramedCoordinateRing.gen ℂ Q d a i₀ i *
        FramedCoordinateRing.gen ℂ Q d b j j₀))) ≤
      ⨆ p, LinearMap.range (ρ (wordEntry q ⟨_, i₀⟩ ⟨_, j₀⟩ p)) := by
  let N : Submodule ℂ F := ⨆ p, LinearMap.range (ρ (wordEntry q ⟨_, i₀⟩ ⟨_, j₀⟩ p))
  let K : AddSubgroup (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    { carrier := {T | ∀ w, ρ T w ∈ N}
      zero_mem' := fun w => by simp
      add_mem' := fun hS hT w => by simpa using add_mem (hS w) (hT w)
      neg_mem' := fun hT w => by simpa using hT w }
  have hK := frobenius_word_mem hℓ hℓ1 hq ha hb K (fun T hT b w => by
    simpa using hT (ρ b w)) fun p w => Submodule.mem_iSup_of_mem p ⟨w, rfl⟩
  set Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
  have hp : ∀ p : List (Q.I₁ ⊕ Q.I₁), (∀ s ∈ p, s ∈ S) → ∀ x y,
      ρ ((p.map fun s => block ((FramedCoordinateRing.gen ℂ Q d s).map Fr)).prod x y) =
        (p.map fun s => block (X s)).prod x y • 1 := fun p hp x y => by
    induction p generalizing x with
    | nil => simp only [List.map_nil, List.prod_nil, Matrix.one_apply]; split_ifs <;> simp
    | cons s p ih =>
      have hs : ∀ z, ρ (block ((FramedCoordinateRing.gen ℂ Q d s).map Fr) x z) =
          block (X s) x z • 1 := fun z => by
        simp only [block, Matrix.of_apply]
        split_ifs
        · exact hX s (hp s List.mem_cons_self) _ _
        · simp
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, map_sum, map_mul, hs,
        ih fun s hs => hp s (List.mem_cons_of_mem _ hs), smul_mul_smul_comm, mul_one,
        Finset.sum_smul]
  rintro _ ⟨w, rfl⟩
  suffices h : ∀ Y ∈ Submodule.span ℂ
      {Y : Matrix (Fin (d (Q.doubledTarget a))) (Fin (d (Q.doubledSource b))) ℂ |
        ∃ p : List (Q.I₁ ⊕ Q.I₁), (∀ s ∈ p, s ∈ S) ∧
          Y = Matrix.of fun i' j' => (p.map fun s => block (X s)).prod ⟨_, i'⟩ ⟨_, j'⟩},
      (∑ i', ∑ j', Y i' j' • ρ (Fr (FramedCoordinateRing.gen ℂ Q d a i₀ i' *
        FramedCoordinateRing.gen ℂ Q d b j' j₀))) w ∈ N by
    simpa [Matrix.single_apply, ite_and, Fr] using h _ hs
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨p, hpS, rfl⟩ := hY
    have h := hK (a :: (p ++ [b])) w
    simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_nil,
      List.prod_nil, mul_one, block_mul_apply, mul_block_apply, Matrix.map_apply, map_sum, map_mul,
      hp p hpS, Finset.mul_sum, smul_mul_assoc, one_mul, mul_smul_comm] at h
    simpa only [map_mul, Matrix.of_apply] using h
  | zero => simp
  | add Y Z _ _ hY hZ =>
    simpa only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, LinearMap.add_apply] using
      add_mem hY hZ
  | smul c Y _ hY =>
    simpa only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      LinearMap.smul_apply] using N.smul_mem c hY

end FurtherProofs.QuiverAzumaya

end
