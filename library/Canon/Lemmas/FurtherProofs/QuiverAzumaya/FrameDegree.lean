/-
Degrees of the moment matrices and of the monomials in a graded fibre.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentMap
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameQuiver
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Degrees in a graded fibre

Let an algebra over `D_q(Mat(P, d))°` be graded by the degrees in some arrows of the quiver that are
no loops.  Then the moment matrices have degree zero, and a monomial has the degree of its letters.

* `FurtherProofs.QuiverAzumaya.map_momentMap_mem`: the moment matrices.
* `FurtherProofs.QuiverAzumaya.map_monomial_mem`, `map_lowestMonomial_mem`: the monomials.
-/

noncomputable section

open Matrix QuantumGroup SourceTargetQuiver FurtherTheory.QuiverAzumaya ShortProofs.QuiverFinite

namespace FurtherProofs.QuiverAzumaya

section Graded

variable {ι B : Type*} [AddCommGroup ι] [DecidableEq ι] [Ring B] [Algebra ℂ B]
  {𝒜 : ι → Submodule ℂ B} [GradedAlgebra 𝒜]

/-- The inverse of a matrix of degree zero has degree zero. -/
theorem inverse_mem_zero {n : Type*} [Fintype n] [DecidableEq n] {M M' : Matrix n n B}
    (hM : ∀ i k, M i k ∈ 𝒜 0) (h : M * M' = 1) (h' : M' * M = 1) (i k : n) : M' i k ∈ 𝒜 0 := by
  have e : M * M'.map (GradedRing.proj 𝒜 0) = 1 := by
    rw [← (Matrix.map_one (GradedRing.proj 𝒜 0) (map_zero _) (by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem]) :
        (1 : Matrix n n B).map _ = 1), ← h]
    ext i k
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, GradedRing.proj_apply]
    exact Finset.sum_congr rfl fun l _ => by
      rw [DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 (hM i l)]
  have e' : M'.map (GradedRing.proj 𝒜 0) = M' := by
    rw [← Matrix.one_mul (M'.map _), ← h', Matrix.mul_assoc, e, Matrix.mul_one]
  rw [← e']
  exact SetLike.coe_mem _

end Graded

section Fibre

variable {P : SourceTargetQuiver.{0, 0}} [DecidableEq P.I₀] [Fintype P.I₁] [LinearOrder P.I₁]
  {d : P.I₀ → ℕ} {q : ℂˣ} {κ : Type} {f : κ → P.I₁} [Fintype κ] {B : Type*} [Ring B]
  [Algebra ℂ B] {𝒜 : (κ → ℤ) → Submodule ℂ B} [GradedAlgebra 𝒜]
  {j : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B}

omit [DecidableEq P.I₀] [Fintype P.I₁] [LinearOrder P.I₁] [Fintype κ] in
/-- The matrices of an arrow and of its reverse have opposite degrees. -/
theorem letterDegree_add (e : P.I₁) : letterDegree f (.inl e) + letterDegree f (.inr e) = 0 := by
  funext c
  by_cases h : e = f c <;> simp [letterDegree, h]

omit [DecidableEq P.I₀] [Fintype P.I₁] [LinearOrder P.I₁] [Fintype κ] in
/-- Other arrows have degree zero. -/
theorem letterDegree_eq_zero {x : P.I₁ ⊕ P.I₁} (hx : ∀ c, Sum.elim id id x ≠ f c) :
    letterDegree f x = 0 := by
  funext c
  rcases x with e | e <;> simpa [letterDegree] using hx c

/-- **The moment matrices have degree zero.** -/
theorem map_momentMap_mem (hl : ∀ c, P.s (f c) ≠ P.t (f c))
    (hj : ∀ x i k, j (DetLocalizedQuantumQuiverAlgebra.gen q P d x i k) ∈ 𝒜 (letterDegree f x))
    (v : P.I₀) (i k : Fin (d v)) :
    j (DetLocalizedQuantumQuiverAlgebra.momentMap q P d v i k) ∈ 𝒜 0 := by
  have hone : ∀ {n : ℕ} (i k : Fin n),
      j ((1 : Matrix _ _ (DetLocalizedQuantumQuiverAlgebra q P d)) i k) ∈ 𝒜 0 := fun i k => by
    rw [Matrix.one_apply]
    split_ifs
    · rw [map_one]; exact SetLike.GradedOne.one_mem
    · rw [map_zero]; exact zero_mem _
  have hmul : ∀ {l m n : ℕ} {a b : κ → ℤ} {M : Matrix (Fin l) (Fin m) _}
      {N : Matrix (Fin m) (Fin n) _}, (∀ i k, j (M i k) ∈ 𝒜 a) → (∀ i k, j (N i k) ∈ 𝒜 b) →
      a + b = 0 →
        ∀ i k, j ((M * N) i k) ∈ 𝒜 0 := fun hM hN hab i k => by
    rw [Matrix.mul_apply, map_sum]
    exact sum_mem fun l _ => by
      rw [map_mul, ← hab]
      exact SetLike.GradedMul.mul_mem (hM i l) (hN l k)
  have hinv : ∀ {n : ℕ} {M M' : Matrix (Fin n) (Fin n) _}, (∀ i k, j (M i k) ∈ 𝒜 0) →
      M * M' = 1 → M' * M = 1 → ∀ i k, j (M' i k) ∈ 𝒜 0 := fun {n M M'} hM h h' =>
    inverse_mem_zero (M := j.mapMatrix M) (M' := j.mapMatrix M') hM
      (by rw [← map_mul, h, map_one]) (by rw [← map_mul, h', map_one])
  have hG := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := P) (d := d)
  have hfac : ∀ (c : ℂ) e, (∀ i k, j (sourceFactor c
      (DetLocalizedQuantumQuiverAlgebra.gen q P d) e i k) ∈ 𝒜 0) ∧ ∀ i k, j (targetFactor c
      (DetLocalizedQuantumQuiverAlgebra.gen q P d) e i k) ∈ 𝒜 0 := fun c e => by
    unfold sourceFactor targetFactor
    split_ifs with h
    · have h0 : ∀ x : P.I₁ ⊕ P.I₁, Sum.elim id id x = e → letterDegree f x = 0 := fun x hx =>
        letterDegree_eq_zero fun c hc => hl c (by rw [← hc, hx, h])
      exact ⟨fun i k => h0 (.inl e) rfl ▸ hj (.inl e) _ _,
        fun i k => h0 (.inr e) rfl ▸ hj (.inr e) _ _⟩
    · constructor <;> intro i k <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, map_add, map_smul] <;>
        refine add_mem (hone i k) (Submodule.smul_mem _ c ?_)
      · exact hmul (hj (.inl e)) (hj (.inr e)) (letterDegree_add e) i k
      · exact hmul (hj (.inr e)) (hj (.inl e)) ((add_comm _ _).trans (letterDegree_add e)) i k
  have hmoment : ∀ e i k, j (arrowMoment ((q : ℂ) - ↑q⁻¹)
      (DetLocalizedQuantumQuiverAlgebra.gen q P d)
      (fun e => Ring.inverse (sourceFactor ((q : ℂ) - ↑q⁻¹)
        (DetLocalizedQuantumQuiverAlgebra.gen q P d) e))
      (fun e => Ring.inverse (targetFactor ((q : ℂ) - ↑q⁻¹)
        (DetLocalizedQuantumQuiverAlgebra.gen q P d) e)) v e i k) ∈ 𝒜 0 := fun e => by
    have hs := hinv (hfac _ e).1 (hG.source_mul e) (hG.mul_source e)
    have ht := hinv (hfac _ e).2 (hG.target_mul e) (hG.mul_target e)
    unfold arrowMoment
    split_ifs with h₁ h₂ h₂
    · exact hmul (hmul (hmul (fun i k => (hfac _ e).2 _ _) (fun i k => hs _ _) (add_zero 0))
        (fun i k => ht _ _) (add_zero 0)) (fun i k => (hfac _ e).1 _ _) (add_zero 0)
    · exact fun i k => hs _ _
    · exact fun i k => (hfac _ e).2 _ _
    · exact hone
  rw [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct]
  generalize (Finset.univ : Finset P.I₁).sort.reverse = l
  induction l generalizing i k with
  | nil => exact hone i k
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons]
    exact hmul (hmoment e) ih (add_zero 0) i k

omit [Fintype κ] [GradedAlgebra 𝒜] in
/-- **A monomial has the degree of its letters.** -/
theorem map_monomial_mem [SetLike.GradedMonoid 𝒜]
    (hj : ∀ x i k, j (DetLocalizedQuantumQuiverAlgebra.gen q P d x i k) ∈ 𝒜 (letterDegree f x))
    (M : P.Entry d → ℕ) : j (monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d) M) ∈
      𝒜 (∑ e, M e • letterDegree f e.1) := by
  obtain ⟨hnd, hall, -⟩ := arrowList_spec P
  have e : ∑ e, M e • letterDegree f e.1 =
      ((arrowList P).map fun x => (∑ u, M ⟨x, u⟩) • letterDegree f x).sum := by
    rw [Fintype.sum_sigma, ← List.sum_toFinset _ hnd,
      Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (hall x)]
    exact Finset.sum_congr rfl fun x _ =>
      (Finset.sum_smul (f := fun u => M ⟨x, u⟩) (x := letterDegree f x)).symm
  rw [e, monomial, blockMonomial, map_list_prod, List.map_map]
  refine SetLike.list_prod_map_mem_graded _ _ _ fun x _ => ?_
  rw [Function.comp_apply, map_list_prod, List.map_map, ← length_sortedWord]
  generalize sortedWord (fun u => M ⟨x, u⟩) = w
  induction w with
  | nil => simpa using SetLike.GradedOne.one_mem
  | cons u w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, succ_nsmul']
    exact SetLike.GradedMul.mul_mem (hj x _ _) ih

/-- The degree of the monomial of lowest degree. -/
theorem map_lowestMonomial_mem
    (hj : ∀ x i k, j (DetLocalizedQuantumQuiverAlgebra.gen q P d x i k) ∈ 𝒜 (letterDegree f x))
    (ℓ : ℕ) : j (lowestMonomial d f q ℓ) ∈
      𝒜 fun c => -(d (P.s (f c)) * d (P.t (f c)) * (ℓ - 1 : ℕ) : ℤ) := by
  unfold lowestMonomial
  convert map_monomial_mem hj _ using 2
  funext c
  rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single (.inr (f c))]
  · rw [Finset.sum_congr (g := fun _ => -((ℓ - 1 : ℕ) : ℤ)) rfl fun u _ => by simp [letterDegree]]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, doubledSource, doubledTarget, Sum.elim_inr, Sum.elim_inr]
    push_cast
    ring
  · intro x _ hx
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [Pi.smul_apply]
    split_ifs with h
    · obtain ⟨c', rfl⟩ := h
      simp [letterDegree, hx]
    · rw [zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

end Fibre

section Frame

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀]
  [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {B : Type} [Ring B] [Algebra ℂ B]
  [Algebra (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B]
  {𝒜 : (Frame d → ℤ) → Submodule ℂ B} [GradedAlgebra 𝒜]
  {y : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ]
      MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ}
  {j : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B}
  {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}

omit [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] in
/-- The new arrows are different. -/
theorem frame_injective : Function.Injective (frame d v₀) := fun _ _ h =>
  Sum.inr_injective (toLex.injective h)

omit [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] in
/-- The new arrows are no loops. -/
theorem frame_source_ne_target (c : Frame d) :
    (frameQuiver d v₀).s (frame d v₀ c) ≠ (frameQuiver d v₀).t (frame d v₀ c) := by
  rcases c with _ | i
  exacts [Sum.inr_ne_inl, Sum.inl_ne_inr]

omit [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] in
/-- The size of the matrix of a new arrow. -/
theorem frameDim_mul_frameDim (c : Frame d) :
    frameDim d v₀ ((frameQuiver d v₀).s (frame d v₀ c)) *
      frameDim d v₀ ((frameQuiver d v₀).t (frame d v₀ c)) = frameSize d v₀ c := by
  rcases c with _ | i
  exacts [one_mul _, mul_one _]

/-- The moment matrices have degree zero. -/
theorem IsFrameFibre.momentMap_mem (h : IsFrameFibre hℓ hℓ1 hq x 𝒜 y j)
    (v : (frameQuiver d v₀).I₀) (i k : Fin (frameDim d v₀ v)) :
    j (DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀) (frameDim d v₀) v i k) ∈
      𝒜 0 :=
  map_momentMap_mem frame_source_ne_target h.gen_mem v i k

/-- The degree of the monomial of lowest degree. -/
theorem IsFrameFibre.lowestMonomial_mem (h : IsFrameFibre hℓ hℓ1 hq x 𝒜 y j) :
    j (lowestMonomial (frameDim d v₀) (frame d v₀) q ℓ) ∈
      𝒜 fun c => -(frameSize d v₀ c * (ℓ - 1 : ℕ) : ℤ) := by
  convert map_lowestMonomial_mem h.gen_mem ℓ using 2
  funext c
  rw [← frameDim_mul_frameDim, Nat.cast_mul]

end Frame

end FurtherProofs.QuiverAzumaya

end
