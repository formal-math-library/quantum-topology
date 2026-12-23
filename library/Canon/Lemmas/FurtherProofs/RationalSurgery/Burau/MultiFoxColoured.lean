/-
The free differentials of the Artin automorphism of a braid word as a coloured Burau matrix.
-/
import Canon.Lemmas.Burau.Coloured
import Canon.Lemmas.FurtherProofs.RationalSurgery.Burau.Fox
import Canon.Lemmas.FurtherProofs.RationalSurgery.Burau.MultiFox

/-!
# The free differentials of a braid word and the coloured Burau matrices

Let `χ` be a homomorphism from the free group on `x_0, …, x_{n-1}` to a commutative group `A`.
The matrix `Burau.foxMatrix w χ` of the free differentials, read in `ℤ[A]`, of the images of the
generators under the Artin automorphism of a braid word `w` is the coloured Burau matrix of `w`
(`Burau.colBurau`) in which the strand that starts in the position `k` has the colour
`χ (w(x_k))`, a basis element of `ℤ[A]` (`Burau.foxMatrix_eq_colBurau`): the matrix of a letter
is a coloured Burau block (`Burau.foxMatrix_singleton`), and the chain rule multiplies the
blocks along the word.

Hence, for a group presented by the Artin relators of `w` and a homomorphism `ψ` onto `A`,
every principal cofactor of one minus the coloured Burau matrix of `w`, with the colours
`ψ x_k`, is `ψ x_q - 1` times an order of the Alexander module of `ψ`, up to a unit
(`Burau.associated_adjugate_one_sub_colBurau`).
-/

namespace FurtherProofs.RationalSurgery.Burau

open _root_.Burau
open _root_.AddMonoidAlgebra _root_.Alexander FurtherProofs.RationalSurgery.Alexander

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- The basis element of the group ring `ℤ[A]` at an element of `A`, as a unit. -/
noncomputable def monomialUnit (g : Multiplicative A) : (AddMonoidAlgebra ℤ A)ˣ :=
  Units.map (AddMonoidAlgebra.of ℤ A) (toUnits g)

/-- The value of the unit `monomialUnit g`. -/
theorem monomialUnit_val (g : Multiplicative A) :
    ((monomialUnit g : (AddMonoidAlgebra ℤ A)ˣ) : AddMonoidAlgebra ℤ A) =
      single g.toAdd (1 : ℤ) :=
  rfl

/-- The value of the inverse of the unit `monomialUnit g`. -/
theorem monomialUnit_inv_val (g : Multiplicative A) :
    (((monomialUnit g)⁻¹ : (AddMonoidAlgebra ℤ A)ˣ) : AddMonoidAlgebra ℤ A) =
      single (-g.toAdd) (1 : ℤ) := by
  rw [monomialUnit, ← map_inv, ← map_inv]
  rfl

/-- **The matrix of a letter.**  The matrix of the free differentials of the images of the
generators under the Artin automorphism of a letter is a coloured Burau block. -/
theorem foxMatrix_singleton (a : Fin (n - 1) × Bool) (χ : FreeGroup (Fin n) →* Multiplicative A) :
    foxMatrix [a] χ =
      blockMat (colBlock a.2 (monomialUnit (χ (FreeGroup.of (hi a.1))))
        (monomialUnit (χ (FreeGroup.of (lo a.1))))) a.1 := by
  obtain ⟨i, b⟩ := a
  have hXY : (single ((χ (FreeGroup.of (lo i))).toAdd + (χ (FreeGroup.of (hi i))).toAdd) (1 : ℤ) :
      AddMonoidAlgebra ℤ A) * single (-(χ (FreeGroup.of (lo i))).toAdd) (1 : ℤ) =
        single (χ (FreeGroup.of (hi i))).toAdd (1 : ℤ) := by
    rw [single_mul_single, mul_one, add_neg_cancel_comm]
  have hYX : (single (-(χ (FreeGroup.of (hi i))).toAdd) (1 : ℤ) : AddMonoidAlgebra ℤ A) *
      single (χ (FreeGroup.of (lo i))).toAdd (1 : ℤ) =
        single (-(χ (FreeGroup.of (hi i))).toAdd + (χ (FreeGroup.of (lo i))).toAdd) (1 : ℤ) := by
    rw [single_mul_single, mul_one]
  refine Matrix.ext fun k l => ?_
  cases b
  · change multiRow χ (FreeGroup.artinInvHom (lo i) (hi i) (FreeGroup.of k)) l = _
    by_cases h1 : k = lo i
    · rw [h1, FreeGroup.artinInvHom_of_left, multiRow_of]
      simp only [blockMat, colBlock, cond_false, Matrix.of_apply, if_true, Pi.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
      by_cases hl1 : l = lo i
      · simp only [if_pos hl1, if_neg (hl1 ▸ lo_ne_hi i)]
      · simp only [if_neg hl1]
    · by_cases h2 : k = hi i
      · rw [h2, FreeGroup.artinInvHom_of_right (lo_ne_hi i)]
        simp only [multiRow_mul, multiRow_inv, multiRow_of, map_mul, map_inv, toAdd_mul,
          toAdd_inv, blockMat, colBlock, cond_false, Matrix.of_apply, if_neg (hi_ne_lo i),
          if_true, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
          monomialUnit_val, monomialUnit_inv_val]
        by_cases hl1 : l = lo i
        · simp only [if_pos hl1, if_neg (hl1 ▸ lo_ne_hi i)]
          ring
        · by_cases hl2 : l = hi i
          · simp only [if_neg hl1, if_pos hl2]
            linear_combination -hYX
          · simp only [if_neg hl1, if_neg hl2]
            ring
      · rw [FreeGroup.artinInvHom_of_ne h1 h2, multiRow_of]
        simp only [blockMat, Matrix.of_apply, if_neg h1, if_neg h2, Pi.single_apply, eq_comm]
  · change multiRow χ (FreeGroup.artinHom (lo i) (hi i) (FreeGroup.of k)) l = _
    by_cases h1 : k = lo i
    · rw [h1, FreeGroup.artinHom_of_left]
      simp only [multiRow_mul, multiRow_inv, multiRow_of, map_mul, map_inv, toAdd_mul,
        toAdd_inv, blockMat, colBlock, cond_true, Matrix.of_apply, if_true, Pi.add_apply,
        Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
        monomialUnit_val]
      by_cases hl1 : l = lo i
      · simp only [if_pos hl1, if_neg (hl1 ▸ lo_ne_hi i)]
        linear_combination -hXY
      · by_cases hl2 : l = hi i
        · simp only [if_neg hl1, if_pos hl2]
          ring
        · simp only [if_neg hl1, if_neg hl2]
          ring
    · by_cases h2 : k = hi i
      · rw [h2, FreeGroup.artinHom_of_right (lo_ne_hi i), multiRow_of]
        simp only [blockMat, colBlock, cond_true, Matrix.of_apply,
          if_neg (hi_ne_lo i), if_true, Pi.single_apply, ite_self,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
      · rw [FreeGroup.artinHom_of_ne h1 h2, multiRow_of]
        simp only [blockMat, Matrix.of_apply, if_neg h1, if_neg h2, Pi.single_apply, eq_comm]

/-- **The matrix of the free differentials of a braid word is a coloured Burau matrix**: the
strand that starts in the position `k` carries the colour `χ (w(x_k))`, the colour of the
generator of the position in which it ends. -/
theorem foxMatrix_eq_colBurau (w : List (Fin (n - 1) × Bool))
    (χ : FreeGroup (Fin n) →* Multiplicative A) :
    foxMatrix w χ =
      colBurau w (fun k => monomialUnit (χ (Braid.artinWordEquiv w (FreeGroup.of k)))) := by
  induction w with
  | nil => rw [foxMatrix_nil, colBurau_nil]
  | cons a w ih =>
    have h := Braid.map_artinLetterEquiv_of (χ.comp (Braid.artinWordEquiv w).toMonoidHom) a
    have hlo : χ (Braid.artinWordEquiv (a :: w) (FreeGroup.of (lo a.1))) =
        χ (Braid.artinWordEquiv w (FreeGroup.of (hi a.1))) := by
      rw [← adjSwap_lo a.1]
      exact h (lo a.1)
    have hhi : χ (Braid.artinWordEquiv (a :: w) (FreeGroup.of (hi a.1))) =
        χ (Braid.artinWordEquiv w (FreeGroup.of (lo a.1))) := by
      rw [← adjSwap_hi a.1]
      exact h (hi a.1)
    have hc : (fun k => monomialUnit (χ (Braid.artinWordEquiv (a :: w) (FreeGroup.of k)))) ∘
        Braid.BraidGroup.adjSwap n a.1 =
          fun k => monomialUnit (χ (Braid.artinWordEquiv w (FreeGroup.of k))) := by
      funext k
      have h' := h (Braid.BraidGroup.adjSwap n a.1 k)
      rw [adjSwap_adjSwap] at h'
      exact congrArg monomialUnit h'
    rw [foxMatrix_cons, foxMatrix_singleton, ih, colBurau_cons, hc, hlo, hhi]
    rfl

/-- **The principal cofactors of the coloured Burau matrix of a closed braid.**  Let a group `G`
be presented by the generators `x_0, …, x_{n-1}` and the Artin relators `x_k⁻¹ * w(x_k)` of a
braid word `w`, and let `ψ` be a homomorphism of `G` onto a commutative group `A` whose group
ring `ℤ[A]` is a Noetherian domain with greatest common divisors.  Colour the strand in the
position `k` by `ψ x_k`.  If `ψ x_q - 1` and `ψ x_{j₁} - 1` are relatively prime, then the
principal cofactor at `q` of one minus the coloured Burau matrix of `w` is `ψ x_q - 1` times an
order of the Alexander module of `(G, ψ)`, up to a unit. -/
theorem associated_adjugate_one_sub_colBurau [IsDomain (AddMonoidAlgebra ℤ A)]
    [IsGCDMonoid (AddMonoidAlgebra ℤ A)] [IsNoetherianRing (AddMonoidAlgebra ℤ A)]
    {G : Type*} [Group G] (w : List (Fin (n - 1) × Bool))
    (E : PresentedGroup (Set.range (Braid.artinRelator w)) ≃* G)
    (ψ : G →* Multiplicative A) (hψ : Function.Surjective ψ) {Δ : AddMonoidAlgebra ℤ A}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ A) (MultiModule ψ hψ) Δ) (q j₁ : Fin n)
    (hrel : IsRelPrime
      ((monomialUnit (ψ (E (PresentedGroup.of q))) : AddMonoidAlgebra ℤ A) - 1)
      ((monomialUnit (ψ (E (PresentedGroup.of j₁))) : AddMonoidAlgebra ℤ A) - 1)) :
    Associated
      ((1 - colBurau w fun k => monomialUnit (ψ (E (PresentedGroup.of k)))).adjugate q q)
      (((monomialUnit (ψ (E (PresentedGroup.of q))) : AddMonoidAlgebra ℤ A) - 1) * Δ) := by
  have h := associated_adjugate_one_sub_foxMatrix w E ψ hψ hΔ q j₁ hrel
  have hχ : ∀ k, (ψ.comp (E.toMonoidHom.comp
      (PresentedGroup.mk (Set.range (Braid.artinRelator w))))) (Braid.artinRelator w k) = 1 :=
    comp_relator_eq_one (Braid.artinRelator w) _ ψ
      (ker_comp_presentedGroup_mk (Set.range (Braid.artinRelator w)) E)
  have hc : (fun k : Fin n => monomialUnit ((ψ.comp (E.toMonoidHom.comp
      (PresentedGroup.mk (Set.range (Braid.artinRelator w)))))
        (Braid.artinWordEquiv w (FreeGroup.of k)))) =
      fun k => monomialUnit (ψ (E (PresentedGroup.of k))) := by
    funext k
    have h' := DFunLike.congr_fun (comp_artinWordEquiv_eq_self w _ hχ) (FreeGroup.of k)
    exact congrArg monomialUnit h'
  rw [foxMatrix_eq_colBurau, hc] at h
  exact h

end FurtherProofs.RationalSurgery.Burau
