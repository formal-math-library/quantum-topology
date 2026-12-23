/-
Lemmas only: the total Alexander grading on a tiled diagram of a link and its half turn.
-/
import Canon.Lemmas.Grid.TileSurface.Bound

/-!
# The total Alexander grading of a tiled link diagram

On a tiled diagram of a link of any number of components the total Alexander grading of a state
is a constant plus the signed number of its points in the tiles, as every decoration is on some
component.  The half turn carries the total grading to its negative, shifted by the number of
columns less the number of components.

## Main results

* `Grid.Diagram.IsTiling.exists_totalAlexander_eq_tiles`
* `Grid.Diagram.halfTurn_totalAlexander_inv`
-/

namespace Grid.Diagram

variable {n : ℕ} {G : Diagram n} {ι : Type*} [Fintype ι] {T : ι → RectB n} {σ : ι → ℤˣ}

/-- A sum over the columns is the sum over the components of the sums over their columns. -/
theorem sum_component_columns {M : Type*} [AddCommMonoid M] (G : Diagram n) (f : Fin n → M) :
    ∑ c, ∑ i ∈ G.columns c, f i = ∑ i, f i := by
  classical
  have : ∀ c, G.columns c = Finset.univ.filter fun i => G.comp i = c := fun c => by
    ext i
    simp [G.mem_columns]
  simp only [this]
  exact Finset.sum_fiberwise _ G.comp f

/-- On a tiled diagram of a link the total Alexander grading of a state is a constant plus the
signed number of its points in the tiles. -/
theorem IsTiling.exists_totalAlexander_eq_tiles (hT : G.IsTiling T σ) :
    ∃ c : ℤ, ∀ x, G.totalAlexander x = c + ∑ t, (σ t : ℤ) * (tileColumns (T t) x).card := by
  refine ⟨G.totalAlexander 1 - ∑ t, (σ t : ℤ) * (tileColumns (T t) 1).card, fun x => ?_⟩
  have hrect : ∀ r : EmptyRectB n,
      G.totalAlexander r.src - ∑ t, (σ t : ℤ) * (tileColumns (T t) r.src).card =
        G.totalAlexander r.tgt - ∑ t, (σ t : ℤ) * (tileColumns (T t) r.tgt).card := fun r => by
    have htot : G.totalAlexander r.src - G.totalAlexander r.tgt =
        ∑ i, (r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)) := by
      rw [← sum_component_columns G fun i => r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)]
      refine Int.cast_injective (α := ℚ) ?_
      simp only [Int.cast_sub, totalAlexander_cast, ← Finset.sum_sub_distrib,
        G.alexander_src_sub_tgt r, Int.cast_sum]
    have hcorners : ∑ i, (r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)) =
        ∑ t, (σ t : ℤ) * cornerSum (T t) r.rect.chain := by
      simp only [cornerSum_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, hT.corners, Fintype.sum_prod_type, sub_mul,
        ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
    have hcount : ∑ t, (σ t : ℤ) * cornerSum (T t) r.rect.chain =
        ∑ t, (σ t : ℤ) * (tileColumns (T t) r.src).card -
          ∑ t, (σ t : ℤ) * (tileColumns (T t) r.tgt).card := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [← r.tileCount_src_sub_tgt (T t)]; ring
    linarith
  have := eq_of_forall_emptyRect
    (fun y => G.totalAlexander y - ∑ t, (σ t : ℤ) * (tileColumns (T t) y).card) hrect x 1
  linarith

/-- **The total Alexander grading after the half turn.** -/
theorem halfTurn_totalAlexander_inv (G : Diagram n) (x : Equiv.Perm (Fin n)) :
    G.halfTurn.totalAlexander x⁻¹ =
      -G.totalAlexander x - ((n : ℤ) - Fintype.card G.Component) := by
  classical
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  rw [totalAlexander_cast, totalAlexander_cast, ← G.halfTurnComponent.sum_comp]
  have hc : ∀ c, G.halfTurn.alexander x⁻¹ (G.halfTurnComponent c) =
      -G.alexander x c - ((G.numO c : ℚ) - 1) := fun c => by
    obtain ⟨a, rfl⟩ := G.comp_surjective c
    rw [halfTurnComponent_comp, halfTurn_alexander_inv]
  have hnum : ∑ c, (G.numO c : ℚ) = n := by
    have := sum_component_columns G fun _ => (1 : ℚ)
    simpa [numO] using this
  simp only [hc, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hnum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

end Grid.Diagram
