/-
The identity of the pentagon maps of a commutation for rectangle counts weighted by cells.
-/
import Canon.Lemmas.Grid.CommutationSignedMaps
import Canon.Lemmas.Grid.Torsion.CellWeight

/-!
# Weighted pentagons

Let `i`, `j` be adjacent columns of a grid diagram `G`, `j` to the right of `i`, and let `G'` be
`G` with the two columns exchanged.  Over the field with two elements the pentagon map commutes
with the rectangle counts weighted by the cells of a function `c`, up to the homotopy that counts
pentagons weighted by `c` and up to the two thin domains next to the circle `j`, which count with
the difference of the sums of `c` over the columns `i` and `j`.

## Main results

* `Grid.sum_pent_terms_weighted`: the weighted sum of the terms of the pentagon identity.
* `Grid.Diagram.pentWeight_cellOp`: the weighted count and the pentagon map, up to homotopy and
  the thin domains.
* `Grid.Diagram.markOp_of_mul_swap`: the weighted counts of the commuted diagram on the cells of
  the first.
-/

open Finset

namespace Grid

variable {n : ℕ} {i j : Fin n} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

/-- **The weighted identity of the pentagons.**  If every juxtaposition is weighted by a function
`φ` of its 2-chain, the terms of the pentagon identity add up to the value at the thin domains,
weighted by the sum of `φ` at the annuli on the two sides of the circle `j`. -/
theorem sum_pent_terms_weighted (hij : (i : ℕ) + 1 = j) (ra : Fin n)
    (φ : (Fin n × Fin n → ℤ) → ZMod 2)
    (F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → M) (x : Equiv.Perm (Fin n)) :
    ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
        φ (juxt r₁ r₂) •
          ((if PentCond j ra r₂.rect then
              F (r₁.rect.chain + pentChain j i ra r₂.rect) r₂.tgt else 0) +
            (if PentCond j ra r₁.rect then
              F (pentChain j i ra r₁.rect + swapChain i j r₂.rect) r₂.tgt else 0)) =
      (φ (vAnnulus i (finRotate n i)) + φ (vAnnulus j (finRotate n j))) •
        F (vAnnulus i (finRotate n i) + colShift i j (x j) ra) x := by
  have h2 : ∀ m : M, m + m = 0 := fun m => by
    rw [← one_smul (ZMod 2) m, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
  have hn : 2 ≤ n := by have := i.isLt; have := j.isLt; omega
  have hne : i ≠ j := by intro e; rw [e] at hij; omega
  have hneg : ∀ m : M, -m = m := fun m => neg_eq_of_add_eq_zero_left (h2 m)
  have hs : ∀ (r : RectB n) (m : M), sideSign j r • m = m := fun r m => by
    unfold sideSign
    split_ifs <;> simp [hneg]
  have hJ : ∀ (D : Fin n × Fin n → ℤ) (z : Equiv.Perm (Fin n)),
      (D (j, ra) - D (i, ra)) • pentJuxtTerm i j ra F D z = pentJuxtTerm i j ra F D z := by
    intro D z
    unfold pentJuxtTerm
    by_cases h1 : D (i, ra) - D (j, ra) = 1
    · rw [if_pos h1, show D (j, ra) - D (i, ra) = -1 by omega, neg_one_zsmul, hneg]
    · by_cases h1' : D (i, ra) - D (j, ra) = -1
      · rw [show D (j, ra) - D (i, ra) = 1 by omega, one_zsmul]
      · rw [if_neg h1, if_neg h1', smul_zero]
  refine Eq.trans (sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ hr₂ => ?_)
    ((sum_juxt_of_add_self h2 (fun D z => φ D • pentJuxtTerm i j ra F D z) x).trans ?_)
  · have e := pent_terms_eq_signed hij ra F r₁ r₂ (mem_filter.1 hr₂).2.symm
    simp only [hs, hJ] at e
    rw [e]
  have hh : ∀ k : Fin n, hAnnulus k (finRotate n k) (i, ra) - hAnnulus k (finRotate n k) (j, ra)
      = 0 := fun k => by unfold hAnnulus; simp
  have hv : ∀ k l : Fin n, vAnnulus k (finRotate n k) (l, ra) = if l = k then 1 else 0 := by
    intro k l
    unfold vAnnulus
    simp only [inArc_finRotate_iff hn]
  unfold pentJuxtTerm
  simp only [hh, zero_ne_one, if_false, show (0 : ℤ) ≠ -1 by norm_num, smul_zero, zero_add]
  rw [Fintype.sum_eq_add i j hne]
  · simp only [hv, if_true, if_false, hne, hne.symm]
    rw [if_pos (by norm_num), if_neg (by norm_num), if_pos (by norm_num),
      ← vAnnulus_add_colShift hij, add_smul]
  · rintro k ⟨hki, hkj⟩
    simp only [hv, if_neg (Ne.symm hki), if_neg (Ne.symm hkj), sub_self]
    simp

namespace Diagram

open MonomialGenerators

variable (G : Diagram n)

/-- The pentagon map through the bottom of the row `ra`, every pentagon being weighted by `w`,
on the cells of `G`. -/
noncomputable def pentWeight (Z : Finset (Fin n)) (i j ra : Fin n)
    (w : EmptyRectB n → ZMod 2) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :=
  G.markOp Z w (PentCond j ra) (pentChain j i ra)

/-- The thin domains on a generator: the generator of the state with the cells of the column `i`
shifted to the column `j` from the point of the state up to the row `ra`. -/
noncomputable def thinOp (Z : Finset (Fin n)) (i j ra : Fin n) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun g =>
    G.markTerm Z g.2 (vAnnulus i (finRotate n i) + colShift i j (g.1 j) ra) g.1

/-- **The weighted counts and the pentagon map, on the cells of `G`.** -/
theorem pentWeight_cellOp (Z : Finset (Fin n)) (hij : (i : ℕ) + 1 = j) (ra : Fin n)
    (c : Fin n × Fin n → ZMod 2) :
    G.markOp Z (fun r => chainWeight c r.rect.chain) (fun _ => True) (swapChain i j) ∘ₗ
        G.pentWeight Z i j ra (fun _ => 1) + G.pentWeight Z i j ra (fun _ => 1) ∘ₗ G.cellOp Z c +
      (G.markOp Z (fun _ => 1) (fun _ => True) (swapChain i j) ∘ₗ
          G.pentWeight Z i j ra (fun r => chainWeight c r.rect.chain) +
        G.pentWeight Z i j ra (fun r => chainWeight c r.rect.chain) ∘ₗ
          G.blockedBoundary (ZMod 2) (fun _ => 1) Z) =
      (chainWeight c (vAnnulus i (finRotate n i)) + chainWeight c (vAnnulus j (finRotate n j))) •
        G.thinOp Z i j ra := by
  refine lhom_ext_single_one fun x m => ?_
  have hp : ∀ r : RectB n, PentCond j ra r → ∀ p, 0 ≤ pentChain j i ra r p :=
    fun r _ p => pentChain_nonneg j i ra r p
  have hr : ∀ r : RectB n, True → ∀ p, 0 ≤ r.chain p := fun r _ p => r.chain_nonneg p
  have hs : ∀ r : RectB n, True → ∀ p, 0 ≤ swapChain i j r p :=
    fun r _ p => swapChain_nonneg i j r p
  simp only [blockedBoundary_one_eq_markOp, cellOp, pentWeight, thinOp, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.linearCombination_single, one_smul]
  rw [G.markOp_markOp_single Z _ _ _ _ _ _ hp hs, G.markOp_markOp_single Z _ _ _ _ _ _ hr hp,
    G.markOp_markOp_single Z _ _ _ _ _ _ hp hs, G.markOp_markOp_single Z _ _ _ _ _ _ hr hp]
  simp only [true_and, and_true, one_mul, mul_one, ← sum_add_distrib]
  rw [← sum_pent_terms_weighted hij ra (chainWeight c) (fun C z => G.markTerm Z m C z) x]
  refine sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ _ => ?_
  unfold juxt
  rw [chainWeight_add, add_smul, smul_add, smul_add, smul_ite, smul_ite, smul_ite, smul_ite]
  simp only [smul_zero]
  abel

variable {G} {G' : Diagram n}

/-- The weighted counts of the commuted diagram, on the cells of `G`. -/
theorem markOp_of_mul_swap (hO : G'.O = G.O * Equiv.swap i j)
    (hX : G'.X = G.X * Equiv.swap i j) (w : EmptyRectB n → ZMod 2) (cond : RectB n → Prop)
    [DecidablePred cond] (ch : RectB n → Fin n × Fin n → ℤ) (Z : Finset (Fin n)) :
    G'.markOp Z w cond ch = relabelVar (ZMod 2) (Equiv.swap i j) ∘ₗ
      G.markOp (Z.map (Equiv.swap i j).toEmbedding) w cond
        (fun r p => ch r (Equiv.swap i j p.1, p.2)) ∘ₗ relabelVar (ZMod 2) (Equiv.swap i j) := by
  have hw : (fun r : EmptyRectB n => w r * G'.oAvoid Z (ch r.rect)) = fun r =>
      w r * G.oAvoid (Z.map (Equiv.swap i j).toEmbedding)
        (fun p => ch r.rect (Equiv.swap i j p.1, p.2)) := by
    funext r
    congr 1
    unfold oAvoid
    refine if_congr ?_ rfl rfl
    rw [Finset.forall_mem_map]
    simp [hO, Equiv.Perm.mul_apply]
  unfold markOp
  rw [hw, weightedChainOp_of_mul hO hX]
  simp only [Equiv.swap_inv, Finset.map_univ_equiv]

end Diagram

end Grid
