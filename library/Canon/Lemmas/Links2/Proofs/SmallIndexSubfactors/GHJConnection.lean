import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.GHJ
import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.Intertwiner
import Canon.Lemmas.Links2.Proofs.Subfactor.CellBlock

/-!
# The connection of Goodman, de la Harpe and Jones

The connection from `A₁₁` to `E₆` has its values on cells whose vertical edges are named by the
numbers from `0` to `15`. It is a biunitary connection on the official four graphs of the end of a
long arm of `E₆`.

## Main results

* `Published2.Links.CellBlock.isBiunitary_of_equiv`: a connection between two graphs on any four
  graphs with the same edges.
* `Published2.Links.CellBlock.sum_sq_μ`: the squares of the weights of the two graphs have the same
  sum.
* `Published2.Links.SmallIndexSubfactors.exists_isBiunitary_ghjSquare`: the connection from `A₁₁` to
  `E₆`.
-/

open scoped ComplexConjugate Matrix
open Published2.Paragroup

namespace Published2.Links

/-- A connection between two graphs is a biunitary connection on all four graphs with the same
horizontal edges, weights and numbers of vertical edges. -/
theorem CellBlock.isBiunitary_of_equiv {K L : Subfactor.StringGraph} (γ : Subfactor.Connection K L)
    {Γ : FourGraphs K.V L.V} (hK : Γ.upper.adj = (bipartite K).adj)
    (hL : Γ.lower.adj = (bipartite L).adj) (hμ : Γ.upperWeight = K.μ) (hν : Γ.lowerWeight = L.μ)
    (e : ∀ a c, Γ.Edge a c ≃ (fourGraphs γ).Edge a c) :
    FourGraphs.Connection.IsBiunitary (Γ := Γ)
      fun a b c d _ m n _ => γ.W (e a c m).1 (e b d n).1 := by
  have hu (a b) : Γ.upper.adj a b = (fourGraphs γ).upper.adj a b := congrFun₂ hK a b
  have hl (c d) : Γ.lower.adj c d = (fourGraphs γ).lower.adj c d := congrFun₂ hL c d
  let r (a d) := Equiv.sigmaCongrRight fun c => (e a c).prodCongr (finCongr (hl c d))
  let s (a d) := Equiv.sigmaCongrRight fun b => (finCongr (hu a b)).prodCongr (e b d)
  have hb (a : K.V) (d : L.V) : FourGraphs.Connection.block (Γ := Γ)
      (fun a b c d _ m n _ => γ.W (e a c m).1 (e b d n).1) a d =
        ((connection γ).block a d).submatrix (r a d) (s a d) := rfl
  refine ⟨fun a d => ?_, fun a d => ?_, fun a b c d k m n l => ?_⟩
  · rw [hb, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      (isBiunitary_connection γ).block_mul_conjTranspose, Matrix.submatrix_one_equiv]
  · rw [hb, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      (isBiunitary_connection γ).conjTranspose_mul_block, Matrix.submatrix_one_equiv]
  · rw [hμ, hν]
    exact (isBiunitary_connection γ).renormalization (finCongr (hu a b) k) (e a c m) (e b d n)
      (finCongr (hl c d) l)

/-- The weights on the two graphs of a connection have the same sum of squares. -/
theorem CellBlock.sum_sq_μ {K L : Subfactor.StringGraph} (γ : Subfactor.Connection K L) :
    ∑ a, K.μ a ^ 2 = ∑ b, L.μ b ^ 2 := by
  refine mul_left_cancel₀ γ.dim_pos.ne' ?_
  have h1 (a : K.V) : γ.dim * K.μ a ^ 2 =
      ∑ e, if γ.s e = a then K.μ (γ.s e) * L.μ (γ.t e) else 0 := by
    rw [sq, ← mul_assoc, ← γ.sum_μ_t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rw [h, mul_comm]
    · exact zero_mul _
  have h2 (b : L.V) : γ.dim * L.μ b ^ 2 =
      ∑ e, if γ.t e = b then K.μ (γ.s e) * L.μ (γ.t e) else 0 := by
    rw [sq, ← mul_assoc, ← γ.sum_μ_s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rw [h]
    · exact zero_mul _
  simp only [Finset.mul_sum, h1, h2]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := L.V))]
  exact Finset.sum_congr rfl fun e _ => by simp

namespace SmallIndexSubfactors

open _root_.SmallIndexSubfactors.GHJ

/-- The weights of the second graph are the Perron–Frobenius eigenvector of `E₆`, which has the
Coxeter number `12`. -/
theorem isDynkinWeight_target : IsDynkinWeight treeSix 11 target.μ := by
  have hβ : eigenvalue = 2 * Real.cos (Real.pi / ((11 : ℕ) + 1)) := by
    have hpi := Real.pi_pos
    have hcos : 0 < Real.cos (Real.pi / 12) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [show ((11 : ℕ) : ℝ) + 1 = 12 by norm_num]
    refine (sq_eq_sq₀ eigenvalue_pos.le (by positivity)).1 ?_
    rw [sq_eigenvalue, mul_pow, Real.cos_sq, show 2 * (Real.pi / 12) = Real.pi / 6 by ring,
      Real.cos_pi_div_six, value_apply]
    push_cast
    ring
  refine ⟨?_, target.μ_pos, fun v => ?_, ?_⟩
  · refine Published2.PointedGraph.isConnected_dynkinTypeE_six.mono fun v w h => ?_
    rcases h.2 with h | h
    · exact h
    · rwa [(PointedGraph.dynkinTypeE 6).adj_comm] at h
  · rw [← hβ, ← target.sum_μ v]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h : treeSix.adj v w = if targetAdj v w then 1 else 0 := by
      revert v w
      decide +kernel
    rw [h]
    split_ifs <;> simp
  · rw [← CellBlock.sum_sq_μ connection]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [source_eq.2]
    refine congrArg (· ^ 2)
      ((PointedGraph.perronVector_dynkinTypeA (n := 11) (by decide) k).trans ?_)
    rw [← mul_div_assoc]

/-- **The connection from `A₁₁` to `E₆`** is a biunitary connection on the official four graphs of
the end of a long arm of `E₆`, for a naming of the vertical edges. -/
theorem exists_isBiunitary_ghjSquare :
    ∃ e : ∀ k b, (ghjSquare treeSix 11 0 target.μ isDynkinWeight_target).Edge k b ≃
        {i : Fin 16 // upper i = k ∧ lower i = b},
      FourGraphs.Connection.IsBiunitary (Γ := ghjSquare treeSix 11 0 target.μ isDynkinWeight_target)
        fun a b c d _ m n _ => connection.W (e a c m).1 (e b d n).1 := by
  have hcard (k : Fin 11) (b : Fin 6) :
      Module.finrank ℂ (essentialPaths treeSix target.μ k 0 b) =
        Fintype.card {i : Fin 16 // upper i = k ∧ lower i = b} :=
    (finrank_essentialPaths_treeSix isDynkinWeight_target k b).trans (count_connection k b).symm
  refine ⟨fun k b => (finCongr (hcard k b)).trans (Fintype.equivFin _).symm, ?_⟩
  refine CellBlock.isBiunitary_of_equiv connection (funext₂ fun i j => ?_)
    (funext₂ (by decide +kernel : ∀ c d : Fin 6, _)) (funext fun k => ?_) rfl _
  · exact if_congr (by simp [sourceAdj]) rfl rfl
  · rw [source_eq.2]
    refine Eq.trans ?_ (PointedGraph.perronVector_dynkinTypeA (n := 11) (by decide) k).symm
    rw [← mul_div_assoc]
    rfl

end SmallIndexSubfactors

end Published2.Links
