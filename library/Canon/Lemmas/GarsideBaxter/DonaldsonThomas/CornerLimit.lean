import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Monodromy
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.FlagLimit
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.LimitFlag
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TurnLimit

/-!
# The limit of the new flag at a corner

Along a chain of sides round a marked point, let the crossing functions and the vertex functions
have limits, the functions of the first crossed edge the limit zero.  In the frame of the first
side, the flag carried back from the far end of the chain, and at a puncture the flag in general
position fixed by the monodromy, then tend to the opposite standard flag.

## Main statements

* `GarsideBaxter.DonaldsonThomas.hasTriangularLimit_list_prod`: the limits of a product of steps.
* `GarsideBaxter.DonaldsonThomas.tendstoRep_chain`: the flag carried back along the chain.
* `GarsideBaxter.DonaldsonThomas.tendstoRep_fixed`: the flag fixed by a closed chain.
-/

open scoped MatrixGroups
open Filter Topology Matrix FockGoncharov HigherTeichmuller

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {α : Type*} {l : Filter α} {m : ℕ}

/-- The product of a list of steps, the first of which has vanishing limits. -/
theorem hasTriangularLimit_list_prod {S : α → ℕ → Matrix (Fin m) (Fin m) ℝ} {n : ℕ} (hn : 0 < n)
    (h : ∀ k, ∃ R U, HasTriangularLimit l (fun t => S t k) R U)
    (h0 : HasTriangularLimit l (fun t => S t 0) 0 0) :
    HasTriangularLimit l (fun t => ((List.range n).map (S t)).prod) 0 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa using h0
    · obtain ⟨R, U, hk⟩ := h n
      refine ((ih hn').mul_of_ratio_eq_zero hk).congr_family (Eventually.of_forall fun t => ?_)
      rw [List.range_succ, List.map_append, List.prod_append]
      simp

variable {F : Type*} {q q' : ℕ → F × Fin 3} {G : α → F → Fin 3 → Flag ℝ m}
  {ξ : α → ℕ → ℕ → ℝ} {ξ₀ : ℕ → ℕ → ℝ}

/-- The matrix of the `s`-th step of a chain, backwards. -/
private def stepInv (q' : ℕ → F × Fin 3) (G : F → Fin 3 → Flag ℝ m) (ξ : ℕ → ℕ → ℝ) (s : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ((turnMatrix (tripleTable (sideTriple G (q' s))) : Matrix (Fin m) (Fin m) ℝ) *
    crossMatrix (ξ s))⁻¹

/-- The chain backwards, in the frames of its ends. -/
private theorem exists_mk_eq_chain {G : F → Fin 3 → Flag ℝ m} {ξ : ℕ → ℕ → ℝ} (hm : 0 < m)
    (hq : ∀ s, q (s + 1) = ((q' s).1, (q' s).2 + 1)) (hG : ∀ f, IsGenericTriple (G f))
    (hξ : ∀ s a, 0 < a → a < m → ξ s a ≠ 0) (n : ℕ) :
    ∃ B : GL (Fin m) ℝ,
      (B : Matrix (Fin m) (Fin m) ℝ) = ((List.range n).map (stepInv q' G ξ)).prod ∧
      ProjGenLinGroup.mk B = projFrame (sideTriple G (q 0)) *
        (chainProduct (fun s => crossingElement (sideTriple G (q s)) (sideTriple G (q' s)) (ξ s))
          n)⁻¹ * (projFrame (sideTriple G (q n)))⁻¹ := by
  induction n with
  | zero => exact ⟨1, by simp, by simp [chainProduct]⟩
  | succ n ih =>
    obtain ⟨B, hB, hBc⟩ := ih
    set S := sideTriple G (q' n)
    have hS : IsGenericTriple S := (hG _).rotate _
    have hstep := projFrame_rotate_mul_crossClass hS hm (hξ n)
    have hdet : ((turnMatrix (tripleTable S) : Matrix (Fin m) (Fin m) ℝ) *
        crossMatrix (ξ n)).det ≠ 0 := by
      rw [det_mul]
      exact mul_ne_zero (det_turnMatrix_ne_zero (isFullTable_tripleTable hS))
        (det_crossMatrix_ne_zero (hξ n))
    set u := GeneralLinearGroup.mkOfDetNeZero _ hdet
    refine ⟨B * u⁻¹, ?_, ?_⟩
    · rw [List.range_succ, List.map_append, List.prod_append, Units.val_mul, hB,
        Matrix.coe_units_inv]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl
    · have e : sideTriple G (q (n + 1)) = fun i => S (1 + i) := by
        rw [hq]
        exact funext fun i => congrArg (G (q' n).1) (add_assoc _ 1 i)
      rw [map_mul, map_inv, hBc, show ProjGenLinGroup.mk u =
        projFrame (fun i => S (1 + i)) * (projFrame S)⁻¹ * crossClass (ξ n) from hstep.symm, e,
        chainProduct, crossingElement]
      simp only [S]
      group

variable (hm : 0 < m) (hq : ∀ s, q (s + 1) = ((q' s).1, (q' s).2 + 1))
  (hG : ∀ᶠ t in l, ∀ f, IsGenericTriple (G t f))
  (hξ : ∀ᶠ t in l, ∀ s a, 0 < a → a < m → ξ t s a ≠ 0)
  (hξ' : ∀ s a, 0 < a → a < m → Tendsto (fun t => ξ t s a) l (𝓝 (ξ₀ s a)))
  (h0 : ∀ a, 0 < a → a < m → ξ₀ 0 a = 0)
  (hr : ∀ s (a : TripleIndex m),
    ∃ b, Tendsto (fun t => vertexCoordinate (G t (q' s).1) a.1) l (𝓝 b))

include hG hξ hξ' h0 hr in
/-- The product of the steps backwards has vanishing limits. -/
private theorem hasTriangularLimit_chain {n : ℕ} (hn : 0 < n) :
    HasTriangularLimit l (fun t => ((List.range n).map (stepInv q' (G t) (ξ t))).prod) 0 0 := by
  have hperm : ∀ (k : Fin 3) (a : TripleIndex m), (fun i => a.1 (i - k)) ∈
      (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := fun k a => by
    obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 a.2
    refine Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 ?_, fun i => hpos _⟩
    exact (Fintype.sum_equiv (Equiv.subRight k) _ _ fun i => rfl).trans
      (Finset.Nat.mem_antidiagonalTuple.1 hs)
  choose b hb using hr
  have hr' : ∀ s (a : TripleIndex m),
      Tendsto (fun t => vertexCoordinate (sideTriple (G t) (q' s)) a.1) l
        (𝓝 (b s ⟨_, hperm (q' s).2 a⟩)) := fun s a =>
    (hb s ⟨_, hperm (q' s).2 a⟩).congr fun t => by
      obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 a.2
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hs
      exact (vertexCoordinate_rotate _ _ hs hpos).symm
  have hstep : ∀ s, ∃ R U, HasTriangularLimit l (fun t => stepInv q' (G t) (ξ t) s) R U ∧
      ((∀ a, 0 < a → a < m → ξ₀ s a = 0) → R = 0 ∧ U = 0) := fun s =>
    exists_hasTriangularLimit_step (hr' s)
      (hG.mono fun t ht a => vertexCoordinate_ne_zero ((ht _).rotate _) a) (hξ' s)
      (hξ.mono fun t ht => ht s)
  refine hasTriangularLimit_list_prod hn (fun k => ?_) ?_
  · obtain ⟨R, U, h, -⟩ := hstep k
    exact ⟨R, U, h⟩
  · obtain ⟨R, U, h, hz⟩ := hstep 0
    obtain ⟨rfl, rfl⟩ := hz h0
    exact h

include hm hq hG hξ hξ' h0 hr in
/-- **The next flag at the far end of a chain**, carried back, tends to the opposite standard flag
in the frame of the first side. -/
theorem tendstoRep_chain {n : ℕ} (hn : 0 < n) :
    TendstoRep QuotientGroup.mk l (fun t => projFrame (sideTriple (G t) (q 0)) •
      (chainProduct (fun s => crossingElement (sideTriple (G t) (q s))
        (sideTriple (G t) (q' s)) (ξ t s)) n)⁻¹ • G t (q n).1 ((q n).2 + 1))
      ((revFrame : GL (Fin m) ℝ) : Flag ℝ m) := by
  have hprod := hasTriangularLimit_chain hG hξ hξ' h0 hr hn
  refine tendstoRep_of_tendsto revFrame (M := fun t =>
    ((List.range n).map (stepInv q' (G t) (ξ t))).prod *
      (Matrix.diagonal fun j => (((List.range n).map (stepInv q' (G t) (ξ t))).prod j j)⁻¹) *
      ((revFrame : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)) ?_ ?_
  · simpa [unitUpper_zero] using hprod.tendsto_normalized.mul_const
      ((revFrame : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
  filter_upwards [hG, hξ, hprod.diag_ne] with t ht hx hd g hg
  obtain ⟨B, hB, hBc⟩ := exists_mk_eq_chain hm hq ht hx n
  let D : GL (Fin m) ℝ := GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal fun j => (((List.range n).map (stepInv q' (G t) (ξ t))).prod j j)⁻¹)
    (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hd j))
  have hg' : g = B * D * revFrame :=
    Units.ext (by simp [hg, D, hB, GeneralLinearGroup.mkOfDetNeZero])
  have hlast : projFrame (sideTriple (G t) (q n)) • G t (q n).1 ((q n).2 + 1) =
      ((revFrame : GL (Fin m) ℝ) : Flag ℝ m) :=
    (projFrame_smul_first ((ht _).rotate _) hm).2
  have e : projFrame (sideTriple (G t) (q 0)) • (chainProduct (fun s =>
      crossingElement (sideTriple (G t) (q s)) (sideTriple (G t) (q' s)) (ξ t s)) n)⁻¹ •
      G t (q n).1 ((q n).2 + 1) = ((B * revFrame : GL (Fin m) ℝ) : Flag ℝ m) := by
    show _ = ProjGenLinGroup.mk B • ((revFrame : GL (Fin m) ℝ) : Flag ℝ m)
    rw [← hlast, hBc]
    simp only [smul_smul]
    congr 1
    group
  rw [e, hg',
    show B * D * revFrame = B * revFrame * ((revFrame : GL (Fin m) ℝ)⁻¹ * D * revFrame) by group]
  refine QuotientGroup.mk_mul_of_mem _ fun i j (hij : j < i) => ?_
  simp only [revFrame, Units.inv_mk, GeneralLinearGroup.mkOfDetNeZero, Units.val_mul,
    GeneralLinearGroup.val_mk', Matrix.mul_apply, of_apply, diagonal_apply, mul_ite, ite_mul,
    one_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one, D]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with hk hk'
  · exact absurd (hk.trans (by rw [hk', Fin.rev_rev])) hij.ne
  all_goals rfl

include hm hq hG hξ hξ' h0 hr in
/-- **The flag fixed by a closed chain** in general position to the flag of its corner tends to the
opposite standard flag in the frame of the first side. -/
theorem tendstoRep_fixed {n : ℕ} (hn : 0 < n) (hclosed : q n = q 0) {X : α → Flag ℝ m}
    (hX : ∀ᶠ t in l, HasRelativePosition (G t (q 0).1 (q 0).2) (X t) Fin.revPerm ∧
      chainProduct (fun s => crossingElement (sideTriple (G t) (q s))
        (sideTriple (G t) (q' s)) (ξ t s)) n • X t = X t) :
    TendstoRep QuotientGroup.mk l (fun t => projFrame (sideTriple (G t) (q 0)) • X t)
      ((revFrame : GL (Fin m) ℝ) : Flag ℝ m) := by
  have hprod := hasTriangularLimit_chain hG hξ hξ' h0 hr hn
  have hrat : ∀ i j : Fin m, i < j → Tendsto (fun t =>
      ((List.range n).map (stepInv q' (G t) (ξ t))).prod i i /
        ((List.range n).map (stepInv q' (G t) (ξ t))).prod j j) l (𝓝 0) := hprod.ratio
  refine tendstoRep_of_tendsto revFrame
    (M := fun t => eigenMatrix ((List.range n).map (stepInv q' (G t) (ξ t))).prod *
      ((revFrame : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)) ?_ ?_
  · suffices h : Tendsto (fun t => eigenMatrix ((List.range n).map (stepInv q' (G t) (ξ t))).prod)
        l (𝓝 1) by
      simpa using h.mul_const ((revFrame : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simpa [Matrix.one_apply_ne h.ne] using
        tendsto_eigenMatrix hprod.diag_ne hrat hprod.normal i j h
    · simpa [eigenMatrix_self] using tendsto_const_nhds
    · simpa [Matrix.one_apply_ne h.ne', eigenMatrix_of_lt _ h] using tendsto_const_nhds
  filter_upwards [hG, hξ, hX, hprod.blockTriangular, eventually_diag_ne hprod.diag_ne hrat]
    with t ht hx ⟨hpos, hfix⟩ htri hd g hg
  obtain ⟨B, hB, hBc⟩ := exists_mk_eq_chain hm hq ht hx n
  rw [hclosed] at hBc
  have hstd : projFrame (sideTriple (G t) (q 0)) • G t (q 0).1 (q 0).2 =
      ((1 : GL (Fin m) ℝ) : Flag ℝ m) := by
    simpa [sideTriple] using (projFrame_smul_first ((ht _).rotate (q 0).2) hm).1
  obtain ⟨v, hv, hXv⟩ := mk_eq_of_invariant (g := B) (by rwa [hB]) (by rwa [hB])
    (by
      have h := HasRelativePosition.smul hpos (projFrame (sideTriple (G t) (q 0)))
      rwa [hstd] at h)
    (by
      show ProjGenLinGroup.mk B • _ = _
      rw [hBc, ← mul_smul, inv_mul_cancel_right, mul_smul, inv_smul_eq_iff.2 hfix.symm])
  rw [hXv]
  refine congrArg _ (Units.ext ?_)
  rw [hg, hv, hB]
  ext i j
  simp [Matrix.mul_apply, revFrame, ← Fin.rev_eq_iff]

end GarsideBaxter.DonaldsonThomas
