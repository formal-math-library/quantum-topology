/-
Charts at the vertices of a fixed map that have no moduli.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerMap
import Canon.Lemmas.GromovWitten.VirtualClass.NodeVertex
import Canon.Lemmas.GromovWitten.VirtualClass.VertexChart

/-!
# Charts at the vertices without moduli

A vertex of a fixed map has no moduli where one cover ends or where a node joins two covers.  The
functions near such a map are polynomials with given leading terms, and functions on the curves
`z w = b` with such polar parts.  They are the vectors of a vector space on which the scalars act
with positive weights.  The branch divisor vanishes at the zero vector only.

## Main definitions

* `GromovWitten.VertexChart.ofCover`: the end of one cover.
* `GromovWitten.VertexChart.ofNode`: a node between two covers.

## Main results

* `GromovWitten.VertexChart.prod_weight_ofCover`, `GromovWitten.VertexChart.prod_weight_ofNode`: the
  products of the weights.
-/

open Set StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

open CurveBundle

namespace VertexChart

variable {g n m r : ℕ} {ι : Type} [Fintype ι] {w : ι → ℕ}

/-- The coordinates of a vector of a trivial bundle. -/
def trivialCoord : C((trivial g n w).Total, ι → ℂ) :=
  ⟨Quotient.lift (fun x => x.2) fun _ _ ⟨_, _, h⟩ => h, Total.continuous_iff.2 fun _ _ _ =>
    continuous_snd.continuousOn⟩

/-- The chart at a **vertex without moduli**, over the one sphere with three marked points: branch
divisors for the vectors of a vector space. -/
def ofBranch (hg : g = 0) (hn : n = 3) (hw : ∀ i, 0 < w i) (B : (ι → ℂ) → Multiset ℂ)
    (hcard : ∀ y, (B y).card = r) (hB : ∀ l, Continuous fun y => powerSum l (B y))
    (hsmul : ∀ (t : ℂ) y, B (fun i => t ^ w i * y i) = (B y).map (t ^ m * ·))
    (hzero : ∀ y, B y = .replicate r 0 → y = 0) (hι : Fintype.card ι = r) :
    VertexChart g n m r where
  coord := ι
  weight := w
  weight_pos := hw
  bundle := trivial g n w
  residue := ⟨fun x => ((hodgeBundle g n).dual.power m).zeroSection x.proj,
    (((hodgeBundle g n).dual.power m).continuous_zeroSection
      (isOrbifoldAtlas_curveAtlas (by omega)).apply_zero (curveChart (by omega))).comp
        (trivial g n w).continuous_proj⟩
  proj_residue x := by
    obtain ⟨C, v, rfl⟩ := x.exists_mk
    rfl
  residue_smul t x := by
    obtain ⟨C, v, rfl⟩ := x.exists_mk
    exact congrArg Total.mk (map_zero (((hodgeBundle g n).dual.power m).dilate C t)).symm
  branch x := B (trivialCoord x)
  card_branch x _ := hcard _
  continuousOn_powerSum l := ((hB l).comp trivialCoord.continuous).continuousOn
  branch_smul x _ t := by
    obtain ⟨C, v, rfl⟩ := x.exists_mk
    exact hsmul t v
  eq_zero_of_branch x _ h := by
    obtain ⟨C, v, rfl⟩ := x.exists_mk
    exact Total.mk_mem_range_zeroSection.2 (hzero v h)
  card_coord := by omega

/-- The chart at the **end of one cover** of degree `d`: the monic polynomials of degree `d` without
a term of degree `d - 1`. -/
def ofCover {d k : ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m) (hk : k * d = m)
    (hr : r = d - 1) : VertexChart g n m r :=
  have hd : 0 < d := Nat.pos_of_mul_pos_left (hk ▸ hm)
  have hk0 : 0 < k := Nat.pos_of_mul_pos_right (hk ▸ hm)
  ofBranch (w := fun j : Fin (d - 1) => k * (d - j)) hg hn (fun j => Nat.mul_pos hk0 (by omega))
    (fun a => criticalValues (centredPolynomial d a))
    (fun a => by rw [card_criticalValues, natDegree_centredPolynomial, hr])
    (continuous_powerSum_criticalValues hd natDegree_centredPolynomial monic_centredPolynomial
      fun j => by
        simp only [coeff_centredPolynomial]
        split_ifs <;> fun_prop)
    (fun t a => by
      have := criticalValues_centredPolynomial hd a (t ^ k)
      simpa only [← pow_mul, hk] using this)
    (fun a h => eq_zero_of_criticalValues hd (h.trans (by rw [hr])))
    ((Fintype.card_fin _).trans hr.symm)

/-- The weights of the functions `P z + Q w + c` on the curves `z w = b`: those of the coefficients
of `P`, of the coefficients of `Q`, of `b` and of `c`. -/
def nodeWeight (m p q k l : ℕ) : Fin (p - 1) ⊕ Fin (q - 1) ⊕ Unit ⊕ Unit → ℕ :=
  Sum.elim (fun j => k * (p - (j + 1))) (Sum.elim (fun j => l * (q - (j + 1)))
    (Sum.elim (fun _ => k + l) fun _ => m))

/-- The chart at a **node that joins two covers** of degrees `p` and `q`: the functions
`P z + Q w + c` on the curves `z w = b`, where `P` and `Q` are monic polynomials of these degrees
without constant terms. -/
def ofNode {p q k l : ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m) (hk : k * p = m) (hl : l * q = m)
    (hr : r = p + q) : VertexChart g n m r :=
  have hp : 0 < p := Nat.pos_of_mul_pos_left (hk ▸ hm)
  have hk0 : 0 < k := Nat.pos_of_mul_pos_right (hk ▸ hm)
  have hq : 0 < q := Nat.pos_of_mul_pos_left (hl ▸ hm)
  have hl0 : 0 < l := Nat.pos_of_mul_pos_right (hl ▸ hm)
  have hw : ∀ i, 0 < nodeWeight m p q k l i := by
    rintro (j | j | j | j)
    · exact Nat.mul_pos hk0 (by omega)
    · exact Nat.mul_pos hl0 (by omega)
    · exact Nat.add_pos_left hk0 l
    · exact hm
  ofBranch hg hn hw
    (fun y => nodeBranch (polarPolynomial p fun j => y (.inl j))
      (polarPolynomial q fun j => y (.inr (.inl j))) (y (.inr (.inr (.inl ()))))
      (y (.inr (.inr (.inr ())))))
    (fun y => by
      rw [card_nodeBranch (monic_polarPolynomial _) (by rwa [natDegree_polarPolynomial])
        (monic_polarPolynomial _) (by rwa [natDegree_polarPolynomial]), natDegree_polarPolynomial,
        natDegree_polarPolynomial, hr])
    (continuous_powerSum_nodeBranch hp hq (fun _ => monic_polarPolynomial _)
      (fun _ => monic_polarPolynomial _) (fun _ => natDegree_polarPolynomial _)
      (fun _ => natDegree_polarPolynomial _)
      (fun j => by
        simp only [coeff_polarPolynomial]
        split_ifs <;> fun_prop)
      (fun j => by
        simp only [coeff_polarPolynomial]
        split_ifs <;> fun_prop) (by fun_prop) (by fun_prop))
    (fun t y => by
      have hP := monic_polarPolynomial fun j : Fin (p - 1) => y (.inl j)
      have hP' := natDegree_polarPolynomial fun j : Fin (p - 1) => y (.inl j)
      have hQ := monic_polarPolynomial fun j : Fin (q - 1) => y (.inr (.inl j))
      have hQ' := natDegree_polarPolynomial fun j : Fin (q - 1) => y (.inr (.inl j))
      rcases eq_or_ne t 0 with rfl | ht
      · rw [Multiset.eq_replicate.2 (⟨rfl, fun x hx => ?_⟩ : _ ∧ ∀ x ∈ Multiset.map
          ((0 : ℂ) ^ m * ·) (nodeBranch _ _ _ _), x = 0), Multiset.card_map,
          card_nodeBranch hP (by rwa [hP']) hQ (by rwa [hQ']), hP', hQ']
        · have h0 : ∀ i, (0 : ℂ) ^ nodeWeight m p q k l i * y i = 0 := fun i => by
            rw [zero_pow (hw i).ne', zero_mul]
          simp only [h0]
          rw [← nodeBranch_X_pow hp hq]
          exact congrArg₂ (nodeBranch · · 0 0) polarPolynomial_zero polarPolynomial_zero
        · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hx
          rw [zero_pow hm.ne', zero_mul]
      · have h := nodeBranch_scaleRoots (b := y (.inr (.inr (.inl ()))))
          (c := y (.inr (.inr (.inr ())))) hP (by rwa [hP']) (by rwa [hQ']) (pow_ne_zero k ht)
          (pow_ne_zero l ht) (by rw [hP', hQ', ← pow_mul, ← pow_mul, hk, hl])
        simpa only [scaleRoots_polarPolynomial, hP', ← pow_mul, ← pow_add, hk, nodeWeight,
          Sum.elim_inl, Sum.elim_inr] using h)
    (fun y h => by
      have hP' := natDegree_polarPolynomial fun j : Fin (p - 1) => y (.inl j)
      have hQ' := natDegree_polarPolynomial fun j : Fin (q - 1) => y (.inr (.inl j))
      obtain ⟨h1, h2, h3, h4⟩ := eq_zero_of_nodeBranch (monic_polarPolynomial _) (by rwa [hP'])
        (eval_zero_polarPolynomial hp _) (monic_polarPolynomial _) (by rwa [hQ'])
        (eval_zero_polarPolynomial hq _) fun x hx => Multiset.eq_of_mem_replicate (h ▸ hx)
      rw [hP', ← polarPolynomial_zero] at h1
      rw [hQ', ← polarPolynomial_zero] at h2
      funext i
      obtain j | j | j | j := i
      exacts [congrFun (polarPolynomial_injective h1) j, congrFun (polarPolynomial_injective h2) j,
        h3, h4])
    (by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega)

/-- The product of the weights at the end of a cover. -/
theorem prod_weight_ofCover {d k : ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m) (hk : k * d = m)
    (hr : r = d - 1) :
    ∏ i, (ofCover hg hn hm hk hr).weight i = k ^ (d - 1) * d.factorial := by
  have hd : 1 ≤ d := Nat.pos_of_mul_pos_left (hk ▸ hm)
  calc ∏ j : Fin (d - 1), k * (d - j) = k ^ (d - 1) * d.descFactorial (d - 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Nat.descFactorial_eq_prod_range, Fin.prod_univ_eq_prod_range fun j => d - j]
    _ = _ := by
        rw [← Nat.factorial_mul_descFactorial (Nat.sub_le d 1), Nat.sub_sub_self hd,
          Nat.factorial_one, one_mul]

/-- The product of the weights at a node between two covers. -/
theorem prod_weight_ofNode {p q k l : ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m) (hk : k * p = m)
    (hl : l * q = m) (hr : r = p + q) :
    ∏ i, (ofNode hg hn hm hk hl hr).weight i =
      k ^ (p - 1) * (p - 1).factorial * (l ^ (q - 1) * (q - 1).factorial * ((k + l) * m)) := by
  have h : ∀ p k : ℕ, ∏ j : Fin (p - 1), k * (p - (j + 1)) = k ^ (p - 1) * (p - 1).factorial :=
    fun p k => by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range,
        ← Fin.prod_univ_eq_prod_range fun j => p - 1 - j]
      simp only [Nat.sub_sub, add_comm 1]
  calc ∏ i, nodeWeight m p q k l i = _ := by
        simp only [nodeWeight, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, h,
          Finset.univ_unique, Finset.prod_singleton]

end VertexChart

end GromovWitten
