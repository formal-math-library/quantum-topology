/-
The τ-invariant of a grid diagram through the complex `Ĉ(G)`, with the signs of a sign
assignment, does not depend on the column, for a knot.
-/
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.Juxt
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.SignedHatTau

/-!
# The grid `τ`-invariant through `Ĉ(G)`, with signs: the choice of the column

Let `G` be a grid diagram, `k` a commutative ring and `S` a sign assignment, with signed count of
empty rectangles `∂` on the grid complex `C⁻(G)` over `k[U_1, …, U_n]`.  The operator counting,
with their signs, the empty rectangles that contain the `X` of a column is a homotopy between the
variable of the `O` in the row of that `X` and the variable of the `O` in its column; it lowers
the level of the Alexander filtration by one.  Following the knot from a column `j` to a column
`i`, these homotopies add up to a homotopy `H` with `∂H + H∂ = U_j - U_i`.  So, for a diagram of
a knot, a chain `c` of the level `m` with `∂c = U_i f` that is not a boundary modulo `U_i` gives
the chain `c + H f` of the same level, whose differential is `U_j f` and which is not a boundary
modulo `U_j`.

This is the signed companion of `Canon/Lemmas/Grid/HatTauColumn.lean`.

* `Grid.Diagram.differential_comp_signedMarkedDifferential_add`: the homotopy of one `X`;
* `Grid.Diagram.differential_comp_sum_signedMarkedDifferential_add`: the homotopy along the link;
* `Grid.Diagram.hasSignedHatCycle_iff_of_forall_comp_eq`: for a diagram of a knot and a sign
  assignment, the levels with a chain that is a cycle and not a boundary modulo `U_i` do not
  depend on the column `i`.
-/

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]

/-- The operator on the grid complex counting, with the signs `S`, the empty rectangles that
contain the `X` of the column `c`: the linear map over the polynomial ring sending a grid state
`x` to the sum, over the empty rectangles `r` starting at `x` that contain this `X`, of
`S(r) · U_1^{O_1(r)} ⋯ U_n^{O_n(r)} · y`, where `y` is the state at which `r` ends. -/
noncomputable def signedMarkedDifferential (S : EmptyRectB n → ℤˣ) (c : Fin n) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  Finsupp.linearCombination (MvPolynomial (Fin n) k) fun x =>
    ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
      (((S r : ℤˣ) : ℤ) * r.rect.chain (c, G.X c)) •
        (Finsupp.single r.tgt (G.chainMonomial k r.rect.chain) :
          Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k)

/-- `Grid.Diagram.signedMarkedDifferential` on a multiple `p · x` of a grid state. -/
theorem signedMarkedDifferential_single (S : EmptyRectB n → ℤˣ) (c : Fin n)
    (x : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) k) :
    G.signedMarkedDifferential k S c (Finsupp.single x p) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        (((S r : ℤˣ) : ℤ) * r.rect.chain (c, G.X c)) •
          (Finsupp.single r.tgt (p * G.chainMonomial k r.rect.chain) :
            Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) := by
  unfold signedMarkedDifferential
  rw [Finsupp.linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul]

/-- **The homotopy between two variables on the grid complex, with signs.**  For a sign
assignment, the operator counting with their signs the empty rectangles that contain the `X` of
the column `c` is a homotopy, for the signed count of all empty rectangles, between
multiplication by the variable of the `O` in the row of that `X` and multiplication by the
variable of the `O` in its column. -/
theorem differential_comp_signedMarkedDifferential_add (S : SignAssignment n) (c : Fin n) :
    G.differential k S.sign ∘ₗ G.signedMarkedDifferential k S.sign c +
        G.signedMarkedDifferential k S.sign c ∘ₗ G.differential k S.sign =
      ((MvPolynomial.X (G.O.symm (G.X c)) : MvPolynomial (Fin n) k) - MvPolynomial.X c) •
        LinearMap.id := by
  have hz : ∀ (z : ℤ) (a : Equiv.Perm (Fin n)) (b : MvPolynomial (Fin n) k),
      z • (Finsupp.single a b : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) =
        Finsupp.single a ((z : MvPolynomial (Fin n) k) * b) := by
    intro z a b
    rw [Finsupp.smul_single, zsmul_eq_mul]
  have hn := G.two_le_of_column c
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply]
  rw [signedMarkedDifferential_single, map_sum, differential_single, map_sum,
    ← Finset.sum_add_distrib]
  have key := S.sum_juxt
    (fun ch z => ch (c, G.X c) •
      (Finsupp.single z (G.chainMonomial k ch) :
        Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k)) x
  refine Eq.trans (Finset.sum_congr rfl fun r₁ _ => ?_) (key.trans ?_)
  · rw [map_zsmul, differential_single, signedMarkedDifferential_single, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [hz, hz, hz, hz, ← Finsupp.single_add, chainMonomial_juxt, juxt, Pi.add_apply]
    congr 1
    push_cast
    ring
  · simp only [hAnnulus_finRotate_apply hn, vAnnulus_finRotate_apply hn,
      G.chainMonomial_hAnnulus k hn, G.chainMonomial_vAnnulus k hn, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single (G.X c), Finset.sum_eq_single c]
    · rw [if_pos rfl, if_pos rfl, one_smul, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_sub]
    · intro i _ hi
      rw [if_neg (Ne.symm hi), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      rw [if_neg (Ne.symm hi), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The homotopies along a stretch of a component add up, with signs: on the grid complex of a
sign assignment, the variable of a column is homotopic to the variable of every column reached
from it by following the link. -/
theorem differential_comp_sum_signedMarkedDifferential_add (S : SignAssignment n) (j : Fin n)
    (t : ℕ) :
    G.differential k S.sign ∘ₗ
          (∑ s ∈ Finset.range t, G.signedMarkedDifferential k S.sign ((G.next ^ (s + 1)) j)) +
        (∑ s ∈ Finset.range t, G.signedMarkedDifferential k S.sign ((G.next ^ (s + 1)) j)) ∘ₗ
          G.differential k S.sign =
      ((MvPolynomial.X j : MvPolynomial (Fin n) k) - MvPolynomial.X ((G.next ^ t) j)) •
        LinearMap.id := by
  induction t with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, LinearMap.comp_zero, LinearMap.zero_comp, add_zero,
      pow_zero, Equiv.Perm.one_apply, sub_self, zero_smul]
  | succ t ih =>
    have hnext : G.O.symm (G.X ((G.next ^ (t + 1)) j)) = (G.next ^ t) j := by
      rw [pow_succ', Equiv.Perm.mul_apply, G.next_apply, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply]
    rw [Finset.sum_range_succ, LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm, ih,
      differential_comp_signedMarkedDifferential_add G k S, hnext, ← add_smul]
    congr 1
    ring

/-- The operator counting with signs the empty rectangles that contain the `X` of the column `c`
lowers the level of the Alexander filtration by one, in the direction of the component of that
column. -/
theorem signedMarkedDifferential_mem_alexanderFiltration (S : EmptyRectB n → ℤˣ) (c : Fin n)
    {s : G.Component → ℚ} {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k}
    (hz : z ∈ G.alexanderFiltration k s) :
    G.signedMarkedDifferential k S c z ∈ G.alexanderFiltration k (s - Pi.single (G.comp c) 1) := by
  unfold alexanderFiltration at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, m, hm, rfl⟩ := hz
    rw [signedMarkedDifferential_single]
    refine Submodule.sum_mem _ fun r hr => ?_
    have hx : r.src = x := (Finset.mem_filter.1 hr).2
    by_cases hi : r.rect.chain (c, G.X c) = 0
    · rw [hi, mul_zero, zero_smul]
      exact zero_mem _
    · rw [chainMonomial_chain, MvPolynomial.monomial_mul, mul_one]
      exact zsmul_mem (G.single_tgt_mem_alexanderFiltration_sub k r m
        (fun comp => by rw [hx]; exact hm comp) c hi) _
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz

variable {G k}

/-- For a grid diagram of a knot and a sign assignment, a level of the Alexander filtration with
a chain that is a cycle and not a boundary modulo the variable of one column has such a chain
for the variable of every other column: the homotopy between the two variables carries the one
chain to the other. -/
theorem HasSignedHatCycle.of_forall_comp_eq (hG : ∀ j j', G.comp j = G.comp j')
    (S : SignAssignment n) {i : Fin n} (j : Fin n) {m : ℤ}
    (h : G.HasSignedHatCycle k S.sign i m) : G.HasSignedHatCycle k S.sign j m := by
  obtain ⟨c, hc, ⟨f, hf⟩, hce⟩ := h
  have hdd : ∀ z, G.differential k S.sign (G.differential k S.sign z) = 0 :=
    fun z => LinearMap.congr_fun (G.differential_comp_differential k S) z
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 (hG j i)).exists_nat_pow_eq
  have hHd : ∀ z, G.differential k S.sign
        ((∑ s ∈ Finset.range t, G.signedMarkedDifferential k S.sign ((G.next ^ (s + 1)) j)) z) +
      (∑ s ∈ Finset.range t, G.signedMarkedDifferential k S.sign ((G.next ^ (s + 1)) j))
        (G.differential k S.sign z) =
      ((MvPolynomial.X j : MvPolynomial (Fin n) k) - MvPolynomial.X i) • z := by
    intro z
    have h3 := LinearMap.congr_fun (G.differential_comp_sum_signedMarkedDifferential_add k S j t) z
    rw [ht] at h3
    exact h3
  have hHF : ∀ (q : ℚ) (z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      z ∈ G.alexanderFiltration k (fun _ => q + 1) →
      (∑ s ∈ Finset.range t, G.signedMarkedDifferential k S.sign ((G.next ^ (s + 1)) j)) z ∈
        G.alexanderFiltration k (fun _ => q) := by
    intro q z hz
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    refine G.alexanderFiltration_mono k (fun comp => ?_)
      (G.signedMarkedDifferential_mem_alexanderFiltration k S.sign _ hz)
    obtain ⟨l, rfl⟩ := G.comp_surjective comp
    rw [Pi.sub_apply, hG l ((G.next ^ (s + 1)) j), Pi.single_eq_same]
    linarith
  generalize (∑ s ∈ Finset.range t,
    G.signedMarkedDifferential k S.sign ((G.next ^ (s + 1)) j)) = H at hHd hHF
  have hfF : f ∈ G.alexanderFiltration k (fun _ => (m : ℚ) + 1) := by
    have h1 : (MvPolynomial.X i : MvPolynomial (Fin n) k) • f ∈
        G.alexanderFiltration k (fun _ => (m : ℚ)) := by
      rw [← hf]
      exact G.differential_mem_alexanderFiltration k _ hc
    refine G.alexanderFiltration_mono k (fun comp => ?_)
      (G.mem_alexanderFiltration_of_X_smul_mem k i h1)
    have h3 : (Pi.single (G.comp i) (1 : ℚ) : G.Component → ℚ) comp ≤ 1 := by
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    rw [Pi.add_apply]
    linarith
  have hdf : G.differential k S.sign f = 0 := by
    apply eq_zero_of_X_smul_eq_zero k i
    rw [← map_smul, ← hf, hdd]
  have hdH : G.differential k S.sign (H f) =
      ((MvPolynomial.X j : MvPolynomial (Fin n) k) - MvPolynomial.X i) • f := by
    have h3 := hHd f
    rwa [hdf, map_zero, add_zero] at h3
  have hdc' : G.differential k S.sign (c + H f) =
      (MvPolynomial.X j : MvPolynomial (Fin n) k) • f := by
    rw [map_add, hf, hdH, sub_smul]
    abel
  refine ⟨c + H f, add_mem hc (hHF m f hfF), ⟨f, hdc'⟩, fun e g heg => ?_⟩
  have h4 : (MvPolynomial.X j : MvPolynomial (Fin n) k) •
      (f - G.differential k S.sign g) = 0 := by
    have h5 := congrArg (G.differential k S.sign) heg
    rw [map_sub, hdc', hdd, sub_zero, map_smul] at h5
    rw [smul_sub, h5, sub_self]
  have hfg : f = G.differential k S.sign g :=
    sub_eq_zero.1 (eq_zero_of_X_smul_eq_zero k j h4)
  have h6 := hHd g
  rw [← hfg] at h6
  refine hce (e + H g) g ?_
  have h7 : H f = ((MvPolynomial.X j : MvPolynomial (Fin n) k) - MvPolynomial.X i) • g -
      G.differential k S.sign (H g) := eq_sub_of_add_eq' h6
  have h8 : c = (MvPolynomial.X j : MvPolynomial (Fin n) k) • g - H f +
      G.differential k S.sign e := by
    rw [← heg]
    abel
  rw [map_add, h8, h7, sub_smul]
  abel

/-- **The choice of the column, for a knot, with signs.**  For a grid diagram of a knot and a
sign assignment, over any commutative ring of coefficients, the levels of the Alexander
filtration with a chain that is a cycle and not a boundary modulo the variable `U_i` are the
same for every column `i`. -/
theorem hasSignedHatCycle_iff_of_forall_comp_eq (hG : ∀ j j', G.comp j = G.comp j')
    (S : SignAssignment n) (i j : Fin n) (m : ℤ) :
    G.HasSignedHatCycle k S.sign i m ↔ G.HasSignedHatCycle k S.sign j m :=
  ⟨fun h => h.of_forall_comp_eq hG S j, fun h => h.of_forall_comp_eq hG S i⟩

end Diagram

end Grid
