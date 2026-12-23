/-
The values of symmetric functions in finitely many variables.
-/
import Canon.SymmetricFunction.Ring

/-!
# The projections of the ring of symmetric functions

## Main results

* `FurtherTheory.SymmetricLimit.eq_zero_of_proj_eq_zero`: a symmetric function of degree at most
  `d` is determined by its value in `d` variables.
* `FurtherTheory.SymmetricLimit.exists_proj_eq`: every compatible family of symmetric polynomials of
  bounded degree is the family of values of a symmetric function.
-/

noncomputable section

namespace FurtherTheory.SymmetricLimit

open MvPolynomial SymmetricFunctionRing

variable {R : Type*} [CommRing R]

/-- A symmetric polynomial in `N + 1` variables of degree at most `N` is zero if it is zero once the
last variable is. -/
theorem eq_zero_of_killCompl_eq_zero {N : ℕ} {f : MvPolynomial (Fin (N + 1)) R}
    (hf : f.IsSymmetric) (hd : f.totalDegree ≤ N)
    (h : killCompl (Fin.castSucc_injective N) f = 0) : f = 0 := by
  ext m
  rw [coeff_zero]
  rcases lt_or_ge N m.degree with hm | hm
  · exact coeff_eq_zero_of_totalDegree_lt (hd.trans_lt hm)
  obtain ⟨i, hi⟩ : ∃ i, m i = 0 := by
    by_contra! hne
    have : (Finset.univ : Finset (Fin (N + 1))) ⊆ m.support := fun i _ =>
      Finsupp.mem_support_iff.2 (hne i)
    have h1 := Finset.card_le_card this
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : m.support.card ≤ m.degree := by
      rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun a ha => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 ha)
    omega
  have hrange : ((m.mapDomain (Equiv.swap i (Fin.last N))).support : Set (Fin (N + 1))) ⊆
      Set.range Fin.castSucc := fun a ha => by
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at ha
    refine Fin.exists_castSucc_eq.2 fun e => ha ?_
    have := Finsupp.mapDomain_apply (Equiv.swap i (Fin.last N)).injective m i
    rw [e]
    rwa [Equiv.swap_apply_left, hi] at this
  rw [← coeff_rename_mapDomain (Equiv.swap i (Fin.last N)) (Equiv.injective _) f m, hf,
    ← Finsupp.mapDomain_comapDomain Fin.castSucc (Fin.castSucc_injective N) _ hrange,
    ← coeff_killCompl (Fin.castSucc_injective N), h, coeff_zero]

variable (R) in
/-- The value of the complete function in `N` variables. -/
theorem proj_complete (N k : ℕ) : proj N (complete R k) = hsymm (Fin N) R k :=
  rfl

/-- Every statement on symmetric functions that holds for those of one degree and for sums holds for
all. -/
theorem induction_degree {motive : SymmetricFunctionRing R → Prop} (f : SymmetricFunctionRing R)
    (of : ∀ (k : ℕ) (x : ∀ N : ℕ, MvPolynomial (Fin N) R) (hx : x ∈ degreePart R k),
      motive ⟨x, mem_of_mem_degreePart hx⟩)
    (add : ∀ f g, motive f → motive g → motive (f + g)) : motive f := by
  obtain ⟨_, x, rfl⟩ := f
  induction x using DirectSum.induction_on with
  | zero =>
    convert of 0 0 (zero_mem _)
    exact Subtype.ext (map_zero (DirectSum.coeAlgHom (degreePart R)))
  | of k x =>
    convert of k x x.2
    exact Subtype.ext (DirectSum.coeAlgHom_of (degreePart R) k x)
  | add x y hx hy =>
    convert add _ _ hx hy
    exact Subtype.ext (map_add (DirectSum.coeAlgHom (degreePart R)) x y)

/-- The values of a symmetric function are symmetric. -/
theorem isSymmetric_proj (N : ℕ) (f : SymmetricFunctionRing R) : (proj N f).IsSymmetric := by
  induction f using induction_degree with
  | of k x hx => exact (hx N).1
  | add f g hf hg => rw [map_add]; exact hf.add hg

/-- Setting the last variable to zero gives the value in one variable less. -/
theorem killCompl_proj (N : ℕ) (f : SymmetricFunctionRing R) :
    killCompl (Fin.castSucc_injective N) (proj (N + 1) f) = proj N f := by
  induction f using induction_degree with
  | of k x hx => exact (hx N).2.2
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]

/-- The degrees of the values of a symmetric function are bounded. -/
theorem exists_totalDegree_proj_le (f : SymmetricFunctionRing R) :
    ∃ d, ∀ N, (proj N f).totalDegree ≤ d := by
  induction f using induction_degree with
  | of k x hx => exact ⟨k, fun N => (hx N).2.1.totalDegree_le⟩
  | add f g hf hg =>
    obtain ⟨d, hd⟩ := hf
    obtain ⟨e, he⟩ := hg
    exact ⟨max d e, fun N => by
      rw [map_add]
      exact (totalDegree_add _ _).trans (max_le_max (hd N) (he N))⟩

/-- The parts of degree `k` of a compatible family of symmetric polynomials form a symmetric
function of degree `k`. -/
theorem homogeneousComponent_mem_degreePart {g : ∀ N : ℕ, MvPolynomial (Fin N) R}
    (hs : ∀ N, (g N).IsSymmetric)
    (hc : ∀ N, killCompl (Fin.castSucc_injective N) (g (N + 1)) = g N) (k : ℕ) :
    (fun N => homogeneousComponent k (g N)) ∈ degreePart R k := fun N => by
  refine ⟨fun e => ?_, homogeneousComponent_isHomogeneous k _, ?_⟩
  · simp only [rename_homogeneousComponent, hs N e]
  · ext m
    simp only [← hc N, coeff_killCompl, coeff_homogeneousComponent, Finsupp.degree_mapDomain]

/-- Every compatible family of symmetric polynomials of bounded degree is the family of values of a
symmetric function. -/
theorem exists_proj_eq {g : ∀ N : ℕ, MvPolynomial (Fin N) R} (hs : ∀ N, (g N).IsSymmetric)
    (hc : ∀ N, killCompl (Fin.castSucc_injective N) (g (N + 1)) = g N) {d : ℕ}
    (hd : ∀ N, (g N).totalDegree ≤ d) : ∃ f : SymmetricFunctionRing R, ∀ N, proj N f = g N := by
  have hg : g = ∑ k ∈ Finset.range (d + 1), fun N => homogeneousComponent k (g N) := by
    funext N
    rw [Finset.sum_apply]
    conv_lhs => rw [← sum_homogeneousComponent (g N)]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hd N))) fun k _ hk => ?_
    exact homogeneousComponent_eq_zero k _ (Nat.lt_of_succ_le (not_lt.1 (mt Finset.mem_range.2 hk)))
  exact ⟨⟨g, hg ▸ sum_mem fun k _ => mem_of_mem_degreePart
    (homogeneousComponent_mem_degreePart hs hc k)⟩, fun N => rfl⟩

/-- A symmetric function is determined by its values. -/
theorem ext_proj {f g : SymmetricFunctionRing R} (h : ∀ N, proj N f = proj N g) : f = g :=
  Subtype.ext (funext h)

/-- A symmetric function of degree at most `d` is determined by its value in `d` variables. -/
theorem eq_zero_of_proj_eq_zero {d : ℕ} {f : SymmetricFunctionRing R}
    (hd : ∀ N, (proj N f).totalDegree ≤ d) (h : proj d f = 0) : f = 0 := by
  have hup : ∀ N, proj (d + N) f = 0 := fun N => by
    induction N with
    | zero => exact h
    | succ N ih =>
      exact eq_zero_of_killCompl_eq_zero (isSymmetric_proj _ f)
        ((hd _).trans (Nat.le_add_right d N)) ((killCompl_proj _ f).trans ih)
  have hdown : ∀ N k, proj (N + k) f = 0 → proj N f = 0 := fun N k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun hk => ih ((killCompl_proj _ f).symm.trans ((congrArg _ hk).trans (map_zero _)))
  exact ext_proj fun N => (hdown N d (by rw [add_comm]; exact hup N)).trans (map_zero _).symm

end FurtherTheory.SymmetricLimit
