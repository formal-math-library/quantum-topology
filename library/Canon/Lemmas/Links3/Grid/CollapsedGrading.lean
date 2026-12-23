/-
The bigrading of the collapsed grid homology.
-/
import Canon.Lemmas.GradedModule.Internal
import Canon.Lemmas.Grid.HopfFour
import Canon.Lemmas.Grid.TotalAlexander
import Canon.Lemmas.LinearAlgebra.BasisFiber
import Canon.Lemmas.Links3.Algebra.QuotientGrading
import Canon.Lemmas.Links3.Grid.CollapsedHomology
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The bigrading of the collapsed grid homology

The unblocked grid complex is the direct sum of its pieces of each Maslov grading and total
Alexander grading.  The relations of the collapsed complex are homogeneous, so the collapsed complex
and its homology are direct sums of their pieces as well.

## Main results

* `Published3.Grid.collapsedHomologyPiece_isInternal`: the direct sum decomposition.
* `Published3.Grid.X_smul_mem_collapsedHomologyPiece`: the variable `U` has bidegree `(-2, -1)`.
-/

namespace Published3

namespace Grid

open MvPolynomial

variable {n l : ℕ} (G : Grid.Diagram n)

/-- The combinations of the generators `V^m x` of the unblocked grid complex of Maslov grading
`M(x) - 2 ∑ m_i = d` and of total Alexander grading `∑ A_c(x) - ∑ m_i = s`. -/
noncomputable def chainPiece (d s : ℤ) :
    Submodule (ZMod 2) (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :=
  Submodule.span (ZMod 2) {c | ∃ (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ),
    G.maslov x - 2 * ∑ i, (m i : ℤ) = d ∧ ∑ k, G.alexander x k - ∑ i, (m i : ℚ) = s ∧
      c = Finsupp.single x (MvPolynomial.monomial m 1)}

/-- The pieces of all multi-gradings of one sum form the piece of this total grading. -/
theorem iSup_bigradedPiece (d s : ℤ) :
    ⨆ t : {t : G.Component → ℚ // ∑ c, t c = s}, G.bigradedPiece (ZMod 2) d t =
      chainPiece G d s := by
  refine (Submodule.span_iUnion _).symm.trans (congrArg _ ?_)
  ext c
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨t, ht, x, m, h, rfl⟩
    refine ⟨x, m, congrArg Prod.fst h, ?_, rfl⟩
    rw [← ht, ← G.sum_generatorDegree_snd (x, fun i => m i), h]
  · rintro ⟨x, m, hd, hs, rfl⟩
    exact ⟨(G.generatorDegree (x, fun i => m i)).2,
      (G.sum_generatorDegree_snd (x, fun i => m i)).trans hs, x, m, Prod.ext hd rfl, rfl⟩

/-- The summands of the collapsed grid homology come from the pieces of the grid complex. -/
theorem collapsedHomologyPiece_eq (marked : Fin (l + 1) → Fin n) (d s : ℤ) :
    collapsedHomologyPiece G marked d s = Grid.endHomologyClasses (collapsedDifferential G marked)
      ((chainPiece G d s).toAddSubgroup.map (collapseRelations marked).mkQ.toAddMonoidHom) := by
  rw [← iSup_bigradedPiece]
  rfl

/-- The unblocked grid complex is the direct sum of its pieces. -/
theorem chainPiece_isInternal :
    DirectSum.IsInternal fun p : ℤ × ℤ => (chainPiece G p.1 p.2).toAddSubgroup := by
  have h := (Finsupp.basis fun _ : Equiv.Perm (Fin n) =>
    MvPolynomial.basisMonomials (Fin n) (ZMod 2)).isInternal_span_image_fiber
      (fun p => ((G.maslov p.1 - 2 * ∑ i, (p.2 i : ℤ), G.totalAlexander p.1 - ∑ i, (p.2 i : ℤ)) :
        ℤ × ℤ))
  refine GradedModule.isInternal_of_coe_eq (fun p => ?_) h
  have hs : ∀ (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ),
      ∑ k, G.alexander x k - ∑ i, (m i : ℚ) = (p.2 : ℚ) ↔
        G.totalAlexander x - ∑ i, (m i : ℤ) = p.2 := fun x m => by
    rw [← G.totalAlexander_cast]
    exact_mod_cast Iff.rfl
  have h2 : ((Finsupp.basis fun _ : Equiv.Perm (Fin n) =>
      MvPolynomial.basisMonomials (Fin n) (ZMod 2)) ''
        ((fun q : (_ : Equiv.Perm (Fin n)) × (Fin n →₀ ℕ) =>
          ((G.maslov q.1 - 2 * ∑ i, (q.2 i : ℤ), G.totalAlexander q.1 - ∑ i, (q.2 i : ℤ)) :
            ℤ × ℤ)) ⁻¹' {p})) =
      {c | ∃ (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ),
        G.maslov x - 2 * ∑ i, (m i : ℤ) = p.1 ∧
          ∑ k, G.alexander x k - ∑ i, (m i : ℚ) = (p.2 : ℚ) ∧
            c = Finsupp.single x (MvPolynomial.monomial m 1)} := by
    ext c
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Finsupp.coe_basis,
      MvPolynomial.coe_basisMonomials, Sigma.exists, Set.mem_ofPred_eq, hs, Prod.ext_iff]
    exact ⟨fun ⟨x, m, h1, h2⟩ => ⟨x, m, h1.1, h1.2, h2.symm⟩,
      fun ⟨x, m, h1, h2, h3⟩ => ⟨x, m, ⟨h1, h2⟩, h3.symm⟩⟩
  rw [h2]
  rfl

/-- The homogeneous part of degree `k` of the coefficient of a grid state in a chain of one
bidegree. -/
theorem homogeneousComponent_of_mem_chainPiece {d s : ℤ}
    {w : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} (hw : w ∈ chainPiece G d s)
    (y : Equiv.Perm (Fin n)) (k : ℕ) :
    homogeneousComponent k (w y) =
      if G.maslov y - 2 * k = d ∧ G.totalAlexander y - k = s then w y else 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, m, hd, hs, rfl⟩ := hw
    rw [← G.totalAlexander_cast] at hs
    have hs' : G.totalAlexander x - ∑ i, (m i : ℤ) = s := by exact_mod_cast hs
    rcases eq_or_ne x y with rfl | hxy
    · rw [Finsupp.single_eq_same, homogeneousComponent_of_mem
        (isHomogeneous_monomial (n := ∑ i, m i) 1 (by rw [Finsupp.degree_eq_sum]))]
      refine if_congr ?_ rfl rfl
      push_cast [← Nat.cast_inj (R := ℤ)]
      constructor
      · rintro h
        rw [h]
        exact ⟨hd, hs'⟩
      · rintro ⟨-, h2⟩
        linarith
    · rw [Finsupp.single_eq_of_ne (Ne.symm hxy), map_zero, ite_self]
  | zero => simp
  | add a b _ _ ha hb =>
    rw [Finsupp.add_apply, map_add, ha, hb]
    split_ifs <;> simp
  | smul a c _ hc =>
    rw [Finsupp.smul_apply, map_smul, hc]
    split_ifs <;> simp

/-- The homogeneous part of degree `k` of the coefficient of `y` in a sum of homogeneous chains
comes from one of them. -/
theorem homogeneousComponent_coeAddMonoidHom
    (x : DirectSum (ℤ × ℤ) fun p => (chainPiece G p.1 p.2).toAddSubgroup) (y : Equiv.Perm (Fin n))
    (k : ℕ) :
    homogeneousComponent k (DirectSum.coeAddMonoidHom
        (fun p : ℤ × ℤ => (chainPiece G p.1 p.2).toAddSubgroup) x y) =
      (x (G.maslov y - 2 * k, G.totalAlexander y - k)).1 y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of g w =>
    rw [DirectSum.coeAddMonoidHom_of, homogeneousComponent_of_mem_chainPiece G w.2]
    by_cases h : (G.maslov y - 2 * (k : ℤ), G.totalAlexander y - (k : ℤ)) = g
    · subst h
      rw [DirectSum.of_eq_same, if_pos ⟨rfl, rfl⟩]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, if_neg fun h' => h (Prod.ext h'.1 h'.2)]
      rfl
  | add x x' hx hx' =>
    rw [map_add, Finsupp.add_apply, map_add, hx, hx', DirectSum.add_apply]
    rfl

/-- The relations of the collapsed grid complex are homogeneous. -/
theorem mkQ_apply_eq_zero_of_coeAddMonoidHom (marked : Fin (l + 1) → Fin n)
    (x : DirectSum (ℤ × ℤ) fun p => (chainPiece G p.1 p.2).toAddSubgroup)
    (hx : (collapseRelations marked).mkQ (DirectSum.coeAddMonoidHom
        (fun p : ℤ × ℤ => (chainPiece G p.1 p.2).toAddSubgroup) x) = 0) (g : ℤ × ℤ) :
    (collapseRelations marked).mkQ (x g).1 = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_collapseRelations_iff] at hx ⊢
  intro y
  rw [← sum_homogeneousComponent ((x g).1 y), map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [homogeneousComponent_of_mem_chainPiece G (x g).2]
  split_ifs with h
  · obtain rfl : (G.maslov y - 2 * (k : ℤ), G.totalAlexander y - (k : ℤ)) = g := Prod.ext h.1 h.2
    rw [← homogeneousComponent_coeAddMonoidHom, rename_homogeneousComponent, hx, map_zero]
  · exact map_zero _

/-- The differential of the unblocked grid complex lowers the Maslov grading by one and keeps the
Alexander grading. -/
theorem minusDifferential_mem_chainPiece {d s : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} (hc : c ∈ chainPiece G d s) :
    G.minusDifferential (ZMod 2) (fun _ => 1) c ∈ chainPiece G (d - 1) s := by
  rw [G.minusDifferential_eq (ZMod 2) _ (Grid.isSignFunction_of_two_eq_zero (by decide) _)]
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hd, hs, rfl⟩ := hc
    have h1 : Finsupp.single x (monomial m (1 : ZMod 2)) ∈ G.bigradedPiece (ZMod 2) (d - 1 + 1)
        (G.generatorDegree (x, fun i => m i)).2 :=
      Submodule.subset_span ⟨x, m, Prod.ext (by rw [sub_add_cancel]; exact hd) rfl, rfl⟩
    refine Submodule.span_mono ?_ (G.gradedDifferential_mem_bigradedPiece (ZMod 2) (fun _ => 1) h1)
    rintro _ ⟨y, m', hy, rfl⟩
    refine ⟨y, m', congrArg Prod.fst hy, ?_, rfl⟩
    have h2 := G.sum_generatorDegree_snd (y, fun i => m' i)
    rw [← h2, hy, ← hs]
    exact G.sum_generatorDegree_snd (x, fun i => m i)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a c _ hc =>
    rw [← algebraMap_smul (MvPolynomial (Fin n) (ZMod 2)) a c, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ hc

/-- **The collapsed grid homology is the direct sum of its summands** of each Maslov grading and
Alexander grading. -/
theorem collapsedHomologyPiece_isInternal (marked : Fin (l + 1) → Fin n) :
    DirectSum.IsInternal fun p : ℤ × ℤ => collapsedHomologyPiece G marked p.1 p.2 := by
  simp only [collapsedHomologyPiece_eq]
  refine Grid.isInternal_endHomologyClasses (collapsedDifferential G marked)
    (fun p : ℤ × ℤ => (chainPiece G p.1 p.2).toAddSubgroup.map
      (collapseRelations marked).mkQ.toAddMonoidHom) (fun p => (p.1 - 1, p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 : a - 1 = a' - 1 := congrArg Prod.fst h
    have h2 : b = b' := congrArg Prod.snd h
    exact Prod.ext (sub_left_injective h1) h2
  · exact isInternal_map_of_surjective (chainPiece_isInternal G)
      (collapseRelations marked).mkQ.toAddMonoidHom (Submodule.mkQ_surjective _)
      (mkQ_apply_eq_zero_of_coeAddMonoidHom G marked)
  · rintro p _ ⟨c, hc, rfl⟩
    exact ⟨_, minusDifferential_mem_chainPiece G hc, rfl⟩

/-- A variable lowers the Maslov grading of a chain by two and its Alexander grading by one. -/
theorem X_smul_mem_chainPiece (j : Fin n) {d s : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} (hc : c ∈ chainPiece G d s) :
    (X j : MvPolynomial (Fin n) (ZMod 2)) • c ∈ chainPiece G (d - 2) (s - 1) := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hd, hs, rfl⟩ := hc
    refine Submodule.subset_span ⟨x, Finsupp.single j 1 + m, ?_, ?_, ?_⟩
    · simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, Finsupp.single_apply]
      rw [← hd]
      simp
      ring
    · simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, Finsupp.single_apply]
      push_cast
      rw [← hs]
      simp
      ring
    · rw [Finsupp.smul_single, smul_eq_mul, X, monomial_mul, one_mul]
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul a c _ hc => rw [smul_comm]; exact Submodule.smul_mem _ _ hc

/-- **The variable `U` has bidegree `(-2, -1)`** on the collapsed grid homology. -/
theorem X_smul_mem_collapsedHomologyPiece (marked : Fin (l + 1) → Fin n) {d s : ℤ}
    {ξ : collapsedHomology G marked} (hξ : ξ ∈ collapsedHomologyPiece G marked d s) :
    (Polynomial.X : Polynomial (ZMod 2)) • ξ ∈ collapsedHomologyPiece G marked (d - 2) (s - 1) := by
  rw [collapsedHomologyPiece_eq] at hξ ⊢
  obtain ⟨z, ⟨c, hc, hz⟩, rfl⟩ := hξ
  have h1 : collapsedDifferential G marked
      ((X (marked 0) : MvPolynomial (Fin n) (ZMod 2)) • z.1) = 0 := by
    rw [map_smul, LinearMap.mem_ker.1 z.2, smul_zero]
  refine ⟨⟨_, h1⟩, ⟨_, X_smul_mem_chainPiece G (marked 0) hc, ?_⟩, ?_⟩
  · change (collapseRelations marked).mkQ ((X (marked 0) : MvPolynomial (Fin n) (ZMod 2)) • c) =
      (X (marked 0) : MvPolynomial (Fin n) (ZMod 2)) • z.1
    rw [map_smul]
    exact congrArg ((X (marked 0) : MvPolynomial (Fin n) (ZMod 2)) • ·) hz
  · refine Eq.trans ?_ (collapsedHomology_smul G marked Polynomial.X _).symm
    rw [Polynomial.aeval_X]
    rfl

end Grid

end Published3
