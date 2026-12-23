/-
Existence of a non-torsion class in the minus grid homology of a knot.
-/
import Canon.Lemmas.Grid.AlexanderCount
import Canon.Lemmas.Grid.HomogeneousCycles
import Canon.Lemmas.Grid.NonTorsion
import Canon.Lemmas.Grid.VariableHomotopy
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# The minus grid homology of a knot has a non-torsion class

Let `G` be a grid diagram of a knot.  The minus grid homology of `G` over the field with two
elements has a bihomogeneous class that is killed by no power of any variable
(`Grid.Diagram.exists_nonTorsion`), and so the Alexander gradings of such classes, which are
bounded above, have a greatest element (`Grid.Diagram.isGreatest_sSup_nonTorsion`): the maximum
in the definition of the `τ`-invariant of a grid diagram of a knot exists.

The proof has three parts.

* For every integer `a` below some bound the generators `U^m x` of Alexander grading `a` are odd
  in number (`Grid.Diagram.exists_forall_odd_card_generatorDegree`), so the homology has a
  non-zero summand of some bidegree `(d, a)`
  (`Grid.Diagram.exists_gradedHomologyPiece_ne_bot_of_odd`).
* Summands of different bidegrees meet only in zero, the homology being the direct sum of its
  summands (`Grid.Diagram.minusHomologyPiece_isInternal`), so the homology is infinite.
* The homology is a finitely generated module over the polynomial ring, which is Noetherian, and
  all the variables act on it in the same way.  If every bihomogeneous class were killed by a
  power of a variable, one power `U ^ M` would kill the whole homology, which would then be
  generated, as a group, by the finitely many products of a generator with a monomial of degree
  less than `M` in each variable; being a group in which `2 = 0`, it would be finite
  (`Grid.Diagram.finite_endHomology_of_torsion`).
-/

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n) (S : EmptyRectB n → ℤˣ)

/-- If every bihomogeneous class is killed by a power of the variable of the column `i₀`, then
for every cycle `c` some multiple `U ^ m • c` is a boundary. -/
theorem exists_pow_smul_mem_range_of_torsion (i₀ : Fin n)
    (htors : ∀ (d : ℤ) (s : G.Component → ℚ), ∀ ξ ∈ G.gradedHomologyPiece (ZMod 2) S d s,
      ∃ m : ℕ, (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ = 0)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
    (hc : G.gradedDifferential (ZMod 2) S c = 0) :
    ∃ m : ℕ, (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m • c ∈
      LinearMap.range (G.gradedDifferential (ZMod 2) S) := by
  have hv0 : G.blockedBoundary (ZMod 2) S ∅ ((monomialEquiv n (ZMod 2)).symm c) = 0 := by
    apply (monomialEquiv n (ZMod 2)).injective
    rw [G.monomialEquiv_blockedBoundary (ZMod 2) S, LinearEquiv.apply_symm_apply, hc, map_zero]
  have key := G.cycle_induction (ZMod 2) S Set.univ
    (fun v => ∃ m : ℕ, (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m •
      monomialEquiv n (ZMod 2) v ∈ LinearMap.range (G.gradedDifferential (ZMod 2) S))
    ⟨0, by rw [map_zero, smul_zero]; exact Submodule.zero_mem _⟩ ?_ ?_
    ((monomialEquiv n (ZMod 2)).symm c) (by rw [Finsupp.mem_supported]; intro g _; trivial) hv0
  · simpa using key
  · rintro v w ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
    refine ⟨m₁ + m₂, ?_⟩
    rw [map_add, smul_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [pow_add, mul_comm, mul_smul]
      exact Submodule.smul_mem _ _ h₁
    · rw [pow_add, mul_smul]
      exact Submodule.smul_mem _ _ h₂
  · intro γ _ v hv hv0
    have hmem : monomialEquiv n (ZMod 2) v ∈ G.bigradedPiece (ZMod 2) γ.1 γ.2 :=
      (G.mem_gradedPiece_iff_monomialEquiv_mem (ZMod 2) γ.1 γ.2 v).1 hv
    have hker : monomialEquiv n (ZMod 2) v ∈ LinearMap.ker (G.gradedDifferential (ZMod 2) S) := by
      rw [LinearMap.mem_ker, ← G.monomialEquiv_blockedBoundary (ZMod 2) S, hv0, map_zero]
    obtain ⟨m, hm⟩ := htors γ.1 γ.2 _ (mk_mem_endHomologyClasses (G.gradedDifferential (ZMod 2) S)
      (G.bigradedPiece (ZMod 2) γ.1 γ.2).toAddSubgroup ⟨monomialEquiv n (ZMod 2) v, hker⟩ hmem)
    refine ⟨m, ?_⟩
    change (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m •
      (Submodule.Quotient.mk ⟨monomialEquiv n (ZMod 2) v, hker⟩ :
        endHomology (G.gradedDifferential (ZMod 2) S)) = 0 at hm
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hm
    exact hm

/-- If every bihomogeneous class is killed by a power of the variable of the column `i₀`, then
one power of this variable kills the whole homology. -/
theorem exists_pow_smul_eq_zero_of_torsion (i₀ : Fin n)
    (htors : ∀ (d : ℤ) (s : G.Component → ℚ), ∀ ξ ∈ G.gradedHomologyPiece (ZMod 2) S d s,
      ∃ m : ℕ, (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ = 0) :
    ∃ M : ℕ, ∀ ξ : endHomology (G.gradedDifferential (ZMod 2) S),
      (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ M • ξ = 0 := by
  have h1 : ∀ ξ : endHomology (G.gradedDifferential (ZMod 2) S),
      ∃ m : ℕ, (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ = 0 := by
    intro ξ
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    obtain ⟨m, hm⟩ := G.exists_pow_smul_mem_range_of_torsion S i₀ htors c hc
    refine ⟨m, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hm
  choose m hm using h1
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := MvPolynomial (Fin n) (ZMod 2))
    (M := endHomology (G.gradedDifferential (ZMod 2) S))
  refine ⟨∑ ξ ∈ T, m ξ, fun ξ => ?_⟩
  have hmem : ξ ∈ Submodule.span (MvPolynomial (Fin n) (ZMod 2))
      (T : Set (endHomology (G.gradedDifferential (ZMod 2) S))) := by
    rw [hT]
    exact Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    have hle : m x ≤ ∑ ξ ∈ T, m ξ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hm x, smul_zero]
  | zero => exact smul_zero _
  | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_comm, hx, smul_zero]

/-- For a grid diagram of a knot, if every bihomogeneous class is killed by a power of the
variable of the column `i₀`, then the homology of the count of rectangles over the field with two
elements is a finite set. -/
theorem finite_endHomology_of_torsion (hG : ∀ i j, G.comp i = G.comp j) (i₀ : Fin n)
    (htors : ∀ (d : ℤ) (s : G.Component → ℚ), ∀ ξ ∈ G.gradedHomologyPiece (ZMod 2) S d s,
      ∃ m : ℕ, (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ = 0) :
    Finite (endHomology (G.gradedDifferential (ZMod 2) S)) := by
  classical
  obtain ⟨M, hM⟩ := G.exists_pow_smul_eq_zero_of_torsion S i₀ htors
  have hD : G.minusDifferential (ZMod 2) S = G.gradedDifferential (ZMod 2) S :=
    G.minusDifferential_eq (ZMod 2) S (isSignFunction_of_two_eq_zero (by decide) S)
  have hvar : ∀ (i : Fin n) (ξ : endHomology (G.minusDifferential (ZMod 2) S)),
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ M • ξ =
        (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ M • ξ :=
    fun i ξ => G.X_pow_smul_eq_X_pow_smul_of_comp_eq (ZMod 2) S (hG i i₀) M ξ
  rw [hD] at hvar
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := MvPolynomial (Fin n) (ZMod 2))
    (M := endHomology (G.gradedDifferential (ZMod 2) S))
  have hmono : ∀ (μ : Fin n →₀ ℕ), ∀ ξ ∈ T,
      (MvPolynomial.monomial μ (1 : ZMod 2)) • ξ ∈ AddSubgroup.closure
        ((fun p : (Fin n →₀ ℕ) × endHomology (G.gradedDifferential (ZMod 2) S) =>
          (MvPolynomial.monomial p.1 (1 : ZMod 2)) • p.2) ''
          ((((Fintype.piFinset fun _ : Fin n => Finset.range M).image
            Finsupp.equivFunOnFinite.symm) ×ˢ T : Finset _) : Set _)) := by
    intro μ ξ hξ
    by_cases hμ : ∀ i, μ i < M
    · refine AddSubgroup.subset_closure ⟨(μ, ξ), ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_image]
      refine ⟨⟨fun i => μ i, ?_, ?_⟩, hξ⟩
      · rw [Fintype.mem_piFinset]
        exact fun i => Finset.mem_range.2 (hμ i)
      · exact Finsupp.equivFunOnFinite.symm_apply_apply μ
    · push Not at hμ
      obtain ⟨i, hi⟩ := hμ
      have hsplit : MvPolynomial.monomial μ (1 : ZMod 2) =
          MvPolynomial.monomial (μ - Finsupp.single i M) 1 * MvPolynomial.X i ^ M := by
        have hμ' : μ - Finsupp.single i M + Finsupp.single i M = μ := by
          refine Finsupp.ext fun j => ?_
          by_cases hj : j = i
          · subst hj
            simp [Nat.sub_add_cancel hi]
          · simp [Ne.symm hj]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one, hμ']
      rw [hsplit, mul_smul, hvar i ξ, hM ξ, smul_zero]
      exact zero_mem _
  have hpoly : ∀ (p : MvPolynomial (Fin n) (ZMod 2)), ∀ ξ ∈ T,
      p • ξ ∈ AddSubgroup.closure
        ((fun p : (Fin n →₀ ℕ) × endHomology (G.gradedDifferential (ZMod 2) S) =>
          (MvPolynomial.monomial p.1 (1 : ZMod 2)) • p.2) ''
          ((((Fintype.piFinset fun _ : Fin n => Finset.range M).image
            Finsupp.equivFunOnFinite.symm) ×ˢ T : Finset _) : Set _)) := by
    intro p ξ hξ
    rw [p.as_sum, Finset.sum_smul]
    refine AddSubgroup.sum_mem _ fun μ hμ => ?_
    have hcoeff : p.coeff μ = 1 :=
      (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (MvPolynomial.mem_support_iff.1 hμ)
    rw [hcoeff]
    exact hmono μ ξ hξ
  have htop : AddSubgroup.closure
        ((fun p : (Fin n →₀ ℕ) × endHomology (G.gradedDifferential (ZMod 2) S) =>
          (MvPolynomial.monomial p.1 (1 : ZMod 2)) • p.2) ''
          ((((Fintype.piFinset fun _ : Fin n => Finset.range M).image
            Finsupp.equivFunOnFinite.symm) ×ˢ T : Finset _) : Set _)) = ⊤ := by
    rw [eq_top_iff]
    intro ξ _
    have hmem : ξ ∈ Submodule.span (MvPolynomial (Fin n) (ZMod 2))
        (T : Set (endHomology (G.gradedDifferential (ZMod 2) S))) := by
      rw [hT]
      exact Submodule.mem_top
    obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 hmem
    exact AddSubgroup.sum_mem _ fun ξ' hξ' => hpoly _ ξ' hξ'
  have : AddGroup.FG (endHomology (G.gradedDifferential (ZMod 2) S)) :=
    AddGroup.fg_iff.2 ⟨_, htop, Set.Finite.image _ (Finset.finite_toSet _)⟩
  refine AddCommGroup.finite_of_fg_isAddTorsion _ fun ξ =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, two_pos, ?_⟩
  have h2 : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := CharTwo.two_eq_zero
  rw [two_nsmul, ← two_smul (MvPolynomial (Fin n) (ZMod 2)) ξ, h2, zero_smul]

/-- For a grid diagram of a knot the Alexander multi-grading of every generator `U^m x` is given
by one integer. -/
theorem exists_int_generatorDegree (hG : ∀ i j, G.comp i = G.comp j) (i₀ : Fin n)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    ∃ a : ℤ, (G.generatorDegree g).2 = fun _ => (a : ℚ) := by
  obtain ⟨a₁, ha₁⟩ := G.exists_int_alexander hG g.1 (G.comp i₀)
  refine ⟨a₁ - ∑ i, (g.2 i : ℤ), funext fun c => ?_⟩
  have hc : c = G.comp i₀ := by
    obtain ⟨i, rfl⟩ := G.comp_surjective c
    exact hG i i₀
  have hcol : G.columns c = Finset.univ := by
    ext i
    simp [G.mem_columns, hc, hG i i₀]
  simp only [generatorDegree]
  rw [hcol, hc, ha₁]
  push_cast
  ring

/-- **Existence of a non-torsion class.**  For every grid diagram `G` of a knot, the minus grid
homology of `G` over the field with two elements has a bihomogeneous class, of some Maslov
grading `d` and some integral Alexander grading `a`, that is killed by no power of any
variable. -/
theorem exists_nonTorsion (hG : ∀ i j, G.comp i = G.comp j) (i₀ : Fin n) :
    ∃ a d : ℤ, ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
      ∀ (i : Fin n) (m : ℕ),
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0 := by
  have hD : G.minusDifferential (ZMod 2) (fun _ => 1) =
      G.gradedDifferential (ZMod 2) fun _ => 1 :=
    G.minusDifferential_eq (ZMod 2) _ (isSignFunction_of_two_eq_zero (by decide) _)
  have hvar : ∀ (i : Fin n) (m : ℕ)
      (ξ : endHomology (G.minusDifferential (ZMod 2) fun _ => 1)),
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ =
        (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ :=
    fun i m ξ => G.X_pow_smul_eq_X_pow_smul_of_comp_eq (ZMod 2) _ (hG i i₀) m ξ
  have hdisj : ∀ p q : ℤ × (G.Component → ℚ), p ≠ q →
      ∀ ξ : G.minusHomology (ZMod 2) fun _ => 1,
        ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) p.1 p.2 →
          ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) q.1 q.2 → ξ = 0 :=
    fun p q hpq ξ h1 h2 => AddSubgroup.disjoint_def.1
      ((G.minusHomologyPiece_isInternal (ZMod 2) fun _ => 1).addSubgroup_iSupIndep.pairwiseDisjoint
        hpq) h1 h2
  unfold minusHomologyPiece minusHomology at hdisj ⊢
  rw [hD] at hvar hdisj ⊢
  by_contra hcon
  push Not at hcon
  have htors : ∀ (d : ℤ) (s : G.Component → ℚ),
      ∀ ξ ∈ G.gradedHomologyPiece (ZMod 2) (fun _ => 1) d s,
        ∃ m : ℕ, (MvPolynomial.X i₀ : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ = 0 := by
    intro d s ξ hξ
    by_cases hgen : ∃ g, G.generatorDegree g = (d, s)
    · obtain ⟨g, hg⟩ := hgen
      obtain ⟨a, ha⟩ := G.exists_int_generatorDegree hG i₀ g
      rw [hg] at ha
      have ha' : s = fun _ => (a : ℚ) := ha
      subst ha'
      obtain ⟨i, m, hm⟩ := hcon a d ξ hξ
      exact ⟨m, (hvar i m ξ).symm.trans hm⟩
    · have hbot := G.endHomologyClasses_bigradedPiece_eq_bot (ZMod 2)
        (G.gradedDifferential (ZMod 2) fun _ => 1) d s (fun x m h => hgen ⟨(x, m), h⟩)
      have hξ' : ξ ∈ endHomologyClasses (G.gradedDifferential (ZMod 2) fun _ => 1)
          (G.bigradedPiece (ZMod 2) d s).toAddSubgroup := hξ
      rw [hbot] at hξ'
      exact ⟨0, by rw [pow_zero, one_smul]; exact AddSubgroup.mem_bot.1 hξ'⟩
  have hfin := G.finite_endHomology_of_torsion (fun _ => 1) hG i₀ htors
  obtain ⟨a₀, ha₀⟩ := G.exists_forall_odd_card_generatorDegree hG i₀
  have hne : ∀ j : ℕ, ∃ d : ℤ, G.gradedHomologyPiece (ZMod 2) (fun _ => 1) d
      (fun _ => ((a₀ - j : ℤ) : ℚ)) ≠ ⊥ := fun j => by
    obtain ⟨t, hodd, ht⟩ := ha₀ j
    exact G.exists_gradedHomologyPiece_ne_bot_of_odd (fun _ => 1) (by decide) _ t ht hodd
  choose d hd using hne
  have hex : ∀ j : ℕ, ∃ ξ : endHomology (G.gradedDifferential (ZMod 2) fun _ => 1),
      ξ ∈ G.gradedHomologyPiece (ZMod 2) (fun _ => 1) (d j) (fun _ => ((a₀ - j : ℤ) : ℚ)) ∧
        ξ ≠ 0 := fun j => by
    by_contra hall
    push Not at hall
    exact hd j ((AddSubgroup.eq_bot_iff_forall _).2 hall)
  choose ξ hξmem hξne using hex
  have hinj : Function.Injective ξ := by
    intro j j' h
    by_contra hjj
    refine hξne j (hdisj (d j, fun _ => ((a₀ - j : ℤ) : ℚ)) (d j', fun _ => ((a₀ - j' : ℤ) : ℚ)) ?_
      (ξ j) (hξmem j) (h ▸ hξmem j'))
    intro heq
    have h1 := congrFun (Prod.mk.inj heq).2 (G.comp i₀)
    have h2 : (a₀ - j : ℤ) = a₀ - j' := by exact_mod_cast h1
    exact hjj (by omega)
  have hinf : Infinite (endHomology (G.gradedDifferential (ZMod 2) fun _ => 1)) :=
    Infinite.of_injective ξ hinj
  exact not_finite (endHomology (G.gradedDifferential (ZMod 2) fun _ => 1))

/-- **The greatest Alexander grading of a non-torsion class exists.**  For every grid diagram of
a knot, the Alexander gradings of the bihomogeneous classes of the minus grid homology over the
field with two elements that are killed by no power of a variable have a greatest element, which
is their supremum. -/
theorem isGreatest_sSup_nonTorsion (hG : ∀ i j, G.comp i = G.comp j) (i₀ : Fin n) :
    IsGreatest {a : ℤ | ∃ d : ℤ,
      ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
        ∀ (i : Fin n) (m : ℕ),
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0}
      (sSup {a : ℤ | ∃ d : ℤ,
        ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
          ∀ (i : Fin n) (m : ℕ),
            (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0}) := by
  have hbdd := G.bddAbove_nonTorsion i₀
  obtain ⟨a, d, ξ, hξ, hnt⟩ := G.exists_nonTorsion hG i₀
  exact ⟨Int.csSup_mem ⟨a, d, ξ, hξ, hnt⟩ hbdd, fun b hb => le_csSup hbdd hb⟩

end Diagram

end Grid
