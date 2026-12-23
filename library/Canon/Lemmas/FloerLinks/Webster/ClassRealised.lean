import Canon.Lemmas.FloerLinks.Webster.ClassIndex
import Canon.Lemmas.FloerLinks.Webster.ModAbelian
import Canon.Lemmas.FloerLinks.Webster.ProjectiveModules
import Canon.Lemmas.Homology.ZeroDifferential

/-!
# Combinations of the vectors of the triples are classes

A combination of finitely many modules with Laurent series as coefficients is the Euler
characteristic of a complex of `C↑` without differentials: the copies of a module with degrees
raised by `n` sit in one of two neighbouring cohomological degrees, by the sign of the
coefficient, and these go down as `n` grows. So every finite combination of the vectors of the
triples is a class.

## Main results

* `FloerLinks.Webster.exists_eulerSeries_eq_sum`
* `FloerLinks.Webster.exists_isClass_finsum`
-/

universe u v

open CategoryTheory Limits

open scoped LaurentPolynomial TensorProduct

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

attribute [local instance] Abelian.hasFiniteBiproducts

section Block

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- A biproduct has nothing in a degree in which its summands have nothing. -/
theorem deg_biproduct_eq_bot {N : ℕ} (f : Fin N → Mod C Q D ls ν) {j : ℤ}
    (h : ∀ x, (f x).obj.deg j = ⊥) : (⨁ f).obj.deg j = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun z hz => ?_
  have key : (∑ x, biproduct.π f x ≫ biproduct.ι f x).hom.1 z = 0 :=
    Finset.sum_induction (fun x => biproduct.π f x ≫ biproduct.ι f x)
      (fun p : ⨁ f ⟶ ⨁ f => p.hom.1 z = 0)
      (fun p q hp hq => by
        show p.hom.1 z + q.hom.1 z = 0
        rw [hp, hq, add_zero])
      rfl fun x _ => by
        show (biproduct.ι f x).hom.1 ((biproduct.π f x).hom.1 z) = 0
        rw [(AddSubgroup.eq_bot_iff_forall _).1 (h x) _ ((biproduct.π f x).hom.2 j z hz), map_zero]
  exact (congrArg (fun p : ⨁ f ⟶ ⨁ f => p.hom.1 z) biproduct.total).symm.trans key

/-- The dimensions of the pieces add up on biproducts. -/
theorem finrank_piece_biproduct {N : ℕ} (f : Fin N → Mod C Q D ls ν)
    (s : StendhalTriple ls ν) (j : ℤ) :
    Module.finrank k ((piece C Q D ls s j).obj (⨁ f)) =
      ∑ x, Module.finrank k ((piece C Q D ls s j).obj (f x)) := by
  classical
  have : ∀ x, Module.Finite k (((piece C Q D ls s j).obj ∘ f) x) := fun x =>
    finite_pieceSubspace s j (f x)
  rw [((piece C Q D ls s j).mapBiproduct f ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv.finrank_eq]
  exact Module.finrank_pi_fintype k

/-- The pieces of a module with degrees raised by `n`. -/
theorem finrank_piece_gradingShift (s : StendhalTriple ls ν) (M : Mod C Q D ls ν) (n j : ℤ) :
    Module.finrank k ((piece C Q D ls s j).obj ((gradingShift C Q D ls ν n).obj M)) =
      Module.finrank k ((piece C Q D ls s (j - n)).obj M) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = -m := ⟨-n, (neg_neg n).symm⟩
  rw [sub_neg_eq_add]
  exact ((gradingShiftPieceIso C Q D ls s n j).app M).toLinearEquiv.finrank_eq

/-- A combination of modules with series as coefficients is the Euler characteristic of an
object: a complex with the zero differential of shifts of these modules. -/
theorem exists_eulerSeries_eq_sum [NeZero D] {ι : Type*} [Fintype ι] (M : ι → Mod C Q D ls ν)
    (a : ι → QSeries) :
    ∃ X : ScaledDerivedCategory C Q D ls ν, ∀ s, eulerSeries s X =
      ∑ t, a t * pieceSeries s (M t) := by
  classical
  obtain ⟨j₀, hj₀⟩ := exists_forall_coeff_eq_zero a
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℤ, ∀ t, ∀ j < B₀, (M t).obj.deg j = ⊥ := by
    choose S hS using fun t => @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _ (M t).obj
      (M t).property
    obtain ⟨B, hB⟩ := (Finset.univ.biUnion S).bddBelow
    refine ⟨B, fun t j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_⟩
    rw [← hS t x]
    exact Finset.sum_eq_zero fun m hm => GradedModule.component_of_mem_ne _ hx (by
      have := hB (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, hm⟩)
      omega)
  -- the degree of the `d`th slot in cohomological degree `i`
  let e : ℤ → Fin (2 * D) → ℤ := fun i d => j₀ - 2 * D * (i / 2) + (d : ℕ)
  let c : ℤ → ι → Fin (2 * D) → ℕ := fun i t d =>
    ((i.negOnePow : ℤ) * QSeries.coeff (a t) (e i d)).toNat
  let slot : ∀ i, Fin (Fintype.card (Σ t, Σ d, Fin (c i t d))) ≃ Σ t, Σ d, Fin (c i t d) :=
    fun i => (Fintype.equivFin _).symm
  let Y : ℤ → Mod C Q D ls ν := fun i => ⨁ fun x =>
    (gradingShift C Q D ls ν (e i (slot i x).2.1)).obj (M (slot i x).1)
  have hY : scaledComplexes C Q D ls ν (CochainComplex.zeroDiff Y) := by
    refine ⟨j₀ + B₀ - 1, 2, fun i j hij => deg_biproduct_eq_bot _ fun x => ?_⟩
    show (M (slot i x).1).obj.deg (j - e i (slot i x).2.1) = ⊥
    obtain ⟨t, d, z⟩ := slot i x
    have hd : ((d : ℕ) : ℤ) < 2 * D := by exact_mod_cast d.isLt
    refine hB₀ t _ ?_
    rcases hij with hi | hi
    · exfalso
      have h0 : QSeries.coeff (a t) (e i d) = 0 := hj₀ t _ (by
        show j₀ - 2 * D * (i / 2) + (d : ℕ) < j₀
        have hD : (0 : ℤ) ≤ D := Int.natCast_nonneg D
        nlinarith [show 1 ≤ i / 2 by omega])
      have hz := z.isLt
      simp only [c, h0, mul_zero, Int.toNat_zero] at hz
      exact Nat.not_lt_zero _ hz
    · show j - (j₀ - 2 * D * (i / 2) + (d : ℕ)) < B₀
      have hD : (0 : ℤ) ≤ D := Int.natCast_nonneg D
      nlinarith [show 2 * (i / 2) ≤ i by omega]
  refine ⟨(scaledQuasiIso C Q D ls ν).Q.obj ⟨CochainComplex.zeroDiff Y, hY⟩, fun s =>
    qSeries_ext fun J => ?_⟩
  rw [coeff_eulerSeries]
  obtain ⟨S₀, hS₀⟩ := exists_coeff_eulerSeries_eq_sum s ⟨CochainComplex.zeroDiff Y, hY⟩ J
  obtain ⟨B, hB⟩ := exists_forall_coeff_eq_zero fun t => pieceSeries s (M t)
  -- enough pairs of cohomological degrees
  obtain ⟨P, hP₀, hP⟩ : ∃ P : Finset ℤ, (∀ i ∈ S₀, i / 2 ∈ P) ∧
      ∀ j ≤ J - B, -((j - j₀) / (2 * D)) ∈ P ∨ j < j₀ := by
    refine ⟨S₀.image (· / 2) ∪ Finset.Icc (-((J - B - j₀).toNat : ℤ)) 0,
      fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), fun j hj => ?_⟩
    rcases lt_or_ge j j₀ with h | h
    · exact Or.inr h
    · refine Or.inl (Finset.mem_union_right _ (Finset.mem_Icc.2 ?_))
      have h1 := Int.ediv_le_self (2 * (D : ℤ)) (show 0 ≤ j - j₀ by omega)
      have h2 := Int.ediv_nonneg (show 0 ≤ j - j₀ by omega) (show (0 : ℤ) ≤ 2 * D by positivity)
      omega
  let S : Finset ℤ := (P ×ˢ (Finset.univ : Finset Bool)).image fun p =>
    2 * p.1 + if p.2 then 1 else 0
  have hsub : S₀ ⊆ S := fun i hi => Finset.mem_image.2
    ⟨(i / 2, decide (i % 2 = 1)), Finset.mem_product.2 ⟨hP₀ i hi, Finset.mem_univ _⟩, by
      simp only [decide_eq_true_eq]
      split_ifs <;> omega⟩
  have hinj : Set.InjOn (fun p : ℤ × Bool => 2 * p.1 + if p.2 then 1 else 0)
      ↑(P ×ˢ (Finset.univ : Finset Bool)) := fun p _ q _ h => by
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    cases p2 <;> cases q2 <;> simp at h ⊢ <;> omega
  rw [hS₀ S hsub J le_rfl, coeff_finsetSum, Finset.sum_image hinj, Finset.sum_product,
    coeff_finsetSum]
  -- the part of a series that the slots take
  let b : ι → QSeries := fun t =>
    ∑ p ∈ P, ∑ d, QSeries.single (e (2 * p) d) (QSeries.coeff (a t) (e (2 * p) d))
  have hb : ∀ t, ∀ j ≤ J - B, QSeries.coeff (a t) j = QSeries.coeff (b t) j := fun t j hj => by
    have hsingle : ∀ (p : ℤ) (d : Fin (2 * D)),
        QSeries.coeff (QSeries.single (e (2 * p) d) (QSeries.coeff (a t) (e (2 * p) d))) j =
          if e (2 * p) d = j then QSeries.coeff (a t) j else 0 := fun p d => by
      show HahnSeries.coeff (HahnSeries.single (e (2 * p) d)
        (QSeries.coeff (a t) (e (2 * p) d))) j = _
      rw [HahnSeries.coeff_single]
      split_ifs with h1 h2 h2
      · rw [h1]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    simp only [b, coeff_finsetSum, hsingle]
    have hD : (0 : ℤ) < 2 * D := by have := NeZero.pos D; omega
    have heq : ∀ (p : ℤ) (d : Fin (2 * D)), e (2 * p) d = j ↔
        p = -((j - j₀) / (2 * D)) ∧ ((d : ℕ) : ℤ) = (j - j₀) % (2 * D) := fun p d => by
      have hd : ((d : ℕ) : ℤ) < 2 * D := by exact_mod_cast d.isLt
      show j₀ - 2 * D * (2 * p / 2) + (d : ℕ) = j ↔ _
      rw [Int.mul_ediv_cancel_left p (by norm_num : (2 : ℤ) ≠ 0), eq_neg_iff_add_eq_zero]
      constructor
      · intro h
        have := Int.ediv_emod_unique hD |>.2 ⟨show ((d : ℕ) : ℤ) + 2 * D * (-p) = j - j₀ by
          linarith, Int.natCast_nonneg _, hd⟩
        constructor <;> omega
      · rintro ⟨h1, h2⟩
        have := Int.emod_add_mul_ediv (j - j₀) (2 * D)
        rw [show (j - j₀) / (2 * (D : ℤ)) = -p by omega, mul_neg] at this
        omega
    rcases hP j hj with hp | hlt
    · obtain ⟨d₀, hd₀⟩ : ∃ d₀ : Fin (2 * D), ((d₀ : ℕ) : ℤ) = (j - j₀) % (2 * D) :=
        ⟨⟨((j - j₀) % (2 * D)).toNat, by
          have := Int.emod_lt_of_pos (j - j₀) hD
          omega⟩, Int.toNat_of_nonneg (Int.emod_nonneg _ hD.ne')⟩
      rw [Finset.sum_eq_single_of_mem _ hp fun p _ hne => Finset.sum_eq_zero fun d _ =>
          if_neg fun h => hne ((heq p d).1 h).1,
        Finset.sum_eq_single d₀ (fun d _ hne => if_neg fun h => hne (Fin.ext (by
          have := ((heq _ d).1 h).2
          omega))) fun h => absurd (Finset.mem_univ d₀) h, if_pos ((heq _ d₀).2 ⟨rfl, hd₀⟩)]
    · rw [hj₀ t j hlt, Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun d _ => ite_self _]
  -- the coefficient of the product with that part
  have hmul : ∀ t, QSeries.coeff (a t * pieceSeries s (M t)) J = ∑ p ∈ P, ∑ d,
      QSeries.coeff (a t) (e (2 * p) d) *
        (Module.finrank k ((piece C Q D ls s (J - e (2 * p) d)).obj (M t)) : ℤ) := fun t => by
    rw [mul_comm, coeff_mul_congr (hB t) (hb t), mul_comm]
    simp only [b, Finset.sum_mul, coeff_finsetSum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ =>
      HahnSeries.coeff_single_mul
  simp only [hmul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hpiece : ∀ i, QSeries.coeff ((i.negOnePow : ℤ) • pieceSeries s (Y i)) J =
      ∑ t, ∑ d, (i.negOnePow : ℤ) * (((i.negOnePow : ℤ) * QSeries.coeff (a t) (e i d)).toNat : ℤ) *
        (Module.finrank k ((piece C Q D ls s (J - e i d)).obj (M t)) : ℤ) := fun i => by
    rw [coeff_zsmul, coeff_pieceSeries, finrank_piece_biproduct,
      Equiv.sum_comp (slot i) fun x => Module.finrank k
        ((piece C Q D ls s J).obj ((gradingShift C Q D ls ν (e i x.2.1)).obj (M x.1))),
      Fintype.sum_sigma, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_sigma, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [finrank_piece_gradingShift, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.cast_mul, c]
    ring
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_true, if_false, add_zero]
  refine (congrArg₂ (· + ·) (hpiece _) (hpiece _)).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have he : e (2 * p + 1) d = e (2 * p) d := by
    show j₀ - 2 * D * ((2 * p + 1) / 2) + (d : ℕ) = j₀ - 2 * D * (2 * p / 2) + (d : ℕ)
    rw [show (2 * p + 1) / 2 = 2 * p / 2 by omega]
  rw [he, Int.negOnePow_succ, Int.negOnePow_even _ (even_two_mul p), ← add_mul]
  congr 1
  simp only [Units.val_neg, Units.val_one, one_mul, neg_mul]
  rw [add_comm, ← sub_eq_add_neg]
  exact Int.toNat_sub_toNat_neg _

end Block

section Classes

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  (col : Colouring C hC hN S.q w) {n : ℕ} (r : Fin n → (I → ℕ) × Bool)

/-- **Every finite combination of the vectors of the triples is a class.** -/
theorem exists_isClass_finsum (hD : (D : ℤ) = C.index)
    (a : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries)
    (ha : {ν | ∃ t, a ν t ≠ 0}.Finite) :
    ∃ X : Cat C Q D (labels C w r), IsClass Q D col X
      (∑ᶠ ν, ∑ᶠ t, (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r)) := by
  choose X hX using fun ν : Multiset I =>
    exists_eulerSeries_eq_sum (fun t => projObj C Q D t) (a ν)
  refine ⟨X, (isClass_iff_of_eq_index hD).2 ⟨a, ha, fun ν s j => ?_, rfl⟩⟩
  rw [finsum_eq_sum_of_fintype, ← coeff_eulerSeries, hX ν s]
  simp only [pieceSeries_projObj]

end Classes

end FloerLinks.Webster
