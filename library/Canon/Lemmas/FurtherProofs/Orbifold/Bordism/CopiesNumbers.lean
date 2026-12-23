/-
The numbers of solutions on copies of a bordism over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OpenPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Copies
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unions

/-!
# Numbers of solutions on copies

If a bordism consists of several copies of one bordism, then the values of its numbers of solutions
on homogeneous cycles and cocycles are the products of those for the copies, up to factors which are
not zero.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsCount.exists_evaluation_eq_prod`: bordisms with several pieces
  which are the same.
* `FurtherProofs.Orbifold.Bordism.IsCopies.exists_evaluation_eq`: **copies of a bordism**.
-/

open scoped Manifold ContDiff Quaternion
open Function Set

noncomputable section

namespace FurtherProofs.Orbifold

open SliceType
open InstantonKnot (evaluation)

namespace Bordism

namespace IsPiece

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ ι' κ' ι'' κ'' : Type} {P : ι → 𝒮} {P' : κ → 𝒮}
  {N : ι' → 𝒮} {N' : κ' → 𝒮} {W : ι'' → 𝒮} {W' : κ'' → 𝒮} {L : Bordism P P'} {X : Bordism N N'}
  {Q : Bordism W W'}
  {f : ∀ i, OpenPartialHomeomorph (ℝ × (datum (P i)).Slice) X.Space}
  {f' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (P' k)).Slice) X.Space}
  {a : OpenPartialHomeomorph L.Space X.Space} {S : L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

end IsPiece

section Pieces

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {P : ι → FloerSlice}
  {P' : κ → FloerSlice} {L : Bordism P P'} {r₀ : ι → ℕ} {r₀' : κ → ℕ} {l : Entries P P'}
  [Nonempty L.Space]

/-- **The numbers of solutions on a bordism with several pieces which are the same.** -/
theorem IsCount.exists_evaluation_eq_prod (hl : IsCount L r₀ r₀' l) (I : Type) [Finite I] :
    ∀ [Fintype I] [DecidableEq I] [Nonempty I]
      {Q : Bordism (fun x : I × ι => P x.2) fun y : I × κ => P' y.2}
      {a : I → OpenPartialHomeomorph L.Space Q.Space} {S : I → L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {r r' c},
      (∀ i, L.IsPiece Q (fun x => Q.incoming (i, x)) (fun y => Q.outgoing (i, y)) (a i) (S i)) →
      (Pairwise fun i j => Disjoint (a i).target (a j).target) → ⋃ i, (a i).target = univ →
      IsCount Q r r' c →
      ∃ z : (I × ι → ZMod 2) → (I × κ → ZMod 2) → ℂ, (∀ p q, z p q ≠ 0) ∧
        ∀ {p q} {χ : ∀ x : I × ι, (P x.2).Generator → ℂ} {φ : ∀ y : I × κ, (P' y.2).Generator → ℂ},
          (∀ x, (P x.2).IsCycle (p x) (χ x)) → (∀ y, (P' y.2).IsCocycle (q y) (φ y)) →
            evaluation c.complex χ φ = z p q *
              ∏ i, evaluation l.complex (fun x => χ (i, x)) fun y => φ (i, y) := by
  induction I using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    intro _ _ _ Q a S r r' c h hd hU hc
    have : Fintype α := Fintype.ofEquiv β e.symm
    have : DecidableEq α := e.injective.decidableEq
    have : Nonempty α := e.nonempty
    set Q₁ : Bordism (fun x : α × ι => P x.2) fun y : α × κ => P' y.2 :=
      Q.reindex (e.prodCongr (.refl ι)) (e.prodCongr (.refl κ)) with hQ₁
    obtain ⟨r₁, hr₁⟩ := Countable.exists_injective_nat (α × ι)
    obtain ⟨r₁', hr₁'⟩ := Countable.exists_injective_nat (α × κ)
    obtain ⟨d, hd₁⟩ := Q₁.exists_isCount hr₁ hr₁'
    obtain ⟨z, hz, h1⟩ := hc.exists_evaluation_reindex hd₁
    obtain ⟨z', hz', h2⟩ := ih (Q := Q₁) (a := fun i => a (e i)) (S := fun i => S (e i))
      (fun i => (h (e i)).reindex _ _) (fun i j hij => hd (e.injective.ne hij))
      ((e.surjective.iUnion_comp fun i => (a i).target).trans hU) hd₁
    refine ⟨fun p q => z p q * z' (fun x => p (e x.1, x.2)) fun y => q (e y.1, y.2), fun p q =>
      mul_ne_zero (hz _ _) (hz' _ _), fun {p q χ φ} hχ hφ => ?_⟩
    have h3 := h1 hχ hφ
    have h4 := h2 (p := fun x => p (e x.1, x.2)) (q := fun y => q (e y.1, y.2))
      (χ := fun x => χ (e x.1, x.2)) (φ := fun y => φ (e y.1, y.2)) (fun x => hχ (e x.1, x.2))
      fun y => hφ (e y.1, y.2)
    rw [e.prod_comp fun i => evaluation l.complex (fun x => χ (i, x)) fun y => φ (i, y)] at h4
    rw [mul_assoc, ← h4]
    exact h3
  | h_empty =>
    intro _ _ h
    exact h.some.elim
  | @h_option α _ ih =>
    intro i₀ _ _ Q a S r r' c h hd hU hc
    obtain rfl : i₀ = instFintypeOption := Subsingleton.elim _ _
    have : DecidableEq α := (Option.some_injective α).decidableEq
    rcases isEmpty_or_nonempty α with hα | hα
    · have h0 : (a none).target = univ := by
        rw [← hU, iUnion_option, iUnion_of_empty, union_empty]
      set Q₁ : Bordism P P' :=
        Q.reindex (Equiv.uniqueProd ι (Option α)).symm (Equiv.uniqueProd κ (Option α)).symm
      have h1 : L.IsPiece Q₁ Q₁.incoming Q₁.outgoing (a none) (S none) := (h none).reindex _ _
      have h2 := h1.isIsomorphism h0
      obtain ⟨d, hd'⟩ := Q₁.exists_isCount hl.1 hl.2.1
      obtain ⟨z₁, hz₁, k₁⟩ := hc.exists_evaluation_reindex hd'
      obtain ⟨z₂, hz₂, k₂⟩ := h2.exists_evaluation_eq hl hd'
      refine ⟨fun p q => z₁ p q * z₂ (fun x => p (none, x)) fun y => q (none, y), fun p q => by
        simp [*], fun {p q χ φ} hχ hφ => (k₁ hχ hφ).trans ?_⟩
      rw [mul_assoc, Fintype.prod_option, Fintype.prod_empty, mul_one]
      exact congrArg _ (k₂ (fun x => hχ (none, x)) fun y => hφ (none, y))
    · -- the first piece and all the others
      set Q₁ : Bordism (fun x : ι ⊕ α × ι => P (optionProdEquiv.symm x).2)
        fun y : κ ⊕ α × κ => P' (optionProdEquiv.symm y).2 :=
        Q.reindex optionProdEquiv.symm optionProdEquiv.symm
      have hU' : (a none).target ∪ ⋃ j, (a (some j)).target = univ :=
        (iUnion_option fun i => (a i).target).symm.trans hU
      have hdU : Disjoint (a none).target (⋃ j, (a (some j)).target) :=
        disjoint_iUnion_right.2 fun j => hd (Option.some_ne_none j).symm
      have hcl (i) : IsClopen (a i).target := by
        refine ⟨isOpen_compl_iff.1 ?_, (a i).open_target⟩
        rw [show (a i).targetᶜ = ⋃ j : {j // j ≠ i}, (a j).target from ?_]
        · exact isOpen_iUnion fun j => (a j).open_target
        · refine Subset.antisymm (fun x hx => ?_)
            (iUnion_subset fun j => (hd j.2).subset_compl_right)
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hU.ge (mem_univ x))
          exact mem_iUnion.2 ⟨⟨j, fun h => hx (h ▸ hj)⟩, hj⟩
      have (N : FloerSlice) : ConnectedSpace (datum N).Slice := N.connectedSpace
      obtain ⟨x₀⟩ := ‹Nonempty L.Space›
      obtain ⟨j₀⟩ := id hα
      obtain ⟨L', R', b, b', T, T', h1, h2, h3⟩ := Q₁.exists_isPart_isPart
        (U := (a none).target) (V := ⋃ j, (a (some j)).target) (a none).open_target
        (isOpen_iUnion fun j => (a (some j)).open_target) hdU hU' ⟨_, (h none).mem_target x₀⟩
        ⟨_, mem_iUnion.2 ⟨j₀, (h (some j₀)).mem_target x₀⟩⟩
        (fun x => (h none).target_incoming_subset (hcl _) x (Q.source_incoming (none, x)))
        (fun x => ((h (some x.1)).target_incoming_subset (hcl _) x.2
          (Q.source_incoming (some x.1, x.2))).trans (subset_iUnion_of_subset x.1 subset_rfl))
        (fun y => (h none).target_outgoing_subset (hcl _) y (Q.source_outgoing (none, y)))
        fun y => ((h (some y.1)).target_outgoing_subset (hcl _) y.2
          (Q.source_outgoing (some y.1, y.2))).trans (subset_iUnion_of_subset y.1 subset_rfl)
      obtain ⟨S₀, hS₀⟩ := (h none).exists_isPiece (g := L'.incoming) (g' := L'.outgoing) h1
        subset_rfl L'.agreesAlong_incoming L'.agreesAlong_outgoing L'.source_incoming
        L'.source_outgoing h1.incoming h1.outgoing h1.eqOn_incoming h1.eqOn_outgoing
      have h5 (j : α) := (h (some j)).exists_isPiece (g := fun x => R'.incoming (j, x))
        (g' := fun y => R'.outgoing (j, y)) h2 (subset_iUnion_of_subset j subset_rfl)
        (fun x => R'.agreesAlong_incoming (j, x)) (fun y => R'.agreesAlong_outgoing (j, y))
        (fun x => R'.source_incoming (j, x)) (fun y => R'.source_outgoing (j, y))
        (fun x => h2.incoming (j, x)) (fun y => h2.outgoing (j, y))
        (fun x => h2.eqOn_incoming (j, x)) fun y => h2.eqOn_outgoing (j, y)
      choose S' hS' using h5
      have h6 : L.IsIsomorphism L' ((a none).trans b.symm) S₀ := hS₀.isIsomorphism
        (eq_univ_of_forall fun x => ⟨h1.source_eq.ge trivial,
          h1.target_eq.le (b.map_source (h1.source_eq.ge trivial))⟩)
      obtain ⟨s, hs⟩ := Countable.exists_injective_nat (α × ι)
      obtain ⟨s', hs'⟩ := Countable.exists_injective_nat (α × κ)
      obtain ⟨t, ht⟩ := Countable.exists_injective_nat (ι ⊕ α × ι)
      obtain ⟨t', ht'⟩ := Countable.exists_injective_nat (κ ⊕ α × κ)
      obtain ⟨l', hl'⟩ := L'.exists_isCount hl.1 hl.2.1
      obtain ⟨m, hm⟩ := R'.exists_isCount hs hs'
      obtain ⟨d, hd'⟩ := Q₁.exists_isCount ht ht'
      obtain ⟨z₁, hz₁, k₁⟩ := hc.exists_evaluation_reindex hd'
      obtain ⟨z₂, hz₂, k₂⟩ := h3 hd' hl' hm
      obtain ⟨z₃, hz₃, k₃⟩ := h6.exists_evaluation_eq hl hl'
      have h7 : ⋃ j, ((a (some j)).trans b'.symm).target = univ := eq_univ_of_forall fun x => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (h2.target_eq.le (b'.map_source (h2.source_eq.ge trivial)))
        exact mem_iUnion.2 ⟨j, h2.source_eq.ge trivial, hj⟩
      obtain ⟨z₄, hz₄, k₄⟩ := ih (Q := R') hS' (fun i j hij =>
        ((hd ((Option.some_injective α).ne hij)).preimage b').mono inter_subset_right
          inter_subset_right) h7 hm
      refine ⟨fun p q => z₁ p q * (z₂ (fun x => p (optionProdEquiv.symm x))
        (fun y => q (optionProdEquiv.symm y)) * (z₃ (fun x => p (none, x)) (fun y => q (none, y)) *
          z₄ (fun x => p (some x.1, x.2)) fun y => q (some y.1, y.2))), fun p q => by simp [*],
        fun {p q χ φ} hχ hφ => (k₁ hχ hφ).trans ?_⟩
      have e₂ := k₂ (p := fun x => p (optionProdEquiv.symm x))
        (q := fun y => q (optionProdEquiv.symm y)) (a := fun x => χ (optionProdEquiv.symm x))
        (φ := fun y => φ (optionProdEquiv.symm y)) (fun x => hχ _) fun y => hφ _
      have e₃ := k₃ (p := fun x => p (none, x)) (q := fun y => q (none, y))
        (a := fun x => χ (none, x)) (φ := fun y => φ (none, y)) (fun x => hχ (none, x))
        fun y => hφ (none, y)
      have e₄ := k₄ (p := fun x => p (some x.1, x.2)) (q := fun y => q (some y.1, y.2))
        (χ := fun x => χ (some x.1, x.2)) (φ := fun y => φ (some y.1, y.2))
        (fun x => hχ (some x.1, x.2)) fun y => hφ (some y.1, y.2)
      rw [mul_assoc]
      refine congrArg _ (e₂.trans ?_)
      rw [mul_assoc, Fintype.prod_option, mul_mul_mul_comm]
      exact congrArg _ (congrArg₂ _ e₃ e₄)

/-- The same for families of slices which are equal to those of the pieces, not by definition. -/
private theorem exists_evaluation_eq_prod_of_heq (hl : IsCount L r₀ r₀' l) {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I] {V : I × ι → FloerSlice} {V' : I × κ → FloerSlice}
    (hV : V = fun x => P x.2) (hV' : V' = fun y => P' y.2) {Q : Bordism V V'}
    {f : ∀ (_ : I) i, OpenPartialHomeomorph (ℝ × (datum (P i)).Slice) Q.Space}
    {f' : ∀ (_ : I) k, OpenPartialHomeomorph (ℝ × (datum (P' k)).Slice) Q.Space}
    {a : I → OpenPartialHomeomorph L.Space Q.Space} {S : I → L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {r r' c}
    (h : ∀ i, L.IsPiece Q (f i) (f' i) (a i) (S i)) (hf : ∀ i x, HEq (f i x) (Q.incoming (i, x)))
    (hf' : ∀ i y, HEq (f' i y) (Q.outgoing (i, y)))
    (hd : Pairwise fun i j => Disjoint (a i).target (a j).target) (hU : ⋃ i, (a i).target = univ)
    (hc : IsCount Q r r' c) :
    ∃ z : (I × ι → ZMod 2) → (I × κ → ZMod 2) → ℂ, (∀ p q, z p q ≠ 0) ∧
      ∀ {p q} {χ : ∀ x, (V x).Generator → ℂ} {φ : ∀ y, (V' y).Generator → ℂ}
        {χ' : ∀ (_ : I) x, (P x).Generator → ℂ} {φ' : ∀ (_ : I) y, (P' y).Generator → ℂ},
        (∀ i x, HEq (χ (i, x)) (χ' i x)) → (∀ i y, HEq (φ (i, y)) (φ' i y)) →
        (∀ x, (V x).IsCycle (p x) (χ x)) → (∀ y, (V' y).IsCocycle (q y) (φ y)) →
          evaluation c.complex χ φ = z p q * ∏ i, evaluation l.complex (χ' i) (φ' i) := by
  subst hV hV'
  obtain rfl : f = fun i x => Q.incoming (i, x) :=
    funext fun i => funext fun x => eq_of_heq (hf i x)
  obtain rfl : f' = fun i y => Q.outgoing (i, y) :=
    funext fun i => funext fun y => eq_of_heq (hf' i y)
  obtain ⟨z, hz, h1⟩ := hl.exists_evaluation_eq_prod I h hd hU hc
  refine ⟨z, hz, fun {p q χ φ χ' φ'} e e' hχ hφ => ?_⟩
  obtain rfl : χ' = fun i x => χ (i, x) := funext fun i => funext fun x => (eq_of_heq (e i x)).symm
  obtain rfl : φ' = fun i y => φ (i, y) := funext fun i => funext fun y => (eq_of_heq (e' i y)).symm
  exact h1 hχ hφ

end Pieces

/-- **Copies of a bordism**: the numbers of solutions are products. -/
theorem IsCopies.exists_evaluation_eq {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {H K : FloerSlice}
    {Q : Bordism (Sum.elim (fun _ : I => H) noSlice) (Sum.elim (fun _ : I => H) fun _ : I => K)}
    {L : Bordism (Sum.elim (fun _ : Unit => H) noSlice)
      (Sum.elim (fun _ : Unit => H) fun _ : Unit => K)} {a S} (hQ : Q.IsCopies L a S) {r r' c}
    (hc : IsCount Q r r' c) {r₀ r₀' l} (hl : IsCount L r₀ r₀' l) :
    ∃ z : (I → ZMod 2) → (I → ZMod 2) → (I → ZMod 2) → ℂ, (∀ p q s, z p q s ≠ 0) ∧
      ∀ {p q s} {χ η : I → H.Generator → ℂ} {ψ : I → K.Generator → ℂ},
        (∀ i, H.IsCycle (p i) (χ i)) → (∀ i, H.IsCocycle (q i) (η i)) →
          (∀ i, K.IsCocycle (s i) (ψ i)) →
            evaluation c.complex (Sum.rec χ isEmptyElim) (Sum.rec η ψ) = z p q s * ∏ i,
              evaluation l.complex (Sum.rec (fun _ => χ i) isEmptyElim)
                (Sum.rec (fun _ => η i) fun _ => ψ i) := by
  have : Nonempty L.Space := by
    obtain ⟨y⟩ : Nonempty H.datum.Slice := inferInstance
    exact ⟨L.incoming (.inl ()) (0, y)⟩
  let g : I × (Unit ⊕ Empty) ≃ I ⊕ Empty := (Equiv.prodSumDistrib I Unit Empty).trans
    (.sumCongr (.prodUnique I Unit) (.prodEmpty I))
  let g' : I × (Unit ⊕ Unit) ≃ I ⊕ I := (Equiv.prodSumDistrib I Unit Unit).trans
    (.sumCongr (.prodUnique I Unit) (.prodUnique I Unit))
  obtain ⟨t, ht⟩ := Countable.exists_injective_nat (I × (Unit ⊕ Empty))
  obtain ⟨t', ht'⟩ := Countable.exists_injective_nat (I × (Unit ⊕ Unit))
  obtain ⟨d, hd⟩ := (Q.reindex g g').exists_isCount ht ht'
  obtain ⟨z₁, hz₁, h1⟩ := hc.exists_evaluation_reindex hd
  obtain ⟨z₂, hz₂, h2⟩ := exists_evaluation_eq_prod_of_heq hl (Q := Q.reindex g g')
    (funext fun ⟨i, x⟩ => by rcases x with x | x; exacts [rfl, x.elim])
    (funext fun ⟨i, y⟩ => by rcases y with y | y <;> rfl) (fun i => (hQ.isPiece i).reindex g g')
    (fun i x => by rcases x with x | x; exacts [.rfl, x.elim])
    (fun i y => by rcases y with y | y <;> exact .rfl) hQ.disjoint hQ.iUnion_target hd
  refine ⟨fun p q s => z₁ (Sum.elim p isEmptyElim) (Sum.elim q s) *
    z₂ (fun x => Sum.elim p isEmptyElim (g x)) fun y => Sum.elim q s (g' y), fun p q s => by
      simp [*], fun {p q s χ η ψ} hχ hη hψ => ?_⟩
  have h3 : ∀ i, (Sum.elim (fun _ : I => H) noSlice i).IsCycle (Sum.elim p isEmptyElim i)
      ((Sum.rec χ isEmptyElim : ∀ i, (Sum.elim (fun _ : I => H) noSlice i).Generator → ℂ) i) :=
    Sum.rec hχ isEmptyElim
  have h4 : ∀ k, (Sum.elim (fun _ : I => H) (fun _ : I => K) k).IsCocycle (Sum.elim q s k)
      ((Sum.rec η ψ : ∀ k, (Sum.elim (fun _ : I => H) (fun _ : I => K) k).Generator → ℂ) k) :=
    Sum.rec hη hψ
  refine (h1 h3 h4).trans ?_
  rw [mul_assoc]
  refine congrArg _ (h2 (fun i x => ?_) (fun i y => ?_) (fun x => h3 (g x)) fun y => h4 (g' y))
  · rcases x with x | x
    exacts [.rfl, x.elim]
  · rcases y with y | y <;> exact .rfl

end Bordism

end FurtherProofs.Orbifold
