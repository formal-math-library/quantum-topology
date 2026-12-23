/-
Elimination of variables by a first factor.
-/
import Canon.Lemmas.FoamCategories.Comparison.FactorLists
import Canon.Lemmas.FoamCategories.Comparison.MarkExclusion

/-!
# Elimination of variables

A first factor whose right entries are variables, up to a triangular change, can be left out by
substituting for these variables.

* `FoamCat.ColouredKR.exists_triangular`: a triangular system is exact and generates the kernel
  of a substitution.
* `FoamCat.ColouredKR.sameTotal_eliminate`: **the elimination**.
-/

namespace FoamCat.ColouredKR

open MvPolynomial Koszul

variable {k σ τ : Type} [CommRing k] {c : ℕ}

/-- Homomorphisms that agree on some variables agree on the polynomials in them. -/
theorem algHom_congr_of_mem_supported {A : Type} [CommRing A] [Algebra k A] {s : Set σ}
    (f g : MvPolynomial σ k →ₐ[k] A) (h : ∀ v ∈ s, f (X v) = g (X v)) {p : MvPolynomial σ k}
    (hp : p ∈ supported k s) : f p = g p := by
  refine Algebra.adjoin_induction (p := fun x _ => f x = g x) ?_ (fun r => ?_)
    (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy])
    (fun x y _ _ hx hy => by rw [map_mul, map_mul, hx, hy]) hp
  · rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  · rw [AlgHom.commutes, AlgHom.commutes]

/-- **A triangular system.**  Variables plus polynomials in the variables before them and in others
generate the kernel of a substitution for these variables, and are exact. -/
theorem exists_triangular {wt : τ → ℤ} (e : Fin c → ℤ) (g : Fin c → MvPolynomial (τ ⊕ Fin c) k)
    (hg : ∀ j, g j ∈ supported k (Set.range Sum.inl ∪ Sum.inr '' {i | i < j}))
    (hgd : ∀ j, IsWeightedHomogeneous (Sum.elim wt e) (g j) (e j)) :
    ∃ q : Fin c → MvPolynomial τ k, (∀ j, IsWeightedHomogeneous wt (q j) (e j)) ∧
      RingHom.ker (aeval (Sum.elim X q) :
        MvPolynomial (τ ⊕ Fin c) k →ₐ[k] MvPolynomial τ k).toRingHom =
        Ideal.span (Set.range fun j => X (Sum.inr j) + g j) ∧
      IsExact fun j => X (Sum.inr j) + g j := by
  classical
  -- the solution
  obtain ⟨q, hqd, hq⟩ : ∃ q : Fin c → MvPolynomial τ k,
      (∀ j, IsWeightedHomogeneous wt (q j) (e j)) ∧
        ∀ j, q j = -aeval (Sum.elim X q) (g j) := by
    suffices H : ∀ m, ∃ q : Fin c → MvPolynomial τ k,
        (∀ j, IsWeightedHomogeneous wt (q j) (e j)) ∧
          ∀ j : Fin c, (j : ℕ) < m → q j = -aeval (Sum.elim X q) (g j) by
      obtain ⟨q, hqd, hq⟩ := H c
      exact ⟨q, hqd, fun j => hq j j.isLt⟩
    intro m
    induction m with
    | zero => exact ⟨0, fun j => isWeightedHomogeneous_zero k _ _, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨q, hqd, hq⟩ := ih
      by_cases hm : m < c
      swap
      · exact ⟨q, hqd, fun j _ => hq j (by omega)⟩
      let v := -aeval (Sum.elim X q) (g ⟨m, hm⟩)
      have hvd : IsWeightedHomogeneous wt v (e ⟨m, hm⟩) := by
        refine (isWeightedHomogeneous_aeval (fun u => ?_) (hgd ⟨m, hm⟩)).neg
        rcases u with u | u
        · exact isWeightedHomogeneous_X k wt u
        · exact hqd u
      have hsame : ∀ j : Fin c, (j : ℕ) ≤ m →
          aeval (Sum.elim X (Function.update q ⟨m, hm⟩ v)) (g j) = aeval (Sum.elim X q) (g j) :=
        fun j hj => by
          refine algHom_congr_of_mem_supported _ _ ?_ (hg j)
          rintro _ (⟨u, rfl⟩ | ⟨i, hi, rfl⟩)
          · rw [aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inl]
          · have hne : i ≠ ⟨m, hm⟩ := fun h => by
              have h' := Fin.lt_def.1 hi
              rw [h] at h'
              exact absurd h' (Nat.not_lt.2 hj)
            rw [aeval_X, aeval_X, Sum.elim_inr, Sum.elim_inr, Function.update_of_ne hne]
      refine ⟨Function.update q ⟨m, hm⟩ v, fun j => ?_, fun j hj => ?_⟩
      · by_cases hjm : j = ⟨m, hm⟩
        · subst hjm
          rw [Function.update_self]
          exact hvd
        · rw [Function.update_of_ne hjm]
          exact hqd j
      · rw [hsame j (by omega)]
        by_cases hjm : j = ⟨m, hm⟩
        · subst hjm
          rw [Function.update_self]
        · rw [Function.update_of_ne hjm]
          exact hq j (by have := Fin.val_ne_of_ne hjm; simp only at this; omega)
  let ι : MvPolynomial τ k →ₐ[k] MvPolynomial (τ ⊕ Fin c) k := rename Sum.inl
  let ψ : MvPolynomial (τ ⊕ Fin c) k →ₐ[k] MvPolynomial τ k := aeval (Sum.elim X q)
  let b : Fin c → MvPolynomial (τ ⊕ Fin c) k := fun j => X (Sum.inr j) + g j
  let b' : Fin c → MvPolynomial (τ ⊕ Fin c) k := fun j => X (Sum.inr j) - ι (q j)
  have hsec : ∀ p, ψ (ι p) = p := fun p => by
    change aeval (Sum.elim X q) (rename Sum.inl p) = p
    rw [aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply]
  -- the two systems differ by combinations of the members before
  have hdiff : ∀ j, b j - b' j ∈ Ideal.span (b' '' {i | i < j}) := fun j => by
    rw [show b j - b' j = g j - ι (ψ (g j)) by
      simp only [b, b']
      rw [hq j, map_neg]
      ring]
    let J := Ideal.span (b' '' {i | i < j})
    refine Ideal.Quotient.eq.1 (algHom_congr_of_mem_supported (Ideal.Quotient.mkₐ k J)
      ((Ideal.Quotient.mkₐ k J).comp (ι.comp ψ)) ?_ (hg j))
    rintro _ (⟨u, rfl⟩ | ⟨i, hi, rfl⟩)
    · simp [ι, ψ]
    · refine Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, hi, ?_⟩)
      simp [b', ι, ψ]
  have hspan : ∀ j, Ideal.span (b '' {i | i < j}) = Ideal.span (b' '' {i | i < j}) := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      have hle : ∀ i, i < j → Ideal.span (b' '' {l | l < i}) ≤ Ideal.span (b' '' {l | l < j}) :=
        fun i hi => Ideal.span_mono (Set.image_mono fun l (hl : l < i) => hl.trans hi)
      refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le] <;> rintro _ ⟨i, hi, rfl⟩
      · rw [← sub_add_cancel (b i) (b' i)]
        exact add_mem (hle i hi (hdiff i)) (Ideal.subset_span ⟨i, hi, rfl⟩)
      · rw [show b' i = b i - (b i - b' i) by ring]
        refine sub_mem (Ideal.subset_span ⟨i, hi, rfl⟩) ?_
        have h := hdiff i
        rw [← ih i hi] at h
        exact Ideal.span_mono (Set.image_mono fun l (hl : l < i) => hl.trans hi) h
  refine ⟨q, hqd, ?_, ?_⟩
  · rw [ker_eq_span_of_section ψ ι hsec]
    have hall : Ideal.span (Set.range b) = Ideal.span (Set.range b') := by
      refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le] <;> rintro _ ⟨i, rfl⟩
      · rw [← sub_add_cancel (b i) (b' i)]
        exact add_mem (Ideal.span_mono (Set.image_subset_range _ _) (hdiff i))
          (Ideal.subset_span ⟨i, rfl⟩)
      · rw [show b' i = b i - (b i - b' i) by ring]
        refine sub_mem (Ideal.subset_span ⟨i, rfl⟩) ?_
        have h := hdiff i
        rw [← hspan] at h
        exact Ideal.span_mono (Set.image_subset_range _ _) h
    rw [hall]
    refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le] <;> rintro _ ⟨v, rfl⟩
    · rcases v with u | i
      · simp [ι, ψ]
      · exact Ideal.subset_span ⟨i, by simp [b', ι, ψ]⟩
    · exact Ideal.subset_span ⟨Sum.inr v, by simp [b', ι, ψ]⟩
  · refine fun x h₀ hx =>
      exists_lowering_eq b (fun j => (j : ℕ)) Fin.val_injective ?_ x h₀ hx
    intro r p hp
    have hr : {s : Fin c | (s : ℕ) < (r : ℕ)} = {s | s < r} := rfl
    rw [hr, hspan] at hp ⊢
    have h := mem_span_of_linear (z := fun i : Fin c => (Sum.inr i : τ ⊕ Fin c))
      Sum.inr_injective (g := fun i => ι (q i)) (fun i => ?_) (G := ∅) (Set.empty_subset _) r p
    · rw [Set.empty_union] at h
      refine h ?_
      rw [show (X (Sum.inr r) - ι (q r)) = b r - (b r - b' r) by simp only [b']; ring, sub_mul]
      exact sub_mem hp (Ideal.mul_mem_right _ _ (hdiff r))
    · rw [supported_eq_range_rename, AlgHom.mem_range]
      refine ⟨rename (fun u => ⟨Sum.inl u, fun ⟨l, hl⟩ => Sum.inr_ne_inl hl⟩) (q i), ?_⟩
      rw [rename_rename]
      rfl

variable {wt : σ → ℤ} {wt' : τ → ℤ} {γ : ℤ}

/-- **The elimination**: a first factor with exact right entries that generate the kernel of a
surjection is left out along it. -/
theorem sameTotal_eliminate {G : Factor k σ} {L : List (Factor k σ)}
    {a b : Fin c → MvPolynomial σ k} {e : G.Gen ≃ Finset (Fin c)}
    (h : IsKoszulHead (listFamily (G :: L)) a b e) (hexact : IsExact b)
    (hq : G.qDegree (e.symm ∅) = 0) (ψ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hψ : Function.Surjective ψ) (hker : RingHom.ker ψ.toRingHom = Ideal.span (Set.range b))
    (hdeg : ∀ p j, IsWeightedHomogeneous wt p j → IsWeightedHomogeneous wt' (ψ p) j) :
    SameTotal wt wt' γ (listFamily (G :: L))
      (listFamily (L.map (Factor.map · ψ.toRingHom))) :=
  SameTotal.trans (fun hT => transfer_elimination hT h hexact hq ψ hψ hker hdeg)
    (sameTotal_congr (by simp) fun i => List.getElem_map _)

end FoamCat.ColouredKR
