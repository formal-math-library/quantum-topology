import Canon.Lemmas.Cluster.Graded

/-!
# Terms of lowest degree in a quantum torus

The monomials of a quantum seed have a degree in a partially ordered group.  An element of the
quantum torus may be a multiple of one monomial up to monomials of larger degree; such lowest terms
multiply and divide.

## Main statements

* `FurtherTheorems.QuantumDouble.HasLowestTerm.eq`: an element has one lowest term.
* `FurtherTheorems.QuantumDouble.HasLowestTerm.mul`, `HasLowestTerm.of_mul`: products and quotients.
* `FurtherTheorems.QuantumDouble.exists_hasLowestTerm_sum`: in a total order a sum of elements with
  different lowest terms has one of them.
-/

open Cluster Cluster.QuantumSeed

namespace FurtherTheorems.QuantumDouble

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {S : QuantumSeed v F ex}

section Partial

variable {Γ : Type*} [AddCommGroup Γ] [PartialOrder Γ] {d : (ι → ℤ) →+ Γ} {x y : F} {c e : k}
  {α β γ : ι → ℤ}

/-- The element `x` is the multiple by `c` of the monomial of `α` up to monomials of larger
degree. -/
def HasLowestTerm (S : QuantumSeed v F ex) (d : (ι → ℤ) →+ Γ) (x : F) (c : k) (α : ι → ℤ) : Prop :=
  x - c • S.M α ∈ S.Mspan {β | d α < d β}

/-- A monomial is its own lowest term. -/
theorem hasLowestTerm_M (S : QuantumSeed v F ex) (d : (ι → ℤ) →+ Γ) (α : ι → ℤ) :
    HasLowestTerm S d (S.M α) 1 α := by
  simp [HasLowestTerm]

/-- Elements with a lowest term have no monomials of smaller degree. -/
theorem HasLowestTerm.mem (h : HasLowestTerm S d x c α) : x ∈ S.Mspan {β | d α ≤ d β} := by
  have h1 : x = (x - c • S.M α) + c • S.M α := (sub_add_cancel _ _).symm
  rw [h1]
  exact Submodule.add_mem _ (S.Mspan_mono (fun β hβ => le_of_lt hβ) h)
    (Submodule.smul_mem _ _ (S.M_mem_Mspan le_rfl))

/-- Elements whose lowest term has a degree larger than that of `β` have only such monomials. -/
theorem HasLowestTerm.mem_of_lt (h : HasLowestTerm S d x c α) (hβ : d β < d α) :
    x ∈ S.Mspan {a | d β < d a} :=
  S.Mspan_mono (fun _ ha => hβ.trans_le ha) h.mem

/-- The lowest term of a multiple. -/
theorem HasLowestTerm.smul (hx : HasLowestTerm S d x c α) (e : k) :
    HasLowestTerm S d (e • x) (e * c) α := by
  rw [HasLowestTerm, mul_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ hx

/-- Monomials of larger degree do not change a lowest term. -/
theorem HasLowestTerm.add (hx : HasLowestTerm S d x c α) (hy : y ∈ S.Mspan {β | d α < d β}) :
    HasLowestTerm S d (x + y) c α := by
  rw [HasLowestTerm, add_sub_right_comm]
  exact Submodule.add_mem _ hx hy

/-- A multiple of a monomial that is a combination of others vanishes. -/
theorem eq_zero_of_smul_M_mem {C : Set (ι → ℤ)} (h : c • S.M α ∈ S.Mspan C) (hα : α ∉ C) :
    c = 0 :=
  (S.smul_eq_zero_iff c (S.M_ne_zero α)).1 (S.Mspan_disjoint (Set.disjoint_singleton_left.2 hα)
    (Submodule.smul_mem _ _ (S.M_mem_Mspan rfl)) h)

/-- An element has only one lowest term. -/
theorem HasLowestTerm.eq (hx : HasLowestTerm S d x c α) (hy : HasLowestTerm S d x e β)
    (hc : c ≠ 0) (he : e ≠ 0) : α = β ∧ c = e := by
  have key : ∀ {c e : k} {α β : ι → ℤ}, HasLowestTerm S d x c α → HasLowestTerm S d x e β →
      c ≠ 0 → α = β ∨ d β < d α := by
    intro c e α β hx hy hc
    by_contra h
    refine hc (eq_zero_of_smul_M_mem (S := S) (α := α)
      (C := {β} ∪ {a | d β < d a} ∪ {a | d α < d a}) ?_ (by simpa using h))
    have h1 : c • S.M α = e • S.M β + (x - e • S.M β) - (x - c • S.M α) := by abel
    rw [h1]
    exact Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (S.M_mem_Mspan (.inl (.inl rfl))))
      (S.Mspan_mono (fun a ha => .inl (.inr ha)) hy)) (S.Mspan_mono (fun a ha => .inr ha) hx)
  obtain rfl : α = β := (key hx hy hc).elim id fun h => (key hy hx he).elim Eq.symm fun h' =>
    absurd h' h.asymm
  refine ⟨rfl, sub_eq_zero.1 (eq_zero_of_smul_M_mem (S := S) (α := α) (C := {a | d α < d a}) ?_
    (lt_irrefl _))⟩
  have h1 : (c - e) • S.M α = (x - e • S.M α) - (x - c • S.M α) := by
    rw [sub_smul]
    abel
  rw [h1]
  exact Submodule.sub_mem _ hy hx

variable [IsOrderedAddMonoid Γ]

/-- Lowest terms multiply. -/
theorem HasLowestTerm.mul (hx : HasLowestTerm S d x c α) (hy : HasLowestTerm S d y e β) :
    HasLowestTerm S d (x * y) (c * e * (v ^ S.form α β : kˣ)) (α + β) := by
  have h1 : x * y - (c * e * (v ^ S.form α β : kˣ)) • S.M (α + β) =
      (x - c • S.M α) * y + c • S.M α * (y - e • S.M β) := by
    rw [sub_mul, mul_sub, smul_mul_smul_comm, S.M_mul_M, Units.smul_def, smul_smul]
    abel
  rw [HasLowestTerm, h1]
  refine Submodule.add_mem _ (S.mul_mem_Mspan_of hx hy.mem fun a ha b hb => ?_)
    (S.mul_mem_Mspan_of (Submodule.smul_mem _ _ (S.M_mem_Mspan (Set.mem_singleton α))) hy
      fun a ha b hb => ?_)
  · simpa only [Set.mem_ofPred_eq, map_add] using add_lt_add_of_lt_of_le ha hb
  · rw [Set.mem_singleton_iff.1 ha]
    simpa only [Set.mem_ofPred_eq, map_add, add_lt_add_iff_left] using hb

/-- If the product with an element whose lowest term is the monomial of `β` has no monomials of
degree smaller than that of `γ`, then the factor has none of degree smaller than that of `γ - β`. -/
theorem HasLowestTerm.mem_of_mul (hy : HasLowestTerm S d y 1 β) (hx : x ∈ S.torus)
    (hxy : x * y ∈ S.Mspan {a | d γ ≤ d a}) : x ∈ S.Mspan {a | d (γ - β) ≤ d a} := by
  classical
  have key : ∀ s : Finset (ι → ℤ), (∀ a ∈ s, ¬ d (γ - β) ≤ d a) → ∀ x ∈ S.Mspan s,
      x * y ∈ S.Mspan {a | d γ ≤ d a} → x = 0 := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs x hx hxy
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simpa [S.Mspan_empty] using hx
      obtain ⟨a₀, ha₀, hmin⟩ := s.exists_minimalFor d hne
      obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := S.exists_add_of_mem_Mspan {a | d a = d a₀} hx
      have hx₀' := S.Mspan_mono Set.inter_subset_right hx₀
      have h0 : x₀ * S.M β ∈ S.Mspan {a | d a = d a₀ + d β} :=
        S.mul_mem_Mspan_of hx₀' (S.M_mem_Mspan (Set.mem_singleton β)) fun a ha b hb => by
          rw [Set.mem_singleton_iff.1 hb]
          exact (map_add d a β).trans (congrArg (· + d β) ha)
      have h1 : x₀ * (y - S.M β) + x₁ * y ∈ S.Mspan {a | d a = d a₀ + d β}ᶜ := by
        refine Submodule.add_mem _ (S.mul_mem_Mspan_of hx₀' (by simpa [HasLowestTerm] using hy)
          fun a ha b hb h => ?_) (S.mul_mem_Mspan_of hx₁ hy.mem fun a ha b hb h => ?_)
        · have h2 : d a + d b = d a₀ + d β := (map_add d a b).symm.trans h
          rw [show d a = d a₀ from ha, add_left_cancel_iff] at h2
          exact (ne_of_gt hb) h2
        · have h2 : d a + d b = d a₀ + d β := (map_add d a b).symm.trans h
          have h3 : d a ≤ d a₀ := le_of_add_le_add_right ((add_le_add le_rfl hb).trans_eq h2)
          exact ha.2 (h3.antisymm (hmin ha.1 h3))
      have h2 := (S.mem_of_add_mem disjoint_compl_right h0 h1 (A := {a | d γ ≤ d a}) (by
        rwa [← add_assoc, ← mul_add, add_sub_cancel, ← add_mul])).1
      have h3 : x₀ * S.M β = 0 := S.Mspan_disjoint (Set.disjoint_left.2 fun a ha hb =>
        hs a₀ ha₀ <| by
          rw [map_sub, sub_le_iff_le_add]
          exact hb.trans_eq ha) h0 h2
      obtain rfl : x₀ = 0 := (mul_eq_zero.1 h3).resolve_right (S.M_ne_zero β)
      rw [zero_add] at hxy ⊢
      refine ih (s.filter fun a => d a ≠ d a₀) (Finset.filter_ssubset.2 ⟨a₀, ha₀, by simp⟩)
        (fun a ha => hs a (Finset.mem_filter.1 ha).1) x₁ (S.Mspan_mono (fun a ha => ?_) hx₁) hxy
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ha)
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ :=
    S.exists_add_of_mem_Mspan {a | d (γ - β) ≤ d a} (S.mem_torus_iff.1 hx)
  have hx₁' := S.Mspan_mono Set.inter_subset_right hx₁
  obtain ⟨s, hs, hxs⟩ := S.exists_finset_of_mem_Mspan hx₂
  rw [key s (fun a ha => (hs ha).2) x₂ hxs, add_zero]
  · exact hx₁'
  · rw [show x₂ * y = (x₁ + x₂) * y - x₁ * y by rw [add_mul, add_sub_cancel_left]]
    refine Submodule.sub_mem _ hxy (S.mul_mem_Mspan_of hx₁' hy.mem fun a ha b hb => ?_)
    have h := add_le_add ha hb
    rwa [← map_add, sub_add_cancel, ← map_add] at h

/-- Lowest terms divide. -/
theorem HasLowestTerm.of_mul (hy : HasLowestTerm S d y 1 β) (hx : x ∈ S.torus)
    (hxy : HasLowestTerm S d (x * y) e γ) :
    HasLowestTerm S d x (e * (v ^ (-S.form γ β) : kˣ)) (γ - β) := by
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ :=
    S.exists_add_of_mem_Mspan {a | d a = d (γ - β)} (hy.mem_of_mul hx hxy.mem)
  have hx₀' := S.Mspan_mono Set.inter_subset_right hx₀
  have hx₁' : x₁ ∈ S.Mspan {a | d (γ - β) < d a} :=
    S.Mspan_mono (fun a ha => lt_of_le_of_ne ha.1 (Ne.symm ha.2)) hx₁
  have h0 : x₀ * S.M β - e • S.M γ ∈ S.Mspan {a | d a = d γ} :=
    Submodule.sub_mem _ (S.mul_mem_Mspan_of hx₀' (S.M_mem_Mspan (Set.mem_singleton β))
      fun a ha b hb => by
        rw [Set.mem_singleton_iff.1 hb]
        exact (map_add d a β).trans ((congrArg (· + d β) ha).trans (by simp)))
      (Submodule.smul_mem _ _ (S.M_mem_Mspan rfl))
  have h1 : x₀ * S.M β - e • S.M γ ∈ S.Mspan {a | d γ < d a} := by
    have h : x₀ * S.M β - e • S.M γ =
        (x₀ + x₁) * y - e • S.M γ - (x₀ * (y - S.M β) + x₁ * y) := by
      rw [add_mul, mul_sub]
      abel
    rw [h]
    refine Submodule.sub_mem _ hxy (Submodule.add_mem _
      (S.mul_mem_Mspan_of hx₀' (by simpa [HasLowestTerm] using hy) fun a ha b hb => ?_)
      (S.mul_mem_Mspan_of hx₁' hy.mem fun a ha b hb => ?_))
    · have h := add_lt_add_of_le_of_lt (le_of_eq ha.symm) hb
      rwa [← map_add, sub_add_cancel, ← map_add] at h
    · have h := add_lt_add_of_lt_of_le ha hb
      rwa [← map_add, sub_add_cancel, ← map_add] at h
  have h2 : x₀ * S.M β = e • S.M γ := sub_eq_zero.1 (S.Mspan_disjoint
    (Set.disjoint_left.2 fun a ha hb => (ne_of_gt hb) ha) h0 h1)
  have h3 : x₀ = (e * (v ^ (-S.form γ β) : kˣ)) • S.M (γ - β) := by
    rw [← mul_left_inj' (S.M_ne_zero β), h2, smul_mul_assoc, S.M_mul_M, Units.smul_def, smul_smul,
      mul_assoc, ← Units.val_mul, ← zpow_add, S.form_sub_left, S.form_self, sub_zero,
      neg_add_cancel, zpow_zero, Units.val_one, mul_one, sub_add_cancel]
  rw [HasLowestTerm, h3, add_sub_cancel_left]
  exact hx₁'

end Partial

section Total

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] {d : (ι → ℤ) →+ Γ}

/-- In a total order a sum of elements with different lowest terms has one of them. -/
theorem exists_hasLowestTerm_sum (hd : Function.Injective d) {σ : Type*} {s : Finset σ}
    (hs : s.Nonempty) {x : σ → F} {c : σ → k} {α : σ → ι → ℤ} (hα : Set.InjOn α s)
    (hx : ∀ i ∈ s, HasLowestTerm S d (x i) (c i) (α i)) :
    ∃ i ∈ s, HasLowestTerm S d (∑ j ∈ s, x j) (c i) (α i) := by
  classical
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun i => d (α i)) hs
  refine ⟨i, hi, ?_⟩
  rw [HasLowestTerm, ← Finset.add_sum_erase s x hi, add_sub_right_comm]
  refine Submodule.add_mem _ (hx i hi) (Submodule.sum_mem _ fun j hj => ?_)
  obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
  have hlt : d (α i) < d (α j) :=
    lt_of_le_of_ne (hmin j hj) fun h => hji (hα hj hi (hd h).symm)
  exact S.Mspan_mono (fun a ha => hlt.trans_le ha) (hx j hj).mem

/-- In a total order every element that is not zero has a lowest term. -/
theorem exists_hasLowestTerm (hd : Function.Injective d) {C : Set (ι → ℤ)} {x : F}
    (hx : x ∈ S.Mspan C) (h0 : x ≠ 0) : ∃ α ∈ C, ∃ c : k, c ≠ 0 ∧ HasLowestTerm S d x c α := by
  rw [Mspan, Finsupp.mem_span_image_iff_linearCombination] at hx
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨a, ha, h⟩ := exists_hasLowestTerm_sum (S := S) hd (s := f.support)
    (Finsupp.support_nonempty_iff.2 fun h => h0 (by simp [h])) (x := fun a => f a • S.M a)
    (c := fun a => f a * 1) (α := id) (Set.injOn_id _) fun a _ => (hasLowestTerm_M S d a).smul _
  exact ⟨a, hf ha, f a, Finsupp.mem_support_iff.1 ha, by rwa [mul_one] at h⟩

end Total

end FurtherTheorems.QuantumDouble
