import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionExists

/-!
# The dimensions that belong to a position

A flag and the image of a matrix determine, at every point, numbers `a r`: the dimensions of the
subquotients of the flag modulo the image. We compute them for the flags in a fixed position.
-/

universe u

open CategoryTheory AlgebraicGeometry Module

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {T : Scheme.{u}} {m n : ℕ} {μ : Fin m → ℕ}

/-- The dimension of the fibre grows with the submodule. -/
theorem fibreRank_mono {t : T} {M M' : Submodule (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t)}
    (h : M ≤ M') : fibreRank M ≤ fibreRank M' :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

/-- The number of vectors in the first `r` blocks is the sum of the sizes of these blocks. -/
theorem card_filter_level (r : ℕ) :
    (Finset.univ.filter fun j : Σ r, Fin (μ r) => level j < r).card =
      ∑ s : Fin m, if s.1 < r then μ s else 0 := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  change ∑ j : Fin (μ s), (if s.1 < r then 1 else 0) = _
  split_ifs <;> simp

/-- The dimension of a step of a flag at a point. -/
theorem BundleFlag.fibreRank_step (V : BundleFlag n μ T) (t : T) (r : ℕ) :
    fibreRank (V.step t r) + ∑ s : Fin m, (if s.1 < r then μ s else 0) = n := by
  obtain ⟨b, hb⟩ := V.exists_basis_stalk t
  obtain ⟨b', hb'⟩ := exists_basis_comp (T.residue t).hom b
  have h : fibreRank (V.step t r) =
      (Finset.univ.filter fun j : Σ r, Fin (μ r) => ¬ level j < r).card := by
    have e : Submodule.span (T.residueField t) ((T.residue t ∘ ·) ''
        (V.step t r : Set (Fin n → T.presheaf.stalk t))) = Submodule.span (T.residueField t)
          (Set.range fun j : {j : Σ r, Fin (μ r) // ¬ level j < r} => b' j) := by
      rw [V.step_eq_flagStep hb]
      refine (flagStep_comp (T.residue t).hom level b r).trans ?_
      rw [← funext hb', flagStep]
      refine congrArg (Submodule.span _) (Set.ext fun v => ?_)
      simp
    rw [fibreRank, e, ← Fintype.card_subtype]
    exact finrank_span_eq_card (b'.linearIndependent.comp _ Subtype.val_injective)
  rw [h, ← card_filter_level, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    ← finrank_eq_card_basis b', finrank_fin_fun]

/-- From the number `m` on the steps of a flag are zero. -/
theorem BundleFlag.step_eq_bot (V : BundleFlag n μ T) (t : T) {r : ℕ} (hr : m ≤ r) :
    V.step t r = ⊥ := by
  obtain ⟨b, hb⟩ := V.exists_basis_stalk t
  rw [V.step_eq_flagStep hb, flagStep_eq_bot b hr]

/-- If the first `r` blocks are empty, then the step `r` is the whole module. -/
theorem BundleFlag.step_eq_top (V : BundleFlag n μ T) (t : T) {r : ℕ}
    (h : ∀ s : Fin m, s.1 < r → μ s = 0) : V.step t r = ⊤ := by
  obtain ⟨b, hb⟩ := V.exists_basis_stalk t
  have (j : Σ r, Fin (μ r)) : r ≤ level j := not_lt.1 fun hj => (h j.1 hj ▸ j.2).elim0
  rw [V.step_eq_flagStep hb, ← b.span_eq, ← Set.image_univ, flagStep]
  exact congrArg (fun s => Submodule.span _ (b '' s)) (Set.eq_univ_of_forall this)

/-- Of `2 m` numbers, the first `min r m` have the same sum as the first `r` in the first half. -/
theorem sum_ite_castAdd (a : Fin (m + m) → ℕ) (r : ℕ) :
    ∑ s : Fin (m + m), (if s.1 < min r m then a s else 0) =
      ∑ s : Fin m, if s.1 < r then a (Fin.castAdd m s) else 0 := by
  have h (s : Fin m) : ¬ (Fin.natAdd m s).1 < min r m := by
    rw [Fin.val_natAdd]
    omega
  have h' (s : Fin m) : (Fin.castAdd m s).1 < min r m ↔ s.1 < r := by
    rw [Fin.val_castAdd]
    omega
  simp only [Fin.sum_univ_add, h, h', if_false, Finset.sum_const_zero, add_zero]

/-- The position of a flag determines the dimensions of the sums. -/
theorem BundleFlag.InPosition.joinRank_add {μ' : Fin (m + m) → ℕ} {N : Type*}
    (hμ : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r) {V : BundleFlag n μ T}
    {W : BundleFlag n μ' T} (h : V.InPosition W) {X : Matrix (Fin n) N Γ(T, ⊤)} {t : T}
    (hX : W.step t m = columnSpan X t) (r : ℕ) : V.joinRank X r t +
      ∑ s : Fin m, (if s.1 < r then μ' (Fin.castAdd m s) else 0) = n := by
  have e : V.step t r ⊔ columnSpan X t = W.step t (min r m) := by
    rw [← hX]
    rcases le_total r m with hr | hr
    · rw [min_eq_left hr]
      exact le_antisymm (sup_le (h.le hμ t hr) (W.step_antitone t hr)) (h.step_le t r)
    · rw [min_eq_right hr, V.step_eq_bot t hr, bot_sup_eq]
  have h := W.fibreRank_step t (min r m)
  rwa [← e, sum_ite_castAdd] at h

/-- Every point has a position. -/
theorem BundleFlag.exists_position {N : Type*} (V : BundleFlag n μ T)
    (X : Matrix (Fin n) N Γ(T, ⊤)) (t : T) :
    ∃ a ≤ μ, ∀ r : ℕ, V.joinRank X r t + ∑ s : Fin m, (if s.1 < r then a s else 0) = n := by
  obtain ⟨P, hP⟩ := V.exists_finset_joinRank X t
  refine ⟨fun r => (P.filter (·.1 = r)).card, fun r => ?_, fun r => ?_⟩
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ P))).trans_eq
      (card_filter_fst r)
  · refine Eq.trans (congrArg (V.joinRank X r t + ·) ?_) (hP r)
    rw [Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.filter_filter]
    split_ifs with hs
    · exact congrArg Finset.card (Finset.filter_congr fun j _ =>
        ⟨fun h => ⟨(congrArg Fin.val h).trans_lt hs, h⟩, fun h => h.2⟩)
    · rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro j - ⟨h₁, rfl⟩
      exact hs h₁

/-- The position of a point is unique. -/
theorem eq_of_sum_ite_eq {a a' : Fin m → ℕ} (h : ∀ r ≤ m,
    ∑ s : Fin m, (if s.1 < r then a s else 0) = ∑ s : Fin m, if s.1 < r then a' s else 0) :
    a = a' := by
  funext r
  have := h (r + 1) r.2
  rw [sum_ite_lt_succ, sum_ite_lt_succ, h r r.2.le] at this
  exact Nat.add_left_cancel this

/-- For `m ≤ r` the sum of the first `r` of `m` numbers is the sum of all. -/
theorem sum_ite_of_le (a : Fin m → ℕ) {r : ℕ} (hr : m ≤ r) :
    ∑ s : Fin m, (if s.1 < r then a s else 0) = ∑ s, a s :=
  Finset.sum_congr rfl fun s _ => if_pos (s.2.trans_le hr)

end ComparisonTheorems.GeometricCanonicalBasis
