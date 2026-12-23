import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Level

/-!
# The weighted flag of a chain with values

A chain of subspaces from `⊥` to `⊤` with a decreasing list of values gives a weighted flag, and
the flags of one complete flag lie in one apartment.

* `GarsideBaxter.Orthoscheme.WeightedFlag.ofChain`: the flag of a chain with values.
* `GarsideBaxter.Orthoscheme.WeightedFlag.level_ofChain`: its levels.
* `GarsideBaxter.Orthoscheme.WeightedFlag.exists_basis_of_chain`: the basis of a complete flag.
-/

open Module Finset

namespace GarsideBaxter.Orthoscheme.WeightedFlag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {N : ℕ}

/-- The weighted flag of a chain `C` from `⊥` to `⊤` with the values `a`: the value of a vector
is the least `a i` with the vector outside `C i`. -/
noncomputable def ofChain (C : Fin (N + 1) → Submodule K V) (hbot : C 0 = ⊥)
    (htop : C (Fin.last N) = ⊤) (a : Fin N → ℝ) : WeightedFlag K V := by
  classical
  exact
  { toFun x := ({i | x ∉ C i.castSucc} : Finset (Fin N)).inf fun i => ((a i : ℝ) : WithTop ℝ)
    map_zero' := by simp
    map_ne_top' x hx := by
      rcases N with _ | N
      · refine absurd ((Submodule.mem_bot K).1 ?_) hx
        rw [← hbot, show (0 : Fin 1) = Fin.last 0 from rfl, htop]
        exact Submodule.mem_top
      · exact ne_top_of_le_ne_top WithTop.coe_ne_top
          (Finset.inf_le (b := (0 : Fin (N + 1))) (by simpa [hbot] using hx))
    min_le_map_add' x y := by
      refine Finset.le_inf fun i hi => ?_
      by_cases hxi : x ∈ C i.castSucc
      · refine min_le_of_right_le (Finset.inf_le (mem_filter.2 ⟨mem_univ i, fun hyi => ?_⟩))
        exact (mem_filter.1 hi).2 (add_mem hxi hyi)
      · exact min_le_of_left_le (Finset.inf_le (mem_filter.2 ⟨mem_univ i, hxi⟩))
    map_smul' c hc x := by simp [Submodule.smul_mem_iff _ hc] }

variable {C : Fin (N + 1) → Submodule K V} {hbot : C 0 = ⊥} {htop : C (Fin.last N) = ⊤}
  {a : Fin N → ℝ}

/-- The level of a chain with values at `s` is the intersection of the terms with values below
`s`. -/
theorem mem_level_ofChain {s : ℝ} {x : V} :
    x ∈ (ofChain C hbot htop a).level s ↔ ∀ i, a i < s → x ∈ C i.castSucc := by
  classical
  rw [mem_level, ofChain]
  simp only [Finset.le_inf_iff, mem_filter, mem_univ, true_and, WithTop.coe_le_coe]
  exact forall_congr' fun i =>
    ⟨fun h hs => by_contra fun hx => (h hx).not_gt hs, fun h hx => not_lt.1 fun hs => hx (h hs)⟩

/-- The number of the values that are at least `s`, as a place in the chain. -/
noncomputable def countAbove (a : Fin N → ℝ) (s : ℝ) : Fin (N + 1) :=
  ⟨#{i | s ≤ a i}, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ {i | s ≤ a i})⟩

/-- For decreasing values those at least `s` come first. -/
theorem le_apply_iff (ha : Antitone a) (s : ℝ) (i : Fin N) :
    s ≤ a i ↔ (i : ℕ) < countAbove a s := by
  have hdown : ∀ j k : Fin N, j ≤ k → s ≤ a k → s ≤ a j := fun j k h hk => hk.trans (ha h)
  constructor <;> intro h
  · have : Finset.Iic i ⊆ ({j | s ≤ a j} : Finset (Fin N)) := fun j hj =>
      mem_filter.2 ⟨mem_univ j, hdown j i (mem_Iic.1 hj) h⟩
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    exact Nat.lt_of_succ_le this
  · by_contra hi
    have hsub : ({j | s ≤ a j} : Finset (Fin N)) ⊆ Finset.Iio i := fun j hj =>
      mem_Iio.2 (not_le.1 fun hij => hi (hdown i j hij (mem_filter.1 hj).2))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    exact absurd h (not_lt.2 this)

/-- The levels of a monotone chain with decreasing values are terms of the chain. -/
theorem level_ofChain (hC : Monotone C) (ha : Antitone a) (s : ℝ) :
    (ofChain C hbot htop a).level s = C (countAbove a s) := by
  ext x
  rw [mem_level_ofChain]
  constructor
  · intro h
    by_cases hN : (countAbove a s : ℕ) < N
    · exact h ⟨_, hN⟩ (not_le.1 fun hle => lt_irrefl _ ((le_apply_iff ha s ⟨_, hN⟩).1 hle))
    · rw [show countAbove a s = Fin.last N from Fin.ext (by
        have := (countAbove a s).isLt; simp; omega), htop]
      exact Submodule.mem_top
  · intro h i hi
    exact hC (show countAbove a s ≤ i.castSucc from
      not_lt.1 fun hlt => hi.not_ge ((le_apply_iff ha s i).2 hlt)) h

variable [Finite V]

/-- A complete flag has an adapted basis: every flag of it with decreasing values is adapted to
this basis with these values. -/
theorem exists_basis_of_chain (hC : Monotone C) (hbot : C 0 = ⊥) (htop : C (Fin.last N) = ⊤)
    (hdim : ∀ k, finrank K (C k) = k) :
    ∃ b : Basis (Fin N) K V, ∀ a, Antitone a → (ofChain C hbot htop a).Adapted b a := by
  have hN : finrank K V = N := by
    rw [← finrank_top K V, ← htop, hdim, Fin.val_last]
  -- an adapted basis of the flag with the values `-i`
  let d : Fin N → ℝ := fun i => -(i : ℝ)
  have hd : Antitone d := fun i j h => neg_le_neg (Nat.cast_le.2 h)
  obtain ⟨b₀, c₀, -, h₀, -⟩ := exists_common_adapted (ofChain C hbot htop d) (ofChain C hbot htop d)
  obtain ⟨σ, hσ, hanti⟩ := h₀.exists_antitone
  let e : Fin (Fintype.card (Fin (finrank K V))) ≃ Fin N :=
    finCongr ((Fintype.card_fin _).trans hN)
  refine ⟨(b₀.reindex σ).reindex e, ?_⟩
  set b := (b₀.reindex σ).reindex e
  have hb : (ofChain C hbot htop d).Adapted b ((c₀ ∘ σ.symm) ∘ e.symm) := hσ.reindex e
  have hanti' : Antitone ((c₀ ∘ σ.symm) ∘ e.symm) := fun i j h => hanti h
  have hcount : ∀ s, countAbove ((c₀ ∘ σ.symm) ∘ e.symm) s = countAbove d s := fun s => by
    refine Fin.ext ?_
    change #{i | s ≤ ((c₀ ∘ σ.symm) ∘ e.symm) i} = (countAbove d s : ℕ)
    rw [← hb.finrank_level s, level_ofChain hC hd, hdim]
  have hfirst : ∀ k : Fin (N + 1), C k = Submodule.span K (b '' {i | (i : ℕ) < k}) := fun k => by
    have hk : countAbove d (1 / 2 - (k : ℕ)) = k := Fin.ext (by
      change #{i : Fin N | (1 / 2 - (k : ℕ) : ℝ) ≤ d i} = k
      have : univ.filter (fun i : Fin N => (1 / 2 - (k : ℕ) : ℝ) ≤ d i) =
          univ.filter fun i : Fin N => (i : ℕ) < k := by
        refine Finset.filter_congr fun i _ => ⟨fun h => ?_, fun h => ?_⟩
        · by_contra hlt
          have : ((k : ℕ) : ℝ) ≤ (i : ℕ) := Nat.cast_le.2 (not_lt.1 hlt)
          simp only [d] at h
          linarith
        · have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
          simp only [d]
          linarith
      rw [this, Fin.card_filter_val_lt]
      exact min_eq_right (Nat.le_of_lt_succ k.isLt))
    have hlev := hb.level_eq (1 / 2 - (k : ℕ))
    rw [level_ofChain hC hd, hk] at hlev
    rw [hlev]
    congr 2
    ext i
    simp only [Set.mem_ofPred_eq]
    rw [le_apply_iff hanti', hcount, hk]
  intro a ha
  have : ofChain C hbot htop a = ofBasis b a := eq_of_level_eq fun s => by
    rw [level_ofChain hC ha, (adapted_ofBasis b a).level_eq, hfirst]
    congr 2
    ext i
    exact (le_apply_iff ha s i).symm
  exact this ▸ adapted_ofBasis b a

end GarsideBaxter.Orthoscheme.WeightedFlag
