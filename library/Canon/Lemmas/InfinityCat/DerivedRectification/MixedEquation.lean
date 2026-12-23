import Canon.Lemmas.InfinityCat.DerivedRectification.FirstVertex

/-!
# The equation of the mixed cochains

The mixed cochains of chains of vertices satisfy the equation of a simplex of the differential
graded nerve in which the totalisation is one more, final, vertex.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

namespace InfinityCat.DerivedRectification

open DGNerve

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {A : Type u} [Category.{v} A] [Abelian A] {n l : ℕ}
  (σ : Simplex ℤ (ChainComplex A ℤ) n)

/-- The first end of a chain followed by its interior, continued by the first end. -/
def seq {α : Type*} {m : ℕ} (a : α) (c : Fin m → α) : ℕ → α
  | 0 => a
  | s + 1 => if h : s < m then c ⟨s, h⟩ else a

/-- The entries after the first one are those of the interior. -/
theorem seq_succ {α : Type*} {m : ℕ} (a : α) (c : Fin m → α) {s : ℕ} (h : s < m) :
    seq a c (s + 1) = c ⟨s, h⟩ := dif_pos h

/-- The sequence of a chain is increasing. -/
theorem isMonotoneUpTo_seq {m : ℕ} {a b : Fin (n + 1)} {c : Fin m → Fin (n + 1)}
    (h : IsChain a b c) : IsMonotoneUpTo (seq a c) m := by
  rintro (_ | i) (_ | j) hij hj
  · exact le_rfl
  · rw [seq_succ a c (by omega : j < m)]
    exact h.left_le _
  · omega
  · rw [seq_succ a c (by omega : i < m), seq_succ a c (by omega : j < m)]
    exact h.mono (Fin.mk_le_mk.2 (by omega))

/-- The sequence of a chain stays below its last end. -/
theorem seq_le {m : ℕ} {a b : Fin (n + 1)} {c : Fin m → Fin (n + 1)} (h : IsChain a b c) (s : ℕ) :
    seq a c s ≤ b := by
  cases s with
  | zero => exact h.le
  | succ s =>
    simp only [seq]
    split_ifs
    · exact h.le_right _
    · exact h.le

/-- Two families of cochains into a totalisation agree when their components do. -/
theorem cochain_ext {K : CochainComplex A ℤ} {d : ℤ} {z w : Cochain K (totalComplex σ) d}
    (h : ∀ (p q : ℤ) (hpq : p + d = q) (k : ℕ) (c : ℕ → Fin (n + 1)), IsStrictUpTo c k →
      ∀ s : ℤ, s + k = q →
        z.v p q hpq ≫ component σ k c (c k) q s = w.v p q hpq ≫ component σ k c (c k) q s) :
    z = w :=
  Cochain.ext _ _ fun p q hpq => totalX_ext σ (h p q hpq)

/-- The mixed cochain of the sequence of a chain. -/
noncomputable def mixedSeq (θ : Fin (l + 1) →o Fin (n + 1)) {m : ℕ} (a : Fin (n + 1))
    (c : Fin m → Fin (n + 1)) :
    Cochain (vertexComplex σ a) (totalComplex (σ.map θ)) (-(m : ℤ)) :=
  mixed σ θ m (seq a c)

/-- The components of the mixed cochain of a chain. -/
theorem mixedSeq_v_component (θ : Fin (l + 1) →o Fin (n + 1)) {m : ℕ} (a : Fin (n + 1))
    (c : Fin m → Fin (n + 1)) (p q : ℤ) (hpq : p + -(m : ℤ) = q) {k : ℕ} {d : ℕ → Fin (l + 1)}
    (hd : IsMonotoneUpTo d k) (s : ℤ) :
    (mixedSeq σ θ a c).v p q hpq ≫ component (σ.map θ) k d (d k) q s =
      entry σ (m + k + 1) (append m (seq a c) (θ ∘ d)) a (θ (d k)) p s :=
  mixed_v_component σ θ (r := m) (v := seq a c) p q hpq hd rfl s

/-- A mixed cochain of a chain with a repetition is zero. -/
theorem mixed_seq_eq_zero (θ : Fin (l + 1) →o Fin (n + 1)) {m : ℕ} {a b : Fin (n + 1)}
    {c : Fin m → Fin (n + 1)} (h : IsChain a b c) (hn : ¬ IsStrictUpTo (seq a c) m) :
    mixedSeq σ θ a c = 0 := by
  refine cochain_ext (σ.map θ) fun p q hpq k d hd s _ => ?_
  obtain ⟨i, hi, heq⟩ := (isMonotoneUpTo_seq h).exists_eq_succ hn
  rw [Cochain.zero_v, zero_comp, mixedSeq_v_component σ θ a c p q hpq hd.isMonotoneUpTo]
  refine entry_eq_zero_of_eq σ (i := i) (by omega) (by omega) ?_ _ _ _ _
  simp only [append]
  rw [if_pos (by omega), if_pos (by omega), heq]

/-- A mixed cochain of a restricted simplex is the one of the composite restriction. -/
theorem mixed_map {l' : ℕ} (β : Fin (l + 1) →o Fin (n + 1)) (θ : Fin (l' + 1) →o Fin (l + 1))
    {m : ℕ} {a b : Fin (l + 1)} {c : Fin m → Fin (l + 1)} (h : IsChain a b c) (hb : b ≤ θ 0) :
    mixedSeq (σ.map β) θ a c =
      (mixedSeq σ (β.comp θ) (β a) (β ∘ c) :
        Cochain (vertexComplex σ (β a)) (totalComplex (σ.map (β.comp θ))) (-(m : ℤ))) := by
  refine cochain_ext (σ.map (β.comp θ)) fun p q hpq k d hd s _ => ?_
  refine (mixedSeq_v_component (σ.map β) θ a c p q hpq hd.isMonotoneUpTo s).trans ?_
  refine Eq.trans ?_ (mixedSeq_v_component σ (β.comp θ) (β a) (β ∘ c) p q hpq hd.isMonotoneUpTo s).symm
  have hmon : IsMonotoneUpTo (append m (seq a c) (θ ∘ d)) (m + k + 1) :=
    isMonotoneUpTo_append (isMonotoneUpTo_seq h) (hd.isMonotoneUpTo.map θ)
      ((seq_le h m).trans (hb.trans (θ.monotone (Fin.zero_le _))))
  refine (entry_map σ β hmon (by simp [append, seq]) (by
    simp [append, show m + k + 1 - (m + 1) = k by omega]) p s).trans ?_
  refine entry_congr σ (fun i hi => ?_) _ _ _ _
  simp only [Function.comp_apply, append]
  split_ifs with him
  · cases i with
    | zero => rfl
    | succ i =>
      rw [seq_succ a c (by omega : i < m), seq_succ (β a) (β ∘ c) (by omega : i < m)]
      rfl
  · rfl

/-- A mixed cochain of length zero is a cycle. -/
theorem δ_mixed_zero (θ : Fin (l + 1) →o Fin (n + 1)) {a b : Fin (n + 1)}
    {c : Fin 0 → Fin (n + 1)} (h : IsChain a b c) (hb : b ≤ θ 0) :
    δ (-((0 : ℕ) : ℤ)) 1 (mixedSeq σ θ a c) = 0 := by
  refine cochain_ext (σ.map θ) fun p q hpq k d hd s hs => ?_
  rw [Cochain.zero_v, zero_comp]
  refine Eq.trans (δ_mixed σ θ (isMonotoneUpTo_seq h) ((seq_le h 0).trans hb) 1 p q (by simp) hpq
      hd.isMonotoneUpTo s hs) ?_
  rfl

/-- The equation of the mixed cochains of chains. -/
theorem δ_mixed_seq (θ : Fin (l + 1) →o Fin (n + 1)) {m : ℕ} {a b : Fin (n + 1)}
    {c : Fin (m + 1) → Fin (n + 1)} (h : IsChain a b c) (hb : b ≤ θ 0) :
    δ (-((m + 1 : ℕ) : ℤ)) (-(m : ℤ)) (mixedSeq σ θ a c) =
      ∑ t : Fin (m + 1), ((m + 1 - t : ℕ) : ℤ).negOnePow •
        (mixedSeq σ θ a (c ∘ t.succAbove) -
          (value σ (t : ℕ) a (c t) (lowerPart c t) (h.lower t)).comp
            (mixedSeq σ θ (c t) (upperPart c t))
            (show -((t : ℕ) : ℤ) + -((m - t : ℕ) : ℤ) = -(m : ℤ) by omega)) := by
  refine cochain_ext (σ.map θ) fun p q hpq k d hd s hs => ?_
  refine (δ_mixed σ θ (isMonotoneUpTo_seq h) ((seq_le h _).trans hb) (-(m : ℤ)) p q (by omega) hpq
    hd.isMonotoneUpTo s hs).trans ?_
  rw [Finset.sum_range]
  let G : Cochain (vertexComplex σ a) (totalComplex (σ.map θ)) (-(m : ℤ)) →+
      ((vertexComplex σ a).X p ⟶ (vertexComplex (σ.map θ) (d k)).X s) :=
    AddMonoidHom.mk' (fun z => z.v p q hpq ≫ component (σ.map θ) k d (d k) q s)
      (fun z w => by rw [Cochain.add_v, Preadditive.add_comp])
  change _ = G _
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht := t.isLt
  rw [Units.smul_def, map_zsmul, map_sub, coe_negOnePow_natCast]
  congr 2
  · refine Eq.trans ?_ (mixedSeq_v_component σ θ a (c ∘ t.succAbove) p q hpq
      hd.isMonotoneUpTo s).symm
    rw [Nat.add_sub_cancel]
    refine entry_congr σ (fun i hi => ?_) _ _ _ _
    unfold append
    split_ifs with him
    · cases i with
      | zero => rfl
      | succ i =>
        simp only [Function.comp_apply]
        rw [seq_succ a (c ∘ t.succAbove) (by omega : i < m)]
        by_cases hit : i + 1 < (t : ℕ) + 1
        · rw [show skip ((t : ℕ) + 1) (i + 1) = i + 1 from if_pos hit,
            seq_succ a c (by omega : i < m + 1)]
          simp [Fin.succAbove, Fin.lt_def, show i < (t : ℕ) by omega]
        · rw [show skip ((t : ℕ) + 1) (i + 1) = i + 1 + 1 from if_neg hit,
            seq_succ a c (by omega : i + 1 < m + 1)]
          simp [Fin.succAbove, Fin.lt_def, show ¬ i < (t : ℕ) by omega]
    · rfl
  · change _ = (((value σ (t : ℕ) a (c t) (lowerPart c t) (h.lower t)).comp
        (mixedSeq σ θ (c t) (upperPart c t))
        (show -((t : ℕ) : ℤ) + -((m - t : ℕ) : ℤ) = -(m : ℤ) by omega)).v p q hpq) ≫ _
    have key : ∀ (x : Fin (n + 1)), x = c t →
        entry σ ((t : ℕ) + 1) (seq a c) a x p (p + 1 - (((t : ℕ) + 1 : ℕ) : ℤ)) ≫
          entry σ (m + 1 - ((t : ℕ) + 1) + k + 1)
            (append (m + 1 - ((t : ℕ) + 1)) (shiftBy (seq a c) ((t : ℕ) + 1)) (θ ∘ d)) x (θ (d k))
            (p + 1 - (((t : ℕ) + 1 : ℕ) : ℤ)) s =
        entry σ ((t : ℕ) + 1) (seq a c) a (c t) p (p + 1 - (((t : ℕ) + 1 : ℕ) : ℤ)) ≫
          entry σ (m - t + k + 1)
            (append (m - t) (shiftBy (seq a c) ((t : ℕ) + 1)) (θ ∘ d)) (c t) (θ (d k))
            (p + 1 - (((t : ℕ) + 1 : ℕ) : ℤ)) s := by
      rintro _ rfl
      rw [show m + 1 - ((t : ℕ) + 1) = m - t by omega]
    refine (key _ (seq_succ a c t.isLt)).trans ?_
    rw [Cochain.comp_v _ _ _ p (p + 1 - (((t : ℕ) + 1 : ℕ) : ℤ)) q (by omega) (by omega)]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg₂ (· ≫ ·) ?_ ?_
    · exact entry_succ σ ((isMonotoneUpTo_seq h).mono (by omega)) rfl (seq_succ a c t.isLt).symm _
        (fun u => (seq_succ a c (by omega : (u : ℕ) < m + 1)).symm) (h.lower t) _ _ (by omega)
    · refine Eq.trans (entry_congr σ (fun i hi => ?_) _ _ _ _)
        (mixedSeq_v_component σ θ (c t) (upperPart c t) _ q (by omega)
          hd.isMonotoneUpTo s).symm
      unfold append
      split_ifs with him
      · cases i with
        | zero => exact seq_succ a c t.isLt
        | succ i =>
          simp only [shiftBy]
          rw [seq_succ (c t) (upperPart c t) (by omega : i < m - t),
            show (t : ℕ) + 1 + (i + 1) = (t : ℕ) + 1 + i + 1 by omega,
            seq_succ a c (by omega : (t : ℕ) + 1 + i < m + 1)]
          rfl
      · rfl

end InfinityCat.DerivedRectification
