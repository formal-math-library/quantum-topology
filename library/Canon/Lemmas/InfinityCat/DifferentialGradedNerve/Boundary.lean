import Canon.InfinityCat.DifferentialGradedNerve

/-!
# The boundary equations of the differential graded nerve are compatible

A family assigns to every tuple `i, c 0, …, c (m-1), j` an element of degree `m` of the complex of
morphisms from `X i` to `X j`.  The differential graded nerve prescribes the differential of that
element as an alternating sum over the interior entries.  If the prescribed equation holds on the
two pieces at each interior entry, then applying the prescription twice gives zero: this is what
lets inner horns be filled.

## Main results

* `InfinityCat.DGNerve.sum_rhs_sub_d_two_eq_zero`
-/

universe w v u

open CategoryTheory

namespace InfinityCat.DGNerve

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {Q : Type*}
  {X : Q → C}
  (g : ∀ (m : ℕ) (i j : Q), (Fin m → Q) → (hom (k := k) (X i) (X j)).X (m : ℤ))

/-- The entries of a tuple after the `t`-th one. -/
abbrev upperPiece {m : ℕ} (c : Fin (m + 1) → Q) (t : Fin (m + 1)) : Fin (m - t : ℕ) → Q :=
  fun s => c ⟨(t : ℕ) + 1 + s, by omega⟩

/-- The entries of a tuple before the `t`-th one. -/
abbrev lowerPiece {m : ℕ} (c : Fin (m + 1) → Q) (t : Fin (m + 1)) : Fin (t : ℕ) → Q :=
  fun s => c ⟨s, s.isLt.trans t.isLt⟩

/-- The composite of the values on the two pieces `v, u, j` and `i, l, v`. -/
noncomputable def two {p q N : ℕ} (h : p + q = N) (i v j : Q)
    (u : Fin p → Q) (l : Fin q → Q) :
    (hom (k := k) (X i) (X j)).X (N : ℤ) :=
  comp (k := k) (p : ℤ) (q : ℤ) (N : ℤ) (by omega) (g p v j u) (g q i v l)

/-- The composite of the values on three pieces. -/
noncomputable def three {p r q w N : ℕ} (hw : r + q = w) (h : p + w = N)
    (i a b j : Q) (u : Fin p → Q) (e : Fin r → Q)
    (l : Fin q → Q) : (hom (k := k) (X i) (X j)).X (N : ℤ) :=
  comp (k := k) (p : ℤ) (w : ℤ) (N : ℤ) (by omega) (g p b j u) (two g hw i a b e l)

/-- The prescribed differential of the value on a tuple with interior `c`. -/
noncomputable def rhs (m : ℕ) (i j : Q) (c : Fin (m + 1) → Q) :
    (hom (k := k) (X i) (X j)).X (m : ℤ) :=
  ∑ t : Fin (m + 1), ((m + 1 - t : ℕ) : ℤ).negOnePow •
    (g m i j (c ∘ t.succAbove) -
      two g (p := m - t) (q := t) (by omega) i (c t) j (upperPiece c t) (lowerPiece c t))

/-- The value on a tuple satisfies its equation. -/
def BoundaryEq : ∀ (m : ℕ) (_ _ : Q), (Fin m → Q) → Prop
  | 0, i, j, c => ((hom (k := k) (X i) (X j)).d ((0 : ℕ) : ℤ) (-1)).hom (g 0 i j c) = 0
  | m + 1, i, j, c =>
      ((hom (k := k) (X i) (X j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom (g (m + 1) i j c) =
        rhs g m i j c

variable {g}

/-- The composite of two pieces depends only on the entries. -/
theorem two_congr {p q p' q' N : ℕ} (h : p + q = N) (h' : p' + q' = N) (hp : p = p')
    {i j v v' : Q} (hv : v = v') {u : Fin p → Q} {u' : Fin p' → Q}
    (hu : ∀ r : Fin p, u r = u' (Fin.cast hp r)) {l : Fin q → Q}
    {l' : Fin q' → Q} (hl : ∀ r : Fin q, l r = l' (Fin.cast (by omega) r)) :
    two g h i v j u l = two g h' i v' j u' l' := by
  subst hp hv
  obtain rfl : q = q' := by omega
  obtain rfl : u = u' := funext hu
  obtain rfl : l = l' := funext hl
  rfl

/-- The composite of three pieces depends only on the entries. -/
theorem three_congr {p r q w p' r' q' w' N : ℕ} (hw : r + q = w) (h : p + w = N)
    (hw' : r' + q' = w') (h' : p' + w' = N) (hp : p = p') (hr : r = r')
    {i j a a' b b' : Q} (ha : a = a') (hb : b = b') {u : Fin p → Q}
    {u' : Fin p' → Q} (hu : ∀ s : Fin p, u s = u' (Fin.cast hp s))
    {e : Fin r → Q} {e' : Fin r' → Q}
    (he : ∀ s : Fin r, e s = e' (Fin.cast hr s))
    {l : Fin q → Q} {l' : Fin q' → Q}
    (hl : ∀ s : Fin q, l s = l' (Fin.cast (by omega) s)) :
    three g hw h i a b j u e l = three g hw' h' i a' b' j u' e' l' := by
  subst hp hr ha hb
  obtain rfl : q = q' := by omega
  obtain rfl : w = w' := by omega
  obtain rfl : u = u' := funext hu
  obtain rfl : e = e' := funext he
  obtain rfl : l = l' := funext hl
  rfl

/-- Composing a prescribed differential with a further piece on the right. -/
theorem comp_rhs_left {p q N : ℕ} (h : p + q = N) {i v j : Q}
    (u : Fin (p + 1) → Q) (l : Fin q → Q) :
    comp (k := k) (p : ℤ) (q : ℤ) (N : ℤ) (by omega) (rhs g p v j u) (g q i v l) =
      ∑ s : Fin (p + 1), ((p + 1 - s : ℕ) : ℤ).negOnePow •
        (two g h i v j (u ∘ s.succAbove) l -
          three g (p := p - s) (r := s) (q := q) (w := s + q) rfl (by omega) i v (u s) j
            (upperPiece u s) (lowerPiece u s) l) := by
  simp only [rhs, map_sum, LinearMap.sum_apply, Units.smul_def, map_zsmul, LinearMap.smul_apply,
    map_sub, LinearMap.sub_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 2
  exact EnrichedDGCategory.assoc (k := k) _ _ _ _ _ _ _ _ (by omega) (by omega) _ _ _

/-- Composing a prescribed differential with a further piece on the left. -/
theorem comp_rhs_right {p q N : ℕ} (h : p + q = N) {i v j : Q}
    (u : Fin p → Q) (l : Fin (q + 1) → Q) :
    comp (k := k) (p : ℤ) (q : ℤ) (N : ℤ) (by omega) (g p v j u) (rhs g q i v l) =
      ∑ s : Fin (q + 1), ((q + 1 - s : ℕ) : ℤ).negOnePow •
        (two g h i v j u (l ∘ s.succAbove) -
          three g (p := p) (r := q - s) (q := s) (by omega) h i (l s) v j
            u (upperPiece l s) (lowerPiece l s)) := by
  simp only [rhs, map_sum, Units.smul_def, map_zsmul, map_sub]
  rfl

/-- The entries of a tuple, the `a`-th one omitted. -/
def skip (a r : ℕ) : ℕ := if r < a then r else r + 1

/-- `Fin.succAbove` skips its argument. -/
theorem succAbove_val {N : ℕ} (a : Fin (N + 1)) (r : Fin N) :
    (a.succAbove r : ℕ) = skip a r := by
  rcases lt_or_ge (r : ℕ) (a : ℕ) with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 h), skip, if_pos h]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 h), skip, if_neg (not_lt.2 h)]; rfl

/-- Omitting one entry of a tuple of `N + 1` entries leaves one of `N`. -/
theorem skip_lt {a r N : ℕ} (hr : r < N) : skip a r < N + 1 := by
  unfold skip; split_ifs <;> omega

variable (g) {m : ℕ} (i j : Q) (c : Fin (m + 2) → Q)

/-- The piece above `a` with `b` omitted, and the piece below `a`. -/
noncomputable def upperTerm (a b : Fin (m + 2)) (h : (a : ℕ) < b) :
    (hom (k := k) (X i) (X j)).X (m : ℤ) :=
  two g (p := m - a) (q := a) (by omega) i (c a) j
    (fun r => c ⟨skip b (a + 1 + r), skip_lt (by omega)⟩) (fun r => c ⟨r, by omega⟩)

/-- The piece above `b`, and the piece below `b` with `a` omitted. -/
noncomputable def lowerTerm (a b : Fin (m + 2)) (h : (a : ℕ) < b) :
    (hom (k := k) (X i) (X j)).X (m : ℤ) :=
  two g (p := m + 1 - b) (q := b - 1) (by omega) i (c b) j
    (fun r => c ⟨b + 1 + r, by omega⟩) (fun r => c ⟨skip a r, skip_lt (by omega)⟩)

/-- The three pieces cut out by `a` and `b`. -/
noncomputable def middleTerm (a b : Fin (m + 2)) (h : (a : ℕ) < b) :
    (hom (k := k) (X i) (X j)).X (m : ℤ) :=
  three g (p := m + 1 - b) (r := b - a - 1) (q := a) (w := b - 1) (by omega) (by omega)
    i (c a) (c b) j (fun r => c ⟨b + 1 + r, by omega⟩) (fun r => c ⟨a + 1 + r, by omega⟩)
    (fun r => c ⟨r, by omega⟩)

/-- The tuple with both `a` and `b` omitted. -/
noncomputable def omitTerm (a b : Fin (m + 2)) (h : (a : ℕ) < b) :
    (hom (k := k) (X i) (X j)).X (m : ℤ) :=
  g m i j (c ∘ b.succAbove ∘ Fin.succAbove (⟨a, by omega⟩ : Fin (m + 1)))

/-- A sum over the entries above `t`. -/
theorem sum_above {M : Type*} [AddCommMonoid M] {K L : ℕ} (t : Fin K) (hL : t + 1 + L = K)
    (F : ∀ r : Fin K, (t : ℕ) < r → M) :
    ∑ s : Fin L, F ⟨t + 1 + s, by omega⟩ (show (t : ℕ) < t + 1 + s by omega) =
      ∑ r : Fin K, if h : (t : ℕ) < r then F r h else 0 := by
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij'
    (fun s _ => ⟨⟨t + 1 + s, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      show (t : ℕ) < t + 1 + s by omega⟩⟩)
    (fun r _ => ⟨(r.1 : ℕ) - t - 1, by have := (Finset.mem_filter.1 r.2).2; omega⟩)
    (fun _ _ => Finset.mem_attach _ _) (fun _ _ => Finset.mem_univ _)
    (fun s _ => Fin.ext (show (t : ℕ) + 1 + s - t - 1 = s by omega))
    (fun r _ => Subtype.ext (Fin.ext (by
      have := (Finset.mem_filter.1 r.2).2
      show (t : ℕ) + 1 + ((r.1 : ℕ) - t - 1) = r.1
      omega)))
    (fun _ _ => rfl)

/-- A sum over the entries below `t`. -/
theorem sum_below {M : Type*} [AddCommMonoid M] {K : ℕ} (t : Fin K)
    (F : ∀ r : Fin K, (r : ℕ) < t → M) :
    ∑ s : Fin (t : ℕ), F ⟨s, by omega⟩ s.isLt =
      ∑ r : Fin K, if h : (r : ℕ) < t then F r h else 0 := by
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij'
    (fun s _ => ⟨⟨s, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, s.isLt⟩⟩)
    (fun r _ => ⟨r.1, (Finset.mem_filter.1 r.2).2⟩)
    (fun _ _ => Finset.mem_attach _ _) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The prescribed differentials of two pieces, each composed with the other piece and expanded:
what the Leibniz rule makes of the differential of their composite. -/
noncomputable def twoExpansion (g : ∀ (m : ℕ) (i j : Q), (Fin m → Q) →
      (hom (k := k) (X i) (X j)).X (m : ℤ)) {p q N : ℕ} (h : p + q = N + 1)
    (i v j : Q) (u : Fin p → Q) (l : Fin q → Q) :
    (hom (k := k) (X i) (X j)).X (N : ℤ) :=
  (∑ s : Fin p, ((p - s : ℕ) : ℤ).negOnePow •
    (two g (p := p - 1) (q := q) (by have := s.isLt; omega) i v j
        (fun r => u ⟨skip s r, by have := s.isLt; have := skip_lt (a := (s : ℕ)) r.isLt; omega⟩) l -
      three g (p := p - 1 - s) (r := s) (q := q) (w := s + q) rfl (by have := s.isLt; omega) i v (u s) j
        (fun r => u ⟨s + 1 + r, by have := s.isLt; omega⟩) (fun r => u ⟨r, by have := s.isLt; omega⟩) l)) +
  (p : ℤ).negOnePow • ∑ s : Fin q, ((q - s : ℕ) : ℤ).negOnePow •
    (two g (p := p) (q := q - 1) (by have := s.isLt; omega) i v j u
        (fun r => l ⟨skip s r, by have := s.isLt; have := skip_lt (a := (s : ℕ)) r.isLt; omega⟩) -
      three g (p := p) (r := q - 1 - s) (q := s) (w := q - 1) (by have := s.isLt; omega) (by have := s.isLt; omega)
        i (l s) v j u (fun r => l ⟨s + 1 + r, by have := s.isLt; omega⟩) (fun r => l ⟨r, by have := s.isLt; omega⟩))

/-- Without interior entries above, the expansion is the composite with the prescription below. -/
theorem twoExpansion_zero_left {q N : ℕ} (h : 0 + (q + 1) = N + 1) {i v j : Q}
    (u : Fin 0 → Q) (l : Fin (q + 1) → Q) :
    twoExpansion g h i v j u l =
      comp (k := k) ((0 : ℕ) : ℤ) (q : ℤ) (N : ℤ) (by omega) (g 0 v j u) (rhs g q i v l) := by
  obtain rfl : q = N := by omega
  rw [twoExpansion, Fin.sum_univ_zero, zero_add, comp_rhs_right (zero_add q)]
  refine Eq.trans (by rw [Nat.cast_zero, Int.negOnePow_zero, one_smul]) (Finset.sum_congr rfl
    fun s _ => ?_)
  congr 2
  refine two_congr _ _ rfl rfl (fun _ => rfl) fun r => ?_
  exact congrArg l (Fin.ext (succAbove_val s r).symm)

/-- Without interior entries below, the expansion is the composite with the prescription above. -/
theorem twoExpansion_zero_right {p N : ℕ} (h : p + 1 + 0 = N + 1) {i v j : Q}
    (u : Fin (p + 1) → Q) (l : Fin 0 → Q) :
    twoExpansion g h i v j u l =
      comp (k := k) (p : ℤ) ((0 : ℕ) : ℤ) (N : ℤ) (by omega) (rhs g p v j u) (g 0 i v l) := by
  obtain rfl : p = N := by omega
  rw [twoExpansion, Fin.sum_univ_zero, smul_zero, add_zero, comp_rhs_left (add_zero p)]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 2
  refine two_congr _ _ rfl rfl (fun r => ?_) fun _ => rfl
  exact congrArg u (Fin.ext (succAbove_val s r).symm)

/-- With interior entries on both sides the expansion has both composites. -/
theorem twoExpansion_succ {p q N : ℕ} (h : p + 1 + (q + 1) = N + 1) {i v j : Q}
    (u : Fin (p + 1) → Q) (l : Fin (q + 1) → Q) :
    twoExpansion g h i v j u l =
      comp (k := k) (p : ℤ) ((q + 1 : ℕ) : ℤ) (N : ℤ) (by omega) (rhs g p v j u) (g (q + 1) i v l) +
        ((p + 1 : ℕ) : ℤ).negOnePow •
          comp (k := k) ((p + 1 : ℕ) : ℤ) (q : ℤ) (N : ℤ) (by omega) (g (p + 1) v j u)
            (rhs g q i v l) := by
  rw [twoExpansion, comp_rhs_left (q := q + 1) (N := N) (by omega),
    comp_rhs_right (p := p + 1) (N := N) (by omega)]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    congr 2
    refine two_congr _ _ rfl rfl (fun r => ?_) fun _ => rfl
    exact congrArg u (Fin.ext (succAbove_val s r).symm)
  · congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 2
    refine two_congr _ _ rfl rfl (fun _ => rfl) fun r => ?_
    exact congrArg l (Fin.ext (succAbove_val s r).symm)

/-- The differential of a composite of two pieces on which the equation holds. -/
theorem d_two_eq {p q N : ℕ} (h : p + q = N + 1) {i v j : Q}
    (u : Fin p → Q) (l : Fin q → Q)
    (hu : BoundaryEq g p v j u) (hl : BoundaryEq g q i v l) :
    ((hom (k := k) (X i) (X j)).d ((N + 1 : ℕ) : ℤ) (N : ℤ)).hom (two g h i v j u l) =
      twoExpansion g h i v j u l := by
  obtain _ | p := p <;> obtain _ | q := q
  · omega
  · obtain rfl : q = N := by omega
    refine (EnrichedDGCategory.leibniz (k := k) _ _ _ (-1) (q : ℤ) _ _ (by norm_num) (by simp)
      (by simp) _ _).trans ?_
    rw [show ((hom (k := k) (X v) (X j)).d ((0 : ℕ) : ℤ) (-1)).hom (g 0 v j u) = 0 from hu,
      show ((hom (k := k) (X i) (X v)).d ((q + 1 : ℕ) : ℤ) (q : ℤ)).hom (g (q + 1) i v l) =
        rhs g q i v l from hl, map_zero, LinearMap.zero_apply, zero_add, twoExpansion_zero_left,
      show (((0 : ℕ) : ℤ)).negOnePow = 1 from rfl, one_smul]
  · obtain rfl : p = N := by omega
    refine (EnrichedDGCategory.leibniz (k := k) _ _ _ (p : ℤ) (-1) _ _ (by simp) (by norm_num)
      (by simp) _ _).trans ?_
    rw [show ((hom (k := k) (X i) (X v)).d ((0 : ℕ) : ℤ) (-1)).hom (g 0 i v l) = 0 from hl,
      show ((hom (k := k) (X v) (X j)).d ((p + 1 : ℕ) : ℤ) (p : ℤ)).hom (g (p + 1) v j u) =
        rhs g p v j u from hu, map_zero, smul_zero, add_zero, twoExpansion_zero_right]
  · refine (EnrichedDGCategory.leibniz (k := k) _ _ _ (p : ℤ) (q : ℤ) _ _ (by simp) (by simp)
      (by simp) _ _).trans ?_
    rw [show ((hom (k := k) (X v) (X j)).d ((p + 1 : ℕ) : ℤ) (p : ℤ)).hom (g (p + 1) v j u) =
        rhs g p v j u from hu,
      show ((hom (k := k) (X i) (X v)).d ((q + 1 : ℕ) : ℤ) (q : ℤ)).hom (g (q + 1) i v l) =
        rhs g q i v l from hl, twoExpansion_succ]

/-- The expansion at the pieces cut out by `t`, in terms of pairs of entries. -/
theorem twoExpansion_cut (t : Fin (m + 2)) :
    twoExpansion g (p := m + 1 - t) (q := t) (N := m) (by omega) i (c t) j (upperPiece c t)
        (lowerPiece c t) =
      (∑ r : Fin (m + 2), if h : (t : ℕ) < r then ((m + 2 - r : ℕ) : ℤ).negOnePow •
        (upperTerm g i j c t r h - middleTerm g i j c t r h) else 0) +
      ((m + 1 - t : ℕ) : ℤ).negOnePow • ∑ r : Fin (m + 2), if h : (r : ℕ) < t then
        ((t - r : ℕ) : ℤ).negOnePow •
          (lowerTerm g i j c r t h - middleTerm g i j c r t h) else 0 := by
  rw [twoExpansion]
  congr 1
  · rw [← sum_above t (L := m + 1 - t) (by omega)]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    · congr 2; dsimp only; omega
    congr 1
    · refine two_congr _ _ ?_ rfl (fun r => ?_) fun _ => rfl
      · omega
      · refine congrArg c (Fin.ext ?_)
        simp only [skip, Fin.val_cast]
        split_ifs <;> omega
    · unfold middleTerm
      refine three_congr (g := g) _ _ _ _ ?_ ?_ ?_ ?_ (fun r => ?_) (fun r => ?_) fun r => ?_
      all_goals first
        | rfl
        | (dsimp only; omega)
        | (refine congrArg c (Fin.ext ?_); simp only [Fin.val_cast]; omega)
  · congr 1
    rw [← sum_below t]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 2
    unfold middleTerm
    refine three_congr (g := g) _ _ _ _ ?_ ?_ ?_ ?_ (fun r => ?_) (fun r => ?_) fun r => ?_
    all_goals first
      | rfl
      | (dsimp only; omega)

/-- Two successive deletions do not depend on their order. -/
theorem omitTerm_eq (t : Fin (m + 2)) (s : Fin (m + 1)) (h : (t : ℕ) ≤ s) :
    g m i j ((c ∘ t.succAbove) ∘ s.succAbove) =
      omitTerm g i j c t ⟨s + 1, by omega⟩ (show (t : ℕ) < s + 1 by omega) := by
  refine congrArg (g m i j) (funext fun r => congrArg c (Fin.ext ?_))
  simp only [Function.comp_apply, succAbove_val, skip]
  split_ifs <;> omega

/-- The prescribed differential on a tuple with `t` omitted. -/
theorem rhs_omit (t : Fin (m + 2)) :
    rhs g m i j (c ∘ t.succAbove) =
      (∑ r : Fin (m + 2), if h : (t : ℕ) < r then ((m + 2 - r : ℕ) : ℤ).negOnePow •
        (omitTerm g i j c t r h - lowerTerm g i j c t r h) else 0) +
      ∑ r : Fin (m + 2), if h : (r : ℕ) < t then ((m + 1 - r : ℕ) : ℤ).negOnePow •
        (omitTerm g i j c r t h - upperTerm g i j c r t h) else 0 := by
  classical
  rw [← Finset.sum_add_distrib, Fin.sum_univ_succAbove _ t]
  simp only [lt_irrefl, dite_false, add_zero, zero_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases lt_or_ge (s : ℕ) (t : ℕ) with hs | hs
  · have hr : t.succAbove s = ⟨s, by omega⟩ :=
      Fin.ext (by rw [succAbove_val, skip, if_pos hs])
    simp only [hr]
    rw [dif_neg (by omega), dif_pos hs, zero_add]
    congr 1
    congr 1
    refine two_congr _ _ ?_ (congrArg c hr) (fun r => ?_) fun r => ?_
    · rfl
    · refine congrArg c (Fin.ext ?_)
      simp only [succAbove_val, Fin.val_cast]
    · refine congrArg c (Fin.ext ?_)
      simp only [succAbove_val, skip, Fin.val_cast]
      rw [if_pos (by omega)]
  · have hr : t.succAbove s = ⟨s + 1, by omega⟩ :=
      Fin.ext (by rw [succAbove_val, skip, if_neg (by omega)])
    simp only [hr]
    rw [dif_pos (by omega), dif_neg (by omega), add_zero]
    congr 1
    · congr 2; omega
    congr 1
    · exact omitTerm_eq g i j c t s hs
    · refine two_congr _ _ ?_ (congrArg c hr) (fun r => ?_) fun r => ?_
      · dsimp only; omega
      · refine congrArg c (Fin.ext ?_)
        simp only [succAbove_val, skip, Fin.val_cast]
        rw [if_neg (by omega)]
        omega
      · refine congrArg c (Fin.ext ?_)
        simp only [succAbove_val, Fin.val_cast]

/-- Applying the prescription twice gives zero: the prescriptions on the tuples with one entry
omitted cancel against the expansions at the pieces cut out by the entries. -/
theorem sum_rhs_sub_twoExpansion_eq_zero :
    ∑ t : Fin (m + 2), ((m + 2 - t : ℕ) : ℤ).negOnePow •
      (rhs g m i j (c ∘ t.succAbove) -
        twoExpansion g (p := m + 1 - t) (q := t) (N := m) (by omega) i (c t) j (upperPiece c t)
          (lowerPiece c t)) = 0 := by
  classical
  simp only [rhs_omit, twoExpansion_cut g i j c]
  have key : ∀ t r : Fin (m + 2),
      ((m + 2 - t : ℕ) : ℤ).negOnePow •
        ((if h : (t : ℕ) < r then ((m + 2 - r : ℕ) : ℤ).negOnePow •
            (omitTerm g i j c t r h - lowerTerm g i j c t r h) else 0) -
          if h : (t : ℕ) < r then ((m + 2 - r : ℕ) : ℤ).negOnePow •
            (upperTerm g i j c t r h - middleTerm g i j c t r h) else 0) =
      -(((m + 2 - r : ℕ) : ℤ).negOnePow •
        ((if h : (t : ℕ) < r then ((m + 1 - t : ℕ) : ℤ).negOnePow •
            (omitTerm g i j c t r h - upperTerm g i j c t r h) else 0) -
          ((m + 1 - r : ℕ) : ℤ).negOnePow • if h : (t : ℕ) < r then
            ((r - t : ℕ) : ℤ).negOnePow •
              (lowerTerm g i j c t r h - middleTerm g i j c t r h) else 0)) := by
    intro t r
    by_cases h : (t : ℕ) < r
    · simp only [dif_pos h, smul_sub, smul_smul]
      rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add,
        show ((m + 1 - t : ℕ) : ℤ) = ((m + 2 - t : ℕ) : ℤ) - 1 by omega,
        show ((m + 1 - r : ℕ) : ℤ) + ((r - t : ℕ) : ℤ) = ((m + 2 - t : ℕ) : ℤ) - 1 by omega,
        show ((m + 2 - r : ℕ) : ℤ) + (((m + 2 - t : ℕ) : ℤ) - 1) =
          ((m + 2 - t : ℕ) : ℤ) + ((m + 2 - r : ℕ) : ℤ) - 1 by omega,
        Int.negOnePow_sub, Int.negOnePow_one]
      simp only [mul_neg, mul_one, Units.neg_smul]
      abel
    · simp only [dif_neg h, smul_zero, sub_zero, neg_zero]
  rw [Finset.sum_congr rfl fun t _ => by
    rw [add_sub_add_comm, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      smul_add, Finset.smul_sum, Finset.smul_sum]]
  rw [Finset.sum_add_distrib]
  conv_lhs => enter [2]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [key t r]
  exact neg_add_cancel _

/-- If the equation holds on the two pieces cut out by each interior entry, then the differential
of the prescribed sum vanishes once the equations hold on the tuples with one entry omitted. -/
theorem sum_rhs_sub_d_two_eq_zero
    (hu : ∀ t : Fin (m + 2), BoundaryEq g (m + 1 - (t : ℕ)) (c t) j (upperPiece c t))
    (hl : ∀ t : Fin (m + 2), BoundaryEq g (t : ℕ) i (c t) (lowerPiece c t)) :
    ∑ t : Fin (m + 2), ((m + 2 - t : ℕ) : ℤ).negOnePow •
      (rhs g m i j (c ∘ t.succAbove) -
        ((hom (k := k) (X i) (X j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom
          (two g (p := m + 1 - t) (q := t) (by omega) i (c t) j
            (upperPiece c t) (lowerPiece c t))) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (sum_rhs_sub_twoExpansion_eq_zero g i j c)
  rw [d_two_eq (g := g) (N := m) _ _ _ (hu t) (hl t)]

end InfinityCat.DGNerve
