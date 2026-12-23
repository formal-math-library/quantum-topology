/-
The colour sum of two stacked foams of Khovanov.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovSingularEdges
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovStackColouring

/-!
# The colour sum of a stack

The colour sum of two stacked foams is a sum over the colourings of the web between them, whose
terms are products of a number of the lower foam and one of the upper foam.

## Main results

* `KhovanovFoam.Foam.even_card_curves`: the parity of the number of singular curves of a stack is a
  sum of contributions of the two foams.
* `KhovanovFoam.Foam.colourSum_stack`: the colour sum of a stack.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

section Negative

variable {T : ℕ} {vertex : Fin T → Fin 3 → Space}

/-- The side `s` has the colour `0`, and by the left-hand rule the colours `2` and `1` follow
around its edge. -/
def IsNegativeSide (vertex : Fin T → Fin 3 → Space) (c : Fin T → Fin 3) (s : Fin T × Fin 3) :
    Prop :=
  ∃ s' s'', IsTurn vertex s s' s'' ∧ c s.1 = 0 ∧ c s'.1 = 2 ∧ c s''.1 = 1

theorem isNegative_iff_exists {c : Fin T → Fin 3} {C : SingularCurve vertex} :
    IsNegative vertex c C ↔ ∃ s, Quot.mk _ s = C ∧ IsNegativeSide vertex c s.1 := by
  simp only [IsNegative, IsNegativeSide, exists_and_left]

/-- The order of the colours around a singular curve is the same everywhere along the curve. -/
theorem IsComplex.isAlongCurves (h : IsComplex vertex) (hc : ∀ s, ¬ IsBoundary vertex s)
    {c : Fin T → Fin 3} (hcol : IsColouring vertex c) :
    IsAlongCurves vertex (IsNegativeSide vertex c) := by
  rintro s r hs hr ⟨s', s'', ht, h₀, h₂, h₁⟩ hsr
  obtain ⟨q, q', q'', he, hq, e₀, e₂, e₁⟩ := h.exists_turn_of_mk_eq hc hcol
    (s := ⟨s, hs⟩) (r := ⟨r, hr⟩) (Quot.sound hsr) ht
  exact ⟨q, he, q', q'', hq, e₀.trans h₀, e₂.trans h₂, e₁.trans h₁⟩

theorem IsNegativeSide.isBinding (h : IsComplex vertex) {c : Fin T → Fin 3} {s : Fin T × Fin 3}
    (hs : IsNegativeSide vertex c s) : IsBinding vertex s := by
  obtain ⟨s', s'', ht, h₀, h₂, h₁⟩ := hs
  have hne : ∀ {x y : Fin T × Fin 3} {i j : Fin 3}, c x.1 = i → c y.1 = j → i ≠ j → x ≠ y :=
    fun hx hy hij e => hij (hx.symm.trans ((congrArg (fun z => c z.1) e).trans hy))
  exact (h.sides_le s).antisymm (Finset.two_lt_card.2 ⟨s, mem_sidesAlong.2 rfl, s',
    mem_sidesAlong.2 ht.1, s'', mem_sidesAlong.2 ht.2.1, hne h₀ h₂ (by decide),
    hne h₀ h₁ (by decide), hne h₂ h₁ (by decide)⟩)

end Negative

section Term

open PreFoam

/-- The term of a colour sum with the numerator `x`, `n` negative curves, and `e i j` half the Euler
characteristic of the surface of the colours `i` and `j`. -/
noncomputable def colourTerm (x : FractionRing (MvPolynomial (Fin 3) ℤ)) (n : ℕ)
    (e : Fin 3 → Fin 3 → ℤ) : FractionRing (MvPolynomial (Fin 3) ℤ) :=
  (-1) ^ (e 0 2 + n) * x /
    ((root 0 - root 1) ^ e 0 1 * (root 0 - root 2) ^ e 0 2 * (root 1 - root 2) ^ e 1 2)

theorem colourTerm_mul (x y : FractionRing (MvPolynomial (Fin 3) ℤ)) (m n : ℕ)
    (e f : Fin 3 → Fin 3 → ℤ) :
    colourTerm x m e * colourTerm y n f = colourTerm (x * y) (m + n) fun i j => e i j + f i j := by
  simp only [colourTerm, Nat.cast_add,
    zpow_add₀ (root_sub_root_ne_zero (show (0 : Fin 3) ≠ 1 by decide)),
    zpow_add₀ (root_sub_root_ne_zero (show (0 : Fin 3) ≠ 2 by decide)),
    zpow_add₀ (root_sub_root_ne_zero (show (1 : Fin 3) ≠ 2 by decide)),
    zpow_add₀ (neg_ne_zero.2 (one_ne_zero (α := FractionRing (MvPolynomial (Fin 3) ℤ))))]
  ring

theorem colourTerm_congr {x : FractionRing (MvPolynomial (Fin 3) ℤ)} {m n : ℕ}
    {e f : Fin 3 → Fin 3 → ℤ} (hmn : Even (m + n)) (he : ∀ i j, i ≠ j → e i j = f i j) :
    colourTerm x m e = colourTerm x n f := by
  have h : ((-1) ^ (m : ℤ) : FractionRing (MvPolynomial (Fin 3) ℤ)) = (-1) ^ (n : ℤ) := by
    rw [Nat.even_iff] at hmn
    rw [zpow_natCast, zpow_natCast, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := n),
      show m % 2 = n % 2 by omega]
  simp only [colourTerm, zpow_add₀ (neg_ne_zero.2
    (one_ne_zero (α := FractionRing (MvPolynomial (Fin 3) ℤ)))), h, he 0 1 (by decide),
    he 0 2 (by decide), he 1 2 (by decide)]

end Term

namespace Foam

variable {Γ₀ Γ₁ Γ₂ : Web} (U : Foam Γ₀ Γ₁) (V : Foam Γ₁ Γ₂)

/-- The singular edges of a stack are those of the two foams. -/
noncomputable def stackSingularEdge (P : Fin (U.numTriangles + V.numTriangles) × Fin 3 → Prop) :
    SingularEdge U.vertex (fun s => P (U.lowerSide V s)) ⊕
      SingularEdge V.vertex (fun s => P (U.upperSide V s)) ≃ SingularEdge (U.stackVertex V) P :=
  Equiv.ofBijective (Sum.elim
    (fun x => ⟨(lowerHalf x.1.1, lowerHalf x.1.2), x.2.elim fun s hs => ⟨U.lowerSide V s,
      isBinding_lowerSide.2 hs.1, hs.2.1, by rw [tail_lowerSide, head_lowerSide, ← hs.2.2]⟩⟩)
    fun x => ⟨(upperHalf x.1.1, upperHalf x.1.2), x.2.elim fun s hs => ⟨U.upperSide V s,
      isBinding_upperSide.2 hs.1, hs.2.1, by rw [tail_upperSide, head_upperSide, ← hs.2.2]⟩⟩) <| by
    refine ⟨?_, ?_⟩
    · rintro (x | x) (y | y) h
      · exact congrArg _ (Subtype.ext (Prod.ext
          (lowerHalf_injective (congrArg (fun z => z.1.1) h))
          (lowerHalf_injective (congrArg (fun z => z.1.2) h))))
      · obtain ⟨s, hs, -, hx⟩ := x.2
        obtain ⟨s', hs', -, hy⟩ := y.2
        refine absurd (congrArg (fun z => z.1.1) h) ?_
        simp only [Sum.elim_inl, Sum.elim_inr, ← hx, ← hy]
        exact U.tail_ne_of_isBinding V hs hs'
      · obtain ⟨s, hs, -, hx⟩ := y.2
        obtain ⟨s', hs', -, hy⟩ := x.2
        refine absurd (congrArg (fun z => z.1.1) h).symm ?_
        simp only [Sum.elim_inl, Sum.elim_inr, ← hx, ← hy]
        exact U.tail_ne_of_isBinding V hs hs'
      · exact congrArg _ (Subtype.ext (Prod.ext
          (upperHalf_injective (congrArg (fun z => z.1.1) h))
          (upperHalf_injective (congrArg (fun z => z.1.2) h))))
    · rintro ⟨_, s, hs, hp, rfl⟩
      induction s using U.stackSide_induction V with
      | lower s => exact ⟨Sum.inl ⟨_, s, isBinding_lowerSide.1 hs, hp, rfl⟩, Subtype.ext
          (Prod.ext (U.tail_lowerSide V s).symm (U.head_lowerSide V s).symm)⟩
      | upper s => exact ⟨Sum.inr ⟨_, s, isBinding_upperSide.1 hs, hp, rfl⟩, Subtype.ext
          (Prod.ext (U.tail_upperSide V s).symm (U.head_upperSide V s).symm)⟩

/-- The contribution of the lower foam to the parity of a number of singular curves. -/
noncomputable def lowerCurves (P : Fin U.numTriangles × Fin 3 → Prop) : ℕ :=
  lowerCount (fun x : SingularEdge U.vertex P => lowerHalf x.1.1) fun x => lowerHalf x.1.2

/-- The contribution of the upper foam to the parity of a number of singular curves. -/
noncomputable def upperCurves (P : Fin V.numTriangles × Fin 3 → Prop) : ℕ :=
  upperCount (fun x : SingularEdge V.vertex P => upperHalf x.1.1) fun x => upperHalf x.1.2

/-- The parity of a number of singular curves of a stack is the sum of contributions of the two
foams. -/
theorem even_card_curves {P : Fin (U.numTriangles + V.numTriangles) × Fin 3 → Prop}
    (hc : ∀ s, ¬ IsBoundary (U.stackVertex V) s) (hP : IsAlongCurves (U.stackVertex V) P) :
    Even (Nat.card {C : SingularCurve (U.stackVertex V) // ∃ s, Quot.mk _ s = C ∧ P s.1} +
      U.lowerCurves (fun s => P (U.lowerSide V s)) +
        V.upperCurves fun s => P (U.upperSide V s)) := by
  have hs : ∀ e, id (((U.stackSingularEdge V P).symm e).elim
      (fun x => lowerHalf x.1.1) fun x => upperHalf x.1.1) = e.1.1 := fun e => by
    obtain ⟨e, rfl⟩ := (U.stackSingularEdge V P).surjective e
    rw [Equiv.symm_apply_apply]
    cases e <;> rfl
  have ht : ∀ e, id (((U.stackSingularEdge V P).symm e).elim
      (fun x => lowerHalf x.1.2) fun x => upperHalf x.1.2) = e.1.2 := fun e => by
    obtain ⟨e, rfl⟩ := (U.stackSingularEdge V P).surjective e
    rw [Equiv.symm_apply_apply]
    cases e <;> rfl
  have h₁ := (U.isComplex_stack V).isArcSystem hc hP
  have h₂ := (h₁.congr (U.stackSingularEdge V P).symm Function.injective_id hs ht).even_count_add
  rw [(U.isComplex_stack V).card_singularCurve hP]
  rwa [← arcCircleCount_congr (U.stackSingularEdge V P).symm Function.injective_id hs ht]

variable {U V} in
theorem isNegativeSide_lowerSide {c₁ : Fin U.numTriangles → Fin 3} {c₂ : Fin V.numTriangles → Fin 3}
    {s : Fin U.numTriangles × Fin 3} :
    IsNegativeSide (U.stackVertex V) (Fin.append c₁ c₂) (U.lowerSide V s) ↔
      IsNegativeSide U.vertex c₁ s := by
  constructor
  · intro h
    have hs := isBinding_lowerSide.1 (h.isBinding (U.isComplex_stack V))
    obtain ⟨s', s'', ht, hc⟩ := h
    obtain ⟨s', rfl⟩ := U.exists_lowerSide V hs ht.1
    obtain ⟨s'', rfl⟩ := U.exists_lowerSide V hs ht.2.1
    exact ⟨s', s'', ⟨(U.edge_lowerSide_inj V).1 ht.1, (U.edge_lowerSide_inj V).1 ht.2.1,
      (U.sideOrder_lowerSide V).1 ht.2.2⟩, by simpa using hc⟩
  · rintro ⟨s', s'', ht, hc⟩
    exact ⟨U.lowerSide V s', U.lowerSide V s'', ⟨(U.edge_lowerSide_inj V).2 ht.1,
      (U.edge_lowerSide_inj V).2 ht.2.1, (U.sideOrder_lowerSide V).2 ht.2.2⟩, by simpa using hc⟩

variable {U V} in
theorem isNegativeSide_upperSide {c₁ : Fin U.numTriangles → Fin 3} {c₂ : Fin V.numTriangles → Fin 3}
    {s : Fin V.numTriangles × Fin 3} :
    IsNegativeSide (U.stackVertex V) (Fin.append c₁ c₂) (U.upperSide V s) ↔
      IsNegativeSide V.vertex c₂ s := by
  constructor
  · intro h
    have hs := isBinding_upperSide.1 (h.isBinding (U.isComplex_stack V))
    obtain ⟨s', s'', ht, hc⟩ := h
    obtain ⟨s', rfl⟩ := U.exists_upperSide V hs ht.1
    obtain ⟨s'', rfl⟩ := U.exists_upperSide V hs ht.2.1
    exact ⟨s', s'', ⟨(U.edge_upperSide_inj V).1 ht.1, (U.edge_upperSide_inj V).1 ht.2.1,
      (U.sideOrder_upperSide V).1 ht.2.2⟩, by simpa using hc⟩
  · rintro ⟨s', s'', ht, hc⟩
    exact ⟨U.upperSide V s', U.upperSide V s'', ⟨(U.edge_upperSide_inj V).2 ht.1,
      (U.edge_upperSide_inj V).2 ht.2.1, (U.sideOrder_upperSide V).2 ht.2.2⟩, by simpa using hc⟩

/-- The contribution of the lower foam to the value of a stack at a colouring. -/
noncomputable def lowerValue (c : Fin U.numTriangles → Fin 3) :
    FractionRing (MvPolynomial (Fin 3) ℤ) :=
  colourTerm (∏ t, PreFoam.root (c t) ^ U.dots t) (U.lowerCurves (IsNegativeSide U.vertex c))
    fun i j => eulerChar U.vertex (pairSurface c i j) / 2

/-- The contribution of the upper foam to the value of a stack at a colouring. -/
noncomputable def upperValue (c : Fin V.numTriangles → Fin 3) :
    FractionRing (MvPolynomial (Fin 3) ℤ) :=
  colourTerm (∏ t, PreFoam.root (c t) ^ V.dots t) (V.upperCurves (IsNegativeSide V.vertex c))
    fun i j => (eulerChar V.vertex (pairSurface c i j) + 1) / 2

/-- The value of a stack at a colouring is a product of contributions of the two foams. -/
theorem colourValue_stack (hc : ∀ s, ¬ IsBoundary (U.stackVertex V) s)
    {c₁ : Fin U.numTriangles → Fin 3} {c₂ : Fin V.numTriangles → Fin 3}
    (h : IsColouring (U.stackVertex V) (Fin.append c₁ c₂)) :
    colourValue (U.stackVertex V) (Fin.append U.dots V.dots) (Fin.append c₁ c₂) =
      U.lowerValue c₁ * V.upperValue c₂ := by
  obtain ⟨h₁, h₂, he⟩ := (U.isColouring_stack V).1 h
  have h₃ := U.even_card_curves V hc ((U.isComplex_stack V).isAlongCurves hc h)
  simp only [isNegativeSide_lowerSide, isNegativeSide_upperSide] at h₃
  rw [lowerValue, upperValue, colourTerm_mul]
  refine Eq.trans ?_ (colourTerm_congr (m := Nat.card {C : SingularCurve (U.stackVertex V) //
    IsNegative (U.stackVertex V) (Fin.append c₁ c₂) C})
    (e := fun i j => eulerChar (U.stackVertex V) (pairSurface (Fin.append c₁ c₂) i j) / 2) ?_
    fun i j hij => ?_)
  · rw [colourValue, colourTerm]
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  · rw [← add_assoc]
    simp only [isNegative_iff_exists]
    exact h₃
  · have h₄ := (U.isComplex_stack V).even_eulerChar_pairSurface hc h hij
    rw [U.eulerChar_stack V h₁ he hij] at h₄ ⊢
    rw [Int.even_iff] at h₄
    omega

open Classical in
/-- The contributions of the lower foam to the colour sum of a stack, for the colourings of the web
between the two. -/
noncomputable def lowerVector (γ : {γ // Γ₁.IsColouring γ}) :
    FractionRing (MvPolynomial (Fin 3) ℤ) :=
  ∑ c with IsColouring U.vertex c ∧ (fun e => c (U.topSide e).1) = γ.1, U.lowerValue c

open Classical in
/-- The contributions of the upper foam to the colour sum of a stack, for the colourings of the web
between the two. -/
noncomputable def upperVector (γ : {γ // Γ₁.IsColouring γ}) :
    FractionRing (MvPolynomial (Fin 3) ℤ) :=
  ∑ c with IsColouring V.vertex c ∧ (fun e => c (V.bottomSide e).1) = γ.1, V.upperValue c

noncomputable instance : Fintype {γ // Γ₁.IsColouring γ} := Fintype.ofFinite _

open Matrix in
/-- The colour sum of two stacked foams is a sum over the colourings of the web between them. -/
theorem colourSum_stack (hc : ∀ s, ¬ IsBoundary (U.stackVertex V) s) :
    colourSum (U.stackVertex V) (Fin.append U.dots V.dots) = U.lowerVector ⬝ᵥ V.upperVector := by
  classical
  have key : ∀ (c₁ : Fin U.numTriangles → Fin 3) (c₂ : Fin V.numTriangles → Fin 3),
      (if IsColouring (U.stackVertex V) (Fin.append c₁ c₂) then colourValue (U.stackVertex V)
        (Fin.append U.dots V.dots) (Fin.append c₁ c₂) else 0) = ∑ γ : {γ // Γ₁.IsColouring γ},
        (if IsColouring U.vertex c₁ ∧ (fun e => c₁ (U.topSide e).1) = γ.1 then U.lowerValue c₁
          else 0) *
        if IsColouring V.vertex c₂ ∧ (fun e => c₂ (V.bottomSide e).1) = γ.1 then V.upperValue c₂
          else 0 := by
    intro c₁ c₂
    split_ifs with h
    · obtain ⟨h₁, h₂, he⟩ := (U.isColouring_stack V).1 h
      rw [Finset.sum_eq_single ⟨_, U.isColouring_top h₁⟩, if_pos ⟨h₁, rfl⟩,
        if_pos ⟨h₂, funext fun e => (he e).symm⟩, U.colourValue_stack V hc h]
      · exact fun γ _ hγ => mul_eq_zero_of_left (if_neg fun h => hγ (Subtype.ext h.2.symm)) _
      · exact fun h => absurd (Finset.mem_univ _) h
    · refine (Finset.sum_eq_zero fun γ _ => ?_).symm
      by_contra hne
      have h₁ := of_not_not fun hn => left_ne_zero_of_mul hne (if_neg hn)
      have h₂ := of_not_not fun hn => right_ne_zero_of_mul hne (if_neg hn)
      exact h ((U.isColouring_stack V).2 ⟨h₁.1, h₂.1, fun e => congrFun (h₁.2.trans h₂.2.symm) e⟩)
  rw [colourSum, ← (Fin.appendEquiv U.numTriangles V.numTriangles).sum_comp, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => key c₁ c₂).trans ?_
  simp only [dotProduct, lowerVector, upperVector, Finset.sum_filter, Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := {γ // Γ₁.IsColouring γ}))]
  exact Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm

end Foam

end KhovanovFoam
