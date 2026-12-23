import Canon.Lemmas.Jacobi.Wheeling.Graft
import Canon.Lemmas.Jacobi.Wheeling.Strut
import Canon.Lemmas.Jacobi.Wheeling.ColouredWheel

/-!
# Spans of diagrams with prescribed numbers of legs

For a condition `P` on the numbers of legs of a diagram at the sites, `legSpan κ P` is the span
of the classes of the diagrams that satisfy it. These spans are the bookkeeping of the sums of
mergings `Jacobi.TangleSpace.fuseSum`: products add the numbers of legs, a merging of a leg of
colour `q` removes one leg of colour `q`, and the sum of the mergings of the legs of colour `q`
into the legs of colour `s` vanishes on diagrams without legs of one of the two colours and is
linear over the diagrams without legs of both.

## Main definitions

* `Jacobi.TangleSpace.legSpan κ P`: the span of the classes of the diagrams whose numbers of legs
  satisfy `P`.

## Main statements

* `Jacobi.TangleSpace.mul_mem_legSpan`, `Jacobi.TangleSpace.fuseSum_mem_legSpan`,
  `Jacobi.TangleSpace.fuseSum_eq_zero_of_mem_legSpan`: products and sums of mergings.
* `Jacobi.TangleSpace.fuseSum_mul_of_mem_legSpan_left`,
  `Jacobi.TangleSpace.fuseSum_mul_of_mem_legSpan_right`: a factor without legs of the two colours
  comes out of the sum of mergings.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- The numbers of legs of two stacked diagrams are the sums of the numbers of legs. -/
theorem numLegs_stack_eq_add (D E : TangleDiagram S) :
    (D.stack E).numLegs = D.numLegs + E.numLegs := by
  funext c
  change ((D.legs c).map Sum.inl ++ (E.legs c).map Sum.inr).length = _
  rw [List.length_append, List.length_map, List.length_map]
  rfl

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The span of the classes of the diagrams whose numbers of legs at the sites satisfy the
condition `P`. -/
def legSpan (P : (S → ℕ) → Prop) : Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ D : TangleDiagram S, P (fun c => D.numLegs c) ∧ x = of k κ D}

variable {κ}

/-- The class of a diagram whose numbers of legs satisfy `P` lies in `legSpan κ P`. -/
theorem of_mem_legSpan {P : (S → ℕ) → Prop} (D : TangleDiagram S)
    (h : P (fun c => D.numLegs c)) : of k κ D ∈ legSpan κ P :=
  Submodule.subset_span ⟨D, h, rfl⟩

/-- A weaker condition on the numbers of legs gives a larger span. -/
theorem legSpan_mono {P Q : (S → ℕ) → Prop} (h : ∀ n, P n → Q n) :
    legSpan (k := k) κ P ≤ legSpan κ Q :=
  Submodule.span_mono fun _ ⟨D, hD, hx⟩ => ⟨D, h _ hD, hx⟩

/-- A linear map that sends the classes of the diagrams satisfying `P` into a submodule sends
their span into it. -/
theorem map_mem_of_mem_legSpan {M : Type*} [AddCommGroup M] [Module k M]
    (f : TangleSpace k κ →ₗ[k] M) (N : Submodule k M) {P : (S → ℕ) → Prop}
    (h : ∀ D : TangleDiagram S, P (fun c => D.numLegs c) → f (of k κ D) ∈ N)
    {x : TangleSpace k κ}
    (hx : x ∈ legSpan κ P) : f x ∈ N := by
  have key : legSpan (k := k) κ P ≤ N.comap f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    exact h D hD
  exact key hx

section algebra

variable [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The unit lies in the span of the diagrams whose numbers of legs satisfy `P` as soon as `P`
holds for a diagram without legs. -/
theorem one_mem_legSpan {P : (S → ℕ) → Prop} (h : P 0) :
    (1 : TangleSpace k κ) ∈ legSpan κ P := by
  rw [stack_one_def]
  exact of_mem_legSpan (empty S) h

/-- Products add the numbers of legs. -/
theorem mul_mem_legSpan {P₁ P₂ P : (S → ℕ) → Prop} {x y : TangleSpace k κ}
    (hx : x ∈ legSpan κ P₁) (hy : y ∈ legSpan κ P₂)
    (h : ∀ m n, P₁ m → P₂ n → P (m + n)) : x * y ∈ legSpan κ P := by
  refine map_mem_of_mem_legSpan (LinearMap.mulRight k y) (legSpan κ P) (fun D hD => ?_) hx
  refine map_mem_of_mem_legSpan (LinearMap.mulLeft k (of k κ D)) (legSpan κ P) (fun E hE => ?_) hy
  rw [LinearMap.mulLeft_apply, of_mul_of]
  refine of_mem_legSpan (D.stack E) ?_
  have e : (fun c => (D.stack E).numLegs c) = (fun c => D.numLegs c) + fun c => E.numLegs c :=
    numLegs_stack_eq_add D E
  rw [e]
  exact h _ _ hD hE

variable {s q : S} (hs : κ s = SiteKind.asterisk) (hq : κ q = SiteKind.asterisk)

/-- A merging of a leg of colour `q` removes one leg of colour `q`: the sum of all mergings of
the legs of colour `q` into the legs of colour `s` maps the span for a condition `P` into the
span for a condition `Q` that holds for the numbers of legs so obtained. -/
theorem fuseSum_mem_legSpan {P Q : (S → ℕ) → Prop} {x : TangleSpace k κ}
    (hx : x ∈ legSpan κ P)
    (h : ∀ n m, P n → m q + 1 = n q → (∀ c, c ≠ q → m c = n c) → Q m) :
    fuseSum κ s q hs hq x ∈ legSpan κ Q := by
  refine map_mem_of_mem_legSpan (fuseSum κ s q hs hq) (legSpan κ Q) (fun D hD => ?_) hx
  rw [fuseSum_of]
  refine Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun v _ => ?_
  unfold fuseTerm
  split_ifs with hvl hm
  · exact of_mem_legSpan (D.fuse v l hvl) (h _ _ hD (numLegs_fuse_of_mem D hvl hm.2)
      fun c hc => numLegs_fuse_of_notMem D v l hvl c fun hl => D.legs_disjoint c q hc hl hm.2)
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

/-- The sum of all mergings of the legs of colour `q` into the legs of colour `s` vanishes on
the diagrams without legs of colour `q` or without legs of colour `s`. -/
theorem fuseSum_eq_zero_of_mem_legSpan {P : (S → ℕ) → Prop} {x : TangleSpace k κ}
    (hx : x ∈ legSpan κ P) (h : ∀ n, P n → n q = 0 ∨ n s = 0) :
    fuseSum κ s q hs hq x = 0 := by
  refine (Submodule.mem_bot k).mp
    (map_mem_of_mem_legSpan (fuseSum κ s q hs hq) ⊥ (fun D hD => ?_) hx)
  rw [Submodule.mem_bot, fuseSum_of]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun v _ => ?_
  rcases h _ hD with h0 | h0
  · exact fuseTerm_of_notMem_right D fun hl => by
      rw [List.length_eq_zero_iff.mp h0] at hl
      exact List.not_mem_nil hl
  · exact fuseTerm_of_notMem_left D fun hv => by
      rw [List.length_eq_zero_iff.mp h0] at hv
      exact List.not_mem_nil hv

/-- The sum of all mergings on two stacked diagrams, the first without legs of the colours `s`
and `q`. -/
theorem fuseSum_stack_of_left_legs_eq_nil (X Y : TangleDiagram S) (hXs : X.legs s = [])
    (hXq : X.legs q = []) :
    (X.stack Y).fuseSum k κ s q = of k κ X * Y.fuseSum k κ s q := by
  have h1 : ∀ (l : X.L) (v : X.L ⊕ Y.L), fuseTerm k κ s q (X.stack Y) v (Sum.inl l) = 0 :=
    fun l v => fuseTerm_of_notMem_right (X.stack Y) fun h => by
      have := (inl_mem_stack_legs X Y q l).mp h
      rw [hXq] at this
      exact List.not_mem_nil this
  have h2 : ∀ (l : Y.L) (v : X.L), fuseTerm k κ s q (X.stack Y) (Sum.inl v) (Sum.inr l) = 0 :=
    fun l v => fuseTerm_of_notMem_left (X.stack Y) fun h => by
      have := (inl_mem_stack_legs X Y s v).mp h
      rw [hXs] at this
      exact List.not_mem_nil this
  change (∑ l : X.L ⊕ Y.L, ∑ v : X.L ⊕ Y.L, fuseTerm k κ s q (X.stack Y) v l) = _
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun l _ => Finset.sum_eq_zero fun v _ => h1 l v),
    zero_add]
  unfold TangleDiagram.fuseSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun v _ => h2 l v), zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => fuseTerm_stack_inr_inr X Y v l

/-- The sum of all mergings on two stacked diagrams, the second without legs of the colours `s`
and `q`. -/
theorem fuseSum_stack_of_right_legs_eq_nil (Y X : TangleDiagram S) (hXs : X.legs s = [])
    (hXq : X.legs q = []) :
    (Y.stack X).fuseSum k κ s q = Y.fuseSum k κ s q * of k κ X := by
  have h1 : ∀ (l : X.L) (v : Y.L ⊕ X.L), fuseTerm k κ s q (Y.stack X) v (Sum.inr l) = 0 :=
    fun l v => fuseTerm_of_notMem_right (Y.stack X) fun h => by
      have := (inr_mem_stack_legs Y X q l).mp h
      rw [hXq] at this
      exact List.not_mem_nil this
  have h2 : ∀ (l : Y.L) (v : X.L), fuseTerm k κ s q (Y.stack X) (Sum.inr v) (Sum.inl l) = 0 :=
    fun l v => fuseTerm_of_notMem_left (Y.stack X) fun h => by
      have := (inr_mem_stack_legs Y X s v).mp h
      rw [hXs] at this
      exact List.not_mem_nil this
  change (∑ l : Y.L ⊕ X.L, ∑ v : Y.L ⊕ X.L, fuseTerm k κ s q (Y.stack X) v l) = _
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := Finset.univ) (f := fun l : X.L =>
    ∑ v : Y.L ⊕ X.L, fuseTerm k κ s q (Y.stack X) v (Sum.inr l))
    (fun l _ => Finset.sum_eq_zero fun v _ => h1 l v), add_zero]
  unfold TangleDiagram.fuseSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := Finset.univ) (f := fun v : X.L =>
    fuseTerm k κ s q (Y.stack X) (Sum.inr v) (Sum.inl l)) (fun v _ => h2 l v), add_zero,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => fuseTerm_stack_inl_inl Y X v l

/-- A factor without legs of the colours `s` and `q`, on the left, comes out of the sum of all
mergings of the legs of colour `q` into the legs of colour `s`. -/
theorem fuseSum_mul_of_mem_legSpan_left {A : TangleSpace k κ}
    (hA : A ∈ legSpan κ fun n => n s = 0 ∧ n q = 0) (B : TangleSpace k κ) :
    fuseSum κ s q hs hq (A * B) = A * fuseSum κ s q hs hq B := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨X, hX, rfl⟩ := hA
    induction B using induction_on with
    | h0 => simp
    | hof Y =>
      rw [of_mul_of, fuseSum_of, fuseSum_of]
      exact fuseSum_stack_of_left_legs_eq_nil X Y (List.length_eq_zero_iff.mp hX.1)
        (List.length_eq_zero_iff.mp hX.2)
    | hadd x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
    | hsmul a x hx => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hx]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, map_add, add_mul, hx, hy]
  | smul a x _ hx => rw [smul_mul_assoc, map_smul, smul_mul_assoc, hx]

/-- A factor without legs of the colours `s` and `q`, on the right, comes out of the sum of all
mergings of the legs of colour `q` into the legs of colour `s`. -/
theorem fuseSum_mul_of_mem_legSpan_right {A : TangleSpace k κ}
    (hA : A ∈ legSpan κ fun n => n s = 0 ∧ n q = 0) (B : TangleSpace k κ) :
    fuseSum κ s q hs hq (B * A) = fuseSum κ s q hs hq B * A := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨X, hX, rfl⟩ := hA
    induction B using induction_on with
    | h0 => simp
    | hof Y =>
      rw [of_mul_of, fuseSum_of, fuseSum_of]
      exact fuseSum_stack_of_right_legs_eq_nil Y X (List.length_eq_zero_iff.mp hX.1)
        (List.length_eq_zero_iff.mp hX.2)
    | hadd x y hx hy => rw [add_mul, map_add, map_add, add_mul, hx, hy]
    | hsmul a x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add, mul_add, hx, hy]
  | smul a x _ hx => rw [mul_smul_comm, map_smul, mul_smul_comm, hx]

/-- A combination of diagrams without legs on the strands lies in the span of the diagrams all
of whose legs are free. -/
theorem mem_freeLegged_of_mem_legSpan {P : (S → ℕ) → Prop} {x : TangleSpace k κ}
    (hx : x ∈ legSpan κ P) (h : ∀ n, P n → ∀ s, κ s = SiteKind.interval → n s = 0) :
    x ∈ freeLegged (k := k) κ := by
  refine map_mem_of_mem_legSpan LinearMap.id (freeLegged κ) (fun D hD => ?_) hx
  exact Submodule.subset_span ⟨D, fun t ht => List.length_eq_zero_iff.mp (h _ hD t ht), rfl⟩

end algebra

section examples

variable [DecidableEq S]

/-- The class of `n` parallel struts between the sites `s` and `t` lies in the span of the
diagrams whose numbers of legs satisfy `P` as soon as `P` holds for `n` legs at `s`, `n` legs at
`t` and none elsewhere. -/
theorem of_struts_mem_legSpan {s t : S} (hst : s ≠ t) (n : ℕ) {P : (S → ℕ) → Prop}
    (h : P (fun c => if c = s ∨ c = t then n else 0)) :
    of k κ (struts s t hst n) ∈ legSpan κ P := by
  refine of_mem_legSpan (struts s t hst n) ?_
  have e : (fun c => (struts s t hst n).numLegs c) = fun c => if c = s ∨ c = t then n else 0 := by
    funext c
    by_cases hcs : c = s
    · subst hcs
      rw [if_pos (Or.inl rfl)]
      exact (congrArg List.length (struts_legs_left c t hst n)).trans
        ((List.length_map _).trans List.length_finRange)
    · by_cases hct : c = t
      · subst hct
        rw [if_pos (Or.inr rfl)]
        exact (congrArg List.length (struts_legs_right s c hst n)).trans
          ((List.length_map _).trans List.length_finRange)
      · rw [if_neg (not_or.mpr ⟨hcs, hct⟩)]
        exact congrArg List.length (struts_legs_of_ne s t hst n hcs hct)
  rw [e]
  exact h

end examples

end TangleSpace

end Jacobi

end
