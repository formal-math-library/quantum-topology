/-
Leading scalars of maps between the top algebras of a cube and their gauge.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.LastTurnedGauge
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.TopAlgebra
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Leading scalars on the edges of the top annular cube

Over a state whose meetings lie on different circles the top annular algebra is the quotient of
the polynomials in the segments by `Seam.StrandCode.topIdeal`; it is graded, and what lies above
degree `δ` is `Seam.StrandCode.deepIdeal`.  Let polynomials `z` on the edges of the cube carry the
ideals into each other, let `z'` go back where the coordinates after the edge are oriented, with
`z z'` a nonzero multiple of the sum of the two segments, and let the squares vanish and the mixed
squares at a last turned coordinate too (`Seam.StrandCode.IsEdgeSystem`).  Then each `z` is a
scalar times the factor of its edge up to higher degree, and with the signs of the cube these
scalars are quotients of one nowhere vanishing function of the states.

The bottom edge at the last turned coordinate decides which square is used: after a merge the
composite upwards sees the scalars, after a split the composite that goes down at that coordinate.

## Main declarations

* `FloerLinks.GrigsbyNi.Seam.StrandCode.deepIdeal`, `mem_deepIdeal_iff`.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.IsEdgeSystem`.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.IsEdgeSystem.exists_gauge`: the gauge.
-/

open KhovanovB KhovanovB.CubeCommutes Function MvPolynomial

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam.StrandCode

variable {n m : ℕ} (S : StrandCode n m) (K : Type*) [Field K]

/-- The meetings lie on different circles. -/
def IsTopState (s : Fin m → Bool) : Prop := Injective fun j : Fin n => S.circ s (Sum.inl j)

/-- The segment that ends at the second passage of a crossing. -/
abbrev segIn (c : Fin m) : Node n m := S.inSeg (Sum.inr (c, false))

/-- The segment that starts at the second passage of a crossing. -/
abbrev segOut (c : Fin m) : Node n m := Sum.inr (c, false)

/-- The sum of the two segments at a crossing. -/
def segSum (c : Fin m) : MvPolynomial (Node n m) K := X (S.segIn c) + X (segOut c)

/-- The relations of a state together with what lies above degree `δ`. -/
def deepIdeal (s : Fin m → Bool) (δ : ℕ) : Ideal (MvPolynomial (Node n m) K) :=
  S.topIdeal K s ⊔ idealOfVars (Node n m) K ^ (δ + 1)

/-- The number of circles labelled `x`. -/
def xCount (x : S.TopGen) : ℕ := (Finset.univ.filter fun C => x.1.2 C = true).card

variable {S K}

/-- The monomial of a labelling has as degree the number of circles labelled `x`. -/
theorem degree_eq_xCount {x : S.TopGen} {d : Node n m →₀ ℕ}
    (h : IsLabelling (S.circ x.1.1) d x.1.2) : Finsupp.degree d = S.xCount x := by
  have h1 : ∑ C, CircleWeight.circleWeight (S.circ x.1.1) (fun y => (d y : ℤ)) C =
      ∑ C, if x.1.2 C then (1 : ℤ) else 0 := Finset.sum_congr rfl fun C _ => h C
  unfold CircleWeight.circleWeight at h1
  rw [Finset.sum_comm] at h1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
  rw [Finset.sum_boole] at h1
  rw [Finsupp.degree_eq_sum]
  exact_mod_cast h1

/-- The deep ideal is read on the generators with few labels `x`. -/
theorem mem_deepIdeal_iff (hS : S.IsBounded) {s : Fin m → Bool} (hs : S.IsTopState s) {δ : ℕ}
    {r : MvPolynomial (Node n m) K} :
    r ∈ S.deepIdeal K s δ ↔
      ∀ x : S.TopGen, x.1.1 = s → S.xCount x ≤ δ → S.topPoly K s r x = 0 := by
  classical
  have hhigh : ∀ f ∈ idealOfVars (Node n m) K ^ (δ + 1), ∀ x : S.TopGen, S.xCount x ≤ δ →
      S.topPoly K s f x = 0 := by
    intro f hf x hx
    rw [f.as_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [topPoly_monomial, if_neg]
    rintro ⟨-, hl⟩
    have := (mem_pow_idealOfVars_iff _ _).1 hf d hd
    rw [degree_eq_xCount hl] at this
    omega
  constructor
  · intro hr x _ hx
    obtain ⟨j, hj, f, hf, rfl⟩ := Submodule.mem_sup.1 hr
    rw [map_add, Pi.add_apply, topPoly_eq_zero_of_mem hS hj, Pi.zero_apply, zero_add,
      hhigh f hf x hx]
  · intro h
    let low := ∑ d ∈ r.support.filter (fun d => Finsupp.degree d ≤ δ), monomial d (r.coeff d)
    let high := ∑ d ∈ r.support.filter (fun d => ¬Finsupp.degree d ≤ δ), monomial d (r.coeff d)
    have hsplit : r = low + high := by
      rw [Finset.sum_filter_add_sum_filter_not]
      exact r.as_sum
    have hhi : high ∈ idealOfVars (Node n m) K ^ (δ + 1) := by
      refine sum_mem fun d hd => (mem_pow_idealOfVars_iff _ _).2 fun e he => ?_
      have he' := support_monomial_subset he
      rw [Finset.mem_singleton] at he'
      have := (Finset.mem_filter.1 hd).2
      subst he'
      omega
    have hlow : low ∈ S.topIdeal K s := by
      have : low ∈ LinearMap.ker (S.topPoly K s) := by
        refine LinearMap.mem_ker.2 (funext fun x => ?_)
        by_cases hxs : x.1.1 = s
        swap
        · exact topPoly_eq_zero_of_ne hxs _
        by_cases hx : S.xCount x ≤ δ
        · have h0 := h x hxs hx
          rwa [hsplit, map_add, Pi.add_apply, hhigh high hhi x hx, add_zero] at h0
        · rw [map_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun d hd => ?_
          rw [topPoly_monomial, if_neg]
          rintro ⟨-, hl⟩
          have := (Finset.mem_filter.1 hd).2
          rw [degree_eq_xCount hl] at this
          omega
      rwa [ker_topPoly hS hs] at this
    rw [hsplit]
    exact add_mem (Ideal.mem_sup_left hlow) (Ideal.mem_sup_right hhi)

open scoped Classical in
/-- The value of a product with a variable: the label of its circle is taken away. -/
theorem topPoly_mul_X {s : Fin m → Bool} (f : MvPolynomial (Node n m) K)
    (y : Node n m) (l : S.Circle s → Bool) (hl : S.deg ⟨s, l⟩ = n)
    (hl' : S.deg ⟨s, update l (S.circ s y) false⟩ = n) :
    S.topPoly K s (f * X y) ⟨⟨s, l⟩, hl⟩ =
      if l (S.circ s y) then S.topPoly K s f ⟨⟨s, update l (S.circ s y) false⟩, hl'⟩ else 0 := by
  induction f using MvPolynomial.induction_on' with
  | add u v hu hv =>
    rw [add_mul, map_add, map_add, Pi.add_apply, Pi.add_apply, hu, hv]
    split_ifs <;> simp
  | monomial d r =>
    rw [X, monomial_mul, mul_one, topPoly_monomial, topPoly_monomial, ← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [true_and]
    constructor
    · intro h
      have h0 := h (S.circ s y)
      rw [circleWeight_monomial_add, if_pos rfl] at h0
      have h1 := circleWeight_nat_nonneg (S.circ s) d (S.circ s y)
      have hy : l (S.circ s y) = true := by
        by_contra hc
        simp only [Bool.not_eq_true] at hc
        rw [hc] at h0
        simp only [Bool.false_eq_true, if_false] at h0
        omega
      refine ⟨hy, fun C => ?_⟩
      have hC := h C
      rw [circleWeight_monomial_add] at hC
      rcases eq_or_ne C (S.circ s y) with rfl | hne
      · rw [update_self]
        rw [hy] at h0
        simp at h0 ⊢
        omega
      · rw [update_of_ne hne]
        rwa [if_neg hne.symm, add_zero] at hC
    · rintro ⟨hy, h⟩ C
      rw [circleWeight_monomial_add, h C]
      rcases eq_or_ne C (S.circ s y) with rfl | hne
      · rw [update_self, if_pos rfl, hy]
        simp
      · rw [update_of_ne hne, if_neg hne.symm, add_zero]

open scoped Classical in
/-- A constant is read on the generator without labels `x`. -/
theorem topPoly_C (s : Fin m → Bool) (r : K) (x : S.TopGen) :
    S.topPoly K s (C r) x = if x.1.1 = s ∧ ∀ E, x.1.2 E = false then r else 0 := by
  rw [← monomial_zero', topPoly_monomial]
  refine if_congr (and_congr_right fun _ => forall_congr' fun E => ?_) rfl rfl
  cases x.1.2 E <;> simp [CircleWeight.circleWeight]

/-- A circle without a meeting. -/
def IsFree (S : StrandCode n m) (s : Fin m → Bool) (C : S.Circle s) : Prop :=
  ∀ j, S.circ s (Sum.inl j) ≠ C

/-- A labelling of degree `n` of a state. -/
theorem deg_eq_of_free (hS : S.IsBounded) {s : Fin m → Bool} (hs : S.IsTopState s)
    {l : S.Circle s → Bool} (hl : ∀ C, l C = true → S.IsFree s C) : S.deg ⟨s, l⟩ = n :=
  (S.deg_eq_iff hS _).2 ⟨hs, fun j => Bool.eq_false_iff.2 fun h => hl _ h j rfl⟩

/-- The labels `x` of a generator of degree `n` are on circles without meetings. -/
theorem isFree_of_label (hS : S.IsBounded) (x : S.TopGen) {C : S.Circle x.1.1}
    (h : x.1.2 C = true) : S.IsFree x.1.1 C := fun j hj => by
  have := ((S.deg_eq_iff hS x.1).1 x.2).2 j
  rw [hj, h] at this
  exact Bool.noConfusion this

/-- **The leading scalar at a finer state**: a polynomial killed by the difference of two segments
on different circles is a multiple of their sum up to higher degree. -/
theorem exists_scalar_segSum (hS : S.IsBounded) {s : Fin m → Bool} (hs : S.IsTopState s)
    {c : Fin m} (hab : S.circ s (S.segIn c) ≠ S.circ s (segOut c))
    (hfree : S.IsFree s (S.circ s (S.segIn c)) ∨ S.IsFree s (S.circ s (segOut c)))
    {g : MvPolynomial (Node n m) K}
    (hg : g * (X (S.segIn c) - X (segOut c)) ∈ S.topIdeal K s) :
    ∃ q : K, g - C q * S.segSum K c ∈ S.deepIdeal K s 1 := by
  classical
  set A := S.circ s (S.segIn c) with hA
  set B := S.circ s (segOut c) with hB
  -- the values at labellings
  let val : (S.Circle s → Bool) → K := fun l =>
    if h : S.deg ⟨s, l⟩ = n then S.topPoly K s g ⟨⟨s, l⟩, h⟩ else 0
  have hval : ∀ l (h : S.deg ⟨s, l⟩ = n), S.topPoly K s g ⟨⟨s, l⟩, h⟩ = val l := fun l h => by
    simp only [val, dif_pos h]
  have key : ∀ l : S.Circle s → Bool, (∀ E, l E = true → S.IsFree s E) →
      (if l A then val (update l A false) else 0) = if l B then val (update l B false) else 0 := by
    intro l hl
    have hd := deg_eq_of_free hS hs hl
    have hd' : ∀ E, S.deg ⟨s, update l E false⟩ = n := fun E => deg_eq_of_free hS hs fun F h => by
      rcases eq_or_ne F E with rfl | hne
      · simp at h
      · exact hl F (by rwa [update_of_ne hne] at h)
    have h0 : S.topPoly K s (g * X (S.segIn c) - g * X (segOut c)) ⟨⟨s, l⟩, hd⟩ = 0 := by
      rw [← mul_sub, topPoly_eq_zero_of_mem hS hg, Pi.zero_apply]
    rw [map_sub, Pi.sub_apply, sub_eq_zero, topPoly_mul_X g _ l hd (hd' _),
      topPoly_mul_X g _ l hd (hd' _), hval, hval] at h0
    exact h0
  let none' : S.Circle s → Bool := fun _ => false
  let one' : S.Circle s → S.Circle s → Bool := fun E F => decide (F = E)
  have hone : ∀ E, S.IsFree s E → ∀ F, one' E F = true → S.IsFree s F := fun E hE F h => by
    obtain rfl := of_decide_eq_true h; exact hE
  have hup : ∀ E, update (one' E) E false = none' := fun E => by
    funext F; rcases eq_or_ne F E with rfl | h <;> simp [one', none', *]
  have h00 : val none' = 0 := by
    rcases hfree with h | h
    · have := key (one' A) (hone A h)
      simpa [one', hab.symm, hup] using this
    · have := key (one' B) (hone B h)
      simpa [one', hab, hup] using this.symm
  have htwo : ∀ E F, S.IsFree s E → S.IsFree s F →
      ∀ G, decide (G = E ∨ G = F) = true → S.IsFree s G := fun E F hE hF G h => by
    rcases of_decide_eq_true h with rfl | rfl <;> assumption
  have hdrop : ∀ E F : S.Circle s, E ≠ F →
      update (fun G => decide (G = E ∨ G = F)) E false = one' F := fun E F hne => by
    funext G
    rcases eq_or_ne G E with rfl | h
    · simp [one', hne]
    · simp [one', h]
  have hdrop' : ∀ E F : S.Circle s, E ≠ F →
      update (fun G => decide (G = E ∨ G = F)) F false = one' E := fun E F hne => by
    rw [show (fun G => decide (G = E ∨ G = F)) = fun G => decide (G = F ∨ G = E) by
      funext G; simp [or_comm], hdrop F E hne.symm]
  let q : K := if S.IsFree s A then val (one' A) else val (one' B)
  have h1 : ∀ D, S.IsFree s D → val (one' D) = if D = A ∨ D = B then q else 0 := by
    intro D hD
    split_ifs with hDAB
    · by_cases hfA : S.IsFree s A
      · rcases hDAB with rfl | rfl
        · simp [q, hfA]
        · have := key _ (htwo A B hfA hD)
          simp only [decide_true, true_or, or_true, if_true, hdrop A B hab, hdrop' A B hab] at this
          simp [q, hfA, this]
      · rcases hDAB with rfl | rfl
        · exact absurd hD hfA
        · simp [q, hfA]
    · simp only [not_or] at hDAB
      rcases hfree with h | h
      · have := key _ (htwo A D h hD)
        rw [hdrop A D (Ne.symm hDAB.1)] at this
        simpa [hab.symm, Ne.symm hDAB.2] using this
      · have := key _ (htwo B D h hD)
        rw [hdrop B D (Ne.symm hDAB.2)] at this
        simpa [hab, Ne.symm hDAB.1] using this.symm
  refine ⟨q, (mem_deepIdeal_iff hS hs).2 ?_⟩
  rintro ⟨⟨t, l⟩, hd⟩ (ht : t = s) hx
  subst ht
  have hfr : ∀ E, l E = true → S.IsFree t E := fun E h => isFree_of_label hS ⟨⟨t, l⟩, hd⟩ h
  have hd' : ∀ E, S.deg ⟨t, update l E false⟩ = n := fun E => deg_eq_of_free hS hs fun F h => by
    rcases eq_or_ne F E with rfl | hne
    · simp at h
    · exact hfr F (by rwa [update_of_ne hne] at h)
  have hC : ∀ y, S.topPoly K t (C q * X y) ⟨⟨t, l⟩, hd⟩ =
      if l (S.circ t y) ∧ ∀ F, update l (S.circ t y) false F = false then q else 0 := fun y => by
    rw [topPoly_mul_X _ y l hd (hd' _), topPoly_C, ← ite_and]
    simp
  rw [map_sub, Pi.sub_apply, sub_eq_zero, segSum, mul_add, map_add, Pi.add_apply, hC, hC, hval]
  have hle : (Finset.univ.filter fun E => l E = true).card ≤ 1 := hx
  by_cases hall : ∀ E, l E = false
  · rw [show l = none' from funext hall, h00]
    simp [none']
  · simp only [not_forall, Bool.not_eq_false] at hall
    obtain ⟨D, hD⟩ := hall
    have hl : l = one' D := funext fun F => by
      rcases eq_or_ne F D with rfl | hne
      · simp [one', hD]
      · simp only [one', hne, decide_false]
        by_contra hF
        exact hne (Finset.card_le_one.1 hle F (by simpa using hF) D (by simp [hD]))
    rw [hl, h1 D (hfr D hD)]
    have hiff : ∀ E, (one' D E = true ∧ ∀ F, update (one' D) E false F = false) ↔ E = D := by
      intro E
      refine ⟨fun h => of_decide_eq_true h.1, fun h => ?_⟩
      subst h
      exact ⟨by simp [one'], fun F => congrFun (hup E) F⟩
    simp only [hiff, ← hA, ← hB]
    rcases eq_or_ne D A with rfl | hDA
    · simp [hab.symm]
    · rcases eq_or_ne D B with rfl | hDB
      · simp [hab]
      · simp [hDA, hDB, Ne.symm hDA, Ne.symm hDB]

open scoped Classical in
/-- A multiple of the sum of two segments on different circles vanishes to degree one only if the
multiple is zero. -/
theorem eq_zero_of_segSum_mem (hS : S.IsBounded) {s : Fin m → Bool} (hs : S.IsTopState s)
    {c : Fin m} (hab : S.circ s (S.segIn c) ≠ S.circ s (segOut c))
    (hfree : S.IsFree s (S.circ s (S.segIn c)) ∨ S.IsFree s (S.circ s (segOut c)))
    {r : K} (h : C r * S.segSum K c ∈ S.deepIdeal K s 1) : r = 0 := by
  obtain ⟨D, hD, hDab⟩ : ∃ D, S.IsFree s D ∧
      (D = S.circ s (S.segIn c) ∨ D = S.circ s (segOut c)) := by
    rcases hfree with h' | h'
    · exact ⟨_, h', Or.inl rfl⟩
    · exact ⟨_, h', Or.inr rfl⟩
  have hd : S.deg ⟨s, fun E => decide (E = D)⟩ = n := deg_eq_of_free hS hs fun E hE => by
    obtain rfl := of_decide_eq_true hE; exact hD
  have h0 := (mem_deepIdeal_iff hS hs).1 h ⟨⟨s, fun E => decide (E = D)⟩, hd⟩ rfl
    (le_of_eq (by rw [xCount, Finset.card_eq_one]; exact ⟨D, by ext E; simp⟩))
  have hX : ∀ y, S.topPoly K s (C r * X y) ⟨⟨s, fun E => decide (E = D)⟩, hd⟩ =
      if S.circ s y = D then r else 0 := fun y => by
    rw [topPoly_mul_X _ y _ hd (deg_eq_of_free hS hs fun E hE => by
      rcases eq_or_ne E (S.circ s y) with rfl | hne
      · simp at hE
      · rw [update_of_ne hne] at hE
        obtain rfl := of_decide_eq_true hE; exact hD), topPoly_C, ← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [decide_eq_true_eq, and_iff_left_iff_imp, true_and]
    rintro rfl F
    rcases eq_or_ne F (S.circ s y) with rfl | hne <;> simp [*]
  rw [segSum, mul_add, map_add, Pi.add_apply, hX, hX] at h0
  rcases hDab with rfl | rfl
  · simpa [hab.symm] using h0
  · simpa [hab] using h0

/-- A constant vanishes to degree zero only if it is zero. -/
theorem eq_zero_of_C_mem (hS : S.IsBounded) {s : Fin m → Bool} (hs : S.IsTopState s) {r : K}
    (h : C r ∈ S.deepIdeal K s 0) : r = 0 := by
  have hd : S.deg ⟨s, fun _ => false⟩ = n :=
    deg_eq_of_free hS hs fun E hE => Bool.noConfusion hE
  have h0 := (mem_deepIdeal_iff hS hs).1 h ⟨⟨s, fun _ => false⟩, hd⟩ rfl (by simp [xCount])
  rw [topPoly_C, if_pos ⟨rfl, fun _ => rfl⟩] at h0
  exact h0

/-- Of two circles that merge to a state with the meetings apart one has no meeting. -/
theorem isFree_or_of_refines {s t : Fin m → Bool} {c : Fin m}
    (h : Refines (S.circ s) (S.circ t) (S.segIn c) (segOut c)) (ht : S.IsTopState t) :
    S.IsFree s (S.circ s (S.segIn c)) ∨ S.IsFree s (S.circ s (segOut c)) := by
  by_contra hc
  simp only [IsFree, not_or, not_forall, not_ne_iff] at hc
  obtain ⟨⟨i, hi⟩, j, hj⟩ := hc
  have : (i : Fin n) = j := ht ((h.of_fine_eq hi).trans (h.2.1.trans (h.of_fine_eq hj).symm))
  exact h.1 (by rw [← hi, this, hj])

/-- Two pairs of segments that separate the same circle have one sum. -/
theorem segSum_sub_mem {s t : Fin m → Bool} {c d : Fin m}
    (h : Refines (S.circ s) (S.circ t) (S.segIn d) (segOut d))
    (hu : S.circ t (S.segIn c) = S.circ t (S.segIn d))
    (hv : S.circ t (segOut c) = S.circ t (S.segIn d))
    (hne : S.circ s (S.segIn c) ≠ S.circ s (segOut c)) :
    S.segSum K c - S.segSum K d ∈ S.topIdeal K s := by
  have hX : ∀ y y', S.circ s y = S.circ s y' →
      (X y - X y' : MvPolynomial (Node n m) K) ∈ S.topIdeal K s := fun y y' he =>
    Ideal.subset_span (Or.inl (Or.inl ⟨y, y', S.circ_eq_iff.1 he, rfl⟩))
  rcases (h.coarse_eq_iff _).1 hu with h1 | h1 <;> rcases (h.coarse_eq_iff _).1 hv with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · have := add_mem (hX _ _ h1) (hX _ _ h2)
    convert this using 1
    simp only [segSum]; ring
  · have := add_mem (hX _ _ h1) (hX _ _ h2)
    convert this using 1
    simp only [segSum]; ring
  · exact absurd (h1.trans h2.symm) hne

/-- Leading terms multiply. -/
theorem mul_sub_mem_deepIdeal {t u : Fin m → Bool} {g g' f f' : MvPolynomial (Node n m) K}
    {r r' : K} {i j : ℕ} (hg : g - C r * f ∈ S.deepIdeal K t i)
    (hg' : g' - C r' * f' ∈ S.deepIdeal K u j) (hf : f ∈ idealOfVars (Node n m) K ^ i)
    (hf' : f' ∈ idealOfVars (Node n m) K ^ j)
    (hmap : ∀ p ∈ S.topIdeal K t, p * g' ∈ S.topIdeal K u) :
    g * g' - C (r * r') * (f * f') ∈ S.deepIdeal K u (i + j) := by
  have hg'M : g' ∈ S.topIdeal K u ⊔ idealOfVars (Node n m) K ^ j := by
    obtain ⟨p, hp, e, he, hpe⟩ := Submodule.mem_sup.1 hg'
    have : g' = p + (e + C r' * f') := by linear_combination -hpe
    rw [this]
    exact add_mem (Ideal.mem_sup_left hp) (Ideal.mem_sup_right (add_mem
      (Ideal.pow_le_pow_right (Nat.le_succ j) he) (Ideal.mul_mem_left _ _ hf')))
  have h1 : (g - C r * f) * g' ∈ S.deepIdeal K u (i + j) := by
    obtain ⟨p, hp, e, he, hpe⟩ := Submodule.mem_sup.1 hg
    rw [← hpe, add_mul]
    refine add_mem (Ideal.mem_sup_left (hmap p hp)) ?_
    obtain ⟨p', hp', e', he', rfl⟩ := Submodule.mem_sup.1 hg'M
    rw [mul_add]
    refine add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hp')) (Ideal.mem_sup_right ?_)
    rw [Nat.add_right_comm, pow_add]
    exact Ideal.mul_mem_mul he he'
  have h2 : C r * f * (g' - C r' * f') ∈ S.deepIdeal K u (i + j) := by
    obtain ⟨p, hp, e, he, hpe⟩ := Submodule.mem_sup.1 hg'
    rw [← hpe, mul_add]
    refine add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hp)) (Ideal.mem_sup_right ?_)
    rw [Nat.add_assoc, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hf he)
  convert add_mem h1 h2 using 1
  rw [C_mul]
  ring

variable (S) in
/-- Polynomials on the edges between states with the meetings apart that carry the relations into
each other, square to zero and, where the coordinates after the edge are oriented, have partners
going back: their composites are multiples `κ` of the sum of the two segments and anticommute
with the edges at earlier crossings. -/
structure IsEdgeSystem (z z' : (Fin m → Bool) → Fin m → MvPolynomial (Node n m) K)
    (κ : Fin m → K) : Prop where
  mergeOrSplit : ∀ s c, s c = false → S.IsTopState s → S.IsTopState (update s c true) →
    S.IsMergeOrSplit s c
  map_mem : ∀ s c, s c = false → S.IsTopState s → S.IsTopState (update s c true) →
    ∀ f ∈ S.topIdeal K s, f * z s c ∈ S.topIdeal K (update s c true)
  back_mem : ∀ s c, s c = false → (∀ j, c < j → s j = S.oriented j) → S.IsTopState s →
    S.IsTopState (update s c true) →
    ∀ f ∈ S.topIdeal K (update s c true), f * z' (update s c true) c ∈ S.topIdeal K s
  composite : ∀ s c, s c = false → (∀ j, c < j → s j = S.oriented j) → S.IsTopState s →
    S.IsTopState (update s c true) →
    z s c * z' (update s c true) c - C (κ c) * S.segSum K c ∈ S.topIdeal K s ∧
      z s c * z' (update s c true) c - C (κ c) * S.segSum K c ∈
        S.topIdeal K (update s c true)
  scalar_ne_zero : ∀ c, κ c ≠ 0
  square : ∀ s c d, d < c → s c = false → s d = false → (∀ j, c < j → s j = S.oriented j) →
    S.IsTopState s → S.IsTopState (update s c true) → S.IsTopState (update s d true) →
    S.IsTopState (update (update s c true) d true) →
    z s c * z (update s c true) d + z s d * z (update s d true) c ∈
      S.topIdeal K (update (update s c true) d true)
  mixed : ∀ s c d, d < c → s c = false → s d = false → (∀ j, c < j → s j = S.oriented j) →
    S.IsTopState s → S.IsTopState (update s c true) → S.IsTopState (update s d true) →
    S.IsTopState (update (update s c true) d true) →
    z (update s c true) d * z' (update (update s c true) d true) c +
        z' (update s c true) c * z s d ∈ S.topIdeal K (update s d true)
  last_turned : ∀ s c, S.IsTopState s → s c = !S.oriented c →
    (∀ j, c < j → s j = S.oriented j) → S.IsTopState (update s c (S.oriented c))

namespace IsEdgeSystem

variable {z z' : (Fin m → Bool) → Fin m → MvPolynomial (Node n m) K} {κ : Fin m → K}

open scoped Classical in
/-- The degree of the factor of an edge. -/
def factorDegree (S : StrandCode n m) (s : Fin m → Bool) (c : Fin m) : ℕ :=
  if S.circ s (S.segIn c) = S.circ s (segOut c) then 1 else 0

/-- The factor of an edge has its degree. -/
theorem edgeFactor_eq (s : Fin m → Bool) (c : Fin m) :
    S.edgeFactor K s c =
      if S.circ s (S.segIn c) = S.circ s (segOut c) then S.segSum K c else 1 := by
  classical
  rw [edgeFactor]
  exact if_congr S.circ_eq_iff.symm rfl rfl

/-- A multiple of the sum of two segments lies in the first power of the variables. -/
theorem segSum_mem (c : Fin m) : S.segSum K c ∈ idealOfVars (Node n m) K ^ 1 := by
  rw [pow_one]
  exact add_mem (Ideal.subset_span ⟨_, rfl⟩) (Ideal.subset_span ⟨_, rfl⟩)

variable (h : S.IsEdgeSystem z z' κ)
include h

/-- Every edge has a leading scalar. -/
theorem exists_scalar (hS : S.IsBounded) {s : Fin m → Bool} {c : Fin m} (hc : s c = false)
    (hs : S.IsTopState s) (ht : S.IsTopState (update s c true)) :
    ∃ q : K, z s c - C q * S.edgeFactor K s c ∈
      S.deepIdeal K (update s c true) (factorDegree S s c) := by
  classical
  rw [edgeFactor_eq, factorDegree]
  split_ifs with hsp
  · have hr := (h.mergeOrSplit s c hc hs ht).split hsp
    refine exists_scalar_segSum hS ht hr.1 (isFree_or_of_refines hr hs) ?_
    rw [mul_comm]
    exact h.map_mem s c hc hs ht _
      (Ideal.subset_span (Or.inl (Or.inl ⟨_, _, S.circ_eq_iff.1 hsp, rfl⟩)))
  · refine ⟨constantCoeff (z s c), Ideal.mem_sup_right ?_⟩
    rw [mul_one, zero_add, mem_pow_idealOfVars_iff']
    intro x hx
    obtain rfl : x = 0 := Finsupp.degree_eq_zero_iff _ |>.1 (by omega)
    simp [constantCoeff_eq]

/-- The scalar of an edge whose later coordinates are oriented, and that of its partner. -/
theorem exists_back_scalar (hS : S.IsBounded) {s : Fin m → Bool} {c : Fin m} (hc : s c = false)
    (hup : ∀ j, c < j → s j = S.oriented j) (hs : S.IsTopState s)
    (ht : S.IsTopState (update s c true)) {q : K}
    (hq : z s c - C q * S.edgeFactor K s c ∈
      S.deepIdeal K (update s c true) (factorDegree S s c)) :
    q ≠ 0 ∧ z' (update s c true) c -
      C (κ c / q) * (if S.circ s (S.segIn c) = S.circ s (segOut c) then 1 else S.segSum K c) ∈
      S.deepIdeal K s (1 - factorDegree S s c) := by
  classical
  have hms := h.mergeOrSplit s c hc hs ht
  obtain ⟨hcs, hct⟩ := h.composite s c hc hup hs ht
  rw [edgeFactor_eq] at hq
  unfold factorDegree at hq ⊢
  split_ifs with hsp
  · rw [if_pos hsp] at hq
    rw [if_pos hsp] at hq
    have hr := hms.split hsp
    set r := constantCoeff (z' (update s c true) c)
    have hr0 : z' (update s c true) c - C r * 1 ∈ S.deepIdeal K s 0 := by
      refine Ideal.mem_sup_right ?_
      rw [mul_one, mem_pow_idealOfVars_iff']
      intro x hx
      obtain rfl : x = 0 := Finsupp.degree_eq_zero_iff _ |>.1 (by omega)
      simp [r, constantCoeff_eq]
    have hp := mul_sub_mem_deepIdeal hr0 hq
      (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
      (segSum_mem c)
      (fun p hp => h.map_mem s c hc hs ht p hp)
    have : C (r * q - κ c) * S.segSum K c ∈ S.deepIdeal K (update s c true) 1 := by
      rw [show C (r * q - κ c) * S.segSum K c =
          z s c * z' (update s c true) c - C (κ c) * S.segSum K c -
            (z' (update s c true) c * z s c - C (r * q) * (1 * S.segSum K c)) by
        rw [map_sub]; ring]
      exact sub_mem (Ideal.mem_sup_left hct) hp
    have hrq := sub_eq_zero.1
      (eq_zero_of_segSum_mem hS ht hr.1 (isFree_or_of_refines hr hs) this)
    have hq0 : q ≠ 0 := fun h0 => h.scalar_ne_zero c (by rw [← hrq, h0, mul_zero])
    refine ⟨hq0, ?_⟩
    rw [← hrq, mul_div_cancel_right₀ _ hq0, Nat.sub_self]
    exact hr0
  · rw [if_neg hsp] at hq
    rw [if_neg hsp] at hq
    have hr := hms.merge hsp
    obtain ⟨r, hr1⟩ := exists_scalar_segSum hS hs hsp (isFree_or_of_refines hr ht) (c := c)
      (g := z' (update s c true) c) (by
        rw [mul_comm]
        exact h.back_mem s c hc hup hs ht _
          (Ideal.subset_span (Or.inl (Or.inl ⟨_, _, S.circ_eq_iff.1 hr.2.1, rfl⟩))))
    have hp := mul_sub_mem_deepIdeal hq hr1
      (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
      (segSum_mem c)
      (fun p hp => h.back_mem s c hc hup hs ht p hp)
    have : C (q * r - κ c) * S.segSum K c ∈ S.deepIdeal K s 1 := by
      rw [show C (q * r - κ c) * S.segSum K c =
          z s c * z' (update s c true) c - C (κ c) * S.segSum K c -
            (z s c * z' (update s c true) c - C (q * r) * (1 * S.segSum K c)) by
        rw [map_sub]; ring]
      exact sub_mem (Ideal.mem_sup_left hcs) hp
    have hrq := sub_eq_zero.1
      (eq_zero_of_segSum_mem hS hs hsp (isFree_or_of_refines hr ht) this)
    have hq0 : q ≠ 0 := fun h0 => h.scalar_ne_zero c (by rw [← hrq, h0, zero_mul])
    refine ⟨hq0, ?_⟩
    rwa [← hrq, mul_div_cancel_left₀ _ hq0, Nat.sub_zero]

omit h in
/-- Two leading terms with one factor whose sum is deep give a deep multiple of the factor. -/
theorem add_scalar_mem {I : Ideal (MvPolynomial (Node n m) K)}
    {a b f : MvPolynomial (Node n m) K} {r r' : K} (ha : a - C r * f ∈ I) (hb : b - C r' * f ∈ I)
    (hab : a + b ∈ I) : C (r + r') * f ∈ I := by
  rw [show C (r + r') * f = a + b - (a - C r * f) - (b - C r' * f) by rw [map_add]; ring]
  exact sub_mem (sub_mem hab ha) hb

omit h in
/-- The scalars going down at a crossing are inverse to those going up. -/
theorem anticomm_of_inverse {a q q' p p' : K} (ha : a ≠ 0) (hq : q ≠ 0) (hq' : q' ≠ 0)
    (e : p' * (a / q') + a / q * p = 0) : q * p' + p * q' = 0 := by
  have : a * (q * p' + p * q') = q * q' * (p' * (a / q') + a / q * p) := by field_simp
  rw [e, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left ha

omit h in
/-- A leading term may be read with a congruent factor. -/
theorem sub_scalar_mem_congr {I : Ideal (MvPolynomial (Node n m) K)}
    {a f f' : MvPolynomial (Node n m) K} {r : K} (ha : a - C r * f ∈ I) (hf : f - f' ∈ I) :
    a - C r * f' ∈ I := by
  rw [show a - C r * f' = a - C r * f + C r * (f - f') by ring]
  exact add_mem ha (Ideal.mul_mem_left _ _ hf)

/-- **The scalars anticommute on the squares at a last turned coordinate.** -/
theorem scalar_anticomm (hS : S.IsBounded) {s : Fin m → Bool} {c d : Fin m} (hdc : d < c)
    (hc : s c = false) (hd : s d = false) (hup : ∀ j, c < j → s j = S.oriented j)
    (h00 : S.IsTopState s) (h10 : S.IsTopState (update s c true))
    (h01 : S.IsTopState (update s d true))
    (h11 : S.IsTopState (update (update s c true) d true)) {q q' p p' : K}
    (hq : z s c - C q * S.edgeFactor K s c ∈
      S.deepIdeal K (update s c true) (factorDegree S s c))
    (hq' : z (update s d true) c - C q' * S.edgeFactor K (update s d true) c ∈
      S.deepIdeal K (update (update s c true) d true) (factorDegree S (update s d true) c))
    (hp : z s d - C p * S.edgeFactor K s d ∈
      S.deepIdeal K (update s d true) (factorDegree S s d))
    (hp' : z (update s c true) d - C p' * S.edgeFactor K (update s c true) d ∈
      S.deepIdeal K (update (update s c true) d true) (factorDegree S (update s c true) d)) :
    q * p' + p * q' = 0 := by
  classical
  have hT : update (update s d true) c true = update (update s c true) d true :=
    update_comm hdc.ne _ _ s
  have hcd : update s c true d = false := by rw [update_of_ne hdc.ne]; exact hd
  have hdc' : update s d true c = false := by rw [update_of_ne hdc.ne']; exact hc
  have hup' : ∀ j, c < j → update s d true j = S.oriented j := fun j hj => by
    rw [update_of_ne (hdc.trans hj).ne']; exact hup j hj
  have m1 := h.mergeOrSplit s c hc h00 h10
  have m2 := h.mergeOrSplit s d hd h00 h01
  have m1' : MergeOrSplit (S.circ (update s d true)) (S.circ (update (update s c true) d true))
      (S.segIn c) (segOut c) := by
    have := h.mergeOrSplit (update s d true) c hdc' h01 (by rw [hT]; exact h11)
    rw [IsMergeOrSplit, hT] at this
    exact this
  have m2' : MergeOrSplit (S.circ (update s c true)) (S.circ (update (update s c true) d true))
      (S.segIn d) (segOut d) := h.mergeOrSplit (update s c true) d hcd h10 h11
  have hmap1 : ∀ f ∈ S.topIdeal K (update s c true),
      f * z (update s c true) d ∈ S.topIdeal K (update (update s c true) d true) :=
    h.map_mem _ d hcd h10 h11
  have hmap2 : ∀ f ∈ S.topIdeal K (update s d true),
      f * z (update s d true) c ∈ S.topIdeal K (update (update s c true) d true) := by
    have := h.map_mem (update s d true) c hdc' h01 (by rw [hT]; exact h11)
    rwa [hT] at this
  have hback : ∀ f ∈ S.topIdeal K (update (update s c true) d true),
      f * z' (update (update s c true) d true) c ∈ S.topIdeal K (update s d true) := by
    have := h.back_mem (update s d true) c hdc' hup' h01 (by rw [hT]; exact h11)
    rwa [hT] at this
  have hq2 : z (update s d true) c - C q' * S.edgeFactor K (update s d true) c ∈
      S.deepIdeal K (update (update s d true) c true) (factorDegree S (update s d true) c) := by
    rwa [hT]
  obtain ⟨hq'0, hb'⟩ := h.exists_back_scalar hS hdc' hup' h01 (by rw [hT]; exact h11) hq2
  rw [hT] at hb'
  obtain ⟨hq0, hb⟩ := h.exists_back_scalar hS hc hup h00 h10 hq
  have hsq := h.square s c d hdc hc hd hup h00 h10 h01 h11
  have hmx := h.mixed s c d hdc hc hd hup h00 h10 h01 h11
  have hone : (1 : MvPolynomial (Node n m) K) ∈ idealOfVars (Node n m) K ^ 0 := by
    rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  rw [edgeFactor_eq] at hq hp hq' hp'
  unfold factorDegree at hq hp hq' hp' hb hb'
  rcases face_types m1 m2 m1' m2' with ⟨hs1, hs2⟩ | ⟨n1, e1', n2, e2', hcl⟩ |
    ⟨e1, n1', e2, n2', hall⟩
  · -- both crossings keep their kind
    by_cases S1 : S.circ s (S.segIn c) = S.circ s (segOut c)
    · -- the composite that goes down at `c`
      have S1' := hs1.1 S1
      rw [if_pos S1] at hb
      rw [if_pos S1'] at hb'
      rw [if_pos S1] at hb
      rw [if_pos S1'] at hb'
      simp only [Nat.sub_self] at hb hb'
      by_cases S2 : S.circ s (S.segIn d) = S.circ s (segOut d)
      · rw [if_pos S2, if_pos S2] at hp
        rw [if_pos (hs2.1 S2), if_pos (hs2.1 S2)] at hp'
        have P1 := mul_sub_mem_deepIdeal hp' hb' (segSum_mem d) hone hback
        have P2 := mul_sub_mem_deepIdeal hb hp hone (segSum_mem d)
          (h.map_mem s d hd h00 h01)
        rw [mul_one] at P1
        rw [one_mul] at P2
        have := eq_zero_of_segSum_mem hS h01 (m2.split S2).1
          (isFree_or_of_refines (m2.split S2) h00)
          (add_scalar_mem P1 P2 (Ideal.mem_sup_left hmx))
        exact anticomm_of_inverse (h.scalar_ne_zero c) hq0 hq'0 this
      · rw [if_neg S2, if_neg S2] at hp
        rw [if_neg (fun e => S2 (hs2.2 e)), if_neg (fun e => S2 (hs2.2 e))] at hp'
        have P1 := mul_sub_mem_deepIdeal hp' hb' hone hone hback
        have P2 := mul_sub_mem_deepIdeal hb hp hone hone (h.map_mem s d hd h00 h01)
        rw [mul_one] at P1
        rw [one_mul] at P2
        have := add_scalar_mem P1 P2 (Ideal.mem_sup_left hmx)
        rw [mul_one] at this
        have := eq_zero_of_C_mem hS h01 this
        exact anticomm_of_inverse (h.scalar_ne_zero c) hq0 hq'0 this
    · -- the composite upwards
      have S1' : ¬ S.circ (update s d true) (S.segIn c) = S.circ (update s d true) (segOut c) :=
        fun e => S1 (hs1.2 e)
      rw [if_neg S1, if_neg S1] at hq
      rw [if_neg S1', if_neg S1'] at hq'
      by_cases S2 : S.circ s (S.segIn d) = S.circ s (segOut d)
      · rw [if_pos S2, if_pos S2] at hp
        rw [if_pos (hs2.1 S2), if_pos (hs2.1 S2)] at hp'
        have P1 := mul_sub_mem_deepIdeal hq hp' hone (segSum_mem d) hmap1
        have P2 := mul_sub_mem_deepIdeal hp hq' (segSum_mem d) hone hmap2
        rw [one_mul] at P1
        rw [mul_one] at P2
        exact eq_zero_of_segSum_mem hS h11 (m2'.split (hs2.1 S2)).1
          (isFree_or_of_refines (m2'.split (hs2.1 S2)) h10)
          (add_scalar_mem P1 P2 (Ideal.mem_sup_left hsq))
      · rw [if_neg S2, if_neg S2] at hp
        rw [if_neg (fun e => S2 (hs2.2 e)), if_neg (fun e => S2 (hs2.2 e))] at hp'
        have P1 := mul_sub_mem_deepIdeal hq hp' hone hone hmap1
        have P2 := mul_sub_mem_deepIdeal hp hq' hone hone hmap2
        rw [one_mul] at P1 P2
        have := add_scalar_mem P1 P2 (Ideal.mem_sup_left hsq)
        rw [mul_one] at this
        exact eq_zero_of_C_mem hS h11 this
  · -- two merges of the same two circles, then splits
    rw [if_neg n1, if_neg n1] at hq
    rw [if_pos e1', if_pos e1'] at hq'
    rw [if_neg n2, if_neg n2] at hp
    rw [if_pos e2', if_pos e2'] at hp'
    have P1 := mul_sub_mem_deepIdeal hq hp' hone (segSum_mem d) hmap1
    have P2 := mul_sub_mem_deepIdeal hp hq' hone (segSum_mem c) hmap2
    rw [one_mul] at P1 P2
    have hr := m2'.split e2'
    have hr1 := m1.merge n1
    have hu : S.circ (update s c true) (S.segIn c) = S.circ (update s c true) (S.segIn d) := by
      rcases hcl with ⟨ha, -⟩ | ⟨ha, -⟩
      · exact hr1.of_fine_eq ha
      · exact (hr1.of_fine_eq ha).trans hr.2.1.symm
    have hne : S.circ (update (update s c true) d true) (S.segIn c) ≠
        S.circ (update (update s c true) d true) (segOut c) := (m1'.split e1').1
    have hsum : S.segSum K c - S.segSum K d ∈
        S.topIdeal K (update (update s c true) d true) :=
      segSum_sub_mem hr hu (hr1.2.1.symm.trans hu) hne
    exact eq_zero_of_segSum_mem hS h11 hr.1 (isFree_or_of_refines hr h10)
      (add_scalar_mem P1 (sub_scalar_mem_congr P2 (Ideal.mem_sup_left hsum))
        (Ideal.mem_sup_left hsq))
  · -- two splits of one circle, then merges
    rw [if_pos e1] at hb
    rw [if_neg n1'] at hb'
    rw [if_pos e1] at hb
    rw [if_neg n1'] at hb'
    rw [if_pos e2, if_pos e2] at hp
    rw [if_neg n2', if_neg n2'] at hp'
    simp only [Nat.sub_self, Nat.sub_zero] at hb hb'
    have P1 := mul_sub_mem_deepIdeal hp' hb' hone (segSum_mem c) hback
    have P2 := mul_sub_mem_deepIdeal hb hp hone (segSum_mem d) (h.map_mem s d hd h00 h01)
    rw [one_mul] at P1 P2
    have hr := m2.split e2
    have hsum : S.segSum K c - S.segSum K d ∈ S.topIdeal K (update s d true) :=
      segSum_sub_mem hr hall (e1.symm.trans hall) n1'
    have := eq_zero_of_segSum_mem hS h01 hr.1 (isFree_or_of_refines hr h00)
      (add_scalar_mem (sub_scalar_mem_congr P1 (Ideal.mem_sup_left hsum)) P2
        (Ideal.mem_sup_left hmx))
    exact anticomm_of_inverse (h.scalar_ne_zero c) hq0 hq'0 this

open scoped Classical in
/-- **The gauge.**  With the signs of the cube the leading scalars are quotients of one nowhere
vanishing function of the states. -/
theorem exists_gauge (hS : S.IsBounded) :
    ∃ η : (Fin m → Bool) → K, (∀ s, η s ≠ 0) ∧ ∀ s c, s c = false → S.IsTopState s →
      S.IsTopState (update s c true) →
        z s c - C (η (update s c true) / η s * (edgeSign s c : K)) * S.edgeFactor K s c ∈
          S.deepIdeal K (update s c true) (factorDegree S s c) := by
  have hex : ∀ s c, ∃ q : K, s c = false → S.IsTopState s → S.IsTopState (update s c true) →
      z s c - C q * S.edgeFactor K s c ∈
        S.deepIdeal K (update s c true) (factorDegree S s c) := fun s c => by
    by_cases hx : s c = false ∧ S.IsTopState s ∧ S.IsTopState (update s c true)
    · obtain ⟨q, hq⟩ := h.exists_scalar hS hx.1 hx.2.1 hx.2.2
      exact ⟨q, fun _ _ _ => hq⟩
    · exact ⟨0, fun a b e => absurd ⟨a, b, e⟩ hx⟩
  choose q hq using hex
  have hsign : ∀ (s : Fin m → Bool) c, (edgeSign s c : K) * (edgeSign s c : K) = 1 := fun s c => by
    rw [← Int.cast_mul, edgeSign, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, Int.cast_one]
  obtain ⟨r, hr0, hr⟩ := exists_potential_of_lastTurned S.oriented S.IsTopState
    (fun s c => q s c * (edgeSign s c : K)) (fun s c hs hsc hup => by
      have hb := h.last_turned s c hs hsc hup
      refine ⟨hb, mul_ne_zero ?_ fun h0 => by simpa [h0] using hsign (update s c false) c⟩
      have hboth : ∀ x, S.IsTopState (update s c x) := fun x => by
        rcases Bool.eq_or_eq_not x (S.oriented c) with rfl | rfl
        · exact hb
        · rwa [← hsc, update_eq_self]
      have hbot : update (update s c false) c true = update s c true := update_idem _ _ _
      have hself : update s c false c = false := update_self _ _ _
      exact (h.exists_back_scalar hS hself
        (fun j hj => by rw [update_of_ne hj.ne']; exact hup j hj) (hboth false)
        (hbot ▸ hboth true) (hq _ c hself (hboth false) (hbot ▸ hboth true))).1)
    fun s c d hdc hsc hsd hup hs hsd' hsc' hscd => by
      set b := update (update s c false) d false with hb
      have hcor : ∀ x y, S.IsTopState (update (update s c x) d y) := fun x y => by
        rcases Bool.eq_or_eq_not x (S.oriented c) with rfl | rfl <;>
          rcases Bool.eq_or_eq_not y (S.oriented d) with rfl | rfl
        · exact hscd
        · rwa [← hsd, update_comm hdc.ne', update_eq_self]
        · rwa [← hsc, update_eq_self]
        · rwa [← hsc, update_eq_self, ← hsd, update_eq_self]
      have ec : ∀ x, update b c x = update (update s c x) d false := fun x => by
        rw [hb, update_comm hdc.ne, update_idem]
      have ed : ∀ y, update b d y = update (update s c false) d y := fun y => update_idem _ _ _
      have ecd : update (update b c true) d true = update (update s c true) d true := by
        rw [ec, update_idem]
      have hbc : b c = false := by rw [hb, update_of_ne hdc.ne', update_self]
      have hbd : b d = false := update_self _ _ _
      have hbup : ∀ j, c < j → b j = S.oriented j := fun j hj => by
        rw [hb, update_of_ne (hdc.trans hj).ne', update_of_ne hj.ne']; exact hup j hj
      have t00 : S.IsTopState b := hcor false false
      have t10 : S.IsTopState (update b c true) := ec true ▸ hcor true false
      have t01 : S.IsTopState (update b d true) := ed true ▸ hcor false true
      have t11 : S.IsTopState (update (update b c true) d true) := ecd ▸ hcor true true
      have hbdc : update b d true c = false := by rw [update_of_ne hdc.ne']; exact hbc
      have hbcd : update b c true d = false := by rw [update_of_ne hdc.ne]; exact hbd
      have hT : update (update b d true) c true = update (update b c true) d true :=
        update_comm hdc.ne _ _ b
      have hq' := hq (update b d true) c hbdc t01 (hT ▸ t11)
      rw [hT] at hq'
      have key := h.scalar_anticomm hS hdc hbc hbd hbup t00 t10 t01 t11
        (hq b c hbc t00 t10) hq' (hq b d hbd t00 t01) (hq _ d hbcd t10 t11)
      have hs' : (edgeSign b c : K) * (edgeSign (update b c true) d : K) =
          -((edgeSign b d : K) * (edgeSign (update b d true) c : K)) := by
        exact_mod_cast congrArg (Int.cast : ℤ → K) (edgeSign_antisymm b hdc.ne' hbc hbd)
      show q b c * (edgeSign b c : K) * (q (update b c true) d * edgeSign (update b c true) d) =
        q b d * (edgeSign b d : K) * (q (update b d true) c * edgeSign (update b d true) c)
      linear_combination q b c * q (update b c true) d * hs' -
        (edgeSign b d : K) * edgeSign (update b d true) c * key
  refine ⟨r, hr0, fun s c hc hs ht => ?_⟩
  have := (hr s c hc hs ht).2
  rw [this, mul_div_assoc, div_self (hr0 s), mul_one, mul_assoc, hsign, mul_one]
  exact hq s c hc hs ht

end IsEdgeSystem

end FloerLinks.GrigsbyNi.Seam.StrandCode

end
