import Canon.Khovanov.ArcAlgebra.Contraction
import Canon.Lemmas.Khovanov.ArcAlgebra.ClosingColour
import Canon.Lemmas.Khovanov.ArcAlgebra.SaddleChain

/-!
# Presentations of the contraction and saddle cobordisms

The surfaces of the two contractions and of the saddle at a crossing are chains of saddles between
two-coloured pairings.  So they have presentations whose components are the classes
`KhovanovArc.Piece` and whose numbers of saddles are those in their definitions.

## Main results

* `KhovanovArc.nonempty_leftPresentation`, `KhovanovArc.nonempty_rightPresentation`,
  `KhovanovArc.nonempty_saddlePresentation`.
-/

noncomputable section

open TangleB Finset

namespace KhovanovArc

variable {m n : ℕ}

/-- The points of a class that is closed under a matching are twice the left ends of arcs in it. -/
theorem card_filter_eq_two_mul {p : ℕ} {K : Type*} [DecidableEq K] (x : Matching p)
    {F : Fin (2 * p) → K} (hF : ∀ i, F (x.partner i) = F i) (k : K) :
    (univ.filter fun i => F i = k).card =
      2 * (univ.filter fun i => i < x.partner i ∧ F i = k).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := univ.filter fun i => F i = k)
    fun i => i < x.partner i
  have hbij : ((univ.filter fun i => F i = k).filter fun i => ¬i < x.partner i).card =
      ((univ.filter fun i => F i = k).filter fun i => i < x.partner i).card := by
    refine Finset.card_nbij' x.partner x.partner ?_ ?_ (fun i _ => x.partner_partner i)
      (fun i _ => x.partner_partner i)
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hi ⊢
      exact ⟨(hF i).trans hi.1, by
        rw [x.partner_partner]; exact lt_of_le_of_ne (not_lt.1 hi.2) (x.partner_ne i)⟩
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hi ⊢
      exact ⟨(hF i).trans hi.1, by rw [x.partner_partner]; exact not_lt.2 hi.2.le⟩
  rw [hbij, Finset.filter_filter] at hsplit
  simp only [and_comm] at hsplit ⊢
  omega

/-- Halved fibre sizes add up over coarser classes. -/
theorem sum_card_filter_div_two {p : ℕ} {K K' : Type*} [Fintype K] [DecidableEq K]
    [DecidableEq K'] (x : Matching p) {F : Fin (2 * p) → K} (hF : ∀ i, F (x.partner i) = F i)
    (φ : K → K') (γ : K') :
    ∑ k with φ k = γ, (univ.filter fun i => F i = k).card / 2 =
      (univ.filter fun i => φ (F i) = γ).card / 2 := by
  rw [card_filter_eq_two_mul x (F := fun i => φ (F i)) (fun i => congrArg φ (hF i)),
    Nat.mul_div_cancel_left _ two_pos,
    Finset.card_eq_sum_card_fiberwise (f := F) (t := univ.filter fun k => φ k = γ) fun i hi => by
      simpa using (Finset.mem_filter.1 hi).2.2]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [card_filter_eq_two_mul x hF, Nat.mul_div_cancel_left _ two_pos, Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  have := (Finset.mem_filter.1 hk).2
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨h₁, h₂ ▸ this⟩, h₂⟩
  · exact fun h => ⟨h.1.1, h.2⟩

section Transport

open CircleSurface

attribute [local instance high] componentsFintype

open scoped Classical

variable {Z A B K : Type} [Fintype Z] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype K] [DecidableEq K]

omit [DecidableEq A] in
/-- A surface given by points presents the surface with the components `K` seen through `κ`. -/
theorem nonempty_presentation_of_isSurface {f : Z → A} {g : Z → B} {P : Multiset Z}
    {L} (h : IsSurface LabelTensor.comulOne f g (Setoid.ker f ⊔ Setoid.ker g) P L)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (κ : Z → K)
    (hκ : Function.Surjective κ) (ι : A → K) (ο : B → K) (hι : ∀ z, ι (f z) = κ z)
    (hο : ∀ z, ο (g z) = κ z)
    (hback : ∀ x y, κ x = κ y → (Setoid.ker f ⊔ Setoid.ker g) x y) (s : K → ℕ)
    (hs : ∀ k, s k = P.countP fun z => κ z = k) :
    Nonempty (EdgeProduct.Presentation ι ο s) := by
  obtain ⟨a, b, S, ha, hb, -⟩ := h
  have hle : Setoid.ker f ⊔ Setoid.ker g ≤ Setoid.ker κ :=
    sup_le (fun x y e => (hι x).symm.trans ((congrArg ι e).trans (hι y)))
      fun x y e => (hο x).symm.trans ((congrArg ο e).trans (hο y))
  let q : Quotient (Setoid.ker f ⊔ Setoid.ker g) → K := Quotient.lift κ fun _ _ e => hle e
  have hq : Function.Bijective q := by
    refine ⟨fun u v => Quotient.inductionOn₂ u v fun x y e => Quotient.sound (hback x y e),
      fun k => ?_⟩
    obtain ⟨z, rfl⟩ := hκ k
    exact ⟨Quotient.mk _ z, rfl⟩
  let e := Equiv.ofBijective q hq
  have ea : e ∘ a = ι := funext fun i => by
    obtain ⟨z, rfl⟩ := hf i
    exact (congrArg e (ha z)).trans (hι z).symm
  have eb : e ∘ b = ο := funext fun o => by
    obtain ⟨z, rfl⟩ := hg o
    exact (congrArg e (hb z)).trans (hο z).symm
  have es : saddleCount (Setoid.ker f ⊔ Setoid.ker g) P ∘ e.symm = s := funext fun k => by
    rw [hs k, Function.comp_apply, saddleCount]
    refine Multiset.countP_congr rfl fun z _ => propext ?_
    exact e.eq_symm_apply
  exact ⟨ea ▸ eb ▸ es ▸ S.reindex e⟩

end Transport

variable (D : PD (2 * n) (2 * m))

/-- A pairing of the darts together with the two points of each free circle. -/
def withLoops (q : D.Dart → D.Dart) :
    D.Dart ⊕ Fin D.loops × Bool → D.Dart ⊕ Fin D.loops × Bool :=
  Sum.map q fun l => (l.1, !l.2)

/-- The point under a point of the doubled set. -/
def toPoint : D.Dart ⊕ Fin D.loops × Bool → Point D :=
  Sum.map id Prod.fst

/-- A point as a point of the doubled set. -/
def ofPoint : Point D → D.Dart ⊕ Fin D.loops × Bool :=
  Sum.map id fun l => (l, false)

/-- The colours on the doubled set. -/
def doubledColour (χ : D.Dart → Bool) : D.Dart ⊕ Fin D.loops × Bool → Bool :=
  Sum.elim χ Prod.snd

variable {D}

/-- A doubled point lies on the circle of the chosen double of its point. -/
theorem ofPoint_toPoint (q : D.Dart → D.Dart) (x : D.Dart ⊕ Fin D.loops × Bool) :
    PairingSaddle.SameCircle (withLoops D D.edge) (withLoops D q) (ofPoint D (toPoint D x)) x := by
  rcases x with x | ⟨l, b⟩
  · exact .refl _
  · cases b
    · exact .refl _
    · exact .rel _ _ (.inl rfl)

/-- The circles of a pairing are those of the doubled pairing. -/
theorem mk_toPoint_eq_iff (q : D.Dart → D.Dart) (x y : D.Dart ⊕ Fin D.loops × Bool) :
    Quotient.mk (circleSetoid D q) (toPoint D x) = Quotient.mk (circleSetoid D q) (toPoint D y) ↔
      PairingSaddle.SameCircle (withLoops D D.edge) (withLoops D q) x y := by
  refine PairingSaddle.eq_iff_sameCircle (f := fun z => Quotient.mk (circleSetoid D q) (toPoint D z))
    (fun z => ?_) (fun z => ?_) (fun x y h => ?_) x y
  · rcases z with z | z
    · exact Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl)))
    · rfl
  · rcases z with z | z
    · exact Quotient.sound (.symm _ _ (.rel _ _ (.inr rfl)))
    · rfl
  · have key : ∀ u v, circleSetoid D q u v →
        PairingSaddle.SameCircle (withLoops D D.edge) (withLoops D q) (ofPoint D u)
          (ofPoint D v) := fun u v huv => by
      induction huv with
      | rel u v h =>
        rcases u with u | u <;> rcases v with v | v <;> try exact h.elim
        rcases h with rfl | rfl
        · exact .rel _ _ (.inl rfl)
        · exact .rel _ _ (.inr rfl)
      | refl u => exact .refl _
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
    exact ((ofPoint_toPoint q x).symm _ _).trans _ _ _
      ((key _ _ (Quotient.exact h)).trans _ _ _ (ofPoint_toPoint q y))

/-- Every class of points is the class of a doubled point. -/
theorem mk_toPoint_surjective (r : Setoid (Point D)) :
    Function.Surjective fun z => Quotient.mk r (toPoint D z) :=
  Quotient.mk_surjective.comp fun p => ⟨ofPoint D p, by rcases p with p | p <;> rfl⟩

/-- An involution of darts stays one after adding the doubled loops. -/
theorem involutive_withLoops {q : D.Dart → D.Dart} (h : Function.Involutive q) :
    Function.Involutive (withLoops D q) := by
  rintro (x | ⟨l, b⟩) <;> simp [withLoops, h _]

/-- A colour-reversing map of darts stays colour-reversing on the doubled set. -/
theorem doubledColour_withLoops {χ : D.Dart → Bool} {q : D.Dart → D.Dart}
    (h : ∀ d, χ (q d) = !χ d) (z : D.Dart ⊕ Fin D.loops × Bool) :
    doubledColour D χ (withLoops D q z) = !doubledColour D χ z := by
  rcases z with x | z <;> simp [doubledColour, withLoops, h]

/-- At a crossing where the resolution changes, the new arc at an end is the old one at the
opposite end. -/
theorem smooth_update_true (s : D.State) {k : D.Crossing} (hk : s k = false) (j : ZMod 4) :
    D.smooth (Function.update s k true) (k, j) = D.smooth s (k, j + 2) ∧
      ((D.smooth s (k, 0) = (k, j) ∨ D.smooth s (k, 2) = (k, j)) ∨ j = 0 ∨ j = 2) := by
  have key : ∀ (ov : Bool) (j : ZMod 4),
      (if ((decide (j = 1 ∨ j = 3)) == ov) = true then j + 1 else j - 1) =
        (if ((decide (j + 2 = 1 ∨ j + 2 = 3)) == ov) = false then j + 2 + 1 else j + 2 - 1) ∧
      (((if ((decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3)) == ov) = false then (0 : ZMod 4) + 1
          else 0 - 1) = j ∨
        (if ((decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3)) == ov) = false then (2 : ZMod 4) + 1
          else 2 - 1) = j) ∨ j = 0 ∨ j = 2) := by decide
  obtain ⟨k₁, k₂⟩ := key (D.oddOver k) j
  simp only [PD.smooth, PD.isOver, Function.update_self, hk, ← apply_ite (Prod.mk k),
    Prod.mk.injEq, true_and]
  exact ⟨k₁, k₂⟩

/-- Re-pairing at a crossing changes its resolution. -/
theorem repair_closing (s : D.State) {k : D.Crossing} (hk : s k = false) (a : Matching n)
    (c : Matching m) (z : D.Dart ⊕ Fin D.loops × Bool) :
    PairingSaddle.repair (withLoops D (closing D s a c)) (Sum.inl (Sum.inl (k, 0)))
        (Sum.inl (Sum.inl (k, 2))) z =
      withLoops D (closing D (Function.update s k true) a c) z := by
  have hne : (0 : ZMod 4) ≠ 2 := by decide
  have hinv : ∀ x, D.smooth s (D.smooth s x) = x := D.toRaw.smooth_involutive s
  obtain ⟨e0, -⟩ := smooth_update_true s hk 0
  obtain ⟨e2, -⟩ := smooth_update_true s hk 2
  rw [zero_add] at e0
  rw [show (2 : ZMod 4) + 2 = 0 from rfl] at e2
  rcases z with (x | i) | l
  · obtain ⟨k', j⟩ := x
    rcases eq_or_ne k' k with rfl | hkk
    · obtain ⟨ej, hj⟩ := smooth_update_true s hk j
      have hx : D.smooth s (k', j + 2) = D.smooth (Function.update s k' true) (k', j) := ej.symm
      simp only [withLoops, closing, Sum.map_inl, Sum.elim_inl, PairingSaddle.repair,
        Sum.inl.injEq, Prod.mk.injEq, true_and]
      by_cases h0 : j = 0
      · simp [h0, e0]
      by_cases h2 : j = 2
      · simp [h2, hne.symm, e2]
      simp only [h0, h2, if_false]
      rcases hj with (hj | hj) | hj | hj
      · rw [if_pos hj.symm]
        refine congrArg (Sum.inl ∘ Sum.inl) ?_
        -- the old partner of the end `0` is joined to the end `2`
        have : D.smooth (Function.update s k' true) (D.smooth (Function.update s k' true) (k', 2)) =
            (k', 2) := D.toRaw.smooth_involutive _ _
        rwa [e2, hj, eq_comm] at this
      · have hne' : ¬(k', j) = D.smooth s (k', 0) := fun e => by
          have := hinv (k', 0)
          have h' := hinv (k', 2)
          rw [hj] at h'
          rw [← e] at this
          exact hne (Prod.ext_iff.1 (this.symm.trans h')).2
        rw [if_neg hne', if_pos hj.symm]
        refine congrArg (Sum.inl ∘ Sum.inl) ?_
        have : D.smooth (Function.update s k' true) (D.smooth (Function.update s k' true) (k', 0)) =
            (k', 0) := D.toRaw.smooth_involutive _ _
        rwa [e0, hj, eq_comm] at this
      · exact absurd hj h0
      · exact absurd hj h2
    · have hsm : ∀ j, D.smooth (Function.update s k true) (k', j) = D.smooth s (k', j) := fun j => by
        simp [PD.smooth, Function.update_of_ne hkk]
      have hfst : ∀ j, (D.smooth s (k, j)).1 = k := fun j => by unfold PD.smooth; split <;> rfl
      have hne' : ∀ j', (k', j) ≠ D.smooth s (k, j') := fun j' e => hkk (by
        rw [← hfst j', ← e])
      simp [withLoops, closing, PairingSaddle.repair, hkk, hne', hsm]
  · rcases i with i | i <;> simp [withLoops, closing, PairingSaddle.repair]
  · simp [withLoops, closing, PairingSaddle.repair]

/-- The saddle at a crossing has a presentation. -/
theorem nonempty_saddlePresentation (s : D.State) {k : D.Crossing} (hk : s k = false)
    (a : Matching n) (c : Matching m) :
    let f := closing D s a c
    let g := closing D (Function.update s k true) a c
    Nonempty (EdgeProduct.Presentation (pieceOfFirst D f g) (pieceOfSecond D f g) fun p =>
      if Quotient.mk (pieceSetoid D f g) (Sum.inl (Sum.inl (k, 0))) = p then 1 else 0) := by
  intro f g
  obtain ⟨χ, hedge, hclose, hopp⟩ := exists_closing_colour D
  let u : D.Dart ⊕ Fin D.loops × Bool := Sum.inl (Sum.inl (k, 0))
  let v : D.Dart ⊕ Fin D.loops × Bool := Sum.inl (Sum.inl (k, 2))
  let fq := fun z => Quotient.mk (circleSetoid D f) (toPoint D z)
  let gq := fun z => Quotient.mk (circleSetoid D g) (toPoint D z)
  have hrep : PairingSaddle.repairs (withLoops D f) [(u, v)] = withLoops D g :=
    funext (repair_closing s hk a c)
  obtain ⟨L, hL⟩ := PairingSaddle.exists_isSurface_repairs (χ := doubledColour D χ)
    (involutive_withLoops D.edge_edge) (doubledColour_withLoops hedge)
    (involutive_withLoops (closing_involutive D s a c)) (doubledColour_withLoops (hclose s a c))
    (ps := [(u, v)])
    (fun p hp => by
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨hopp k, by simp [u, v, (by decide : (0 : ZMod 4) ≠ 2)]⟩)
    (List.pairwise_singleton _ _) fq gq (mk_toPoint_eq_iff f)
    (fun x y => hrep.symm ▸ mk_toPoint_eq_iff g x y) (mk_toPoint_surjective _)
    (mk_toPoint_surjective _)
  refine nonempty_presentation_of_isSurface hL (mk_toPoint_surjective _) (mk_toPoint_surjective _)
    (fun z => Quotient.mk _ (toPoint D z)) (mk_toPoint_surjective _) _ _ (fun _ => rfl)
    (fun _ => rfl) (fun x y h => ?_) _ fun p => ?_
  · have key : ∀ p q, pieceSetoid D f g p q →
        (Setoid.ker fq ⊔ Setoid.ker gq) (ofPoint D p) (ofPoint D q) := fun p q hpq => by
      induction hpq with
      | rel p q h =>
        have hpp : ∀ p : Point D, toPoint D (ofPoint D p) = p := by rintro (x | x) <;> rfl
        rcases h with h | h
        · refine (le_sup_left : Setoid.ker fq ≤ _) (Quotient.sound ?_)
          rw [hpp, hpp]; exact .rel _ _ h
        · refine (le_sup_right : Setoid.ker gq ≤ _) (Quotient.sound ?_)
          rw [hpp, hpp]; exact .rel _ _ h
      | refl p => exact Setoid.refl' _ _
      | symm p q _ ih => exact Setoid.symm' _ ih
      | trans p q r _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂
    have hself : ∀ z, (Setoid.ker fq ⊔ Setoid.ker gq) z (ofPoint D (toPoint D z)) := fun z =>
      (le_sup_left : Setoid.ker fq ≤ _) ((mk_toPoint_eq_iff f _ _).2 (ofPoint_toPoint f z)).symm
    exact Setoid.trans' _ (hself x) (Setoid.trans' _ (key _ _ (Quotient.exact h))
      (Setoid.symm' _ (hself y)))
  · simp [Multiset.countP_cons, ← Multiset.cons_zero, u, toPoint]
    congr

section Attach

variable {p : ℕ} (e : Fin (2 * p) → Fin (2 * n) ⊕ Fin (2 * m)) (x y : Matching p)
  (q q' : D.Dart → D.Dart)

/-- A pairing on the doubled points of a vertical flat tangle and of `D`: on the vertical part
`x` at the glued line and `y` at the free one. -/
def attachedPairing (q : D.Dart → D.Dart) :
    (Fin (2 * p) × Bool) ⊕ (D.Dart ⊕ Fin D.loops × Bool) →
      (Fin (2 * p) × Bool) ⊕ (D.Dart ⊕ Fin D.loops × Bool) :=
  Sum.map (fun z => (if z.2 then y.partner z.1 else x.partner z.1, z.2)) (withLoops D q)

/-- The re-pairings that contract the arcs at the glued line. -/
def attachedPairs : List
    (((Fin (2 * p) × Bool) ⊕ (D.Dart ⊕ Fin D.loops × Bool)) ×
      ((Fin (2 * p) × Bool) ⊕ (D.Dart ⊕ Fin D.loops × Bool))) :=
  (univ.filter fun i => i < x.partner i).toList.map fun i =>
    (Sum.inl (i, false), Sum.inr (Sum.inl (Sum.inr (e (x.partner i)))))

/-- Contracting the arcs `x` of a vertical flat tangle against those at the end points `e` of `D`
is a surface with one saddle for each arc, presented on the components between the closures `q`
and `q'`. -/
theorem nonempty_attachedPresentation (he : Function.Injective e) {χ : D.Dart → Bool}
    (hedge : ∀ d, χ (D.edge d) = !χ d) (hq : Function.Involutive q) (fq : ∀ d, χ (q d) = !χ d)
    (fq' : ∀ d, χ (q' d) = !χ d) (hqe : ∀ i, q (Sum.inr (e i)) = Sum.inr (e (x.partner i)))
    (hqe' : ∀ i, q' (Sum.inr (e i)) = Sum.inr (e (y.partner i)))
    (hqq : ∀ d, (∀ i, d ≠ Sum.inr (e i)) → q' d = q d)
    (a b : Matching p) (side : Fin (2 * p) × Bool ≃ Fin (2 * p) ⊕ Fin (2 * p))
    (hside : ∀ z, closing (vertical p) (verticalState p) a b (Sum.inr (side z)) =
      Sum.inr (side (if z.2 then y.partner z.1 else x.partner z.1, z.2)))
    (hswap : ∀ z, (side z).swap = side (z.1, !z.2))
    (τ : Point (vertical p) → Point D) (hτ : ∀ z, τ (Sum.inl (Sum.inr (side z))) =
      Sum.inl (Sum.inr (e z.1)))
    (h : ∀ u v, circleSetoid (vertical p) (closing (vertical p) (verticalState p) a b) u v →
      pieceSetoid D q q' (τ u) (τ v)) :
    Nonempty (EdgeProduct.Presentation
      (Sum.elim (Quotient.map τ h : Circle (vertical p) (verticalState p) a b → Piece D q q')
        (pieceOfFirst D q q'))
      (pieceOfSecond D q q') fun k => (univ.filter fun i =>
        Quotient.mk (pieceSetoid D q q') (Sum.inl (Sum.inr (e i))) = k).card / 2) := by
  let P : (Fin (2 * p) × Bool) ⊕ (D.Dart ⊕ Fin D.loops × Bool) → _ :=
    Sum.map (fun z => (z.1, !z.2)) (withLoops D D.edge)
  let Q := attachedPairing x y q
  let ps := attachedPairs (D := D) e x
  let col : (Fin (2 * p) × Bool) ⊕ (D.Dart ⊕ Fin D.loops × Bool) → Bool :=
    Sum.elim (fun z => if z.2 then χ (Sum.inr (e z.1)) else !χ (Sum.inr (e z.1)))
      (doubledColour D χ)
  have fx : ∀ i, χ (Sum.inr (e (x.partner i))) = !χ (Sum.inr (e i)) := fun i => by
    rw [← hqe, fq]
  have fy : ∀ i, χ (Sum.inr (e (y.partner i))) = !χ (Sum.inr (e i)) := fun i => by
    rw [← hqe', fq']
  have hP : Function.Involutive P := by
    rintro (⟨i, t⟩ | z)
    · simp [P]
    · exact congrArg Sum.inr (involutive_withLoops D.edge_edge z)
  have fP : ∀ z, col (P z) = !col z := by
    rintro (⟨i, t⟩ | z)
    · cases t <;> simp [P, col]
    · exact doubledColour_withLoops hedge z
  have hQ : Function.Involutive Q := by
    rintro (⟨i, t⟩ | z)
    · cases t <;> simp [Q, attachedPairing, Matching.partner_partner]
    · exact congrArg Sum.inr (involutive_withLoops hq z)
  have fQ : ∀ z, col (Q z) = !col z := by
    rintro (⟨i, t⟩ | z)
    · cases t <;> simp [Q, attachedPairing, col, fx, fy]
    · exact doubledColour_withLoops fq z
  -- the four points of a pair lie over the two ends of its arc
  have htouch : ∀ i z, PairingSaddle.Touches Q
      (Sum.inl (i, false), Sum.inr (Sum.inl (Sum.inr (e (x.partner i))))) z ↔
        ∃ j, (j = i ∨ j = x.partner i) ∧
          (z = Sum.inl (j, false) ∨ z = Sum.inr (Sum.inl (Sum.inr (e j)))) := fun i z => by
    simp only [PairingSaddle.Touches, Q, attachedPairing, Sum.map_inl, Sum.map_inr, withLoops,
      hqe, x.partner_partner, Bool.false_eq_true, if_false, or_and_right, exists_or, exists_eq_left]
    tauto
  have hsame : ∀ {i i' j : Fin (2 * p)}, i < x.partner i → i' < x.partner i' →
      (j = i ∨ j = x.partner i) → (j = i' ∨ j = x.partner i') → i = i' := by
    intro i i' j hi hi' h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with h₂ | h₂
    · exact h₂
    · rw [h₂, x.partner_partner] at hi; exact absurd hi' (lt_asymm hi)
    · rw [← h₂, x.partner_partner] at hi'; exact absurd hi (lt_asymm hi')
    · exact Function.Involutive.injective x.partner_partner h₂
  have hd : ps.Pairwise fun u v =>
      ∀ z, PairingSaddle.Touches Q u z → ¬PairingSaddle.Touches Q v z := by
    refine List.pairwise_map.2 ((Finset.nodup_toList _).imp_of_mem fun {i i'} hi hi' hne z => ?_)
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    rw [htouch, htouch]
    rintro ⟨j, hj, hz⟩ ⟨j', hj', hz'⟩
    have : j = j' := by
      rcases hz with rfl | rfl <;> rcases hz' with hz' | hz' <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true, he.eq_iff,
          reduceCtorEq] at hz' <;> exact hz'
    exact hne (hsame hi hi' hj (this ▸ hj'))
  have hps : ∀ u ∈ ps, col u.1 = col u.2 ∧ u.1 ≠ u.2 := fun u hu => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    simp [col, doubledColour, fx]
  have hmem : ∀ j, ∃ i, i < x.partner i ∧ (j = i ∨ j = x.partner i) := fun j => by
    rcases lt_or_gt_of_ne (x.partner_ne j).symm with h | h
    · exact ⟨j, h, .inl rfl⟩
    · exact ⟨x.partner j, by rwa [x.partner_partner], .inr (x.partner_partner j).symm⟩
  -- the pairing at the end: the glued line is joined to the end points `e`
  have hend : ∀ z, PairingSaddle.repairs Q ps z = match z with
      | Sum.inl (j, false) => Sum.inr (Sum.inl (Sum.inr (e j)))
      | Sum.inl (j, true) => Sum.inl (y.partner j, true)
      | Sum.inr (Sum.inl d) =>
          if h : ∃ j, d = Sum.inr (e j) then Sum.inl (h.choose, false)
          else Sum.inr (Sum.inl (q' d))
      | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr (l.1, !l.2)) := by
    have hin : ∀ j,
        PairingSaddle.repairs Q ps (Sum.inl (j, false)) = Sum.inr (Sum.inl (Sum.inr (e j))) ∧
        PairingSaddle.repairs Q ps (Sum.inr (Sum.inl (Sum.inr (e j)))) = Sum.inl (j, false) := by
      intro j
      obtain ⟨i, hi, hj⟩ := hmem j
      have hu : (Sum.inl (i, false), Sum.inr (Sum.inl (Sum.inr (e (x.partner i))))) ∈ ps :=
        List.mem_map.2 ⟨i, by simp [hi], rfl⟩
      obtain ⟨e₁, e₂, e₃, e₄, -⟩ :=
        PairingSaddle.repair_apply (P := P) ⟨hP, hQ, fP, fQ, (hps _ hu).1, (hps _ hu).2⟩
      simp only [Q, attachedPairing, Sum.map_inl, Sum.map_inr, withLoops, hqe, x.partner_partner,
        Bool.false_eq_true, if_false] at e₁ e₂ e₃ e₄
      rw [PairingSaddle.repairs_of_touches hd hu ((htouch i _).2 ⟨j, hj, .inl rfl⟩),
        PairingSaddle.repairs_of_touches hd hu ((htouch i _).2 ⟨j, hj, .inr rfl⟩)]
      rcases hj with rfl | rfl
      · exact ⟨e₁, e₄⟩
      · exact ⟨e₃, e₂⟩
    have hout : ∀ z, (∀ j, z ≠ Sum.inl (j, false) ∧ z ≠ Sum.inr (Sum.inl (Sum.inr (e j)))) →
        PairingSaddle.repairs Q ps z = Q z := fun z hz =>
      PairingSaddle.repairs_of_not_touches hd fun u hu ht => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
        obtain ⟨j, -, hj⟩ := (htouch i z).1 ht
        exact hj.elim (hz j).1 (hz j).2
    rintro (⟨j, _ | _⟩ | d | l)
    · exact (hin j).1
    · exact hout _ fun i => by simp
    · by_cases hd' : ∃ j, d = Sum.inr (e j)
      · simp only [dif_pos hd']
        exact (congrArg _ (congrArg (Sum.inr ∘ Sum.inl) hd'.choose_spec)).trans (hin _).2
      · simp only [dif_neg hd']
        rw [hqq d fun j hj => hd' ⟨j, hj⟩]
        exact hout _ fun j => ⟨by simp, fun hj => hd' ⟨j, by simpa using hj⟩⟩
    · exact hout _ fun i => by simp
  let π : (Fin (2 * p) × Bool) ⊕ (D.Dart ⊕ Fin D.loops × Bool) → Point D :=
    Sum.elim (fun z => Sum.inl (Sum.inr (e z.1))) (toPoint D)
  let g := fun z => Quotient.mk (circleSetoid D q') (π z)
  let f : (Fin (2 * p) × Bool) ⊕ (D.Dart ⊕ Fin D.loops × Bool) →
      Circle (vertical p) (verticalState p) a b ⊕ Quotient (circleSetoid D q) :=
    Sum.map (fun z => Quotient.mk _ (Sum.inl (Sum.inr (side z))))
      fun z => Quotient.mk _ (toPoint D z)
  have hpts : ∀ w : Point (vertical p), ∃ z, w = Sum.inl (Sum.inr (side z)) := by
    rintro ((w | w) | w)
    · exact w.1.elim0
    · exact ⟨side.symm w, by rw [side.apply_symm_apply]⟩
    · exact w.elim0
  have hfs : Function.Surjective f := by
    refine Function.Surjective.sumMap (fun c => ?_) (mk_toPoint_surjective _)
    induction c using Quotient.inductionOn with
    | h w => obtain ⟨z, rfl⟩ := hpts w; exact ⟨z, rfl⟩
  have hgs : Function.Surjective g := fun c => by
    obtain ⟨z, rfl⟩ := mk_toPoint_surjective _ c
    exact ⟨Sum.inr z, rfl⟩
  have linR : ∀ {u v}, PairingSaddle.SameCircle (withLoops D D.edge) (withLoops D q) u v →
      PairingSaddle.SameCircle P Q (Sum.inr u) (Sum.inr v) := fun h => by
    induction h with
    | rel u v h => exact .rel _ _ (h.imp (congrArg Sum.inr) (congrArg Sum.inr))
    | refl u => exact .refl _
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  have hf : ∀ u v, f u = f v ↔ PairingSaddle.SameCircle P Q u v := by
    refine PairingSaddle.eq_iff_sameCircle ?_ ?_ ?_
    · rintro (z | z)
      · refine congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (.inl ?_))))
        exact congrArg Sum.inr (hswap z).symm
      · exact congrArg Sum.inr ((mk_toPoint_eq_iff q _ _).2 (.rel _ _ (.inl rfl))).symm
    · rintro (z | z)
      · refine congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (.inr ?_))))
        exact (hside z).symm
      · exact congrArg Sum.inr ((mk_toPoint_eq_iff q _ _).2 (.rel _ _ (.inr rfl))).symm
    · rintro (z | z) (z' | z') hz
      · have key : ∀ w w', circleSetoid (vertical p) (closing (vertical p) (verticalState p) a b)
            w w' → ∀ z z', w = Sum.inl (Sum.inr (side z)) → w' = Sum.inl (Sum.inr (side z')) →
              PairingSaddle.SameCircle P Q (Sum.inl z) (Sum.inl z') := fun w w' hw => by
          induction hw with
          | rel w w' hw =>
            rintro z z' rfl rfl
            rcases hw with hw | hw
            · have : side z' = side (z.1, !z.2) := by
                rw [← hswap]; exact Sum.inr_injective hw
              rw [side.injective this]
              exact .rel _ _ (.inl rfl)
            · rw [hside] at hw
              rw [side.injective (Sum.inr_injective hw)]
              exact .rel _ _ (.inr rfl)
          | refl w =>
            intro z z' h₁ h₂
            rw [side.injective (Sum.inr_injective (Sum.inl_injective (h₁.symm.trans h₂)))]
            exact .refl _
          | symm w w' _ ih => exact fun z z' h₁ h₂ => (ih z' z h₂ h₁).symm
          | trans w w' w'' _ _ ih₁ ih₂ =>
            intro z z' h₁ h₂
            obtain ⟨z₀, hz₀⟩ := hpts w'
            exact (ih₁ z z₀ h₁ hz₀).trans _ _ _ (ih₂ z₀ z' hz₀ h₂)
        exact key _ _ (Quotient.exact (Sum.inl_injective hz)) z z' rfl rfl
      · exact absurd hz Sum.inl_ne_inr
      · exact absurd hz Sum.inr_ne_inl
      · exact linR ((mk_toPoint_eq_iff q z z').1 (Sum.inr_injective hz))
  let σ : Point D → (Fin (2 * p) × Bool) ⊕ (D.Dart ⊕ Fin D.loops × Bool) :=
    fun w => Sum.inr (ofPoint D w)
  have gstep : ∀ {u v}, PairingSaddle.repairs Q ps u = v →
      PairingSaddle.SameCircle P (PairingSaddle.repairs Q ps) u v := fun h => .rel _ _ (.inr h)
  have hσg : ∀ z, PairingSaddle.SameCircle P (PairingSaddle.repairs Q ps) z (σ (π z)) := by
    rintro (⟨i, _ | _⟩ | d | ⟨l, _ | _⟩)
    · exact gstep (hend _)
    · exact Relation.EqvGen.trans _ (Sum.inl (i, false)) _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (gstep (hend _))
    · exact .refl _
    · exact .refl _
    · exact .rel _ _ (.inl rfl)
  have hg : ∀ u v, g u = g v ↔ PairingSaddle.SameCircle P (PairingSaddle.repairs Q ps) u v := by
    refine PairingSaddle.eq_iff_sameCircle ?_ ?_ ?_
    · rintro (z | z)
      · rfl
      · exact ((mk_toPoint_eq_iff q' _ _).2 (.rel _ _ (.inl rfl))).symm
    · intro z
      rw [hend]
      rcases z with ⟨i, _ | _⟩ | d | l
      · rfl
      · exact (Quotient.sound (s := circleSetoid D q') (Relation.EqvGen.rel
          (Sum.inl (Sum.inr (e i))) (Sum.inl (Sum.inr (e (y.partner i))))
          (Or.inr (hqe' i).symm))).symm
      · by_cases hd' : ∃ j, d = Sum.inr (e j)
        · simp only [dif_pos hd']
          exact congrArg (Quotient.mk _ ∘ Sum.inl) hd'.choose_spec.symm
        · simp only [dif_neg hd']
          exact ((mk_toPoint_eq_iff q' _ (Sum.inl (q' d))).2 (.rel _ _ (.inr rfl))).symm
      · rfl
    · have key : ∀ w w', circleSetoid D q' w w' →
          PairingSaddle.SameCircle P (PairingSaddle.repairs Q ps) (σ w) (σ w') := fun w w' hw => by
        induction hw with
        | rel w w' hw =>
          rcases w with d | l <;> rcases w' with d' | l' <;> try exact hw.elim
          rcases hw with rfl | rfl
          · exact .rel _ _ (.inl rfl)
          · by_cases hd' : ∃ j, d = Sum.inr (e j)
            · obtain ⟨j, rfl⟩ := hd'
              rw [hqe']
              have h₁ := hσg (Sum.inl (j, true))
              have h₂ := hσg (Sum.inl (y.partner j, true))
              exact (h₁.symm _ _).trans _ _ _ ((gstep (hend _)).trans _ _ _ h₂)
            · exact gstep ((hend _).trans (dif_neg hd'))
        | refl w => exact .refl _
        | symm w w' _ ih => exact ih.symm
        | trans w w' w'' _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
      exact fun u v huv => (hσg u).trans _ _ _ ((key _ _ (Quotient.exact huv)).trans _ _ _
        ((hσg v).symm _ _))
  obtain ⟨L, hL⟩ :=
    PairingSaddle.exists_isSurface_repairs hP fP hQ fQ hps hd f g hf hg hfs hgs
  have hκ : Function.Surjective fun z => Quotient.mk (pieceSetoid D q q') (π z) := fun c => by
    obtain ⟨z, rfl⟩ := mk_toPoint_surjective _ c
    exact ⟨Sum.inr z, rfl⟩
  refine nonempty_presentation_of_isSurface hL hfs hgs (fun z => Quotient.mk _ (π z)) hκ _ _ ?_
    (fun _ => rfl) (fun u v huv => ?_) _ fun k => ?_
  · rintro (z | z)
    · exact congrArg (Quotient.mk _) (hτ z)
    · rfl
  · have hσ : ∀ z, (Setoid.ker f ⊔ Setoid.ker g) z (σ (π z)) := fun z =>
      (le_sup_right : Setoid.ker g ≤ _) ((hg _ _).2 (hσg z))
    have hπσ : ∀ w, π (σ w) = w := by rintro (w | w) <;> rfl
    have key : ∀ w w', pieceSetoid D q q' w w' →
        (Setoid.ker f ⊔ Setoid.ker g) (σ w) (σ w') := fun w w' hw => by
      induction hw with
      | rel w w' hw =>
        rcases hw with hw | hw
        · refine (le_sup_left : Setoid.ker f ≤ _) (congrArg Sum.inr (Quotient.sound ?_))
          rcases w with d | l <;> rcases w' with d' | l' <;> exact .rel _ _ hw
        · refine (le_sup_right : Setoid.ker g ≤ _) (Quotient.sound ?_)
          rw [hπσ, hπσ]
          exact .rel _ _ hw
      | refl w => exact Setoid.refl' _ _
      | symm w w' _ ih => exact Setoid.symm' _ ih
      | trans w w' w'' _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂
    exact Setoid.trans' _ (hσ u)
      (Setoid.trans' _ (key _ _ (Quotient.exact huv)) (Setoid.symm' _ (hσ v)))
  · rw [card_filter_eq_two_mul x (F := fun i => Quotient.mk (pieceSetoid D q q')
      (Sum.inl (Sum.inr (e i)))) fun i => Quotient.sound
        (Relation.EqvGen.symm _ _ (.rel _ _ (.inl (.inr (hqe i).symm)))),
      Nat.mul_div_cancel_left _ two_pos]
    simp only [ps, attachedPairs, List.map_map, Multiset.coe_countP, List.countP_map]
    show _ = List.countP
      (fun i => decide (Quotient.mk (pieceSetoid D q q') (Sum.inl (Sum.inr (e i))) = k)) _
    rw [← Multiset.coe_countP, Finset.coe_toList, Multiset.countP_eq_card_filter,
      ← Finset.filter_val, Finset.filter_filter]
    rfl

end Attach

/-- The surface of the contraction at the top line has a presentation. -/
theorem nonempty_leftPresentation (s : D.State) (a : Matching n) (c d : Matching m) :
    let f := closing D s a c
    let g := closing D s a d
    Nonempty (EdgeProduct.Presentation
      (Sum.elim (Quotient.map (toTop D) fun _ _ h => toTop_piece D s a c d h :
        Circle (vertical m) (verticalState m) c d → Piece D f g) (pieceOfFirst D f g))
      (pieceOfSecond D f g) (topSaddles D f g)) := by
  intro f g
  obtain ⟨χ, hedge, hclose, -⟩ := exists_closing_colour D
  exact nonempty_attachedPresentation (Sum.inr : Fin (2 * m) → _) c d f g Sum.inr_injective hedge
    (closing_involutive D s a c) (hclose s a c) (hclose s a d) (fun _ => rfl) (fun _ => rfl)
    (fun z hz => by
      rcases z with z | i | j
      · rfl
      · rfl
      · exact absurd rfl (hz j))
    c d ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _))
    (by rintro ⟨i, _ | _⟩ <;> rfl) (by rintro ⟨i, _ | _⟩ <;> rfl) (toTop D)
    (by rintro ⟨i, _ | _⟩ <;> rfl) fun _ _ h => toTop_piece D s a c d h

/-- The surface of the contraction at the bottom line has a presentation. -/
theorem nonempty_rightPresentation (s : D.State) (a a' : Matching n) (c : Matching m) :
    let f := closing D s a' c
    let g := closing D s a c
    Nonempty (EdgeProduct.Presentation
      (Sum.elim (pieceOfFirst D f g) (Quotient.map (toBottom D) fun _ _ h =>
        toBottom_piece D s a a' c h :
          Circle (vertical n) (verticalState n) a a' → Piece D f g))
      (pieceOfSecond D f g) (bottomSaddles D f g)) := by
  intro f g
  obtain ⟨χ, hedge, hclose, -⟩ := exists_closing_colour D
  obtain ⟨S⟩ := nonempty_attachedPresentation (Sum.inl : Fin (2 * n) → _) a' a f g
    Sum.inl_injective hedge (closing_involutive D s a' c) (hclose s a' c) (hclose s a c)
    (fun _ => rfl) (fun _ => rfl)
    (fun z hz => by
      rcases z with z | i | j
      · rfl
      · exact absurd rfl (hz i)
      · rfl)
    a a' (((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)).trans (Equiv.sumComm _ _))
    (by rintro ⟨i, _ | _⟩ <;> rfl) (by rintro ⟨i, _ | _⟩ <;> rfl) (toBottom D)
    (by rintro ⟨i, _ | _⟩ <;> rfl) fun _ _ h => toBottom_piece D s a a' c h
  refine ⟨{ mergeMap := S.mergeMap ∘ Sum.swap, graph := S.graph,
            component_mergeMap := fun z => (S.component_mergeMap z.swap).trans ?_,
            joined_iff := S.joined_iff, surjective := S.surjective,
            euler := fun w => Eq.trans ?_ (S.euler w) }⟩
  · rcases z with z | z <;> rfl
  · refine congrArg _ (Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun z => ?_)
    rcases z with z | z <;> rfl

end KhovanovArc
