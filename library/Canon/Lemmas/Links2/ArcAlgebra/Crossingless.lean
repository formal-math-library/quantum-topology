/-
The circles and surfaces of crossingless matchings in terms of pairings of plus and minus points.
-/
import Canon.Khovanov.ArcAlgebra.Contraction
import Canon.Lemmas.Khovanov.ArcAlgebra.ClosingColour
import Canon.Published2.ArcAlgebra.Summand

/-!
# Crossingless matchings as pairings

A crossingless matching of `2 n` points on a line joins points of different parity, so it is a
pairing of the points at even places with those at odd places.  The circles of two such matchings,
and the components of the surfaces that contract a matching and its mirror image, are those of the
pairings.
-/

open Equiv.Perm TangleB

namespace Published2.ArcAlgebra

variable {n : ℕ}

/-- The arcs of a crossingless matching, from the points at even places to those at odd places. -/
def ofMatching (a : KhovanovArc.Matching n) :
    {i : Fin (2 * n) // i.val % 2 = 0} ≃ {i : Fin (2 * n) // i.val % 2 = 1} where
  toFun i := ⟨a.partner i, by have := a.val_partner_parity i; have := i.2; omega⟩
  invFun i := ⟨a.partner i, by have := a.val_partner_parity i; have := i.2; omega⟩
  left_inv i := Subtype.ext (a.partner_partner i)
  right_inv i := Subtype.ext (a.partner_partner i)

/-- The point at an even place on the arc of `a` through a given point. -/
def evenPoint (a : KhovanovArc.Matching n) (i : Fin (2 * n)) : {i : Fin (2 * n) // i.val % 2 = 0} :=
  if h : i.val % 2 = 0 then ⟨i, h⟩ else
    ⟨a.partner i, by have := a.val_partner_parity i; omega⟩

/-- The point of the line below or above a point of the vertical tangle. -/
def place : KhovanovArc.Point (KhovanovArc.vertical n) → Fin (2 * n)
  | Sum.inl (Sum.inl x) => x.1.elim0
  | Sum.inl (Sum.inr p) => Sum.elim id id p
  | Sum.inr l => l.elim0

/-- Partners lie on one arc. -/
theorem evenPoint_partner (a : KhovanovArc.Matching n) (i : Fin (2 * n)) :
    evenPoint a (a.partner i) = evenPoint a i := by
  have h := a.val_partner_parity i
  unfold evenPoint
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · exact Subtype.ext (a.partner_partner i)
  · omega

/-- The arcs of `c` join points of one circle. -/
theorem setoid_evenPoint (a c : KhovanovArc.Matching n) (i : Fin (2 * n)) :
    circleSetoid (ofMatching c) (ofMatching a) (evenPoint a i) (evenPoint a (c.partner i)) := by
  have key : ∀ j : Fin (2 * n), j.val % 2 = 1 →
      circleSetoid (ofMatching c) (ofMatching a) (evenPoint a j) (evenPoint a (c.partner j)) :=
    fun j hj => by
    refine ⟨1, Subtype.ext ?_⟩
    have h1 := c.val_partner_parity j
    rw [evenPoint, dif_neg (by omega), evenPoint, dif_pos (by omega)]
    exact congrArg c.partner (a.partner_partner j)
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h
  · have h1 := key (c.partner i) (by have := c.val_partner_parity i; omega)
    rw [c.partner_partner] at h1
    exact Setoid.symm' _ h1
  · exact key i h

/-- A point of the vertical tangle on the lower line. -/
def lower (i : Fin (2 * n)) : KhovanovArc.Point (KhovanovArc.vertical n) :=
  Sum.inl (Sum.inr (Sum.inl i))

/-- A point of the vertical tangle on the upper line. -/
def upper (i : Fin (2 * n)) : KhovanovArc.Point (KhovanovArc.vertical n) :=
  Sum.inl (Sum.inr (Sum.inr i))

/-- A relation on the points of the vertical tangle that contains its strands and the arcs of `a` is
given by its restriction to the points at even places. -/
theorem rel_lower_evenPoint {r : Setoid (KhovanovArc.Point (KhovanovArc.vertical n))}
    {a : KhovanovArc.Matching n}
    (h1 : ∀ i, r (lower i) (upper i))
    (h2 : ∀ i, r (lower i) (lower (a.partner i))) (p : KhovanovArc.Point (KhovanovArc.vertical n)) :
    r p (lower (evenPoint a (place p))) := by
  have h3 : ∀ i, r (lower i) (lower (evenPoint a i)) := fun i => by
    unfold evenPoint
    split_ifs with h
    · exact r.refl _
    · exact h2 i
  rcases p with (x | i | i) | l
  · exact x.1.elim0
  · exact h3 i
  · exact r.trans (r.symm (h1 i)) (h3 i)
  · exact l.elim0

/-- A relation on the points at even places, contained in one on the points of the vertical tangle
that contains the strands and the arcs of `a`. -/
theorem comap_evenPoint_le {r : Setoid (KhovanovArc.Point (KhovanovArc.vertical n))}
    {s : Setoid {i : Fin (2 * n) // i.val % 2 = 0}} {a : KhovanovArc.Matching n}
    (h1 : ∀ i, r (lower i) (upper i)) (h2 : ∀ i, r (lower i) (lower (a.partner i)))
    (h3 : s ≤ r.comap fun i => lower i.1) : s.comap (fun p => evenPoint a (place p)) ≤ r :=
  fun p q h => r.trans (rel_lower_evenPoint h1 h2 p)
    (r.trans (h3 h) (r.symm (rel_lower_evenPoint h1 h2 q)))

/-- The points of one circle of the closure of two matchings. -/
theorem circleSetoid_eq (a c : KhovanovArc.Matching n) :
    KhovanovArc.circleSetoid (KhovanovArc.vertical n)
        (KhovanovArc.closing (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c) =
      (circleSetoid (ofMatching c) (ofMatching a)).comap fun p => evenPoint a (place p) := by
  refine le_antisymm (Setoid.eqvGen_le fun p q h => ?_) ?_
  · rcases p with (x | i | i) | l <;> rcases q with (y | j | j) | l' <;>
      first
        | exact x.1.elim0 | exact y.1.elim0 | exact l.elim0 | exact l'.elim0 | skip
    all_goals rcases h with h | h
    all_goals simp [KhovanovArc.vertical, KhovanovArc.closing, TemperleyLiebB.idPartner] at h
    all_goals subst h
    all_goals first
      | exact SameCycle.refl _ (evenPoint a _)
      | exact setoid_evenPoint a c _
      | exact (evenPoint_partner a _).symm.sameCycle _
  · set r := KhovanovArc.circleSetoid (KhovanovArc.vertical n)
      (KhovanovArc.closing (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c)
    have h1 : ∀ i, r (lower i) (upper i) := fun i => .rel _ _ (.inl rfl)
    have h2 : ∀ i, r (lower i) (lower (a.partner i)) := fun i => .rel _ _ (.inr rfl)
    have h3 : ∀ i, r (upper i) (upper (c.partner i)) := fun i => .rel _ _ (.inr rfl)
    refine comap_evenPoint_le h1 h2 (sameCycle_setoid_le_of_step _ _ fun i => ?_)
    exact r.trans (h2 i) (r.trans (h1 _) (r.trans (h3 _) (r.symm (h1 _))))

/-- The points of one component of the surface that contracts `c` and its mirror image. -/
theorem pieceSetoid_eq (a c d : KhovanovArc.Matching n) :
    KhovanovArc.pieceSetoid (KhovanovArc.vertical n)
        (KhovanovArc.closing (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c)
        (KhovanovArc.closing (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a d) =
      (circleSetoid (ofMatching d) (ofMatching c) ⊔ circleSetoid (ofMatching c) (ofMatching a) ⊔
        circleSetoid (ofMatching d) (ofMatching a)).comap fun p => evenPoint a (place p) := by
  refine le_antisymm (Setoid.eqvGen_le fun p q h => ?_) ?_
  · rcases h with h | h
    · exact Setoid.le_def.1 (le_sup_right.trans le_sup_left)
        (Setoid.le_def.1 (circleSetoid_eq a c).le (.rel _ _ h))
    · exact Setoid.le_def.1 le_sup_right
        (Setoid.le_def.1 (circleSetoid_eq a d).le (.rel _ _ h))
  · set r := KhovanovArc.pieceSetoid (KhovanovArc.vertical n)
      (KhovanovArc.closing (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c)
      (KhovanovArc.closing (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a d)
    have h1 : ∀ i, r (lower i) (upper i) := fun i => .rel _ _ (.inl (.inl rfl))
    have h2 : ∀ i, r (lower i) (lower (a.partner i)) := fun i => .rel _ _ (.inl (.inr rfl))
    have h3 : ∀ i, r (upper i) (upper (c.partner i)) := fun i => .rel _ _ (.inl (.inr rfl))
    have h4 : ∀ i, r (upper i) (upper (d.partner i)) := fun i => .rel _ _ (.inr (.inr rfl))
    exact comap_evenPoint_le h1 h2 (sup_le (sup_le
      (sameCycle_setoid_le_of_step _ _ fun i =>
        r.trans (h1 i) (r.trans (h3 _) (r.trans (h4 _) (r.symm (h1 _)))))
      (sameCycle_setoid_le_of_step _ _ fun i =>
        r.trans (h2 i) (r.trans (h1 _) (r.trans (h3 _) (r.symm (h1 _))))))
      (sameCycle_setoid_le_of_step _ _ fun i =>
        r.trans (h2 i) (r.trans (h1 _) (r.trans (h4 _) (r.symm (h1 _))))))

/-- The classes of a relation that is pulled back along a surjection. -/
noncomputable def quotientEquivOfComap {α β : Type*} {r : Setoid α} {s : Setoid β} (f : α → β)
    (h : r = s.comap f) (hf : f.Surjective) : Quotient r ≃ Quotient s :=
  Equiv.ofBijective (Quotient.map' f fun _ _ hab => Setoid.le_def.1 h.le hab) <| by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · induction p using Quotient.inductionOn with | _ p =>
      induction q using Quotient.inductionOn with | _ q =>
      exact Quotient.sound (Setoid.le_def.1 h.ge (Quotient.exact (s := s) hpq))
    · induction q using Quotient.inductionOn with | _ q =>
      obtain ⟨p, rfl⟩ := hf q
      exact ⟨Quotient.mk _ p, rfl⟩

/-- Every point at an even place lies on an arc. -/
theorem surjective_evenPoint (a : KhovanovArc.Matching n) :
    Function.Surjective fun p : KhovanovArc.Point (KhovanovArc.vertical n) =>
      evenPoint a (place p) := fun i => ⟨lower i, dif_pos i.2⟩

/-- The circles of the closure of two matchings are those of the pairings. -/
noncomputable def circleEquiv (a c : KhovanovArc.Matching n) :
    KhovanovArc.Circle (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c ≃
      Circle (ofMatching c) (ofMatching a) :=
  quotientEquivOfComap _ (circleSetoid_eq a c) (surjective_evenPoint a)

/-- The components of the surface that contracts `c` and its mirror image are those of the
pairings. -/
noncomputable def pieceEquiv (a c d : KhovanovArc.Matching n) :
    KhovanovArc.Piece (KhovanovArc.vertical n)
        (KhovanovArc.closing (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c)
        (KhovanovArc.closing (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a d) ≃
      Component (ofMatching d) (ofMatching c) (ofMatching a) :=
  quotientEquivOfComap _ (pieceSetoid_eq a c d) (surjective_evenPoint a)

/-- The number of saddles of a component. -/
theorem topSaddles_eq (a c d : KhovanovArc.Matching n) (k) :
    KhovanovArc.topSaddles (KhovanovArc.vertical n)
        (KhovanovArc.closing (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c)
        (KhovanovArc.closing (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a d) k =
      Nat.card {p // Component.mk (ofMatching d) (ofMatching c) (ofMatching a) p =
        pieceEquiv a c d k} := by
  set r := KhovanovArc.pieceSetoid (KhovanovArc.vertical n)
    (KhovanovArc.closing (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c)
    (KhovanovArc.closing (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a d) with hr
  let F : Fin (2 * n) → Quotient r := fun j => Quotient.mk r (upper j)
  have hF : ∀ j, F (c.partner j) = F j := fun j =>
    Quotient.sound (r.symm (.rel _ _ (.inl (.inr rfl))))
  have h1 : (Finset.univ.filter fun j => F j = k).card =
      2 * ((Finset.univ.filter fun j => F j = k).filter fun j => j.val % 2 = 0).card := by
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun j => F j = k)
      fun j => j.val % 2 = 0
    have h3 : ((Finset.univ.filter fun j => F j = k).filter fun j => ¬ j.val % 2 = 0).card =
        ((Finset.univ.filter fun j => F j = k).filter fun j => j.val % 2 = 0).card := by
      refine Finset.card_nbij' c.partner c.partner ?_ ?_ (fun j _ => c.partner_partner j)
        fun j _ => c.partner_partner j
      all_goals
        intro j hj
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hj ⊢
        have := c.val_partner_parity j
        exact ⟨(hF j).trans hj.1, by omega⟩
    omega
  have h4 : KhovanovArc.topSaddles (KhovanovArc.vertical n) _ _ k =
    (Finset.univ.filter fun j => F j = k).card / 2 := rfl
  rw [h4, h1, Nat.mul_div_cancel_left _ two_pos, Finset.filter_filter, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  have h5 : ∀ p : {j : Fin (2 * n) // j.val % 2 = 0},
      pieceEquiv a c d (F p) = Component.mk (ofMatching d) (ofMatching c) (ofMatching a) p :=
    fun p => congrArg (Component.mk _ _ _) (dif_pos p.2)
  refine Nat.card_congr
    { toFun := fun j => ⟨⟨j, j.2.2⟩, (h5 ⟨j, j.2.2⟩).symm.trans (congrArg _ j.2.1)⟩
      invFun := fun p => ⟨p.1, (pieceEquiv a c d).injective ((h5 p).trans p.2), p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

section Relabel

variable {C C' K C₁ C₁' K₁ : Type*} [Fintype C] [Fintype C'] [DecidableEq K] [Fintype C₁]
  [Fintype C₁'] [DecidableEq K₁] (eC : C ≃ C₁) (eC' : C' ≃ C₁') (eK : K ≃ K₁) {ι : C → K}
  {ο : C' → K} {ι₁ : C₁ → K₁} {ο₁ : C₁' → K₁}

/-- The genera do not depend on the names of the circles and components. -/
theorem genusOfSaddles_congr (hι : ∀ x, ι₁ (eC x) = eK (ι x)) (hο : ∀ y, ο₁ (eC' y) = eK (ο y))
    {σ : K → ℕ} {σ₁ : K₁ → ℕ} (hσ : ∀ k, σ₁ (eK k) = σ k) (k : K) :
    KhovanovArc.genusOfSaddles ι₁ ο₁ σ₁ (eK k) = KhovanovArc.genusOfSaddles ι ο σ k := by
  unfold KhovanovArc.genusOfSaddles
  rw [hσ, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
    ← Fintype.card_subtype,
    Fintype.card_congr (eC.subtypeEquiv (q := fun x => ι₁ x = eK k) (p := fun x => ι x = k)
      fun x => by rw [hι, eK.apply_eq_iff_eq]),
    Fintype.card_congr (eC'.subtypeEquiv (q := fun x => ο₁ x = eK k) (p := fun x => ο x = k)
      fun x => by rw [hο, eK.apply_eq_iff_eq])]

/-- The coefficients of the map of a surface do not depend on the names of the circles and
components. -/
theorem surfaceCoeff_congr [Fintype K] [Fintype K₁] (hι : ∀ x, ι₁ (eC x) = eK (ι x)) (hο : ∀ y, ο₁ (eC' y) = eK (ο y))
    {g : K → ℕ} {g₁ : K₁ → ℕ} (hg : ∀ k, g₁ (eK k) = g k) (ℓ : C₁ → Bool) (ℓ' : C₁' → Bool) :
    KhovanovArc.surfaceCoeff ι ο g (fun x => ℓ (eC x)) (fun y => ℓ' (eC' y)) =
      KhovanovArc.surfaceCoeff ι₁ ο₁ g₁ ℓ ℓ' := by
  unfold KhovanovArc.surfaceCoeff
  rw [← eK.prod_comp]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hg, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
    ← Fintype.card_subtype,
    Fintype.card_congr (eC.subtypeEquiv (q := fun x => ι₁ x = eK k ∧ ℓ x = true)
      (p := fun x => ι x = k ∧ ℓ (eC x) = true) fun x => by rw [hι, eK.apply_eq_iff_eq]),
    Fintype.card_congr (eC'.subtypeEquiv (q := fun x => ο₁ x = eK k ∧ ℓ' x = false)
      (p := fun x => ο x = k ∧ ℓ' (eC' x) = false) fun x => by rw [hο, eK.apply_eq_iff_eq])]

end Relabel

/-- The component through an incoming circle of the lower closure. -/
theorem pieceEquiv_pieceOfFirst (a c d : KhovanovArc.Matching n) (x) :
    pieceEquiv a c d (KhovanovArc.pieceOfFirst (KhovanovArc.vertical n) _ _ x) =
      Component.incoming (ofMatching d) (ofMatching c) (ofMatching a) (.inr (circleEquiv a c x)) := by
  induction x using Quotient.inductionOn with | _ p => rfl

/-- The component through an outgoing circle. -/
theorem pieceEquiv_pieceOfSecond (a c d : KhovanovArc.Matching n) (x) :
    pieceEquiv a c d (KhovanovArc.pieceOfSecond (KhovanovArc.vertical n) _ _ x) =
      Component.outgoing (ofMatching d) (ofMatching c) (ofMatching a) (circleEquiv a d x) := by
  induction x using Quotient.inductionOn with | _ p => rfl

/-- The component through an incoming circle of the upper closure. -/
theorem pieceEquiv_toTop (a c d : KhovanovArc.Matching n) (x) :
    pieceEquiv a c d (Quotient.map (KhovanovArc.toTop (KhovanovArc.vertical n)) (fun _ _ h =>
        KhovanovArc.toTop_piece (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c d h) x) =
      Component.incoming (ofMatching d) (ofMatching c) (ofMatching a) (.inl (circleEquiv c d x)) := by
  induction x using Quotient.inductionOn with | _ p =>
  have h1 : place (KhovanovArc.toTop (KhovanovArc.vertical n) p) = place p := by
    rcases p with (x | p) | l
    · exact x.1.elim0
    · rfl
    · exact l.elim0
  have h2 : ∀ i, (circleSetoid (ofMatching d) (ofMatching c) ⊔
      circleSetoid (ofMatching c) (ofMatching a) ⊔ circleSetoid (ofMatching d) (ofMatching a))
        (evenPoint a i) (evenPoint c i) := fun i => by
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h
    · rw [evenPoint, evenPoint, dif_pos h, dif_pos h]
    · have h3 := c.val_partner_parity i
      have h4 : evenPoint a (c.partner i) = evenPoint c i := by
        rw [evenPoint, evenPoint, dif_pos (by omega), dif_neg (by omega)]
      exact Setoid.le_def.1 (le_sup_right.trans le_sup_left) (h4 ▸ setoid_evenPoint a c i)
  exact (congrArg (fun i => Component.mk (ofMatching d) (ofMatching c) (ofMatching a)
    (evenPoint a i)) h1).trans (Quotient.sound (h2 (place p)))

/-- The coefficients of the product of Khovanov's arc algebra are those of the pairings. -/
theorem leftSurfaceCoeff_eq (a c d : KhovanovArc.Matching n)
    (ℓ₁ : Circle (ofMatching d) (ofMatching c) → Bool)
    (ℓ₂ : Circle (ofMatching c) (ofMatching a) → Bool)
    (ℓ' : Circle (ofMatching d) (ofMatching a) → Bool) :
    KhovanovArc.leftSurfaceCoeff (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c d
        (fun x => ℓ₁ (circleEquiv c d x)) (fun x => ℓ₂ (circleEquiv a c x))
        (fun x => ℓ' (circleEquiv a d x)) =
      KhovanovArc.surfaceCoeff (Component.incoming (ofMatching d) (ofMatching c) (ofMatching a))
        (Component.outgoing (ofMatching d) (ofMatching c) (ofMatching a))
        (KhovanovArc.genusOfSaddles
          (Component.incoming (ofMatching d) (ofMatching c) (ofMatching a))
          (Component.outgoing (ofMatching d) (ofMatching c) (ofMatching a)) fun k =>
            Nat.card {p // Component.mk (ofMatching d) (ofMatching c) (ofMatching a) p = k})
        (Sum.elim ℓ₁ ℓ₂) ℓ' := by
  have hι : ∀ x, Component.incoming (ofMatching d) (ofMatching c) (ofMatching a)
      ((circleEquiv c d).sumCongr (circleEquiv a c) x) = pieceEquiv a c d (Sum.elim
        (Quotient.map (KhovanovArc.toTop (KhovanovArc.vertical n)) fun _ _ h =>
          KhovanovArc.toTop_piece (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c d h)
        (KhovanovArc.pieceOfFirst (KhovanovArc.vertical n) _ _) x) := by
    rintro (x | x)
    · exact (pieceEquiv_toTop a c d x).symm
    · exact (pieceEquiv_pieceOfFirst a c d x).symm
  have hο := fun y => (pieceEquiv_pieceOfSecond a c d y).symm
  have hg := genusOfSaddles_congr ((circleEquiv c d).sumCongr (circleEquiv a c)) (circleEquiv a d)
    (pieceEquiv a c d) hι hο
    (σ₁ := fun k => Nat.card {p // Component.mk (ofMatching d) (ofMatching c) (ofMatching a) p = k})
    fun k => (topSaddles_eq a c d k).symm
  have h1 := surfaceCoeff_congr ((circleEquiv c d).sumCongr (circleEquiv a c)) (circleEquiv a d)
    (pieceEquiv a c d) hι hο hg (Sum.elim ℓ₁ ℓ₂) ℓ'
  have h2 : (fun x => Sum.elim ℓ₁ ℓ₂ ((circleEquiv c d).sumCongr (circleEquiv a c) x)) =
      Sum.elim (fun x => ℓ₁ (circleEquiv c d x)) fun x => ℓ₂ (circleEquiv a c x) :=
    funext fun x => by rcases x with x | x <;> rfl
  rw [h2] at h1
  exact h1

end Published2.ArcAlgebra
