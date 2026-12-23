/-
Sums of products evaluated on lanes of residues.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Coefficient
import Mathlib.Data.Int.ModEq

/-!
# The evaluation of sums of products for scans

The evaluation on lanes is done here with natural numbers modulo a power of the weight of a lane,
larger than every packed list of small integers, with the pattern of a point looked up by nested
functions and with the points that are used gathered in one mask.  This is the form that the
kernel evaluates fastest.

* `KhovanovB.ColourScan.productsVanish`: the check of a sum of products.
* `KhovanovB.ColourScan.sum_value_eq_zero_of_productsVanish`: its soundness.
-/

namespace KhovanovB

namespace ColourScan

open ColourCycle

/-- A residue of minus a number modulo `P + 1` is `P` times it; this is that of an integer. -/
noncomputable def residue (P : ℕ) (c : ℤ) : ℕ :=
  Int.rec (motive := fun _ => ℕ) (fun a => a) (fun a => Nat.mul P (Nat.succ a)) c

/-- The absolute value, by the eliminator. -/
noncomputable def absValue (c : ℤ) : ℕ :=
  Int.rec (motive := fun _ => ℕ) (fun a => a) (fun a => Nat.succ a) c

/-- Hand the shift past all lanes, the number with every lane set and the patterns of the points
for all colourings of some classes to a continuation. -/
def withLookup {β : Type} (l : List ℕ) (out : ℕ → ℕ → (ℕ → ℕ) → β) : β :=
  List.rec (motive := fun _ => (ℕ → ℕ → (ℕ → ℕ) → β) → β)
    (fun out => out laneBase 1 fun _ => 0)
    (fun K _ ih out => ih fun sh one look =>
      force (Nat.mul one sh) fun top => force (Nat.add one top) fun one' =>
        force (Nat.mul sh sh) fun sh' => force (Nat.succ sh) fun twice => force K fun K' =>
          out sh' one' fun x => Bool.rec (Nat.mul twice (look x)) top (bit K' x))
    l out

/-- The factors of saddles on all lanes, as in `KhovanovB.ColourCycle.flipsLanes`. -/
def flipsResidue (look : ℕ → ℕ) (one : ℕ) (l : List (ℕ × ℕ)) (out : ℕ → ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) out
    (fun p _ ih ok lo hi => force (look p.1) fun u =>
      ih (Nat.land ok (Nat.xor one (Nat.xor u (look p.2)))) (Nat.xor lo u)
        (Nat.xor hi (Nat.land lo u)))
    l

/-- The parities of a monomial on all lanes, added to given ones. -/
def dotsOnto (look : ℕ → ℕ) (S : List ℕ) (acc : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) acc (fun x _ ih => Nat.xor (look x) ih) S

/-- The parts of all pairs of monomials, times a factor, added to a residue. -/
noncomputable def monomialsResidue (look : ℕ → ℕ) (P sh one K : ℕ) (T T' : List (ℤ × List ℕ))
    (ok lo hi acc : ℕ) : ℕ :=
  force (Nat.land ok (Nat.xor one lo)) fun e => force (Nat.land ok lo) fun o =>
    force (Nat.add e (Nat.mul sh o)) fun X =>
      List.rec (motive := fun _ => ℕ) acc
        (fun t _ ih => force (dotsOnto look t.2 hi) fun d =>
            force (Nat.mul K (residue P t.1)) fun c =>
          List.rec (motive := fun _ => ℕ) ih
            (fun t' _ ih' => force (dotsOnto look t'.2 d) fun s =>
              Nat.add ih' (Nat.mul (Nat.mul c (residue P t'.1))
                (Nat.add X (Nat.mul P
                  (Nat.mul 2 (Nat.add (Nat.land e s) (Nat.mul sh (Nat.land o s))))))))
            T') T

/-- The residue of a sum of products on all lanes. -/
noncomputable def totalResidue (look : ℕ → ℕ) (P sh one : ℕ) (l : List Summand) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun t _ ih => flipsResidue look one t.2.1.flips
      (flipsResidue look one t.2.2.flips fun ok lo hi => monomialsResidue look P sh one
        (Nat.mul (lengthFactor sh (Nat.add t.2.1.flips.length t.2.2.flips.length))
          (residue P t.1))
        t.2.1.terms t.2.2.terms ok lo hi ih) one 0 0) l

/-- The sum of the absolute values of the coefficients of monomials. -/
noncomputable def termsNorm (T : List (ℤ × List ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun t _ ih => Nat.add (absValue t.1) ih) T

/-- A bound for the entries of the evaluation of a sum of products. -/
noncomputable def productsBound (l : List Summand) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun t _ ih => Nat.add
      (Nat.mul (Nat.pow 2 (Nat.div (Nat.add t.2.1.flips.length t.2.2.flips.length) 2))
        (Nat.mul (absValue t.1) (Nat.mul (termsNorm t.2.1.terms) (termsNorm t.2.2.terms)))) ih) l

/-- The mask of the points of a coefficient, joined to a mask. -/
def pointsMask (E : Coefficient) (acc : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ)
    (List.rec (motive := fun _ => ℕ) acc
      (fun p _ ih => Nat.lor ih (Nat.lor (Nat.shiftLeft 1 p.1) (Nat.shiftLeft 1 p.2))) E.flips)
    (fun t _ ih => List.rec (motive := fun _ => ℕ) ih
      (fun x _ r => Nat.lor r (Nat.shiftLeft 1 x)) t.2) E.terms

/-- The mask of the points of a sum of products. -/
def usedMask (l : List Summand) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun t _ ih => pointsMask t.2.1 (pointsMask t.2.2 ih)) l

/-- The classes that meet a mask, and what they leave of it. -/
def classesMeeting (cs : List ℕ) (used : ℕ) : List ℕ × ℕ :=
  List.rec (motive := fun _ => List ℕ × ℕ) ([], used)
    (fun K _ ih => force K fun K' => Bool.rec (K' :: ih.1, Nat.xor ih.2 (Nat.land ih.2 K')) ih
      (Nat.beq (Nat.land K' used) 0)) cs

/-- Hand some classes with one more for every point of a mask to a check; no mask may have more
points than the bound. -/
def withSingles (n : ℕ) : ℕ → List ℕ → (List ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (List ℕ → Bool) → Bool)
    (fun rest l out => Bool.rec false (out l) (Nat.beq rest 0))
    (fun _ ih rest l out => Bool.rec
      (force (Nat.shiftLeft 1 (Nat.log2 rest)) fun K => ih (Nat.xor rest K) (K :: l) out)
      (out l) (Nat.beq rest 0)) n

/-- The check that a sum of products vanishes where given pairs of points have one colour. -/
noncomputable def productsVanish (ps : List (ℕ × ℕ)) (l : List Summand) : Bool :=
  Bool.rec false
    ((fun st => withSingles 256 st.2 st.1 fun cs => withLookup cs fun sh one look =>
      force (Nat.mul (Nat.mul sh sh) (Nat.mul sh sh)) fun M => force (Nat.sub M 1) fun P =>
        Nat.beq (Nat.mod (totalResidue look P sh one l) M) 0)
      (classesMeeting (classes ps) (usedMask l)))
    (Nat.blt (productsBound l) laneBase)

/-! ### Soundness -/

/-- The residue of an integer is congruent to it. -/
theorem residue_modEq (P : ℕ) : ∀ c : ℤ, (residue P c : ℤ) ≡ c [ZMOD ((P : ℤ) + 1)] := by
  intro c
  cases c with
  | ofNat a => exact Int.ModEq.refl _
  | negSucc a =>
    rw [Int.modEq_iff_dvd]
    refine ⟨-((a : ℤ) + 1), ?_⟩
    rw [show (residue P (Int.negSucc a) : ℤ) = (P : ℤ) * ((a : ℤ) + 1) from by
      show ((Nat.mul P (Nat.succ a) : ℕ) : ℤ) = _
      simp [Nat.mul_eq], Int.negSucc_eq]
    ring

/-- A congruence with its right side rewritten. -/
theorem modEq_of_eq {m a b c : ℤ} (h : a ≡ b [ZMOD m]) (e : b = c) : a ≡ c [ZMOD m] := e ▸ h

/-- The absolute value by the eliminator. -/
theorem absValue_eq : ∀ c : ℤ, absValue c = c.natAbs := by
  intro c
  cases c <;> rfl

/-- The lookup functions are those of the packed patterns. -/
theorem withLookup_eq {β : Type} : ∀ (l : List ℕ) (out : ℕ → ℕ → (ℕ → ℕ) → β),
    withLookup l out =
      withPatterns l fun sh one ps => out sh one fun x => lookupPattern ps x := by
  intro l
  induction l with
  | nil => exact fun out => rfl
  | cons K l ih =>
    intro out
    refine (ih _).trans ?_
    refine congrArg (withPatterns l) (funext fun sh => funext fun one => funext fun ps => ?_)
    simp only [force_eq]
    refine congrArg (out _ _) (funext fun x => ?_)
    show _ = Bool.rec (motive := fun _ => ℕ) (lookupPattern _ x) _ (bit K x)
    cases bit K x
    · show Nat.mul (Nat.succ sh) (lookupPattern ps x) = _
      induction ps with
      | nil => simp [lookupPattern]
      | cons q ps ihp =>
        show Nat.mul _ (Bool.rec (motive := fun _ => ℕ) (lookupPattern ps x) q.2 (bit q.1 x)) =
          Bool.rec (motive := fun _ => ℕ) (lookupPattern _ x) _ (bit q.1 x)
        cases bit q.1 x
        · exact ihp
        · simp only [Nat.mul_eq, Nat.add_eq, Nat.succ_eq_add_one]
          ring
    · rfl

/-- Parities added to given ones. -/
theorem dotsOnto_eq (ps : List (ℕ × ℕ)) (acc : ℕ) : ∀ S : List ℕ,
    dotsOnto (fun x => lookupPattern ps x) S acc = Nat.xor (dotsLanes ps S) acc := by
  intro S
  induction S with
  | nil => exact (Nat.zero_xor acc).symm
  | cons x S ih =>
    show Nat.xor (lookupPattern ps x) (dotsOnto (fun x => lookupPattern ps x) S acc) = _
    rw [ih]
    exact (Nat.xor_assoc _ _ _).symm

/-- The factors of saddles on residues follow those on integers. -/
theorem flipsResidue_modEq {m : ℤ} {ps : List (ℕ × ℕ)} {one : ℕ} {out' : ℕ → ℕ → ℕ → ℕ}
    {out : ℕ → ℕ → ℕ → ℤ} {G : ℤ → ℤ} (h : ∀ a b c, (out' a b c : ℤ) ≡ G (out a b c) [ZMOD m]) :
    ∀ (l : List (ℕ × ℕ)) (a b c : ℕ),
      (flipsResidue (fun x => lookupPattern ps x) one l out' a b c : ℤ) ≡
        G (flipsLanes ps one l out a b c) [ZMOD m] := by
  intro l
  induction l with
  | nil => exact h
  | cons p l ih =>
    intro a b c
    simp only [flipsResidue, flipsLanes, force_eq] at ih ⊢
    exact ih _ _ _

/-- The pairs of monomials on residues follow those on integers. -/
theorem monomialsResidue_modEq {P : ℕ} (ps : List (ℕ × ℕ)) (sh one : ℕ) {K : ℕ} {F c : ℤ}
    (hK : (K : ℤ) ≡ F * c [ZMOD ((P : ℤ) + 1)]) (ok lo hi acc : ℕ)
    (T' : List (ℤ × List ℕ)) : ∀ T : List (ℤ × List ℕ),
    (monomialsResidue (fun x => lookupPattern ps x) P sh one K T T' ok lo hi acc : ℤ) ≡
      (acc : ℤ) + F * monomialLanes ps sh one c T T' ok lo hi [ZMOD ((P : ℤ) + 1)] := by
  have hP : (P : ℤ) ≡ -1 [ZMOD ((P : ℤ) + 1)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  intro T
  simp only [monomialsResidue, force_eq]
  induction T with
  | nil =>
    refine Eq.subst (motive := fun z => (acc : ℤ) ≡ z [ZMOD ((P : ℤ) + 1)]) ?_ (Int.ModEq.refl _)
    show (acc : ℤ) = _ + F * Int.ofNat 0
    simp
  | cons t T ih =>
    simp only [monomialLanes, force_eq] at ih ⊢
    suffices key : ∀ (R : List (ℤ × List ℕ)) (a : ℕ) (z : ℤ),
        (a : ℤ) ≡ (acc : ℤ) + F * z [ZMOD ((P : ℤ) + 1)] →
        ((List.rec (motive := fun _ => ℕ) a
          (fun t' _ ih' =>
              Nat.add ih' (Nat.mul (Nat.mul (Nat.mul K (residue P t.1)) (residue P t'.1))
            (Nat.add (Nat.add (Nat.land ok (Nat.xor one lo)) (Nat.mul sh (Nat.land ok lo)))
              (Nat.mul P (Nat.mul 2 (Nat.add
                (Nat.land (Nat.land ok (Nat.xor one lo))
                  (dotsOnto (fun x => lookupPattern ps x) t'.2
                    (dotsOnto (fun x => lookupPattern ps x) t.2 hi)))
                (Nat.mul sh (Nat.land (Nat.land ok lo)
                  (dotsOnto (fun x => lookupPattern ps x) t'.2
                    (dotsOnto (fun x => lookupPattern ps x) t.2 hi))))))))))
          R : ℕ) : ℤ) ≡ (acc : ℤ) + F * List.rec (motive := fun _ => ℤ) z
            (fun t' _ ih' => Int.add (pairLanes sh one ok lo hi (dotsLanes ps t.2)
              (dotsLanes ps t'.2) (Int.mul c (Int.mul t.1 t'.1))) ih') R
          [ZMOD ((P : ℤ) + 1)] from key T' _ _ ih
    intro R a z ha
    induction R with
    | nil => exact ha
    | cons u R ihR =>
      have hs : dotsOnto (fun x => lookupPattern ps x) u.2
          (dotsOnto (fun x => lookupPattern ps x) t.2 hi) =
          Nat.xor hi (Nat.xor (dotsLanes ps t.2) (dotsLanes ps u.2)) := by
        rw [dotsOnto_eq, dotsOnto_eq]
        show dotsLanes ps u.2 ^^^ (dotsLanes ps t.2 ^^^ hi) =
          hi ^^^ (dotsLanes ps t.2 ^^^ dotsLanes ps u.2)
        rw [Nat.xor_comm (dotsLanes ps u.2), Nat.xor_comm (dotsLanes ps t.2) hi, Nat.xor_assoc]
      have hterm : ((Nat.mul (Nat.mul (Nat.mul K (residue P t.1)) (residue P u.1))
          (Nat.add (Nat.add (Nat.land ok (Nat.xor one lo)) (Nat.mul sh (Nat.land ok lo)))
            (Nat.mul P (Nat.mul 2 (Nat.add
              (Nat.land (Nat.land ok (Nat.xor one lo))
                (Nat.xor hi (Nat.xor (dotsLanes ps t.2) (dotsLanes ps u.2))))
              (Nat.mul sh (Nat.land (Nat.land ok lo)
                (Nat.xor hi (Nat.xor (dotsLanes ps t.2) (dotsLanes ps u.2))))))))) : ℕ) : ℤ) ≡
          F * pairLanes sh one ok lo hi (dotsLanes ps t.2) (dotsLanes ps u.2)
            (Int.mul c (Int.mul t.1 u.1)) [ZMOD ((P : ℤ) + 1)] := by
        simp only [pairLanes, force_eq, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Int.subNatNat_eq_coe,
          show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl]
        refine (((hK.mul (residue_modEq P t.1)).mul (residue_modEq P u.1)).mul
          ((Int.ModEq.refl _).add (hP.mul (Int.ModEq.refl _)))).trans ?_
        exact modEq_of_eq (Int.ModEq.refl _) (by ring)
      show ((Nat.add _ _ : ℕ) : ℤ) ≡ _ + F * Int.add _ _ [ZMOD _]
      rw [Nat.add_eq, Nat.cast_add, hs, show ∀ x y : ℤ, Int.add x y = x + y from fun _ _ => rfl,
        mul_add, add_left_comm]
      exact modEq_of_eq (ihR.add hterm) (by ring)

/-- The sum on residues follows the sum on integers. -/
theorem totalResidue_modEq {P : ℕ} (ps : List (ℕ × ℕ)) (sh one : ℕ) : ∀ l : List Summand,
    (totalResidue (fun x => lookupPattern ps x) P sh one l : ℤ) ≡ totalLanes ps sh one l
      [ZMOD ((P : ℤ) + 1)] := by
  intro l
  induction l with
  | nil => exact Int.ModEq.refl _
  | cons t l ih =>
    set L := lengthFactor sh (Nat.add t.2.1.flips.length t.2.2.flips.length) with hL
    have h1 : ∀ a b c, ((monomialsResidue (fun x => lookupPattern ps x) P sh one
        (Nat.mul L (residue P t.1)) t.2.1.terms t.2.2.terms a b c
          (totalResidue (fun x => lookupPattern ps x) P sh one l) : ℕ) : ℤ) ≡
        (L : ℤ) * monomialLanes ps sh one t.1 t.2.1.terms t.2.2.terms a b c +
          totalLanes ps sh one l [ZMOD ((P : ℤ) + 1)] := by
      intro a b c
      refine (monomialsResidue_modEq ps sh one (F := (L : ℤ)) (c := t.1) ?_ a b c _ _ _).trans ?_
      · rw [Nat.mul_eq, Nat.cast_mul]
        exact (Int.ModEq.refl _).mul (residue_modEq P t.1)
      · exact modEq_of_eq (ih.add (Int.ModEq.refl _)) (add_comm _ _)
    exact flipsResidue_modEq (G := fun z => (L : ℤ) * z + totalLanes ps sh one l)
      (out := flipsLanes ps one t.2.2.flips
        (monomialLanes ps sh one t.1 t.2.1.terms t.2.2.terms))
      (fun a b c => flipsResidue_modEq (G := fun z => (L : ℤ) * z + totalLanes ps sh one l)
        h1 t.2.2.flips a b c) t.2.1.flips one 0 0

/-- The bound is that of the integers. -/
theorem productsBound_eq : ∀ l : List Summand, productsBound l = totalBound l := by
  intro l
  induction l with
  | nil => rfl
  | cons t l ih =>
    have hin : ∀ (a : ℤ) (z : ℕ) (T' : List (ℤ × List ℕ)), List.rec (motive := fun _ => ℕ) z
        (fun u' _ ih' => Nat.add (Int.natAbs (Int.mul t.1 (Int.mul a u'.1))) ih') T' =
        z + t.1.natAbs * (a.natAbs * termsNorm T') := by
      intro a z T'
      induction T' with
      | nil => simp [termsNorm]
      | cons u T' ihT =>
        show Nat.add _ _ = _ + _ * (_ * Nat.add (absValue u.1) (termsNorm T'))
        rw [ihT, absValue_eq, show Int.mul t.1 (Int.mul a u.1) = t.1 * (a * u.1) from rfl,
          Int.natAbs_mul, Int.natAbs_mul]
        simp only [Nat.add_eq]
        ring
    have hout : ∀ T : List (ℤ × List ℕ), List.rec (motive := fun _ => ℕ) 0
        (fun u _ ih => List.rec (motive := fun _ => ℕ) ih
          (fun u' _ ih' => Nat.add (Int.natAbs (Int.mul t.1 (Int.mul u.1 u'.1))) ih')
            t.2.2.terms) T =
        t.1.natAbs * (termsNorm T * termsNorm t.2.2.terms) := by
      intro T
      induction T with
      | nil => simp [termsNorm]
      | cons u T ihT =>
        refine (hin u.1 _ t.2.2.terms).trans ?_
        rw [ihT, show termsNorm (u :: T) = Nat.add (absValue u.1) (termsNorm T) from rfl,
          absValue_eq]
        simp only [Nat.add_eq]
        ring
    show Nat.add (Nat.mul _ (Nat.mul (absValue t.1) (Nat.mul _ _))) (productsBound l) =
      Nat.add (summandBound t) (totalBound l)
    rw [ih, summandBound, hout, absValue_eq]
    rfl

/-- A bit that is joined. -/
theorem bit_lor_iff (A B x : ℕ) :
    bit (Nat.lor A B) x = true ↔ bit A x = true ∨ bit B x = true := by
  rw [show Nat.lor A B = A ||| B from rfl, bit_lor, Bool.or_eq_true]

/-- The mask of a coefficient has the given points and its own. -/
theorem bit_pointsMask (E : Coefficient) (acc : ℕ) : ∀ {x : ℕ},
    (bit acc x = true ∨ x ∈ E.points) → bit (pointsMask E acc) x = true := by
  obtain ⟨flips, terms⟩ := E
  have h1 : ∀ x, (bit acc x = true ∨ ∃ p ∈ flips, x = p.1 ∨ x = p.2) →
      bit (List.rec (motive := fun _ => ℕ) acc
        (fun p _ ih => Nat.lor ih (Nat.lor (Nat.shiftLeft 1 p.1) (Nat.shiftLeft 1 p.2))) flips)
        x = true := by
    induction flips with
    | nil => intro x h; simpa using h
    | cons p l ih =>
      intro x h
      show bit (Nat.lor _ _) x = true
      rw [bit_lor_iff, bit_lor_iff]
      rcases h with h | ⟨q, hq, hx⟩
      · exact Or.inl (ih x (Or.inl h))
      · rcases List.mem_cons.1 hq with rfl | hq
        · rcases hx with rfl | rfl
          · exact Or.inr (Or.inl ((bit_one_shiftLeft _ _).2 rfl))
          · exact Or.inr (Or.inr ((bit_one_shiftLeft _ _).2 rfl))
        · exact Or.inl (ih x (Or.inr ⟨q, hq, hx⟩))
  have hin : ∀ (a : ℕ) (S : List ℕ) (y : ℕ), (bit a y = true ∨ y ∈ S) →
      bit (List.rec (motive := fun _ => ℕ) a
        (fun z _ r => Nat.lor r (Nat.shiftLeft 1 z)) S) y = true := by
    intro a S
    induction S with
    | nil => intro y h; simpa using h
    | cons z S ihS =>
      intro y h
      show bit (Nat.lor _ _) y = true
      rw [bit_lor_iff]
      rcases h with h | h
      · exact Or.inl (ihS y (Or.inl h))
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inr ((bit_one_shiftLeft _ _).2 rfl)
        · exact Or.inl (ihS y (Or.inr h))
  have h2 : ∀ x, (bit acc x = true ∨ (∃ p ∈ flips, x = p.1 ∨ x = p.2) ∨ ∃ t ∈ terms, x ∈ t.2) →
      bit (pointsMask ⟨flips, terms⟩ acc) x = true := by
    induction terms with
    | nil =>
      intro x h
      refine h1 x ?_
      simpa using h
    | cons t T ih =>
      intro x h
      refine hin _ t.2 x ?_
      rcases h with h | h | ⟨u, hu, hx⟩
      · exact Or.inl (ih x (Or.inl h))
      · exact Or.inl (ih x (Or.inr (Or.inl h)))
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact Or.inr hx
        · exact Or.inl (ih x (Or.inr (Or.inr ⟨u, hu, hx⟩)))
  exact fun {x} h => h2 x (h.imp_right Coefficient.exists_of_mem_points)

/-- The mask of a sum has the points of all its coefficients. -/
theorem bit_usedMask : ∀ {l : List Summand} {t : Summand}, t ∈ l → ∀ {x : ℕ},
    x ∈ t.2.1.points ++ t.2.2.points → bit (usedMask l) x = true := by
  intro l
  induction l with
  | nil => intro t ht; simp at ht
  | cons u l ih =>
    intro t ht x hx
    refine bit_pointsMask _ _ ?_
    rcases List.mem_cons.1 ht with rfl | ht
    · rcases List.mem_append.1 hx with hx | hx
      · exact Or.inr hx
      · exact Or.inl (bit_pointsMask _ _ (Or.inr hx))
    · exact Or.inl (bit_pointsMask _ _ (Or.inl (ih ht hx)))

/-- The classes that meet a mask are among the given ones and cover it but for what is left. -/
theorem classesMeeting_spec (used : ℕ) : ∀ cs : List ℕ,
    (∀ K ∈ (classesMeeting cs used).1, K ∈ cs) ∧
      ∀ x, bit used x = true →
        bit (classesMeeting cs used).2 x = true ∨
          ∃ K ∈ (classesMeeting cs used).1, bit K x = true := by
  intro cs
  induction cs with
  | nil => exact ⟨fun K h => h, fun x hx => Or.inl hx⟩
  | cons K cs ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [show classesMeeting (K :: cs) used = force K (fun K' => Bool.rec
      (K' :: (classesMeeting cs used).1,
        Nat.xor (classesMeeting cs used).2 (Nat.land (classesMeeting cs used).2 K'))
      (classesMeeting cs used) (Nat.beq (Nat.land K' used) 0)) from rfl, force_eq]
    cases Nat.beq (Nat.land K used) 0
    · refine ⟨fun L hL => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.1 hL with rfl | hL
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h1 L hL)
      · rcases h2 x hx with h | ⟨L, hL, hLx⟩
        · cases hK : bit K x
          · left
            rw [bit_eq_testBit] at h hK ⊢
            show ((classesMeeting cs used).2 ^^^ ((classesMeeting cs used).2 &&& K)).testBit x
              = true
            rw [Nat.testBit_xor, Nat.testBit_and, h, hK]
            rfl
          · exact Or.inr ⟨K, List.mem_cons_self, hK⟩
        · exact Or.inr ⟨L, List.mem_cons_of_mem _ hL, hLx⟩
    · exact ⟨fun L hL => List.mem_cons_of_mem _ (h1 L hL), h2⟩

/-- Added single points keep the classes constant and cover the mask. -/
theorem withSingles_spec {k : ℕ → Bool} {out : List ℕ → Bool} : ∀ (n rest : ℕ) (l : List ℕ),
    (∀ K ∈ l, ConstantOn k K) → withSingles n rest l out = true →
    ∃ l', out l' = true ∧ (∀ K ∈ l', ConstantOn k K) ∧ (∀ K ∈ l, K ∈ l') ∧
      ∀ x, bit rest x = true → ∃ K ∈ l', bit K x = true := by
  intro n
  induction n with
  | zero =>
    intro rest l hl h
    change (Bool.rec false (out l) (Nat.beq rest 0) : Bool) = true at h
    cases hb : Nat.beq rest 0
    · rw [hb] at h
      cases h
    · rw [hb] at h
      refine ⟨l, h, hl, fun K hK => hK, fun x hx => ?_⟩
      rw [Nat.eq_of_beq_eq_true hb, bit_eq_testBit, Nat.zero_testBit] at hx
      cases hx
  | succ n ih =>
    intro rest l hl h
    change (Bool.rec (force (Nat.shiftLeft 1 (Nat.log2 rest)) fun K =>
      withSingles n (Nat.xor rest K) (K :: l) out) (out l) (Nat.beq rest 0) : Bool) = true at h
    cases hb : Nat.beq rest 0
    · simp only [hb, force_eq] at h
      have hl' : ∀ K ∈ Nat.shiftLeft 1 (Nat.log2 rest) :: l, ConstantOn k K := fun K hK => by
        rcases List.mem_cons.1 hK with rfl | hK
        · intro x y hx hy
          rw [← (bit_one_shiftLeft _ _).1 hx, (bit_one_shiftLeft _ _).1 hy]
        · exact hl K hK
      obtain ⟨l', ho, hc, hsub, hcov⟩ := ih _ _ hl' h
      refine ⟨l', ho, hc, fun K hK => hsub K (List.mem_cons_of_mem _ hK), fun x hx => ?_⟩
      by_cases hxe : Nat.log2 rest = x
      · exact ⟨_, hsub _ List.mem_cons_self, (bit_one_shiftLeft _ _).2 hxe⟩
      · refine hcov x ?_
        rw [bit_eq_testBit] at hx ⊢
        show (rest ^^^ (1 <<< Nat.log2 rest)).testBit x = true
        rw [Nat.testBit_xor, hx, ← bit_eq_testBit,
          Bool.eq_false_iff.2 fun e => hxe ((bit_one_shiftLeft _ _).1 e)]
        rfl
    · rw [hb] at h
      refine ⟨l, h, hl, fun K hK => hK, fun x hx => ?_⟩
      rw [Nat.eq_of_beq_eq_true hb, bit_eq_testBit, Nat.zero_testBit] at hx
      cases hx

/-- Packed small integers are below the next power of the weight. -/
theorem natAbs_packed_lt : ∀ (n : ℕ) (f : ℕ → ℤ), (∀ i, (f i).natAbs < laneBase) →
    (packed n f).natAbs < laneBase ^ n := by
  intro n
  induction n with
  | zero => intro f _; simp [packed]
  | succ n ih =>
    intro f hf
    have h1 := ih (fun j => f (j + 1)) fun j => hf (j + 1)
    have h0 := hf 0
    rw [packed, pow_succ]
    refine (Int.natAbs_add_le _ _).trans_lt ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc (f 0).natAbs + laneBase * (packed n fun j => f (j + 1)).natAbs
        < laneBase + laneBase * (packed n fun j => f (j + 1)).natAbs := by omega
      _ = laneBase * ((packed n fun j => f (j + 1)).natAbs + 1) := by ring
      _ ≤ laneBase ^ n * laneBase := by
        rw [mul_comm (laneBase ^ n)]
        exact Nat.mul_le_mul_left _ h1

/-- **Soundness of the check of a sum of products.** -/
theorem sum_value_eq_zero_of_productsVanish {ps : List (ℕ × ℕ)} {l : List Summand}
    (hc : productsVanish ps l = true) {k : ℕ → Bool} (hk : ∀ p ∈ ps, k p.1 = k p.2) :
    (l.map (summandValue k)).sum = 0 := by
  unfold productsVanish at hc
  cases hb : Nat.blt (productsBound l) laneBase
  · rw [hb] at hc
    cases hc
  rw [hb] at hc
  have hlt : totalBound l < laneBase := by
    rw [← productsBound_eq]
    exact Nat.blt_eq ▸ hb
  obtain ⟨hsub, hcov⟩ := classesMeeting_spec (usedMask l) (classes ps)
  obtain ⟨cs, hout, hconst, hkeep, hrest⟩ := withSingles_spec 256 _ _
    (fun K hK => constantOn_classes ps hk K (hsub K hK)) hc
  rw [withLookup_eq] at hout
  obtain ⟨n, pat, j, he, hr, hmem⟩ := exists_withPatterns cs hconst
    fun sh one ps => force (Nat.mul (Nat.mul sh sh) (Nat.mul sh sh)) fun M =>
      force (Nat.sub M 1) fun P =>
        Nat.beq (Nat.mod (totalResidue (fun x => lookupPattern ps x) P sh one l) M) 0
  simp only [force_eq] at he
  simp only [force_eq] at hout
  rw [he] at hout
  obtain ⟨f, hf, hfb, hfv⟩ := exists_totalLanes hr l fun t ht x hx => by
    obtain ⟨K, hK, hKx⟩ : ∃ K ∈ cs, bit K x = true := by
      rcases hcov x (bit_usedMask ht hx) with h | ⟨K, hK, hKx⟩
      · exact hrest x h
      · exact ⟨K, hkeep K hK, hKx⟩
    obtain ⟨q, hq, rfl⟩ := hmem K hK
    exact ⟨q, hq, hKx⟩
  set sh := laneBase ^ n with hsh
  set M := Nat.mul (Nat.mul sh sh) (Nat.mul sh sh) with hM
  have hMpos : 0 < M := by
    simp only [hM, hsh, Nat.mul_eq]
    have : 0 < laneBase := by norm_num [laneBase]
    positivity
  have hM' : ((Nat.sub M 1 : ℕ) : ℤ) + 1 = M := by
    rw [show Nat.sub M 1 = M - 1 from rfl, Nat.cast_sub (by omega)]
    simp
  have hres := totalResidue_modEq (P := Nat.sub M 1) pat sh (lanes n fun _ => true) l
  rw [hM', hf] at hres
  have hzero : Nat.mod (totalResidue (fun x => lookupPattern pat x) (Nat.sub M 1) sh
      (lanes n fun _ => true) l) M = 0 := Nat.eq_of_beq_eq_true hout
  have hdvd : (M : ℤ) ∣ packed (n + n + (n + n)) f := by
    refine Int.modEq_zero_iff_dvd.1 (hres.symm.trans ?_)
    rw [Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast]
    exact Nat.dvd_of_mod_eq_zero hzero
  have hsmall : (packed (n + n + (n + n)) f).natAbs < M := by
    have := natAbs_packed_lt (n + n + (n + n)) f fun i => (hfb i).trans_lt hlt
    simpa only [hM, hsh, Nat.mul_eq, pow_add] using this
  have h0 := eq_zero_of_packed_eq_zero _ f (fun i _ => (hfb i).trans_lt hlt)
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by rwa [Int.natAbs_natCast]))
  have hj := hr.1
  rw [← hfv, quadValue, h0 j (by omega), h0 (n + j) (by omega), h0 (n + n + j) (by omega),
    h0 (n + n + (n + j)) (by omega)]
  simp

end ColourScan

end KhovanovB
