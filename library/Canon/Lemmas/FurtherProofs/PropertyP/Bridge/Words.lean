/-
Several insertions in the slices of one slab.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Slab

/-!
# Words of insertions

The surfaces of a list of maps of a slab to the circle are placed in different slices.  The number
of a space with these insertions does not depend on the order, and it is additive in every map.  So
it is a linear form on polynomials in finitely many maps.

## Main definitions

* `FurtherProofs.PropertyP.Slab.angles S`: the maps of the slab to the circle.
* `FurtherProofs.PropertyP.Slab.places S k w`: the surfaces of the maps in the list `w`.
* `FurtherProofs.PropertyP.insertionForm`: the numbers as a linear form on polynomials.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q}

/-- An increasing sequence of times. -/
def slotTime (j : ℕ) : ℝ := (j + 1) / (j + 2)

theorem slotTime_lt {i j : ℕ} (h : i < j) : slotTime i < slotTime j := by
  rw [slotTime, slotTime, div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (i : ℝ) < j := Nat.cast_lt.2 h
  nlinarith

theorem monotone_slotTime : Monotone slotTime :=
  StrictMono.monotone fun _ _ h => slotTime_lt h

theorem slotTime_mem (j : ℕ) : slotTime j ∈ Ioo (0 : ℝ) 1 :=
  ⟨by rw [slotTime]; positivity, by
    rw [slotTime, div_lt_one (by positivity)]
    linarith⟩

/-- Two of the times, as an interval. -/
theorem slot_mem {i j : ℕ} (h : i < j) :
    0 < slotTime i ∧ slotTime i < slotTime j ∧ slotTime j < 1 :=
  ⟨(slotTime_mem i).1, slotTime_lt h, (slotTime_mem j).2⟩

namespace Slab

/-- The maps of the slab to the circle. -/
def angles (S : Slab X) : Submonoid (X → ℂ) where
  carrier := {E | S.IsAngle E}
  mul_mem' hE hE' := hE.mul hE'
  one_mem' := ⟨contMDiffOn_const, fun _ _ => by simp, fun _ _ _ => rfl⟩

variable (S : Slab X)

/-- The surfaces of the maps in the list, in different slices from the time `4 k` of the sequence
on. -/
def places : ℕ → List S.angles → List (Place X)
  | _, [] => []
  | k, E :: w => S.place (a := slotTime (4 * k)) (b := slotTime (4 * k + 1)) E.2
      (slot_mem (Nat.lt_succ_self _)) :: places (k + 1) w

/-- Two maps to the circle are homotopic: their quotient has an angle. -/
def IsHomotopic (E E' : S.angles) : Prop :=
  ∃ φ : X → ℝ, ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ φ S.region ∧
    (∀ (g : G), ∀ x ∈ S.region, φ (g • x) = φ x) ∧
    ∀ x ∈ S.region, E'.1 x = E.1 x * Complex.exp (φ x * Complex.I)

variable {S} {k : ℕ} {w : List S.angles} {l : List (Place X)} {a b a' b' : ℝ}

theorem isFree_cons {p : Place X} : S.IsFree (p :: l) a b ↔
    (∀ x ∈ p.zeros, x ∈ S.region → S.time x ∉ Icc a b) ∧ S.IsFree l a b :=
  List.forall_mem_cons

theorem IsFree.cons_place {E : X → ℂ} {hE : S.IsAngle E} {h : 0 < a ∧ a < b ∧ b < 1}
    (hl : S.IsFree l a' b') (h' : b < a' ∨ b' < a) : S.IsFree (S.place hE h :: l) a' b' :=
  isFree_cons.2 ⟨fun _ hx _ ht => h'.elim
    (fun h' => ((time_mem_of_mem_zeros hE h hx).2.2.trans_lt h').not_ge ht.1)
    fun h' => (h'.trans_le (time_mem_of_mem_zeros hE h hx).2.1).not_ge ht.2, hl⟩

/-- The surfaces of a list are given in the whole slab. -/
theorem region_of_mem_places {p : Place X} (hp : p ∈ S.places k w) : p.region = S.region := by
  induction w generalizing k with
  | nil => simp [places] at hp
  | cons E w ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · exact ih hp

/-- The surfaces of a list lie in late slices. -/
theorem IsFree.places_append (hl : S.IsFree l a b) (h : b < slotTime (4 * k)) :
    S.IsFree (S.places k w ++ l) a b := by
  induction w generalizing k with
  | nil => exact hl
  | cons E w ih => exact (ih (h.trans (slotTime_lt (by lia)))).cons_place (.inr h)

/-- The surfaces of a list are disjoint. -/
theorem isSeparated_places (hl : IsSeparated l) (h : S.IsFree l (slotTime (4 * k)) 1) :
    IsSeparated (S.places k w ++ l) := by
  induction w generalizing k with
  | nil => exact hl
  | cons E w ih =>
    have h1 : slotTime (4 * k) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    exact List.pairwise_cons.2 ⟨((h.mono le_rfl (slotTime_mem _).2.le).places_append
      (slotTime_lt (by lia))).disjoint fun _ => time_mem_of_mem_zeros E.2 _,
        ih (h.mono h1.le le_rfl)⟩

end Slab

namespace IsInvariant

variable {n : Counting} (hn : IsInvariant n) {X : TwistedSpace} (hX : X.IsConnected)
  {S : Slab X.toPiece} {k : ℕ} {w w' : List S.angles} {l : List (Place X.toPiece)}

include hn hX

/-- A surface may be put into another slice. -/
theorem place_eq {E : X.toPiece → ℂ} (hE : S.IsAngle E) {a b a' b' : ℝ}
    (h : 0 < a ∧ a < b ∧ b < 1) (h' : 0 < a' ∧ a' < b' ∧ b' < 1) (hl : IsSeparated l)
    (h1 : S.IsFree l a b) (h2 : S.IsFree l a' b') :
    n X (S.place hE h :: l) = n X (S.place hE h' :: l) :=
  hn.place_congr hX hE hE (φ := fun _ => 0) contMDiffOn_const (fun _ _ _ => rfl)
    (fun _ _ => by simp) h h' hl h1 h2

/-- **The order of the maps does not matter.** -/
theorem places_perm (hw : w.Perm w') (hl : IsSeparated l) (h : S.IsFree l (slotTime (4 * k)) 1) :
    n X (S.places k w ++ l) = n X (S.places k w' ++ l) := by
  induction hw generalizing k l with
  | nil => rfl
  | cons E hw ih =>
    have h1 : slotTime (4 * k) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    have h2 : slotTime (4 * k + 1) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    let p := S.place E.2 (slot_mem (Nat.lt_succ_self (4 * k)))
    have hp : IsSeparated (p :: l) := List.pairwise_cons.2
      ⟨(h.mono le_rfl (slotTime_mem _).2.le).disjoint fun _ => Slab.time_mem_of_mem_zeros E.2 _, hl⟩
    have hp' : S.IsFree (p :: l) (slotTime (4 * (k + 1))) 1 :=
      (h.mono h1.le le_rfl).cons_place (.inl h2)
    have h3 : ∀ w : List S.angles, n X (S.places k (E :: w) ++ l) =
        n X (S.places (k + 1) w ++ p :: l) := fun w =>
      hn.perm hX (Slab.isSeparated_places hl h) List.perm_middle.symm
    rw [h3, h3, ih hp hp']
  | swap E E' w =>
    let R := S.places (k + 2) w ++ l
    let p : S.angles → ℕ → Place X.toPiece := fun E i =>
      S.place E.2 (slot_mem (Nat.lt_succ_self i))
    have hR : ∀ i, 4 * k ≤ i → i < 4 * k + 5 → S.IsFree R (slotTime i) (slotTime (i + 1)) :=
      fun i hi hi' => (h.mono (monotone_slotTime hi) (slotTime_mem _).2.le).places_append
        (slotTime_lt (by lia))
    have hR' : IsSeparated R :=
      Slab.isSeparated_places hl (h.mono (monotone_slotTime (by lia)) le_rfl)
    have h1 : ∀ E i, 4 * k ≤ i → i < 4 * k + 5 → IsSeparated (p E i :: R) := fun E i hi hi' =>
      List.pairwise_cons.2 ⟨(hR i hi hi').disjoint fun _ => Slab.time_mem_of_mem_zeros E.2 _, hR'⟩
    have h2 : ∀ E i j, 4 * k ≤ j → j < 4 * k + 5 → i + 1 < j ∨ j + 1 < i →
        S.IsFree (p E i :: R) (slotTime j) (slotTime (j + 1)) := fun E i j hj hj' hij =>
      (hR j hj hj').cons_place (hij.imp (fun h => slotTime_lt h) fun h => slotTime_lt h)
    have h3 : ∀ E E' i j, 4 * k ≤ i → i < 4 * k + 5 → 4 * k ≤ j → j < 4 * k + 5 →
        i + 1 < j ∨ j + 1 < i → n X (p E i :: p E' j :: R) = n X (p E' j :: p E i :: R) :=
      fun E E' i j hi hi' hj hj' hij => hn.perm hX (List.pairwise_cons.2
        ⟨(h2 E' j i hi hi' hij.symm).disjoint fun _ => Slab.time_mem_of_mem_zeros E.2 _,
          h1 E' j hj hj'⟩) (List.Perm.swap _ _ _)
    have h4 : ∀ E E' i i' j, 4 * k ≤ i → i < 4 * k + 5 → 4 * k ≤ i' → i' < 4 * k + 5 →
        4 * k ≤ j → j < 4 * k + 5 → i + 1 < j ∨ j + 1 < i → i' + 1 < j ∨ j + 1 < i' →
        n X (p E i :: p E' j :: R) = n X (p E i' :: p E' j :: R) :=
      fun E E' i i' j hi hi' hi1 hi1' hj hj' hij hij' => hn.place_eq hX E.2 _ _ (h1 E' j hj hj')
        (h2 E' j i hi hi' hij.symm) (h2 E' j i' hi1 hi1' hij'.symm)
    show n X (p E' (4 * k) :: p E (4 * k + 4) :: R) = n X (p E (4 * k) :: p E' (4 * k + 4) :: R)
    rw [h4 E' E (4 * k) (4 * k + 2) (4 * k + 4), h3 E' E, h4 E E' (4 * k + 4) (4 * k) (4 * k + 2),
      h3 E E', h4 E' E (4 * k + 2) (4 * k + 4) (4 * k), h3 E' E] <;> lia
  | trans _ _ ih ih' => exact (ih hl h).trans (ih' hl h)

/-- **The number is additive** in every map. -/
theorem places_mul (E E' : S.angles) (w : List S.angles) (hl : IsSeparated l)
    (h : S.IsFree l (slotTime (4 * k)) 1) : n X (S.places k ((E * E') :: w) ++ l) =
      n X (S.places k (E :: w) ++ l) + n X (S.places k (E' :: w) ++ l) := by
  let L := S.places (k + 1) w ++ l
  have h1 : slotTime (4 * k) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
  have hL : IsSeparated L := Slab.isSeparated_places hl (h.mono h1.le le_rfl)
  have hL' : S.IsFree L (slotTime (4 * k)) (slotTime (4 * k + 1)) :=
    (h.mono le_rfl (slotTime_mem _).2.le).places_append (slotTime_lt (by lia))
  have h2 := slot_mem (Nat.lt_succ_self (4 * k))
  obtain ⟨b, hb, hb'⟩ := exists_between h2.2.1
  obtain ⟨c, hc, hc'⟩ := exists_between hb'
  refine (hn.place_mul hX E.2 E'.2 h2.1 hb hc hc' h2.2.2 hL hL').trans ?_
  rw [hn.place_eq hX E.2 _ h2 hL (hL'.mono le_rfl (hc.trans hc').le) hL',
    hn.place_eq hX E'.2 _ h2 hL (hL'.mono (hb.trans hc).le le_rfl) hL']
  rfl

/-- **Homotopic maps** give the same number. -/
theorem places_congr (hw : List.Forall₂ S.IsHomotopic w w') (hl : IsSeparated l)
    (h : S.IsFree l (slotTime (4 * k)) 1) :
    n X (S.places k w ++ l) = n X (S.places k w' ++ l) := by
  induction hw generalizing k l with
  | nil => rfl
  | @cons E E' w w' hE hw ih =>
    obtain ⟨φ, hφ, hφg, hE⟩ := hE
    have h1 : slotTime (4 * k) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    have h2 : slotTime (4 * k + 1) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    have hL' : S.IsFree (S.places (k + 1) w ++ l) (slotTime (4 * k)) (slotTime (4 * k + 1)) :=
      (h.mono le_rfl (slotTime_mem _).2.le).places_append (slotTime_lt (by lia))
    let p := S.place E'.2 (slot_mem (Nat.lt_succ_self (4 * k)))
    have hp : IsSeparated (p :: l) := List.pairwise_cons.2 ⟨(h.mono le_rfl
      (slotTime_mem _).2.le).disjoint fun _ => Slab.time_mem_of_mem_zeros E'.2 _, hl⟩
    have hp' : S.IsFree (p :: l) (slotTime (4 * (k + 1))) 1 :=
      (h.mono h1.le le_rfl).cons_place (.inl h2)
    have h3 : ∀ w : List S.angles, n X (S.places k (E' :: w) ++ l) =
        n X (S.places (k + 1) w ++ p :: l) := fun w =>
      hn.perm hX (Slab.isSeparated_places hl h) List.perm_middle.symm
    refine (hn.place_congr hX E.2 E'.2 hφ hφg hE _ (slot_mem (Nat.lt_succ_self (4 * k)))
      (Slab.isSeparated_places hl (h.mono h1.le le_rfl)) hL' hL').trans ?_
    exact (h3 w).trans ((ih hp hp').trans (h3 w').symm)

/-- The number of a multiple of one map and another map. -/
theorem places_pow_mul (E E' : S.angles) (m : ℕ) (w : List S.angles) (hl : IsSeparated l)
    (h : S.IsFree l (slotTime (4 * k)) 1) : n X (S.places k ((E ^ m * E') :: w) ++ l) =
      m * n X (S.places k (E :: w) ++ l) + n X (S.places k (E' :: w) ++ l) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, hn.places_mul hX _ _ _ hl h, ih]
    push_cast
    ring

end IsInvariant

/-! ### The numbers as a linear form -/

variable {X : TwistedSpace} {κ : Type*}

/-- **The numbers of a space with insertions as a linear form** on polynomials: the variables are
maps `E i` of a slab to the circle, and a monomial gives the number with these surfaces in different
slices. -/
def insertionForm (n : Counting) (S : Slab X.toPiece) (l : List (Place X.toPiece))
    (E : κ → S.angles) : MvPolynomial κ ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials κ ℂ).constr ℂ fun m =>
    (n X (S.places 0 ((Finsupp.toMultiset m).toList.map E) ++ l) : ℂ)

variable {n : Counting} (hn : IsInvariant n) (hX : X.IsConnected) {S : Slab X.toPiece}
  {l : List (Place X.toPiece)} (hl : IsSeparated l) (h : S.IsFree l (slotTime 0) 1)

include hn hX hl h

theorem insertionForm_prod (E : κ → S.angles) (w : List κ) :
    insertionForm n S l E (w.map MvPolynomial.X).prod = n X (S.places 0 (w.map E) ++ l) := by
  classical
  have h1 : ((w.map MvPolynomial.X).prod : MvPolynomial κ ℂ) =
      MvPolynomial.basisMonomials κ ℂ (Multiset.toFinsupp (w : Multiset κ)) := by
    rw [MvPolynomial.coe_basisMonomials]
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        ← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
  rw [h1, insertionForm, Module.Basis.constr_basis]
  refine congrArg _ (hn.places_perm hX (List.Perm.map E ?_) hl h)
  rw [← Multiset.coe_eq_coe, Multiset.coe_toList, Multiset.toFinsupp_toMultiset]

/-- **Insertions of a sum**: several copies of a map which is homotopic to `E 0 ^ m * E 1`. -/
theorem insertionForm_pow {E : Fin 2 → S.angles} {F : S.angles} {m : ℕ}
    (hF : S.IsHomotopic F (E 0 ^ m * E 1)) (k : ℕ) :
    insertionForm n S l E (((m : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 +
      MvPolynomial.X 1) ^ k) = n X (S.places 0 (List.replicate k F) ++ l) := by
  let D := E 0 ^ m * E 1
  have h6 : ∀ p, (m : ℂ) * insertionForm n S l E p = insertionForm n S l E (m • p) := fun p => by
    rw [map_nsmul, nsmul_eq_mul]
  have h1 : ∀ w : List (Fin 2), insertionForm n S l E (((m : MvPolynomial (Fin 2) ℂ) *
      MvPolynomial.X 0 + MvPolynomial.X 1) ^ k * (w.map MvPolynomial.X).prod) =
        n X (S.places 0 (List.replicate k D ++ w.map E) ++ l) := by
    induction k with
    | zero =>
      intro w
      rw [pow_zero, one_mul, insertionForm_prod hn hX hl h]
      rfl
    | succ k ih =>
      intro w
      have h2 : ∀ i : Fin 2, n X (S.places 0 (E i :: (List.replicate k D ++ w.map E)) ++ l) =
          n X (S.places 0 (List.replicate k D ++ E i :: w.map E) ++ l) := fun i =>
        hn.places_perm hX (List.perm_middle (a := E i) (l₁ := List.replicate k D)
          (l₂ := w.map E)).symm hl h
      have h3 := hn.places_pow_mul hX (k := 0) (E 0) (E 1) m (List.replicate k D ++ w.map E) hl h
      have h4 := ih (0 :: w)
      have h5 := ih (1 :: w)
      rw [List.map_cons, List.map_cons, List.prod_cons] at h4 h5
      rw [List.replicate_succ, List.cons_append, h3, h2, h2, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, ← h4, ← h5, h6, ← map_add, nsmul_eq_mul]
      congr 1
      ring
  have h2 := h1 []
  rw [List.map_nil, List.prod_nil, mul_one, List.map_nil, List.append_nil] at h2
  rw [h2]
  refine congrArg _ (hn.places_congr hX (k := 0) (List.forall₂_iff_get.2 ?_) hl h).symm
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_replicate, List.getElem_replicate]
  exact hF

end FurtherProofs.PropertyP
