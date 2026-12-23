/-
Insertions in a slab which consists of necks around surfaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LastPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LiftedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Spectrum

/-!
# Slabs which consist of necks

The slices of a slab may have several components, each of which is a surface in a neck.  Then the
insertion of the whole slice is the sum of the insertions of the components.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.IsNeckAngle K S d E`: a neck in a slab and the map to the
  circle which belongs to it.

## Main results

* `FurtherProofs.PropertyP.insertionForm_sum_pow`: insertions of a product of maps to the circle.
* `FurtherProofs.PropertyP.IsInvariant.insertionForm_mul_eq_zero`: the law for one of the necks.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

namespace IsInvariant

variable {n : Counting} (hn : IsInvariant n) {X : TwistedSpace} (hX : X.IsConnected)
  {S : Slab X.toPiece} {k : ℕ} {w : List S.angles} {l : List (Place X.toPiece)}

include hn hX

/-- All surfaces may be put into later slices. -/
theorem places_succ (hl : IsSeparated l) (h : S.IsFree l (slotTime (4 * k)) 1) :
    n X (S.places k w ++ l) = n X (S.places (k + 1) w ++ l) := by
  induction w generalizing k l with
  | nil => rfl
  | cons E w ih =>
    have h1 : slotTime (4 * k) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    have h2 : slotTime (4 * k + 1) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    have h3 : slotTime (4 * (k + 1)) < slotTime (4 * (k + 1 + 1)) := slotTime_lt (by lia)
    let p := S.place E.2 (slot_mem (Nat.lt_succ_self (4 * k)))
    let p' := S.place E.2 (slot_mem (Nat.lt_succ_self (4 * (k + 1))))
    have hp : IsSeparated (p :: l) := List.pairwise_cons.2 ⟨(h.mono le_rfl
      (slotTime_mem _).2.le).disjoint fun _ => Slab.time_mem_of_mem_zeros E.2 _, hl⟩
    have hp' : S.IsFree (p :: l) (slotTime (4 * (k + 1))) 1 :=
      (h.mono h1.le le_rfl).cons_place (.inl h2)
    have h4 := ih hp hp'
    have h5 : S.IsFree (S.places (k + 2) w ++ l) (slotTime (4 * k)) (slotTime (4 * (k + 1) + 1)) :=
      (h.mono le_rfl (slotTime_mem _).2.le).places_append (slotTime_lt (by lia))
    calc n X (S.places k (E :: w) ++ l) = n X (S.places (k + 1) w ++ p :: l) :=
          (hn.perm hX (Slab.isSeparated_places hp hp') List.perm_middle).symm
      _ = n X (S.places (k + 2) w ++ p :: l) := h4
      _ = n X (p :: (S.places (k + 2) w ++ l)) :=
          hn.perm hX (Slab.isSeparated_places hp (hp'.mono h3.le le_rfl)) List.perm_middle
      _ = n X (p' :: (S.places (k + 2) w ++ l)) := hn.place_eq hX E.2 _ _
          (Slab.isSeparated_places hl (h.mono (monotone_slotTime (by lia)) le_rfl))
          (h5.mono le_rfl (monotone_slotTime (by lia)))
          (h5.mono (monotone_slotTime (by lia)) le_rfl)

/-- **The number is additive** in every map: the case of a finite product. -/
theorem places_prod {κ : Type*} (E : κ → S.angles) (s : Finset κ) (w : List S.angles)
    (hl : IsSeparated l) (h : S.IsFree l (slotTime (4 * k)) 1) :
    n X (S.places k ((∏ i ∈ s, E i) :: w) ++ l) = ∑ i ∈ s, n X (S.places k (E i :: w) ++ l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := hn.places_mul hX (k := k) 1 1 w hl h
    rw [mul_one, left_eq_add] at h1
    rw [Finset.prod_empty, Finset.sum_empty, h1]
  | insert i s hi ih => rw [Finset.prod_insert hi, hn.places_mul hX _ _ _ hl h, ih,
      Finset.sum_insert hi]

/-- A factor whose surface gives zero does not change the number. -/
theorem places_replicate_mul {E F : S.angles} (hF : ∀ {a b} (hab : 0 < a ∧ a < b ∧ b < 1)
    (l : List (Place X.toPiece)), IsSeparated l → S.IsFree l a b → n X (S.place F.2 hab :: l) = 0)
    (hl : IsSeparated l) (h : S.IsFree l (slotTime (4 * k)) 1) (m : ℕ) :
    n X (S.places k (List.replicate m (E * F)) ++ l) =
      n X (S.places k (List.replicate m E) ++ l) := by
  induction m generalizing k l with
  | zero => rfl
  | succ m ih =>
    have h1 : slotTime (4 * k) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    have h2 : slotTime (4 * k + 1) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    let p := S.place E.2 (slot_mem (Nat.lt_succ_self (4 * k)))
    have hp : IsSeparated (p :: l) := List.pairwise_cons.2 ⟨(h.mono le_rfl
      (slotTime_mem _).2.le).disjoint fun _ => Slab.time_mem_of_mem_zeros E.2 _, hl⟩
    have hp' : S.IsFree (p :: l) (slotTime (4 * (k + 1))) 1 :=
      (h.mono h1.le le_rfl).cons_place (.inl h2)
    have h3 : ∀ w : List S.angles, n X (S.places k (E :: w) ++ l) =
        n X (S.places (k + 1) w ++ p :: l) := fun w =>
      hn.perm hX (Slab.isSeparated_places hl h) List.perm_middle.symm
    rw [List.replicate_succ, List.replicate_succ, hn.places_mul hX _ _ _ hl h, h3, h3, ih hp hp',
      add_eq_left]
    exact hF _ _ (Slab.isSeparated_places hl (h.mono h1.le le_rfl))
      ((h.mono le_rfl (slotTime_mem _).2.le).places_append (slotTime_lt (by lia)))

end IsInvariant

section Form

variable {n : Counting} (hn : IsInvariant n) {X : TwistedSpace} (hX : X.IsConnected)
  {S : Slab X.toPiece} {l : List (Place X.toPiece)} (hl : IsSeparated l)
  (h : S.IsFree l (slotTime 0) 1) {κ : Type*} [Fintype κ]

include hn hX hl h

/-- **Insertions of a sum**: several copies of a map which is homotopic to a product. -/
theorem insertionForm_sum_pow {E : κ → S.angles} {F : S.angles} (hF : S.IsHomotopic F (∏ i, E i))
    (m : ℕ) : insertionForm n S l E ((∑ i, MvPolynomial.X i) ^ m) =
      n X (S.places 0 (List.replicate m F) ++ l) := by
  let D := ∏ i, E i
  have h1 : ∀ w : List κ, insertionForm n S l E ((∑ i, MvPolynomial.X i) ^ m *
      (w.map MvPolynomial.X).prod) = n X (S.places 0 (List.replicate m D ++ w.map E) ++ l) := by
    induction m with
    | zero =>
      intro w
      rw [pow_zero, one_mul, insertionForm_prod hn hX hl h]
      rfl
    | succ m ih =>
      intro w
      have h2 : ∀ i, (n X (S.places 0 (E i :: (List.replicate m D ++ w.map E)) ++ l) : ℂ) =
          insertionForm n S l E ((∑ i, MvPolynomial.X i) ^ m * (MvPolynomial.X i *
            (w.map MvPolynomial.X).prod)) := fun i => by
        rw [← List.prod_cons, ← List.map_cons, ih]
        exact congrArg _ (hn.places_perm hX (List.perm_middle (a := E i)
          (l₁ := List.replicate m D) (l₂ := w.map E)).symm hl h)
      have h3 : (∑ i, MvPolynomial.X i : MvPolynomial κ ℂ) ^ (m + 1) *
          (w.map MvPolynomial.X).prod = ∑ i, (∑ i, MvPolynomial.X i) ^ m * (MvPolynomial.X i *
            (w.map MvPolynomial.X).prod) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, pow_succ, mul_assoc]
      rw [h3, map_sum, List.replicate_succ, List.cons_append,
        hn.places_prod hX (k := 0) E Finset.univ _ hl h, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => (h2 i).symm
  have h2 := h1 []
  rw [List.map_nil, List.prod_nil, mul_one, List.map_nil, List.append_nil] at h2
  rw [h2]
  refine congrArg _ (hn.places_congr hX (k := 0) (List.forall₂_iff_get.2 ?_) hl h).symm
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_replicate, List.getElem_replicate]
  exact hF

end Form

/-! ### Necks in the slab -/

variable {n : Counting} (hn : IsInvariant n) {X : TwistedSpace} (hX : X.IsConnected)
  {S : Slab X.toPiece} {K : SurfaceNeck}

/-- The map `E` of the slab to the circle is the angle in the neck `d`, and `1` elsewhere. -/
structure SurfaceNeck.IsNeckAngle (K : SurfaceNeck) (S : Slab X.toPiece) (d : K.piece → X.toPiece)
    (E : X.toPiece → ℂ) : Prop where
  isPart : Piece.IsPart d
  mem_region (y : K.piece) : d y ∈ S.region
  time_eq (y : K.piece) : S.time (d y) = K.slab.time y
  apply_eq (y : K.piece) : E (d y) = K.plane y / ‖K.plane y‖
  eq_one {x : X.toPiece} : x ∈ S.region → x ∉ range d → E x = 1

theorem SurfaceNeck.IsNeckAngle.zeros_subset {d : K.piece → X.toPiece} {E : X.toPiece → ℂ}
    (h : K.IsNeckAngle S d E) {hE : S.IsAngle E} {a b : ℝ} (hab : 0 < a ∧ a < b ∧ b < 1) :
    (S.place hE hab).zeros ⊆ range d := fun x hx => by
  by_contra h1
  have h2 : S.placeFun E a b x = 0 := hx.2
  rw [Slab.placeFun, h.eq_one hx.1 h1] at h2
  simp at h2

include hn hX

/-- Copies of the surface in a neck, as surfaces in the slab. -/
theorem SurfaceNeck.IsNeckAngle.places_eq {d : K.piece → X.toPiece} {E : S.angles}
    (hE : K.IsNeckAngle S d E.1) (m k : ℕ) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hld : ∀ p ∈ l, Disjoint p.zeros (range d)) :
    n X (S.places k (List.replicate m E) ++ l) = n X (K.places hE.isPart m ++ l) := by
  let S' := K.slab.map hE.isPart
  let E' : S'.angles := ⟨_, K.isAngle_slab.map hE.isPart⟩
  have hS' : S'.region = range d := image_univ
  have hf : ∀ {a b}, S'.IsFree l a b := fun p hp x hx hxS => by
    rw [hS'] at hxS
    exact (disjoint_left.1 (hld p hp) hx hxS).elim
  have h1 : ∀ {a b : ℝ} (y), S.placeFun E.1 a b (d y) = S'.placeFun E'.1 a b (d y) :=
    fun {a b} y => by
      have h2 : S'.time (d y) = K.slab.time y := hE.isPart.injective.extend_apply _ _ y
      have h3 : E'.1 (d y) = K.plane y / ‖K.plane y‖ :=
        hE.isPart.injective.extend_apply (fun y => K.plane y / ‖K.plane y‖) _ y
      rw [Slab.placeFun, Slab.placeFun, hE.time_eq, h2, hE.apply_eq, h3]
  have h2 : ∀ {a b : ℝ} (h : 0 < a ∧ a < b ∧ b < 1),
      (S'.place E'.2 h).zeros = (S.place E.2 h).zeros ∧ (S'.place E'.2 h).IsMove (S.place E.2 h) :=
    fun {a b} h => by
      have h3 := hE.zeros_subset (hE := E.2) h
      refine ⟨?_, Place.isMove_of_eqOn (U := range d) hE.isPart.isOpenEmbedding.isOpen_range ?_
        (subset_inter hS'.ge ?_) (union_subset (fun x hx => hS'.le hx.1) h3) ?_⟩
      · ext x
        constructor
        · intro hx
          obtain ⟨y, rfl⟩ := hS'.le hx.1
          exact ⟨hE.mem_region y, (h1 y).trans hx.2⟩
        · intro hx
          obtain ⟨y, rfl⟩ := h3 hx
          exact ⟨hS'.ge ⟨y, rfl⟩, (h1 y).symm.trans hx.2⟩
      · rintro g _ ⟨y, rfl⟩
        exact ⟨g • y, hE.isPart.map_smul g y⟩
      · rintro _ ⟨y, rfl⟩
        exact hE.mem_region y
      · rintro _ ⟨y, rfl⟩
        exact (h1 y).symm
  have h3 : ∀ m k, List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p')
      (S'.places k (List.replicate m E')) (S.places k (List.replicate m E)) := fun m => by
    induction m with
    | zero => exact fun k => .nil
    | succ m ih => exact fun k => .cons (h2 _) (ih (k + 1))
  have h4 : n X (S.places k (List.replicate m E) ++ l) =
      n X (S'.places k (List.replicate m E') ++ l) := by
    have h5 := Slab.isSeparated_places (k := k) (w := List.replicate m E') hl hf
    have h6 := hn.append_congr hX (h3 m k)
      ((List.Perm.pairwise_iff (fun h => h.symm) List.perm_append_comm).1 h5)
    rw [hn.perm hX h5 List.perm_append_comm, h6.2]
    exact (hn.perm hX h6.1 List.perm_append_comm).symm
  rw [h4]
  clear h4
  induction k with
  | zero => rfl
  | succ k ih => rw [← hn.places_succ hX hl hf, ih]

/-- **The law for one of the necks** in a slab. -/
theorem IsInvariant.insertionForm_mul_eq_zero {κ : Type*} {d : κ → K.piece → X.toPiece}
    {E : κ → S.angles} (hE : ∀ i, K.IsNeckAngle S (d i) (E i).1)
    (hd : Pairwise (Disjoint on fun i => range (d i))) {l : List (Place X.toPiece)}
    (hl : IsSeparated l) (hlS : ∀ p ∈ l, Disjoint p.zeros S.region) {i : κ} {P : Polynomial ℂ}
    (h : ∀ l : List (Place X.toPiece), IsSeparated l → (∀ p ∈ l, Disjoint p.zeros (range (d i))) →
      ∀ q, sequenceForm (fun m => n X (K.places (hE i).isPart m ++ l)) (P * q) = 0)
    (p : MvPolynomial κ ℂ) :
    insertionForm n S l E (Polynomial.aeval (MvPolynomial.X i) P * p) = 0 := by
  have hf : ∀ {a b}, S.IsFree l a b := fun p hp x hx hxS =>
    (disjoint_left.1 (hlS p hp) hx hxS).elim
  have h0 : ∀ (w : List κ) k, ∀ p ∈ S.places k (w.map E), ∃ j ∈ w, ∃ a b,
      ∃ h : 0 < a ∧ a < b ∧ b < 1, p = S.place (E j).2 h := fun w => by
    induction w with
    | nil => exact fun k p hp => by simp [Slab.places] at hp
    | cons j w ih =>
      intro k p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨j, List.mem_cons_self, _, _, _, rfl⟩
      · obtain ⟨j, hj, h⟩ := ih (k + 1) p hp
        exact ⟨j, List.mem_cons_of_mem _ hj, h⟩
  -- words without the map `i`
  have h1 : ∀ (w : List κ), i ∉ w → ∀ q : Polynomial ℂ, insertionForm n S l E
      (Polynomial.aeval (MvPolynomial.X i) (P * q) * (w.map MvPolynomial.X).prod) = 0 := by
    intro w hw
    let L := S.places 0 (w.map E) ++ l
    have hL : IsSeparated L := Slab.isSeparated_places hl hf
    have hLd : ∀ p ∈ L, Disjoint p.zeros (range (d i)) := fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨j, hj, a, b, hab, rfl⟩ := h0 w 0 p hp
        have h1 : j ≠ i := by
          rintro rfl
          exact hw hj
        exact (hd h1).mono_left ((hE j).zeros_subset hab)
      · exact (hlS p hp).mono_right (range_subset_iff.2 (hE i).mem_region)
    have h2 : ∀ q : Polynomial ℂ, insertionForm n S l E
        (Polynomial.aeval (MvPolynomial.X i) q * (w.map MvPolynomial.X).prod) =
        sequenceForm (fun m => n X (K.places (hE i).isPart m ++ L)) q := fun q => by
      induction q using Polynomial.induction_on' with
      | add q q' h h' => rw [map_add, add_mul, map_add, map_add, h, h']
      | monomial m c =>
        have h3 : (MvPolynomial.X i : MvPolynomial κ ℂ) ^ m * (w.map MvPolynomial.X).prod =
            ((w ++ List.replicate m i).map MvPolynomial.X).prod := by
          rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, mul_comm]
        have h4 : (S.places 0 ((w ++ List.replicate m i).map E) ++ l).Perm
            (S.places w.length (List.replicate m (E i)) ++ L) := by
          rw [List.map_append, Slab.places_append, List.map_replicate, List.length_map, zero_add]
          exact (List.perm_append_comm.append_right l).trans (List.append_assoc _ _ _ ▸ .refl _)
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
          smul_mul_assoc, map_smul, map_pow, Polynomial.aeval_X, h3,
          insertionForm_prod hn hX hl hf, sequenceForm_X_pow,
          hn.perm hX (Slab.isSeparated_places hl hf) h4, (hE i).places_eq hn hX m _ hL hLd]
    exact fun q => (h2 _).trans (h L hL hLd q)
  have h2 : ∀ (w : List κ), i ∉ w → ∀ q : Polynomial ℂ, insertionForm n S l E
      (Polynomial.aeval (MvPolynomial.X i) (P * q) * (w.map MvPolynomial.X).prod * p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro w hw q
      rw [mul_comm _ (MvPolynomial.C c), ← MvPolynomial.smul_eq_C_mul, map_smul, h1 w hw, smul_zero]
    | add p p' h h' => exact fun w hw q => by rw [mul_add, map_add, h w hw, h' w hw, add_zero]
    | mul_X p j h =>
      intro w hw q
      by_cases hj : i = j
      · subst hj
        refine (congrArg _ ?_).trans (h w hw (q * Polynomial.X))
        simp only [map_mul, Polynomial.aeval_X]
        ring
      · refine (congrArg _ ?_).trans (h (j :: w) (by simp [hj, hw]) q)
        rw [List.map_cons, List.prod_cons]
        ring
  simpa using h2 [] (by simp) 1

end FurtherProofs.PropertyP
