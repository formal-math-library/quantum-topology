/-
The part of a vertex in the integral over the fixed maps with one graph.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.GraphIntegral
import Canon.Lemmas.GromovWitten.FixedMaps.SectionBundle
import Canon.Lemmas.FurtherNotions.FixedLocus.Cover
import Canon.Lemmas.FurtherNotions.FixedLocus.Point

/-!
# The vertices in the integral over a fixed locus

The fixed stable maps with one numbered graph are given by the curves at its vertices.  These run
through the moduli spaces of stable curves of genus `Γ.genus v` with `numPoints Γ m v` marked
points.  The integral over these maps in the virtual localisation formula is the integral of a
product of one class for every vertex, times a number for every cover.

## Main definitions

* `GromovWitten.FixedMaps.vertexTerm`: the class of a vertex.

## Main results

* `GromovWitten.FixedMaps.integral_eq_graphIntegral`: the integral over the fixed maps is one over
  the moduli of the curves at the vertices.
-/

open Finset FurtherTheory FurtherNotions GromovWitten.TorusKnotBrane StableNodalCurve
open StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.FixedMaps

/-! ### Products over lists -/

section Lists

variable {α β M : Type*} {L : List α}

/-- A product over the entries of a list with their places. -/
theorem prod_getElem_eq [CommMonoid M] (A : α → ℕ → M) :
    ∏ j : Fin L.length, A L[j] j = (L.mapIdx fun j y => A y j).prod := by
  rw [List.mapIdx_eq_ofFn, List.prod_ofFn]
  rfl

/-- The places of the entries of a list in a longer list. -/
theorem mapIdx_map_eq_map {k : ℕ} {pos : α → ℕ} (f : α → β)
    (h : ∀ j y, L[j]? = some y → pos y = k + j) (A : β → ℕ → M) :
    ((L.map f).mapIdx fun j y => A y (k + j)) = L.map fun y => A (f y) (pos y) := by
  refine List.mapIdx_eq_iff.2 fun j => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases hj : L[j]? with
  | none => rfl
  | some y => simp [h j y hj]

theorem prod_map_eq [CommMonoid M] (hL : L.Nodup) {S : Finset α} (h : ∀ y, y ∈ L ↔ y ∈ S)
    (G : α → M) : (L.map G).prod = ∏ y ∈ S, G y := by
  classical
  rw [← List.prod_toFinset G hL]
  exact prod_congr (by ext; simp [h]) fun _ _ => rfl

theorem length_eq_card (hL : L.Nodup) {S : Finset α} (h : ∀ y, y ∈ L ↔ y ∈ S) :
    L.length = S.card := by
  classical
  rw [← List.toFinset_card_of_nodup hL]
  exact congrArg card (by ext; simp [h])

end Lists

/-! ### Inverses -/

theorem map_ringInverse {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) {r : R} (hr : IsUnit r) :
    f (Ring.inverse r) = Ring.inverse (f r) := by
  obtain ⟨u, rfl⟩ := hr
  have h := Ring.inverse_unit (Units.map (f : R →* S) u)
  rw [Ring.inverse_unit]
  exact h.symm

theorem ringInverse_algebraMap {R : Type*} [CommRing R] [Algebra ℂ R] (z : ℂ) :
    Ring.inverse (algebraMap ℂ R z) = algebraMap ℂ R z⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [map_zero, Ring.inverse_zero, inv_zero, map_zero]
  · rw [← map_ringInverse _ (IsUnit.mk0 z hz), Ring.inverse_eq_inv']

/-! ### The class of a vertex -/

/-- The cotangent line class at the marked point with a given place. -/
def psiAt (g N j : ℕ) : evenRing (Moduli g N) :=
  if h : j < N then cotangentClass ⟨j, h⟩ else 0

/-- The part of a vertex in the integral over a fixed locus, over the space of the curves of genus
`g` with `N` marked points.  Here `w` are the torus weights at the image of the vertex and `z` those
of the discs and covers that end there, and the `a` are the powers of the cotangent line classes. -/
def vertexTerm (g N : ℕ) {r : ℕ} (w : Fin r → ℂ) (z : List ℂ) (a : List ℕ) :
    evenRing (Moduli g N) :=
  algebraMap ℂ _ ((∏ t, w t) ^ (z.length - 1 : ℤ)) * (∏ t, dualHodgeClass _ _ (w t)) *
    (if 2 < 2 * g + z.length + a.length then
      ∏ j : Fin z.length, Ring.inverse (algebraMap ℂ _ z[j] - psiAt g N j)
    else algebraMap ℂ _ <|
      if z.length + a.length = 1 then z.sum else if z.length = 1 then 1 else z.sum⁻¹) *
    ∏ j : Fin a.length, (if 2 < 2 * g + z.length + a.length then psiAt g N (z.length + j)
      else algebraMap ℂ _ (-z.sum)) ^ a[j]

theorem vertexClass_eq {g r : ℕ} (w : Fin r → ℂ) (z : List ℂ) (a : List ℕ) :
    FixedLocus.vertexClass g w z a =
      vertexTerm g (FixedLocus.numPoints g z.length a.length) w z a :=
  rfl

/-- The class of a vertex at which the curve is contracted to a point. -/
theorem vertexTerm_point {g N : ℕ} (hg : g = 0) (hN : 2 < N) {r : ℕ} (w : Fin r → ℂ) (z : List ℂ)
    (a : List ℕ) (h : ¬ 2 < 2 * g + z.length + a.length) : vertexTerm g N w z a =
      algebraMap ℂ _ ((∏ t, w t) ^ (z.length - 1 : ℤ) * (if z.length + a.length = 1 then z.sum else
        if z.length = 1 then 1 else z.sum⁻¹) * (a.map fun k => (-z.sum) ^ k).prod) := by
  subst hg
  have h1 : ∏ j : Fin a.length, (algebraMap ℂ (evenRing (Moduli 0 N)) (-z.sum)) ^ a[j] =
      algebraMap ℂ _ (a.map fun k => (-z.sum) ^ k).prod := by
    simp only [← map_pow]
    rw [← map_prod]
    refine congrArg _ ((prod_getElem_eq fun k _ => (-z.sum) ^ k).trans (congrArg List.prod ?_))
    exact List.mapIdx_eq_iff.2 fun j => List.getElem?_map
  simp only [vertexTerm, if_neg h, FixedLocus.dualHodgeClass_zero hN, prod_const_one, mul_one, h1,
    map_mul]

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)

/-- The places for discs at a vertex. -/
def discsAt (v : Fin a ⊕ Fin b) : List (Fin h) :=
  (List.finRange h).filter fun i => .inl (Γ.leg i) = v

/-- The ends of covers at a vertex. -/
def endsAt (v : Fin a ⊕ Fin b) : List (Fin e × Bool) :=
  ((List.finRange e).flatMap fun k => [(k, false), (k, true)]).filter fun s =>
    (if s.2 then .inr (Γ.ends s.1).2 else .inl (Γ.ends s.1).1) = v

/-- The marked points at a vertex, without the places for discs. -/
def marksAt (v : Fin a ⊕ Fin b) : List (Fin n) :=
  (List.finRange n).filter fun i => m i = v

theorem slots_eq (v : Fin a ⊕ Fin b) : slots Γ m v =
    ((discsAt Γ v).map fun i => Sum.inr (i.castAdd n)) ++ (endsAt Γ v).map Sum.inl ++
      (marksAt m v).map fun i => Sum.inr (i.natAdd h) := by
  simp only [slots, List.filter_append, List.filter_map, discsAt, endsAt, marksAt]
  congr 4 <;> funext i <;> simp [slotVertex]

theorem mem_endsAt {s : Fin e × Bool} {v : Fin a ⊕ Fin b} :
    s ∈ endsAt Γ v ↔ s ∈ coverEnds Γ m v := by
  rw [endsAt, List.mem_filter, decide_eq_true_iff, coverEnds, mem_filter, ← mem_coe, coe_univ]
  exact and_congr_left' (by rcases s with ⟨k, _ | _⟩ <;> simp)

theorem nodup_discsAt (v : Fin a ⊕ Fin b) : (discsAt Γ v).Nodup :=
  (List.nodup_finRange h).filter _

theorem nodup_marksAt (v : Fin a ⊕ Fin b) : (marksAt m v).Nodup :=
  (List.nodup_finRange n).filter _

theorem nodup_endsAt (v : Fin a ⊕ Fin b) : (endsAt Γ v).Nodup :=
  List.Nodup.filter _ (List.nodup_flatMap.2 ⟨fun k _ => by simp,
    (List.nodup_finRange e).imp fun {k l} hkl x hx hx' => hkl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> simpa using hx')⟩)

theorem getElem?_discsAt {v : Fin a ⊕ Fin b} {j : ℕ} {i : Fin h} (hj : (discsAt Γ v)[j]? = some i) :
    (slots Γ m v)[0 + j]? = some (.inr (i.castAdd n)) := by
  have := (List.getElem?_eq_some_iff.1 hj).1
  rw [slots_eq, zero_add, List.append_assoc, List.getElem?_append_left (by simpa),
    List.getElem?_map, hj, Option.map_some]

theorem getElem?_endsAt {v : Fin a ⊕ Fin b} {j : ℕ} {s : Fin e × Bool}
    (hj : (endsAt Γ v)[j]? = some s) :
    (slots Γ m v)[(discsAt Γ v).length + j]? = some (.inl s) := by
  have := (List.getElem?_eq_some_iff.1 hj).1
  rw [slots_eq, List.getElem?_append_left (by simpa), List.getElem?_append_right (by simp),
    List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, hj, Option.map_some]

variable {r : ℕ} [NeZero r] (W : Fin a ⊕ Fin b → Fin r → ℂ) (x : Fin h → ℂ)

/-- The torus weights at the discs and covers of a vertex, for the weights `x` of the discs and
`W v 0` of the tangent line of the sphere at the image. -/
def weightsAt (v : Fin a ⊕ Fin b) : List ℂ :=
  (discsAt Γ v).map x ++ (endsAt Γ v).map fun s => W v 0 / (Γ.degree s.1 : ℕ)

theorem getElem?_marksAt {v : Fin a ⊕ Fin b} {j : ℕ} {y : Fin n} (hj : (marksAt m v)[j]? = some y) :
    (slots Γ m v)[(weightsAt Γ W x v).length + j]? = some (.inr (y.natAdd h)) := by
  have := (List.getElem?_eq_some_iff.1 hj).1
  rw [slots_eq, List.getElem?_append_right (by simp [weightsAt])]
  simp [weightsAt, hj]

theorem length_weightsAt (v : Fin a ⊕ Fin b) :
    (weightsAt Γ W x v).length = #{i | .inl (Γ.leg i) = v} + (coverEnds Γ m v).card := by
  rw [weightsAt, List.length_append, List.length_map, List.length_map,
    length_eq_card (nodup_discsAt Γ v) (S := {i | .inl (Γ.leg i) = v}) (by simp [discsAt]),
    length_eq_card (nodup_endsAt Γ v) fun s => mem_endsAt Γ m]

theorem length_slots_eq (κ : Fin n → ℕ) (v : Fin a ⊕ Fin b) : (slots Γ m v).length =
    (weightsAt Γ W x v).length + ((marksAt m v).map κ).length := by
  simp [slots_eq, weightsAt, add_assoc]

variable {Γ m} in
theorem numPoints_weightsAt (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v)
    (κ : Fin n → ℕ) (v : Fin a ⊕ Fin b) :
    FixedLocus.numPoints (Γ.genus v) (weightsAt Γ W x v).length ((marksAt m v).map κ).length =
      numPoints Γ m v := by
  have h1 := length_slots_eq Γ m W x κ v
  have h2 := length_weightsAt Γ m W x v
  rw [FixedLocus.numPoints, numPoints, ← h1]
  by_cases hv : IsPoint Γ m v
  · have h3 : 0 < (coverEnds Γ m v).card :=
      card_pos.2 (filter_nonempty_iff.2 ((hpt v hv).imp fun s hs => ⟨mem_univ s, hs⟩))
    have h4 : 2 * (Γ.genus v : ℕ) + (slots Γ m v).length ≤ 2 := hv
    rw [if_pos hv, if_pos ⟨by omega, by omega⟩]
    omega
  · have h4 : 2 < 2 * (Γ.genus v : ℕ) + (slots Γ m v).length := not_le.1 hv
    rw [if_neg hv]
    split_ifs <;> omega

/-- The pull back of classes from the factor of a vertex. -/
abbrev atVertex (v : Fin a ⊕ Fin b) : evenRing (Moduli (Γ.genus v) (numPoints Γ m v)) →ₐ[ℂ]
    evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) :=
  evenPullback ⟨fun y => y v, continuous_apply v⟩

variable {Γ m} in
/-- The **integral over the fixed maps** with a numbered graph as an integral over the moduli of the
curves at its vertices, for a torus with the weights `W v` at the image of `v` and `x` on the discs.
-/
theorem integral_eq_graphIntegral (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v)
    (κ : Fin n → ℕ) {l : Fin r → ℤ} :
    let u := fun i => finSumFinEquiv.symm i
    FixedLocus.integral (fun i => Γ.genus (u i)) (fun i t => W (u i) t)
      (fun j s => (finSumFinEquiv (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), 0))
      (fun _ => l) (fun j => Γ.degree j) (fun i => (marksAt m (u i)).map κ)
      (fun i => (discsAt Γ (u i)).map x) =
    (∏ k, coverClass (W (.inl (Γ.ends k).1) 0) (W (.inl (Γ.ends k).1)) l (Γ.degree k)) *
      graphIntegral (fun v => Γ.genus v) (numPoints Γ m)
        (∏ v, atVertex Γ m v (vertexTerm (Γ.genus v) (numPoints Γ m v) (W v) (weightsAt Γ W x v)
          ((marksAt m v).map κ))).1 /
        ∏ k, ((Γ.degree k : ℕ) : ℂ) := by
  intro u
  have hz : FixedLocus.branches (fun i t => W (u i) t) (fun j s => (finSumFinEquiv
      (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), (0 : Fin r))) (fun j => Γ.degree j)
      (fun i => (discsAt Γ (u i)).map x) = fun i => weightsAt Γ W x (u i) := by
    funext i
    refine congrArg (_ ++ ·) ?_
    rw [endsAt]
    refine congrArg (List.map _) (List.filter_congr fun s _ => decide_eq_decide.2 ?_)
    rw [← Equiv.eq_symm_apply]
    cases s.2 <;> rfl
  have key (z : Fin (a + b) → List ℂ) (N : Fin (a + b) → ℕ) (hN : ∀ i, FixedLocus.numPoints
      (Γ.genus (u i)) (z i).length ((marksAt m (u i)).map κ).length = N i) :
      DeligneMumford.productIntegral (fun i => (Γ.genus (u i) : ℕ)) (fun i => FixedLocus.numPoints
          (Γ.genus (u i)) (z i).length ((marksAt m (u i)).map κ).length)
        (∏ i, evenPullback ⟨fun y => y i, continuous_apply i⟩ (FixedLocus.vertexClass
          (Γ.genus (u i)) (W (u i)) (z i) ((marksAt m (u i)).map κ)) :
            evenRing (∀ i, Moduli _ _)).1 =
      DeligneMumford.productIntegral (fun i => (Γ.genus (u i) : ℕ)) N
        (∏ i, evenPullback ⟨fun y => y i, continuous_apply i⟩ (vertexTerm (Γ.genus (u i)) (N i)
          (W (u i)) (z i) ((marksAt m (u i)).map κ)) : evenRing (∀ i, Moduli _ _)).1 := by
    obtain rfl := funext hN
    rfl
  rw [graphIntegral_prod, FixedLocus.integral]
  have h1 := key _ (fun i => numPoints Γ m (u i)) fun i => (congrArg (fun z : List ℂ =>
    FixedLocus.numPoints (Γ.genus (u i)) z.length _) (congrFun hz i)).trans
      (numPoints_weightsAt W x hpt κ (u i))
  refine congrArg (· / _) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_) (h1.trans ?_))
  · simp [u]
  · rw [hz]

/-- The cotangent line class of the curve of a vertex at an end of a cover or a marked point. -/
def slotClass (v : Fin a ⊕ Fin b) (y : Fin e × Bool ⊕ Fin (h + n)) :
    evenRing (Moduli (Γ.genus v) (numPoints Γ m v)) :=
  psiAt _ _ (place Γ m y)

theorem isUnit_sub_slotClass {z : ℂ} (hz : z ≠ 0) (v : Fin a ⊕ Fin b)
    (y : Fin e × Bool ⊕ Fin (h + n)) : IsUnit (algebraMap ℂ _ z - slotClass Γ m v y) := by
  rw [sub_eq_add_neg]
  refine IsNilpotent.isUnit_add_left_of_commute (IsNilpotent.neg ?_) ?_ (Commute.all _ _)
  · rw [slotClass, psiAt]
    split_ifs
    · exact ⟨_, Subtype.ext (DeligneMumford.psi_pow_eq_zero _ (Nat.lt_succ_self _))⟩
    · exact IsNilpotent.zero
  · exact (IsUnit.mk0 z hz).map _

/-- The class of a vertex at which the curve is not contracted to a point. -/
theorem vertexTerm_of_not_isPoint {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) (κ : Fin n → ℕ) :
    vertexTerm (Γ.genus v) (numPoints Γ m v) (W v) (weightsAt Γ W x v) ((marksAt m v).map κ) =
      algebraMap ℂ _ ((∏ t, W v t) ^ ((weightsAt Γ W x v).length - 1 : ℤ)) *
        (∏ t, dualHodgeClass _ _ (W v t)) *
        ((∏ i with .inl (Γ.leg i) = v, Ring.inverse (algebraMap ℂ _ (x i) -
            slotClass Γ m v (.inr (i.castAdd n)))) *
          ∏ s ∈ coverEnds Γ m v, Ring.inverse (algebraMap ℂ _ (W v 0 / (Γ.degree s.1 : ℕ)) -
            slotClass Γ m v (.inl s))) *
        ∏ y with m y = v, slotClass Γ m v (.inr (y.natAdd h)) ^ κ y := by
  have h1 := length_slots_eq Γ m W x κ v
  have h2 : 2 < 2 * (Γ.genus v : ℕ) + (slots Γ m v).length := not_le.1 hv
  have h3 : 2 < 2 * (Γ.genus v : ℕ) + (weightsAt Γ W x v).length +
    ((marksAt m v).map κ).length := by omega
  rw [← prod_map_eq (nodup_discsAt Γ v) (by simp [discsAt]),
    ← prod_map_eq (nodup_endsAt Γ v) fun s => mem_endsAt Γ m,
    ← prod_map_eq (nodup_marksAt m v) (by simp [marksAt])]
  simp only [vertexTerm, if_pos h3]
  congr 1
  · congr 1
    refine (prod_getElem_eq fun y j => Ring.inverse (algebraMap ℂ _ y - psiAt _ _ j)).trans ?_
    rw [weightsAt, List.mapIdx_append, List.prod_append, List.length_map]
    refine congrArg₂ (· * ·) (congrArg List.prod ?_) (congrArg List.prod ?_)
    · refine Eq.trans ?_ (mapIdx_map_eq_map x (fun j i hj => place_eq Γ m (getElem?_discsAt Γ m hj))
        fun y j => Ring.inverse (algebraMap ℂ _ y - psiAt _ _ j))
      simp only [zero_add]
    · refine Eq.trans ?_ (mapIdx_map_eq_map _ (fun j i hj => place_eq Γ m (getElem?_endsAt Γ m hj))
        fun y j => Ring.inverse (algebraMap ℂ _ y - psiAt _ _ j))
      simp only [add_comm]
  · refine (prod_getElem_eq fun y j => psiAt _ _ ((weightsAt Γ W x v).length + j) ^ y).trans ?_
    exact congrArg List.prod (mapIdx_map_eq_map κ (fun j i hj => place_eq Γ m
      (getElem?_marksAt Γ m W x hj)) fun y j => psiAt _ _ j ^ y)

end GromovWitten.FixedMaps
