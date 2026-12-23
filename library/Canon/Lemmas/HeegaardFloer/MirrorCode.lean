/-
The cell code of a pointed Heegaard diagram read from the other side of the surface.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.Homology.TransposeHomology
import Mathlib.Algebra.Field.ZMod
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The mirror of a cell code

A cell code lists the four ends at every crossing in their cyclic order around the crossing, for
one of the two orientations of the surface near the crossing.  Seen from the other side of the
surface the cyclic order is reversed: the end `(p, j)` becomes the end `(p, -j)` (the ends `0`
and `2` of the lower circle keep their names, the ends `1` and `3` of the upper circle are
exchanged), and the corner `(p, j)` between the ends `j` and `j + 1` becomes the corner
`(p, -j - 1)`.

## Main definitions

* `HeegaardFloer.mirrorEnd`, `HeegaardFloer.mirrorCorner`: the new names of an end and of a
  corner.
* `HeegaardFloer.mirrorEdge`, `HeegaardFloer.mirrorBase`: the mirror of a code.

## Main results

* `HeegaardFloer.polygonCount_mirror`: the empty polygons from `y` to `x` of the mirror are those
  from `x` to `y` of the code, so the differential of the mirror is the transpose.
* `HeegaardFloer.finrank_hatHomology_mirror`: the homology of the mirror has the same dimension.
-/

open Finset Function

namespace HeegaardFloer

variable {m g : ℕ}

/-- The end `(p, j)` of a code, seen from the other side of the surface: the end `(p, -j)`. -/
def mirrorEnd (d : Fin m × ZMod 4) : Fin m × ZMod 4 := (d.1, -d.2)

/-- The corner `(p, j)` of a code, between the ends `j` and `j + 1`, seen from the other side of
the surface: the corner `(p, -j - 1)`, between the ends `-j - 1` and `-j`. -/
def mirrorCorner (d : Fin m × ZMod 4) : Fin m × ZMod 4 := (d.1, -d.2 - 1)

/-- The mirror of a code: the arcs of the code between the ends with their new names. -/
def mirrorEdge (edge : Fin m × ZMod 4 → Fin m × ZMod 4) : Fin m × ZMod 4 → Fin m × ZMod 4 :=
  fun d => mirrorEnd (edge (mirrorEnd d))

/-- The corners of the region of the basepoint with their new names. -/
def mirrorBase (P : Finset (Fin m × ZMod 4)) : Finset (Fin m × ZMod 4) := P.image mirrorCorner

/-- The mirror of the mirror of an end is the end. -/
@[simp] theorem mirrorEnd_mirrorEnd (d : Fin m × ZMod 4) : mirrorEnd (mirrorEnd d) = d := by
  simp [mirrorEnd]

/-- The mirror of the mirror of a corner is the corner. -/
@[simp] theorem mirrorCorner_mirrorCorner (d : Fin m × ZMod 4) :
    mirrorCorner (mirrorCorner d) = d := by
  refine Prod.ext rfl ?_
  change -(-d.2 - 1) - 1 = d.2
  ring

/-- Different corners have different mirrors. -/
theorem mirrorCorner_injective : Injective (mirrorCorner : Fin m × ZMod 4 → Fin m × ZMod 4) :=
  LeftInverse.injective mirrorCorner_mirrorCorner

/-- The mirror of the mirror of a code is the code. -/
@[simp] theorem mirrorEdge_mirrorEdge (edge : Fin m × ZMod 4 → Fin m × ZMod 4) :
    mirrorEdge (mirrorEdge edge) = edge := by
  funext d
  simp [mirrorEdge]

/-- If following the arcs of a code twice leads back to the same end, the same holds for its mirror.
-/
theorem mirrorEdge_involutive {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) (d : Fin m × ZMod 4) :
    mirrorEdge edge (mirrorEdge edge d) = d := by
  simp [mirrorEdge, hedge]

/-- A corner is the mirror of a corner of `S` exactly when its own mirror lies in `S`. -/
theorem mem_image_mirrorCorner {S : Finset (Fin m × ZMod 4)} {d : Fin m × ZMod 4} :
    d ∈ S.image mirrorCorner ↔ mirrorCorner d ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rwa [mirrorCorner_mirrorCorner]
  · intro h
    exact ⟨_, h, mirrorCorner_mirrorCorner d⟩

/-- Taking the mirrors of the corners of a set twice gives the set back. -/
@[simp] theorem image_mirrorCorner_image (S : Finset (Fin m × ZMod 4)) :
    (S.image mirrorCorner).image mirrorCorner = S := by
  ext d
  rw [mem_image_mirrorCorner, mem_image_mirrorCorner, mirrorCorner_mirrorCorner]

/-- Renaming the corners of the region of the basepoint twice gives them back. -/
@[simp] theorem mirrorBase_mirrorBase (P : Finset (Fin m × ZMod 4)) :
    mirrorBase (mirrorBase P) = P :=
  image_mirrorCorner_image P

/-- A corner is one of the renamed corners of the region of the basepoint exactly when its mirror is
a corner of that region. -/
theorem mem_mirrorBase {P : Finset (Fin m × ZMod 4)} {d : Fin m × ZMod 4} :
    d ∈ mirrorBase P ↔ mirrorCorner d ∈ P :=
  mem_image_mirrorCorner

/-! ### Boundary circuits -/

/-- In a code whose arcs are exchanged by an involution, the passage to the next corner is
injective. -/
theorem faceNext_injective {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) : Injective (faceNext edge) := by
  intro a b hab
  have e1 : (faceNext edge a).1 = (faceNext edge b).1 := congrArg Prod.fst hab
  have e2 : (faceNext edge a).2 = (faceNext edge b).2 := congrArg Prod.snd hab
  have h1 : edge a = edge b := Prod.ext e1 (sub_left_injective e2)
  rw [← hedge a, h1, hedge b]

/-- In the mirror of a code the boundary circuits run backwards: the next corner of the mirror
of the next corner of `d` is the mirror of `d`. -/
theorem faceNext_mirrorEdge {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) (d : Fin m × ZMod 4) :
    faceNext (mirrorEdge edge) (mirrorCorner (faceNext edge d)) = mirrorCorner d := by
  have h1 : mirrorEnd (mirrorCorner (faceNext edge d)) = edge d := by
    refine Prod.ext rfl ?_
    change -(-((edge d).2 - 1) - 1) = (edge d).2
    ring
  have h2 : mirrorEdge edge (mirrorCorner (faceNext edge d)) = mirrorEnd d := by
    unfold mirrorEdge
    rw [h1, hedge]
  change ((mirrorEdge edge (mirrorCorner (faceNext edge d))).1,
    (mirrorEdge edge (mirrorCorner (faceNext edge d))).2 - 1) = mirrorCorner d
  rw [h2]
  rfl

/-- The same for several steps. -/
theorem iterate_faceNext_mirrorEdge {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) (n : ℕ) (d : Fin m × ZMod 4) :
    (faceNext (mirrorEdge edge))^[n] (mirrorCorner ((faceNext edge)^[n] d)) = mirrorCorner d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' (faceNext edge), iterate_succ_apply, faceNext_mirrorEdge hedge, ih]

/-- The corners of the boundary circuit through `d` are the corners reached from `d` in any
number of steps. -/
theorem mem_faceOf_iff {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {d x : Fin m × ZMod 4} :
    x ∈ faceOf edge d ↔ ∃ n, (faceNext edge)^[n] d = x := by
  have hper := (faceNext_injective hedge).mem_periodicPts d
  have hpos := minimalPeriod_pos_of_mem_periodicPts hper
  have hle : minimalPeriod (faceNext edge) d ≤ 4 * m := by
    have h := minimalPeriod_le_card (f := faceNext edge) (x := d)
    rwa [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm] at h
  simp only [faceOf, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨n, -, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n % minimalPeriod (faceNext edge) d, lt_of_lt_of_le (Nat.mod_lt _ hpos) hle,
      iterate_mod_minimalPeriod_eq⟩

/-- Lying on one boundary circuit is a symmetric relation. -/
theorem mem_faceOf_comm {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {d x : Fin m × ZMod 4} :
    x ∈ faceOf edge d ↔ d ∈ faceOf edge x := by
  have key : ∀ d x : Fin m × ZMod 4, x ∈ faceOf edge d → d ∈ faceOf edge x := by
    intro d x h
    obtain ⟨n, rfl⟩ := (mem_faceOf_iff hedge).1 h
    have hper := (faceNext_injective hedge).mem_periodicPts d
    have hpos := minimalPeriod_pos_of_mem_periodicPts hper
    refine (mem_faceOf_iff hedge).2 ⟨n * (minimalPeriod (faceNext edge) d - 1), ?_⟩
    rw [← iterate_add_apply]
    have h1 : n * (minimalPeriod (faceNext edge) d - 1) + n =
        n * minimalPeriod (faceNext edge) d := by
      obtain ⟨k, hk⟩ : ∃ k, minimalPeriod (faceNext edge) d = k + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hk]
      simp [Nat.mul_succ]
    rw [h1]
    exact ((isPeriodicPt_minimalPeriod (faceNext edge) d).const_mul n)
  exact ⟨key d x, key x d⟩

/-- The boundary circuits of the mirror are the mirrors of the boundary circuits. -/
theorem faceOf_mirrorEdge {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) (d : Fin m × ZMod 4) :
    faceOf (mirrorEdge edge) (mirrorCorner d) = (faceOf edge d).image mirrorCorner := by
  have hedge' := mirrorEdge_involutive hedge
  ext y
  rw [mem_image_mirrorCorner, mem_faceOf_iff hedge', mem_faceOf_comm hedge,
    mem_faceOf_iff hedge]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := iterate_faceNext_mirrorEdge hedge' n (mirrorCorner d)
    rw [mirrorEdge_mirrorEdge, hn, mirrorCorner_mirrorCorner] at h
    exact h
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := iterate_faceNext_mirrorEdge hedge n (mirrorCorner y)
    rw [hn, mirrorCorner_mirrorCorner] at h
    exact h

/-- In a code whose arcs are exchanged by an involution, every corner is a next corner. -/
theorem faceNext_surjective {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) : Surjective (faceNext edge) :=
  Finite.injective_iff_surjective.1 (faceNext_injective hedge)

/-- Every corner is the mirror of the next corner of some corner. -/
theorem exists_mirrorCorner_faceNext {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) (d' : Fin m × ZMod 4) :
    ∃ d, mirrorCorner (faceNext edge d) = d' := by
  obtain ⟨d, hd⟩ := faceNext_surjective hedge (mirrorCorner d')
  exact ⟨d, by rw [hd, mirrorCorner_mirrorCorner]⟩

/-! ### Domains -/

/-- A domain from `x` to `y` of a code is, with the new names of the corners, a domain from `y`
to `x` of the mirror: the multiplicities of the regions are the same, and the boundary along the
lower circles is run in the other direction. -/
theorem IsDomain.mirror {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {P : Finset (Fin m × ZMod 4)} {φ : Fin m × ZMod 4 → ℤ}
    {x y : Finset (Fin m)} (h : IsDomain edge P φ x y) :
    IsDomain (mirrorEdge edge) (mirrorBase P) (φ ∘ mirrorCorner) y x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun d' => ?_, fun d' hd' => h2 _ (mem_mirrorBase.1 hd'), fun p => ?_⟩
  · obtain ⟨d, rfl⟩ := exists_mirrorCorner_faceNext hedge d'
    rw [faceNext_mirrorEdge hedge]
    simp only [comp_apply, mirrorCorner_mirrorCorner]
    exact (h1 d).symm
  · have e0 : mirrorCorner (p, (0 : ZMod 4)) = (p, 3) :=
      Prod.ext rfl (show -(0 : ZMod 4) - 1 = 3 by decide)
    have e1 : mirrorCorner (p, (1 : ZMod 4)) = (p, 2) :=
      Prod.ext rfl (show -(1 : ZMod 4) - 1 = 2 by decide)
    have e2 : mirrorCorner (p, (2 : ZMod 4)) = (p, 1) :=
      Prod.ext rfl (show -(2 : ZMod 4) - 1 = 1 by decide)
    have e3 : mirrorCorner (p, (3 : ZMod 4)) = (p, 0) :=
      Prod.ext rfl (show -(3 : ZMod 4) - 1 = 0 by decide)
    have h4 := h3 p
    simp only [comp_apply, e0, e1, e2, e3]
    linarith

/-- The domains of the mirror of a code are the domains of the code, run backwards. -/
theorem isDomain_mirror {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {P : Finset (Fin m × ZMod 4)} {φ : Fin m × ZMod 4 → ℤ}
    {x y : Finset (Fin m)} :
    IsDomain (mirrorEdge edge) (mirrorBase P) (φ ∘ mirrorCorner) y x ↔ IsDomain edge P φ x y := by
  refine ⟨fun h => ?_, IsDomain.mirror hedge⟩
  have h' := h.mirror (mirrorEdge_involutive hedge)
  rw [mirrorEdge_mirrorEdge, mirrorBase_mirrorBase] at h'
  have e : (φ ∘ mirrorCorner) ∘ mirrorCorner = φ := by
    funext d
    simp
  rwa [e] at h'

/-- The mirror of a code is admissible exactly when the code is. -/
theorem isAdmissibleCode_mirror {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {P : Finset (Fin m × ZMod 4)} :
    IsAdmissibleCode (mirrorEdge edge) (mirrorBase P) ↔ IsAdmissibleCode edge P := by
  have key : ∀ (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4)),
      (∀ d, edge (edge d) = d) → IsAdmissibleCode edge P →
        IsAdmissibleCode (mirrorEdge edge) (mirrorBase P) := by
    intro edge P hedge h φ hφ hpos d
    have e : (φ ∘ mirrorCorner) ∘ mirrorCorner = φ := by
      funext d
      simp
    have h1 : IsDomain edge P (φ ∘ mirrorCorner) ∅ ∅ := by
      rw [← isDomain_mirror hedge, e]
      exact hφ
    have h2 := h _ h1 (fun d => hpos _) (mirrorCorner d)
    simpa using h2
  refine ⟨fun h => ?_, key edge P hedge⟩
  have h' := key _ _ (mirrorEdge_involutive hedge) h
  rwa [mirrorEdge_mirrorEdge, mirrorBase_mirrorBase] at h'

/-- The mirror of a code has bigons and squares for faces away from the basepoint exactly when
the code has. -/
theorem hasBigonSquareFaces_mirror {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {P : Finset (Fin m × ZMod 4)} :
    HasBigonSquareFaces (mirrorEdge edge) (mirrorBase P) ↔ HasBigonSquareFaces edge P := by
  have key : ∀ (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4)),
      (∀ d, edge (edge d) = d) → HasBigonSquareFaces edge P →
        HasBigonSquareFaces (mirrorEdge edge) (mirrorBase P) := by
    intro edge P hedge h d hd
    have h1 := h (mirrorCorner d) (fun h' => hd (mem_mirrorBase.2 h'))
    have h2 := faceOf_mirrorEdge hedge (mirrorCorner d)
    rw [mirrorCorner_mirrorCorner] at h2
    rwa [h2, Finset.card_image_of_injective _ mirrorCorner_injective]
  refine ⟨fun h => ?_, key edge P hedge⟩
  have h' := key _ _ (mirrorEdge_involutive hedge) h
  rwa [mirrorEdge_mirrorEdge, mirrorBase_mirrorBase] at h'

/-! ### The search for the corners of a disc -/

/-- One step of the search among the corners of `S` gives a subset of `S`. -/
theorem grow_subset (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (S T : Finset (Fin m × ZMod 4)) :
    grow edge S T ⊆ S :=
  Finset.filter_subset _ _

/-- One step of the search from a subset `T` of `S` keeps every corner of `T`. -/
theorem subset_grow {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {S T : Finset (Fin m × ZMod 4)}
    (h : T ⊆ S) : T ⊆ grow edge S T := fun _ hd =>
  Finset.mem_filter.2 ⟨h hd, Or.inl hd⟩

/-- One step of the search is monotone in the set of corners that it starts from. -/
theorem grow_mono (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (S : Finset (Fin m × ZMod 4))
    {T T' : Finset (Fin m × ZMod 4)} (h : T ⊆ T') : grow edge S T ⊆ grow edge S T' := by
  intro d hd
  rw [grow, Finset.mem_filter] at hd ⊢
  refine ⟨hd.1, ?_⟩
  rcases hd.2 with h1 | h1 | h1 | ⟨e, he, h1⟩
  · exact Or.inl (h h1)
  · exact Or.inr (Or.inl (h h1))
  · exact Or.inr (Or.inr (Or.inl (h h1)))
  · exact Or.inr (Or.inr (Or.inr ⟨e, h he, h1⟩))

/-- The search from a corner `d` of `S` reaches all of `S` in as many steps as `S` has corners
exactly when `S` is the only subset of `S` that contains `d` and is closed under the steps of
the search. -/
theorem iterate_grow_eq_iff {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {S : Finset (Fin m × ZMod 4)} {d : Fin m × ZMod 4} (hd : d ∈ S) :
    (grow edge S)^[S.card] {d} = S ↔ ∀ T ⊆ S, d ∈ T → grow edge S T ⊆ T → T = S := by
  have hsub : ∀ k, (grow edge S)^[k] {d} ⊆ S := by
    intro k
    cases k with
    | zero => simpa using hd
    | succ k =>
      rw [iterate_succ_apply']
      exact grow_subset _ _ _
  have hmono : ∀ k, (grow edge S)^[k] {d} ⊆ (grow edge S)^[k + 1] {d} := by
    intro k
    rw [iterate_succ_apply']
    exact subset_grow (hsub k)
  constructor
  · intro h T hT hdT hclosed
    have hk : ∀ k, (grow edge S)^[k] {d} ⊆ T := by
      intro k
      induction k with
      | zero => simpa using hdT
      | succ k ih =>
        rw [iterate_succ_apply']
        exact (grow_mono edge S ih).trans hclosed
    exact Finset.Subset.antisymm hT (h ▸ hk S.card)
  · intro h
    -- the search stops growing before it has made as many steps as `S` has corners
    have hstop : ∀ k, (∃ j < k, (grow edge S)^[j + 1] {d} = (grow edge S)^[j] {d}) ∨
        k + 1 ≤ ((grow edge S)^[k] {d}).card := by
      intro k
      induction k with
      | zero =>
        right
        simp
      | succ k ih =>
        rcases ih with ⟨j, hj, hjj⟩ | hcard
        · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hjj⟩
        · by_cases heq : (grow edge S)^[k + 1] {d} = (grow edge S)^[k] {d}
          · exact Or.inl ⟨k, Nat.lt_succ_self k, heq⟩
          · right
            have hlt : ((grow edge S)^[k] {d}).card < ((grow edge S)^[k + 1] {d}).card :=
              Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.2 ⟨hmono k, fun h' => heq h'.symm⟩)
            omega
    obtain ⟨j, hj, hjj⟩ : ∃ j < S.card,
        (grow edge S)^[j + 1] {d} = (grow edge S)^[j] {d} := by
      rcases hstop S.card with h1 | h1
      · exact h1
      · have h2 := Finset.card_le_card (hsub S.card)
        omega
    have hconst : ∀ i, (grow edge S)^[j + i] {d} = (grow edge S)^[j] {d} := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← add_assoc, iterate_succ_apply', ih, ← iterate_succ_apply' (grow edge S), hjj]
    have hn : (grow edge S)^[S.card] {d} = (grow edge S)^[j] {d} := by
      have h1 := hconst (S.card - j)
      rwa [Nat.add_sub_cancel' hj.le] at h1
    have hn1 : (grow edge S)^[S.card + 1] {d} = (grow edge S)^[j] {d} := by
      have h1 := hconst (S.card + 1 - j)
      rwa [Nat.add_sub_cancel' (by omega)] at h1
    have hmem : ∀ k, d ∈ (grow edge S)^[k] {d} := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => exact hmono k ih
    refine h _ (hsub _) (hmem _) ?_
    rw [← iterate_succ_apply' (grow edge S), hn1, hn]

/-- A subset `T` of a union `S` of whole boundary circuits is closed under the steps of the
search in `S` exactly when it holds every corner of `S` with a neighbour in `T` and is a union
of whole boundary circuits. -/
theorem grow_subset_iff {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {S T : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) (hT : T ⊆ S) :
    grow edge S T ⊆ T ↔
      (∀ x ∈ S, (x.1, x.2 + 1) ∈ T ∨ (x.1, x.2 - 1) ∈ T → x ∈ T) ∧
        ∀ x, faceNext edge x ∈ T ↔ x ∈ T := by
  constructor
  · intro h
    have hF : ∀ e ∈ T, faceNext edge e ∈ T := fun e he =>
      h (Finset.mem_filter.2 ⟨(hS e).2 (hT he), Or.inr (Or.inr (Or.inr ⟨e, he, rfl⟩))⟩)
    have himage : T.image (faceNext edge) = T := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
        exact hF e he
      · rw [Finset.card_image_of_injective _ (faceNext_injective hedge)]
    refine ⟨fun x hx hn => h (Finset.mem_filter.2 ⟨hx, ?_⟩), fun x => ⟨fun hx => ?_, hF x⟩⟩
    · rcases hn with hn | hn
      · exact Or.inr (Or.inl hn)
      · exact Or.inr (Or.inr (Or.inl hn))
    · rw [← himage] at hx
      obtain ⟨e, he, hex⟩ := Finset.mem_image.1 hx
      rwa [← faceNext_injective hedge hex]
  · rintro ⟨hN, hF⟩ x hx
    rw [grow, Finset.mem_filter] at hx
    rcases hx.2 with h1 | h1 | h1 | ⟨e, he, rfl⟩
    · exact h1
    · exact hN x hx.1 (Or.inl h1)
    · exact hN x hx.1 (Or.inr h1)
    · exact (hF e).2 he

/-- The mirror of a union of whole boundary circuits is a union of whole boundary circuits of
the mirror. -/
theorem faceNext_mirrorEdge_mem_iff {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {S : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) (d' : Fin m × ZMod 4) :
    faceNext (mirrorEdge edge) d' ∈ S.image mirrorCorner ↔ d' ∈ S.image mirrorCorner := by
  obtain ⟨d, rfl⟩ := exists_mirrorCorner_faceNext hedge d'
  rw [faceNext_mirrorEdge hedge, mem_image_mirrorCorner, mem_image_mirrorCorner,
    mirrorCorner_mirrorCorner, mirrorCorner_mirrorCorner]
  exact (hS d).symm

/-- Closed sets of the search in a union `S` of whole boundary circuits and closed sets of the
search in its mirror correspond. -/
theorem grow_mirrorEdge_subset_iff {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {S T : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) (hT : T ⊆ S) :
    grow (mirrorEdge edge) (S.image mirrorCorner) (T.image mirrorCorner) ⊆
        T.image mirrorCorner ↔ grow edge S T ⊆ T := by
  rw [grow_subset_iff (mirrorEdge_involutive hedge) (faceNext_mirrorEdge_mem_iff hedge hS)
    (Finset.image_subset_image hT), grow_subset_iff hedge hS hT]
  have hplus : ∀ x : Fin m × ZMod 4, mirrorCorner ((mirrorCorner x).1, (mirrorCorner x).2 + 1) =
      (x.1, x.2 - 1) := fun x => Prod.ext rfl (by
    change -(-x.2 - 1 + 1) - 1 = x.2 - 1
    ring)
  have hminus : ∀ x : Fin m × ZMod 4,
      mirrorCorner ((mirrorCorner x).1, (mirrorCorner x).2 - 1) = (x.1, x.2 + 1) := fun x =>
    Prod.ext rfl (by
      change -(-x.2 - 1 - 1) - 1 = x.2 + 1
      ring)
  refine and_congr ⟨fun h x hx hn => ?_, fun h x' hx' hn => ?_⟩ ⟨fun h x => ?_, fun h x' => ?_⟩
  · have h1 := h (mirrorCorner x) (Finset.mem_image_of_mem _ hx) (by
      rw [mem_image_mirrorCorner, mem_image_mirrorCorner, hplus, hminus]
      exact hn.symm)
    rwa [mem_image_mirrorCorner, mirrorCorner_mirrorCorner] at h1
  · rw [mem_image_mirrorCorner] at hx' ⊢
    refine h _ hx' ?_
    rw [mem_image_mirrorCorner, mem_image_mirrorCorner] at hn
    have h1 := hplus (mirrorCorner x')
    have h2 := hminus (mirrorCorner x')
    rw [mirrorCorner_mirrorCorner] at h1 h2
    rw [h1, h2] at hn
    exact hn.symm
  · have h1 := h (mirrorCorner (faceNext edge x))
    rw [faceNext_mirrorEdge hedge, mem_image_mirrorCorner, mem_image_mirrorCorner,
      mirrorCorner_mirrorCorner, mirrorCorner_mirrorCorner] at h1
    exact h1.symm
  · obtain ⟨x, rfl⟩ := exists_mirrorCorner_faceNext hedge x'
    rw [faceNext_mirrorEdge hedge, mem_image_mirrorCorner, mem_image_mirrorCorner,
      mirrorCorner_mirrorCorner, mirrorCorner_mirrorCorner]
    exact (h x).symm

/-- If the search in a union `S` of whole boundary circuits reaches all of `S` from one of its
corners, so does the search in the mirror. -/
theorem exists_iterate_grow_mirrorEdge {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {S : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S)
    (h : ∃ d ∈ S, (grow edge S)^[S.card] {d} = S) :
    ∃ d ∈ S.image mirrorCorner, (grow (mirrorEdge edge) (S.image mirrorCorner))^[
      (S.image mirrorCorner).card] {d} = S.image mirrorCorner := by
  obtain ⟨d, hd, h⟩ := h
  have hd' : mirrorCorner d ∈ S.image mirrorCorner := Finset.mem_image_of_mem _ hd
  refine ⟨mirrorCorner d, hd', (iterate_grow_eq_iff hd').2 fun T' hT' hdT' hcl => ?_⟩
  have hT : T'.image mirrorCorner ⊆ S := by
    intro x hx
    have h1 := hT' (mem_image_mirrorCorner.1 hx)
    rwa [mem_image_mirrorCorner, mirrorCorner_mirrorCorner] at h1
  have hTT : (T'.image mirrorCorner).image mirrorCorner = T' := image_mirrorCorner_image T'
  have h1 : grow edge S (T'.image mirrorCorner) ⊆ T'.image mirrorCorner :=
    (grow_mirrorEdge_subset_iff hedge hS hT).1 (by rwa [hTT])
  have h2 := (iterate_grow_eq_iff hd).1 h _ hT (mem_image_mirrorCorner.2 hdT') h1
  rw [← hTT, h2]

/-! ### Polygons -/

/-- The mirror of a set of corners has as many corners at every crossing. -/
theorem cornerCount_image_mirrorCorner (S : Finset (Fin m × ZMod 4)) (p : Fin m) :
    cornerCount (S.image mirrorCorner) p = cornerCount S p := by
  unfold cornerCount
  refine Finset.card_bij (fun j _ => -j - 1) (fun j hj => ?_) (fun j _ k _ h => ?_)
    (fun k hk => ⟨-k - 1, ?_, by ring⟩)
  · rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, mem_image_mirrorCorner.1 hj.2⟩
  · exact neg_injective (sub_left_injective h)
  · rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, mem_image_mirrorCorner.2 ?_⟩
    have e : mirrorCorner (p, -k - 1) = (p, k) := Prod.ext rfl (by
      change -(-k - 1) - 1 = k
      ring)
    rw [e]
    exact hk.2

/-- The mirror of a union of whole boundary circuits that is an embedded disc is an embedded
disc of the mirror. -/
theorem IsEmbeddedDisc.mirror {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {S : Finset (Fin m × ZMod 4)}
    (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) (h : IsEmbeddedDisc edge S) :
    IsEmbeddedDisc (mirrorEdge edge) (S.image mirrorCorner) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun p j hj hj2 => ?_, exists_iterate_grow_mirrorEdge hedge hS h3⟩
  · have e1 : (S.image mirrorCorner).image Prod.fst = S.image Prod.fst := by
      rw [Finset.image_image]
      rfl
    have e2 : (S.image mirrorCorner).image (faceOf (mirrorEdge edge)) =
        (S.image (faceOf edge)).image (Finset.image mirrorCorner) := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun d _ => faceOf_mirrorEdge hedge d
    have e3 : (Finset.univ.filter fun d : Fin m × ZMod 4 =>
        d ∈ S.image mirrorCorner ∨ (d.1, d.2 - 1) ∈ S.image mirrorCorner).card =
        (Finset.univ.filter fun d : Fin m × ZMod 4 => d ∈ S ∨ (d.1, d.2 - 1) ∈ S).card := by
      refine Finset.card_bij (fun d _ => mirrorEnd d) (fun d hd => ?_) (fun d _ e _ h => ?_)
        (fun e he => ⟨mirrorEnd e, ?_, mirrorEnd_mirrorEnd e⟩)
      · rw [Finset.mem_filter] at hd ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hd.2 with h | h
        · exact Or.inr (mem_image_mirrorCorner.1 h)
        · have h' := mem_image_mirrorCorner.1 h
          have e : mirrorCorner (d.1, d.2 - 1) = mirrorEnd d := Prod.ext rfl (by
            change -(d.2 - 1) - 1 = -d.2
            ring)
          rw [e] at h'
          exact Or.inl h'
      · have h' := congrArg mirrorEnd h
        rwa [mirrorEnd_mirrorEnd, mirrorEnd_mirrorEnd] at h'
      · rw [Finset.mem_filter] at he ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases he.2 with h | h
        · refine Or.inr (mem_image_mirrorCorner.2 ?_)
          have e' : mirrorCorner ((mirrorEnd e).1, (mirrorEnd e).2 - 1) = e := Prod.ext rfl (by
            change -(-e.2 - 1) - 1 = e.2
            ring)
          rwa [e']
        · refine Or.inl (mem_image_mirrorCorner.2 ?_)
          have e' : mirrorCorner (mirrorEnd e) = (e.1, e.2 - 1) := Prod.ext rfl (by
            change -(-e.2) - 1 = e.2 - 1
            ring)
          rwa [e']
    rw [e1, e2, Finset.card_image_of_injective _ (Finset.image_injective mirrorCorner_injective),
      e3]
    exact h1
  · rw [mem_image_mirrorCorner] at hj hj2 ⊢
    rw [mem_image_mirrorCorner]
    have key : ∀ k : ZMod 4, -(k + 2) - 1 + 2 = -k - 1 ∧ -(k + 2) - 1 + 1 = -(k + 1) - 1 ∧
        -(k + 2) - 1 + 3 = -(k + 3) - 1 := by decide
    have hj' : (p, -(j + 2) - 1 + 2) ∈ S := by
      rw [(key j).1]
      exact hj
    rcases h2 p (-(j + 2) - 1) hj2 hj' with h | h
    · left
      rw [(key j).2.1] at h
      exact h
    · right
      rw [(key j).2.2] at h
      exact h

/-- An empty embedded polygon from `x` to `y` of a code is, with the new names of the corners,
an empty embedded polygon from `y` to `x` of the mirror. -/
theorem IsEmptyPolygon.mirror {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) {P : Finset (Fin m × ZMod 4)} {n : ℕ}
    {S : Finset (Fin m × ZMod 4)} {x y : Finset (Fin m)} (h : IsEmptyPolygon edge P n S x y) :
    IsEmptyPolygon (mirrorEdge edge) (mirrorBase P) n (S.image mirrorCorner) y x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S := by
    intro d
    have h6 := h1.1 d
    by_cases hd : d ∈ S <;> by_cases hd' : faceNext edge d ∈ S <;> simp_all
  have e : (fun d => if d ∈ S.image mirrorCorner then (1 : ℤ) else 0) =
      (fun d => if d ∈ S then (1 : ℤ) else 0) ∘ mirrorCorner := by
    funext d
    simp only [comp_apply, mem_image_mirrorCorner]
  refine ⟨?_, ?_, fun p => ?_, fun p hp => ?_, h5.mirror hedge hS⟩
  · rw [e]
    exact h1.mirror hedge
  · simp only [cornerCount_image_mirrorCorner]
    exact h2
  · rw [cornerCount_image_mirrorCorner]
    exact h3 p
  · rw [cornerCount_image_mirrorCorner]
    exact h4 p (by rwa [Finset.union_comm])

/-- The faces of the mirror away from the basepoint are the mirrors of the faces away from the
basepoint. -/
theorem faces_mirror {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) (P : Finset (Fin m × ZMod 4)) :
    faces (mirrorEdge edge) (mirrorBase P) = (faces edge P).image (Finset.image mirrorCorner) := by
  ext F
  simp only [faces, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d', hd', rfl⟩
    refine ⟨_, ⟨mirrorCorner d', fun h => hd' (mem_mirrorBase.2 h), rfl⟩, ?_⟩
    rw [← faceOf_mirrorEdge hedge, mirrorCorner_mirrorCorner]
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨mirrorCorner d, fun h => hd ?_, faceOf_mirrorEdge hedge d⟩
    have h' := mem_mirrorBase.1 h
    rwa [mirrorCorner_mirrorCorner] at h'

/-- The mirror has at least as many empty embedded bigons and squares from `y` to `x` as the
code has from `x` to `y`. -/
theorem polygonCount_le_mirror {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) (P : Finset (Fin m × ZMod 4)) (x y : Finset (Fin m)) :
    polygonCount edge P x y ≤ polygonCount (mirrorEdge edge) (mirrorBase P) y x := by
  unfold polygonCount
  have hunion : ∀ F : Finset (Finset (Fin m × ZMod 4)),
      (F.image (Finset.image mirrorCorner)).biUnion id = (F.biUnion id).image mirrorCorner := by
    intro F
    rw [Finset.image_biUnion, Finset.biUnion_image]
    rfl
  refine Finset.card_le_card_of_injOn (fun F => F.image (Finset.image mirrorCorner))
    (fun F hF => ?_)
    ((Finset.image_injective (Finset.image_injective mirrorCorner_injective)).injOn)
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hF ⊢
  refine ⟨?_, ?_⟩
  · rw [faces_mirror hedge]
    exact Finset.image_subset_image hF.1
  · rw [hunion]
    exact hF.2.imp (IsEmptyPolygon.mirror hedge) (IsEmptyPolygon.mirror hedge)

/-- The empty embedded bigons and squares of the mirror from `y` to `x` are as many as those of
the code from `x` to `y`. -/
theorem polygonCount_mirror {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) (P : Finset (Fin m × ZMod 4)) (x y : Finset (Fin m)) :
    polygonCount (mirrorEdge edge) (mirrorBase P) y x = polygonCount edge P x y := by
  refine le_antisymm ?_ (polygonCount_le_mirror hedge P x y)
  have h := polygonCount_le_mirror (mirrorEdge_involutive hedge) (mirrorBase P) y x
  rwa [mirrorEdge_mirrorEdge, mirrorBase_mirrorBase] at h

/-! ### The complex -/

/-- The differential of the mirror of a code is given by the transpose of the matrix of the
differential of the code. -/
theorem hatDifferential_mirror {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) (circ : Fin m × Bool → Fin g)
    (P : Finset (Fin m × ZMod 4)) :
    hatDifferential (mirrorEdge edge) circ (mirrorBase P) =
      Matrix.mulVecLin (Matrix.of fun y x : {x : Finset (Fin m) // IsGenerator circ x} =>
        (polygonCount edge P x.1 y.1 : ZMod 2)).transpose := by
  unfold hatDifferential
  congr 1
  ext y x
  simp only [Matrix.of_apply, Matrix.transpose_apply, polygonCount_mirror hedge]

/-- The homology of the mirror of a code has the dimension of the homology of the code. -/
theorem finrank_hatHomology_mirror {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) (circ : Fin m × Bool → Fin g)
    (P : Finset (Fin m × ZMod 4)) :
    Module.finrank (ZMod 2) (hatHomology (mirrorEdge edge) circ (mirrorBase P)) =
      Module.finrank (ZMod 2) (hatHomology edge circ P) := by
  have h := DifferentialModule.finrank_homology_transpose (K := ZMod 2)
    (Matrix.of fun y x : {x : Finset (Fin m) // IsGenerator circ x} =>
      (polygonCount edge P x.1 y.1 : ZMod 2))
  rw [← hatDifferential_mirror hedge] at h
  exact h

end HeegaardFloer
