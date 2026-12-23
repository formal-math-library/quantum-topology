import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# A finite presentation of a stabiliser from paths in a finite set

A group acts on a set; finitely many elements with inverses among them are its steps, and a list
of steps is a path, the head acting first. If every element of the stabiliser of a point is the
value of a path that stays in a finite set, and two paths of equal value in that set differ by
exchanges of boundedly long pieces of equal value inside it, the stabiliser is finitely presented.

## Main results

* `MulAction.isFinitelyPresented_stabilizer_of_paths`
-/

namespace MulAction

variable {G X T : Type*} [Group G] [MulAction G X]

/-- The value of a path, the head acting first. -/
def pathValue (ev : T → G) : List T → G
  | [] => 1
  | t :: L => pathValue ev L * ev t

/-- The value of a concatenation is the product in reverse order. -/
theorem pathValue_append (ev : T → G) (L M : List T) :
    pathValue ev (L ++ M) = pathValue ev M * pathValue ev L := by
  induction L with
  | nil => simp [pathValue]
  | cons t L ih => simp [pathValue, ih, mul_assoc]

/-- All points met by a path lie in a set. -/
def StaysIn (ev : T → G) (S : Set X) : X → List T → Prop
  | x, [] => x ∈ S
  | x, t :: L => x ∈ S ∧ StaysIn ev S (ev t • x) L

variable {ev : T → G} {S : Set X} {x : X} {L M : List T}

/-- A path in the set starts in it. -/
theorem StaysIn.head_mem (h : StaysIn ev S x L) : x ∈ S := by
  cases L with
  | nil => exact h
  | cons t L => exact h.1

/-- A concatenation stays in the set exactly when both parts do. -/
theorem staysIn_append :
    StaysIn ev S x (L ++ M) ↔ StaysIn ev S x L ∧ StaysIn ev S (pathValue ev L • x) M := by
  induction L generalizing x with
  | nil => simpa [StaysIn, pathValue] using fun h : StaysIn ev S x M => h.head_mem
  | cons t L ih => simp [StaysIn, pathValue, mul_smul, ih, and_assoc]

/-- A path in the set ends in it. -/
theorem StaysIn.end_mem (h : StaysIn ev S x L) : pathValue ev L • x ∈ S :=
  (staysIn_append.1 (show StaysIn ev S x (L ++ []) by simpa using h)).2

/-- One exchange of pieces of at most `N` steps with the same value, both staying in the set. -/
def Exchange (ev : T → G) (S : Set X) (x₀ : X) (N : ℕ) (L L' : List T) : Prop :=
  ∃ P A B Q, L = P ++ A ++ Q ∧ L' = P ++ B ++ Q ∧ A.length ≤ N ∧ B.length ≤ N ∧
    pathValue ev A = pathValue ev B ∧ StaysIn ev S (pathValue ev P • x₀) A ∧
    StaysIn ev S (pathValue ev P • x₀) B

variable (ev)

open Classical in
/-- The word in the edges that a path runs through. -/
noncomputable def pathWord : X → List T → FreeGroup (S × T)
  | _, [] => 1
  | x, t :: L => pathWord (ev t • x) L *
      if h : x ∈ S then FreeGroup.of (⟨x, h⟩, t) else 1

/-- The word of a concatenation. -/
theorem pathWord_append (x : X) (L M : List T) :
    pathWord ev (S := S) x (L ++ M) =
      pathWord ev (pathValue ev L • x) M * pathWord ev x L := by
  induction L generalizing x with
  | nil => simp [pathWord, pathValue]
  | cons t L ih => simp [pathWord, pathValue, ih, mul_smul, mul_assoc]

/-- The stabiliser of a point is finitely presented if paths in a finite set give all of it and
are related by short exchanges in that set. -/
theorem isFinitelyPresented_stabilizer_of_paths [Finite T] (τ : T → T)
    (hτ : ∀ t, ev (τ t) = (ev t)⁻¹) (hS : S.Finite) (x₀ : X) (hx₀ : x₀ ∈ S) (N : ℕ) (hN : 2 ≤ N)
    (hgen : ∀ g ∈ stabilizer G x₀, ∃ L, StaysIn ev S x₀ L ∧ pathValue ev L = g)
    (hrel : ∀ L, StaysIn ev S x₀ L → pathValue ev L = 1 →
      Relation.EqvGen (Exchange ev S x₀ N) L []) :
    Group.IsFinitelyPresented (stabilizer G x₀) := by
  classical
  have : Finite S := hS
  -- chosen paths to the points reached
  let Reach : X → Prop := fun x => ∃ L, StaysIn ev S x₀ L ∧ pathValue ev L • x₀ = x
  let p : X → List T := fun x => if x = x₀ then [] else if h : Reach x then h.choose else []
  have hp : ∀ x, Reach x → StaysIn ev S x₀ (p x) ∧ pathValue ev (p x) • x₀ = x := by
    intro x hx
    by_cases h : x = x₀
    · simp [p, h, StaysIn, pathValue, hx₀]
    · simpa only [p, if_neg h, dif_pos hx] using hx.choose_spec
  have hp₀ : p x₀ = [] := if_pos rfl
  let g : X → G := fun x => pathValue ev (p x)
  let good : S × T → Prop := fun e => Reach e.1 ∧ ev e.2 • (e.1 : X) ∈ S
  have hgood : ∀ e, good e → Reach (ev e.2 • (e.1 : X)) := fun e he =>
    ⟨p e.1 ++ [e.2], staysIn_append.2 ⟨(hp _ he.1).1,
        by rw [(hp _ he.1).2]; exact ⟨e.1.2, he.2⟩⟩,
      by rw [pathValue_append, mul_smul, (hp _ he.1).2]; simp [pathValue]⟩
  let η : FreeGroup (S × T) →* stabilizer G x₀ := FreeGroup.lift fun e =>
    if h : good e then ⟨(g (ev e.2 • (e.1 : X)))⁻¹ * ev e.2 * g e.1, by
        rw [mem_stabilizer_iff, mul_smul, mul_smul, (hp _ h.1).2, inv_smul_eq_iff,
          (hp _ (hgood e h)).2]⟩
    else 1
  have hη : ∀ L x, Reach x → StaysIn ev S x L →
      (η (pathWord ev x L) : G) = (g (pathValue ev L • x))⁻¹ * pathValue ev L * g x := by
    intro L
    induction L with
    | nil => intro x _ _; simp [pathWord, pathValue]
    | cons t L ih =>
      intro x hx hL
      have hg : good (⟨x, hL.1⟩, t) := ⟨hx, hL.2.head_mem⟩
      rw [pathWord, dif_pos hL.1, _root_.map_mul, Subgroup.coe_mul, ih _ (hgood _ hg) hL.2]
      simp only [η, FreeGroup.lift_apply_of, dif_pos hg, pathValue, mul_smul]
      group
  have hη₀ : ∀ L, StaysIn ev S x₀ L → pathValue ev L • x₀ = x₀ →
      (η (pathWord ev x₀ L) : G) = pathValue ev L := by
    intro L hL hfix
    rw [hη L x₀ ⟨[], hx₀, by simp [pathValue]⟩ hL, hfix]
    simp [g, hp₀, pathValue]
  -- the relators
  let short : Set (S × List T × List T) := {q | q.2.1.length ≤ N ∧ q.2.2.length ≤ N ∧
    Reach q.1 ∧ pathValue ev q.2.1 = pathValue ev q.2.2 ∧ StaysIn ev S q.1 q.2.1 ∧
    StaysIn ev S q.1 q.2.2}
  let R : Set (FreeGroup (S × T)) :=
    (fun q : S × List T × List T =>
        pathWord ev (q.1 : X) q.2.1 * (pathWord ev (q.1 : X) q.2.2)⁻¹) '' short ∪
      (fun x : S => pathWord ev x₀ (p x)) '' {x : S | Reach x} ∪ FreeGroup.of '' {e | ¬good e}
  have hR : R.Finite := by
    have hshort : short.Finite := ((Set.toFinite (Set.univ : Set S)).prod
      ((List.finite_length_le T N).prod (List.finite_length_le T N))).subset
        fun q hq => ⟨trivial, hq.1, hq.2.1⟩
    exact ((hshort.image _).union (Set.toFinite _)).union ((Set.toFinite _).image _)
  set K := Subgroup.normalClosure R
  have hK : ∀ r ∈ R, r ∈ K := fun r hr => Subgroup.subset_normalClosure hr
  have hker : K ≤ η.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro r ((⟨⟨x, A, B⟩, ⟨-, -, hx, he, hA, hB⟩, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨e, he, rfl⟩)
    · refine MonoidHom.mem_ker.2 (Subtype.ext ?_)
      simp only [_root_.map_mul, _root_.map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        hη A x hx hA, hη B x hx hB, ← he, mul_inv_cancel, OneMemClass.coe_one]
    · refine MonoidHom.mem_ker.2 (Subtype.ext ?_)
      show (η (pathWord ev x₀ (p x)) : G) = 1
      rw [hη (p x) x₀ ⟨[], hx₀, by simp [pathValue]⟩ (hp _ hx).1, (hp _ hx).2]
      simp [g, hp₀, pathValue]
    · exact MonoidHom.mem_ker.2 ((FreeGroup.lift_apply_of).trans (dif_neg he))
  -- modulo the relators exchanged paths agree
  let π := QuotientGroup.mk' K
  have hπ : ∀ r ∈ R, π r = 1 := fun r hr => (QuotientGroup.eq_one_iff r).2 (hK r hr)
  have hex : ∀ L L', Exchange ev S x₀ N L L' → StaysIn ev S x₀ L ∨ StaysIn ev S x₀ L' →
      (StaysIn ev S x₀ L ∧ StaysIn ev S x₀ L') ∧
        π (pathWord ev x₀ L) = π (pathWord ev x₀ L') := by
    rintro L L' ⟨P, A, B, Q, rfl, rfl, hAN, hBN, he, hA, hB⟩ h
    simp only [staysIn_append, pathValue_append, he] at h ⊢
    have hPQ : StaysIn ev S x₀ P ∧ StaysIn ev S ((pathValue ev B * pathValue ev P) • x₀) Q :=
      h.elim (fun h => ⟨h.1.1, h.2⟩) fun h => ⟨h.1.1, h.2⟩
    refine ⟨⟨⟨⟨hPQ.1, hA⟩, hPQ.2⟩, ⟨hPQ.1, hB⟩, hPQ.2⟩, ?_⟩
    have hr : π (pathWord ev (pathValue ev P • x₀) A) =
        π (pathWord ev (pathValue ev P • x₀) B) := by
      refine mul_inv_eq_one.1 ?_
      rw [← _root_.map_inv, ← _root_.map_mul]
      exact hπ _ (.inl (.inl ⟨(⟨_, hA.head_mem⟩, A, B),
        ⟨hAN, hBN, ⟨P, hPQ.1, rfl⟩, he, hA, hB⟩, rfl⟩))
    simp only [pathWord_append, pathValue_append, he, _root_.map_mul, hr]
  have heqv : ∀ L L', Relation.EqvGen (Exchange ev S x₀ N) L L' →
      (StaysIn ev S x₀ L ↔ StaysIn ev S x₀ L') ∧
        (StaysIn ev S x₀ L → π (pathWord ev x₀ L) = π (pathWord ev x₀ L')) := by
    intro L L' h
    induction h with
    | rel L L' h =>
      exact ⟨⟨fun hL => (hex L L' h (.inl hL)).1.2, fun hL => (hex L L' h (.inr hL)).1.1⟩,
        fun hL => (hex L L' h (.inl hL)).2⟩
    | refl => exact ⟨Iff.rfl, fun _ => rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.2 h)).symm⟩
    | trans _ _ _ _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.1 h))⟩
  -- a step back cancels a step
  let back : List T → List T := fun L => (L.map τ).reverse
  have hback_value : ∀ L, pathValue ev (back L) = (pathValue ev L)⁻¹ := by
    intro L
    induction L with
    | nil => simp [back, pathValue]
    | cons t L ih =>
      rw [show back (t :: L) = back L ++ [τ t] by simp [back], pathValue_append, ih]
      simp [pathValue, hτ]
  have hback : ∀ L x, Reach x → StaysIn ev S x L →
      StaysIn ev S (pathValue ev L • x) (back L) ∧
        π (pathWord ev (pathValue ev L • x) (back L)) = (π (pathWord ev x L))⁻¹ := by
    intro L
    induction L with
    | nil => intro x _ hx; simpa [back, pathValue, pathWord, StaysIn] using hx
    | cons t L ih =>
      intro x hx hL
      have hg : good (⟨x, hL.1⟩, t) := ⟨hx, hL.2.head_mem⟩
      obtain ⟨h1, h2⟩ := ih _ (hgood _ hg) hL.2
      have hend : pathValue ev (back L) • pathValue ev L • ev t • x = ev t • x := by
        rw [hback_value, inv_smul_smul]
      have htt : StaysIn ev S x [t, τ t] :=
        ⟨hL.1, hL.2.head_mem, by simpa [StaysIn, hτ] using hL.1⟩
      have hcancel : π (pathWord ev x [t, τ t]) = 1 :=
        hπ _ (.inl (.inl ⟨(⟨x, hL.1⟩, [t, τ t], []), ⟨by simpa using hN, by simp, hx,
          by simp [pathValue, hτ], htt, hL.1⟩, by simp [pathWord]⟩))
      rw [show back (t :: L) = back L ++ [τ t] by simp [back],
        show pathValue ev (t :: L) • x = pathValue ev L • ev t • x by simp [pathValue, mul_smul]]
      refine ⟨staysIn_append.2 ⟨h1, by rw [hend]; exact htt.2⟩, ?_⟩
      rw [pathWord_append, hend, _root_.map_mul, h2]
      rw [show [t, τ t] = [t] ++ [τ t] from rfl, pathWord_append, _root_.map_mul] at hcancel
      rw [show pathWord ev (S := S) x (t :: L) =
        pathWord ev (pathValue ev [t] • x) L * pathWord ev x [t] from pathWord_append ev x [t] L,
        _root_.map_mul, mul_inv_rev]
      simp only [pathValue, one_mul] at hcancel ⊢
      rw [eq_inv_of_mul_eq_one_left hcancel]
  -- every class is the class of a closed path
  have hloop : ∀ w : FreeGroup (S × T), ∃ L, StaysIn ev S x₀ L ∧ pathValue ev L • x₀ = x₀ ∧
      π w = π (pathWord ev x₀ L) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨[], hx₀, by simp [pathValue], by simp [pathWord]⟩
    | of e =>
      by_cases he : good e
      · obtain ⟨hP, hPe⟩ := hp _ he.1
        obtain ⟨hQ, hQe⟩ := hp _ (hgood e he)
        obtain ⟨hB, hBw⟩ := hback _ x₀ ⟨[], hx₀, by simp [pathValue]⟩ hQ
        have hend : pathValue ev (p e.1 ++ [e.2]) • x₀ = ev e.2 • (e.1 : X) := by
          rw [pathValue_append, mul_smul, hPe]; simp [pathValue]
        rw [hQe] at hB hBw
        refine ⟨p e.1 ++ [e.2] ++ back (p (ev e.2 • (e.1 : X))),
          staysIn_append.2 ⟨staysIn_append.2 ⟨hP, by rw [hPe]; exact ⟨e.1.2, he.2⟩⟩,
            by rw [hend]; exact hB⟩, ?_, ?_⟩
        · rw [pathValue_append, mul_smul, hend, hback_value, inv_smul_eq_iff]
          exact hQe.symm
        · rw [pathWord_append, pathWord_append, hend, hPe, _root_.map_mul, _root_.map_mul, hBw,
            hπ _ (.inl (.inr ⟨⟨_, he.2⟩, hgood e he, rfl⟩)),
            hπ _ (.inl (.inr ⟨e.1, he.1, rfl⟩))]
          simp [pathWord]
      · exact ⟨[], hx₀, by simp [pathValue], by simp [hπ _ (.inr ⟨e, he, rfl⟩), pathWord]⟩
    | inv_of e ih =>
      obtain ⟨L, hL, he, hw⟩ := ih
      obtain ⟨h1, h2⟩ := hback L x₀ ⟨[], hx₀, by simp [pathValue]⟩ hL
      rw [he] at h1 h2
      exact ⟨back L, h1, by rw [hback_value, inv_smul_eq_iff, he],
        by rw [h2, ← hw, _root_.map_inv]⟩
    | mul v w hv hw =>
      obtain ⟨L, hL, he, hv⟩ := hv
      obtain ⟨M, hM, he', hw⟩ := hw
      exact ⟨M ++ L, staysIn_append.2 ⟨hM, by rwa [he']⟩,
        by rw [pathValue_append, mul_smul, he', he],
        by rw [pathWord_append, he', _root_.map_mul, _root_.map_mul, hv, hw]⟩
  refine Group.IsFinitelyPresented.of_surjective η (fun h => ?_) ⟨R, hR, le_antisymm hker ?_⟩
  · obtain ⟨L, hL, hLh⟩ := hgen h h.2
    exact ⟨pathWord ev x₀ L, Subtype.ext ((hη₀ L hL (by rw [hLh]; exact h.2)).trans hLh)⟩
  · intro w hw
    obtain ⟨L, hL, he, hwL⟩ := hloop w
    have hkL : η (pathWord ev x₀ L) = 1 := by
      have h : (η.comp (MonoidHom.id _)) (w⁻¹ * pathWord ev x₀ L) = 1 :=
        hker (QuotientGroup.eq.1 hwL)
      simpa [MonoidHom.mem_ker.1 hw] using h
    have h1 : pathValue ev L = 1 := by rw [← hη₀ L hL he, hkL]; rfl
    have h2 := (heqv L [] (hrel L hL h1)).2 hL
    exact (QuotientGroup.eq_one_iff w).1 (hwL.trans (by simpa [pathWord] using h2))

end MulAction
