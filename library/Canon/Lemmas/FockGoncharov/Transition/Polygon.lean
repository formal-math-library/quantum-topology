/-
The finite polygons of triangles around an edge: their flags and the positivity of their minors.
-/
import Canon.Lemmas.FockGoncharov.Transition.TriangleTree

/-!
# The polygons of triangles

The branches up to a depth on the two sides of the base side form a polygon.  Every class of paths
from the base point to a point of a face is that of a point of a triangle of such a polygon.  The
flags at its vertices are given by fixed polynomial matrices, and for coordinates in a positive
part of the field they have frames all of whose triples in the cyclic order are positive.

## Main definitions and statements

* `FockGoncharov.polyVertex`, `FockGoncharov.PolyNode`, `FockGoncharov.coverPoint`.
* `FockGoncharov.exists_polyNode`: every class of paths reaches a polygon.
* `FockGoncharov.exists_polyVertex_eq`: the flags at the vertices.
* `FockGoncharov.exists_posCycle`: positivity around a polygon.
-/

open Surface Matrix MvPolynomial
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}
  {q₀ : F × Fin 3} {mate : F × Fin 3 → F × Fin 3} (hmate : ∀ q, T.IsMate q (mate q))

variable (σ) in
/-- The vertices of the polygon of depth `n` around the base side. -/
def polyVertex {α : Type*} (φ : Branch m T q₀ → Fin 3 → α) (n k : ℕ) : α :=
  if k ≤ 2 ^ n then halfVertex σ hmate φ n (rootBranch m T q₀) k
  else halfVertex σ hmate φ n ((rootBranch m T q₀).next σ hmate 0) (k - 2 ^ n)

variable (σ) in
/-- The branch `p` is a triangle of the polygon of depth `n`, with corners at the vertices `w`. -/
def PolyNode (n : ℕ) (p : Branch m T q₀) (w : Fin 3 → ℕ) : Prop :=
  HalfNode σ hmate n (rootBranch m T q₀) p w ∨
    ∃ w', HalfNode σ hmate n ((rootBranch m T q₀).next σ hmate 0) p w' ∧
      w = fun i => w' i + 2 ^ n

/-- The two corners that a branch shares with the triangle before it have the same values. -/
def IsGlued {α : Type*} (φ : Branch m T q₀ → Fin 3 → α) (σ : E → F × Fin 3) : Prop :=
  ∀ p b, φ (p.next σ hmate b) 0 = φ p (b + 1) ∧ φ (p.next σ hmate b) 1 = φ p b

/-- The corners of a triangle of a polygon are distinct vertices in the cyclic order. -/
theorem HalfNode.bounds {n : ℕ} {p p' : Branch m T q₀} {w : Fin 3 → ℕ}
    (h : HalfNode σ hmate n p p' w) : w 1 < w 2 ∧ w 2 < w 0 ∧ ∀ i, w i ≤ 2 ^ n := by
  induction n generalizing p w with
  | zero => exact h.elim
  | succ n ih =>
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have h3 := Nat.two_pow_pos n
    rcases h with ⟨-, rfl⟩ | h | ⟨w', h, rfl⟩
    · refine ⟨by simp, by simp; omega, fun i => ?_⟩
      fin_cases i <;> simp [h2]
    · obtain ⟨a, b, c⟩ := ih h
      exact ⟨a, b, fun i => (c i).trans (by omega)⟩
    · obtain ⟨a, b, c⟩ := ih h
      exact ⟨Nat.add_lt_add_right a _, Nat.add_lt_add_right b _, fun i => by
        show w' i + 2 ^ n ≤ _
        have := c i
        omega⟩

section glued

variable {α : Type*} {φ : Branch m T q₀ → Fin 3 → α} (hφ : IsGlued hmate φ σ)
include hφ

theorem halfVertex_ends : ∀ (n : ℕ) (p : Branch m T q₀),
    halfVertex σ hmate φ n p 0 = φ p 1 ∧ halfVertex σ hmate φ n p (2 ^ n) = φ p 0
  | 0, p => by simp [halfVertex]
  | n + 1, p => by
    refine ⟨?_, ?_⟩
    · rw [halfVertex, if_pos (Nat.zero_le _), (halfVertex_ends n _).1, (hφ p 1).2]
    · have h : ¬ 2 ^ (n + 1) ≤ 2 ^ n := by
        rw [pow_succ]; have := Nat.two_pow_pos n; omega
      rw [halfVertex, if_neg h, show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by rw [pow_succ]; omega,
        (halfVertex_ends n _).2, (hφ p 2).1]
      rfl

theorem halfVertex_add (n : ℕ) (p : Branch m T q₀) (j : ℕ) :
    halfVertex σ hmate φ (n + 1) p (j + 2 ^ n) =
      halfVertex σ hmate φ n (p.next σ hmate 2) j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [halfVertex, if_pos (by omega), zero_add, (halfVertex_ends hmate hφ n _).2,
      (halfVertex_ends hmate hφ n _).1, (hφ p 1).1, (hφ p 2).2]
    rfl
  · rw [halfVertex, if_neg (by omega), Nat.add_sub_cancel]

theorem HalfNode.value : ∀ {n : ℕ} {p p' : Branch m T q₀} {w : Fin 3 → ℕ},
    HalfNode σ hmate n p p' w → ∀ i, φ p' i = halfVertex σ hmate φ n p (w i)
  | n + 1, p, p', w, Or.inl ⟨hp, hw⟩, i => by
    subst hp hw
    obtain ⟨h0, h1⟩ := halfVertex_ends hmate hφ (n + 1) p'
    fin_cases i
    · exact h1.symm
    · exact h0.symm
    · show φ p' 2 = halfVertex σ hmate φ (n + 1) p' (2 ^ n)
      rw [halfVertex, if_pos le_rfl, (halfVertex_ends hmate hφ n _).2, (hφ p' 1).1]
      rfl
  | n + 1, p, p', w, Or.inr (Or.inl h), i => by
    rw [HalfNode.value h i, halfVertex, if_pos]
    exact (HalfNode.bounds hmate h).2.2 i
  | n + 1, p, p', w, Or.inr (Or.inr ⟨w', h, hw⟩), i => by
    subst hw
    rw [HalfNode.value h i, halfVertex_add hmate hφ]

end glued

/-- A triangle of a polygon behind a branch is one in greater depth. -/
theorem HalfNode.exists_succ {n : ℕ} {p p' : Branch m T q₀} {w : Fin 3 → ℕ}
    (h : HalfNode σ hmate n p p' w) : ∃ w', HalfNode σ hmate (n + 1) p p' w' := by
  induction n generalizing p w with
  | zero => exact h.elim
  | succ n ih =>
    rcases h with ⟨rfl, -⟩ | h | ⟨w', h, -⟩
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨v, hv⟩ := ih h
      exact ⟨v, Or.inr (Or.inl hv)⟩
    · obtain ⟨v, hv⟩ := ih h
      exact ⟨_, Or.inr (Or.inr ⟨v, hv, rfl⟩)⟩

theorem HalfNode.exists_next {n : ℕ} {p p' : Branch m T q₀} {w : Fin 3 → ℕ}
    (h : HalfNode σ hmate n p p' w) {b : Fin 3} (hb : b ≠ 0) :
    ∃ w', HalfNode σ hmate (n + 1) p (p'.next σ hmate b) w' := by
  induction n generalizing p w with
  | zero => exact h.elim
  | succ n ih =>
    rcases h with ⟨rfl, -⟩ | h | ⟨w', h, -⟩
    · obtain rfl | rfl : b = 1 ∨ b = 2 :=
        (by decide : ∀ c : Fin 3, c ≠ 0 → c = 1 ∨ c = 2) b hb
      · exact ⟨_, Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨_, Or.inr (Or.inr ⟨_, Or.inl ⟨rfl, rfl⟩, rfl⟩)⟩
    · obtain ⟨v, hv⟩ := ih h
      exact ⟨v, Or.inr (Or.inl hv)⟩
    · obtain ⟨v, hv⟩ := ih h
      exact ⟨_, Or.inr (Or.inr ⟨v, hv, rfl⟩)⟩

theorem PolyNode.exists_le {n n' : ℕ} (hn : n ≤ n') {p : Branch m T q₀} {w : Fin 3 → ℕ}
    (h : PolyNode σ hmate n p w) : ∃ w', PolyNode σ hmate n' p w' := by
  induction n', hn using Nat.le_induction with
  | base => exact ⟨w, h⟩
  | succ n' _ ih =>
    obtain ⟨w', h' | ⟨v, h', -⟩⟩ := ih
    · obtain ⟨u, hu⟩ := h'.exists_succ hmate
      exact ⟨u, Or.inl hu⟩
    · obtain ⟨u, hu⟩ := h'.exists_succ hmate
      exact ⟨_, Or.inr ⟨u, hu, rfl⟩⟩

theorem PolyNode.exists_next {n : ℕ} {p : Branch m T q₀} {w : Fin 3 → ℕ}
    (h : PolyNode σ hmate n p w) {b : Fin 3} (hb : b ≠ 0) :
    ∃ w', PolyNode σ hmate (n + 1) (p.next σ hmate b) w' := by
  rcases h with h | ⟨v, h, -⟩
  · obtain ⟨u, hu⟩ := h.exists_next hmate hb
    exact ⟨u, Or.inl hu⟩
  · obtain ⟨u, hu⟩ := h.exists_next hmate hb
    exact ⟨_, Or.inr ⟨u, hu, rfl⟩⟩

/-! ### The points over the surface -/

/-- A point of the triangle of a branch, with the class of the route to it. -/
def coverPoint (p : Branch m T q₀) (y : idealTriangle) :
    Σ z : ↥((P : Set M)ᶜ), Path.Homotopic.Quotient (T.sideMid q₀) z :=
  ⟨T.faceMap p.side.1 y, p.cls.trans
    (T.pathIn p.side.1 (triangleMid p.side.2) y (p := T.sideMid p.side) rfl rfl)⟩

/-- A class followed by a segment with renamed ends. -/
def extendClass (c : Σ z : ↥((P : Set M)ᶜ), Path.Homotopic.Quotient (T.sideMid q₀) z) (f : F)
    (a y : idealTriangle) (h : c.1 = T.faceMap f a) :
    Σ z : ↥((P : Set M)ᶜ), Path.Homotopic.Quotient (T.sideMid q₀) z :=
  ⟨T.faceMap f y, c.2.trans (T.pathIn f a y h rfl)⟩

theorem sigma_cast {z z' : ↥((P : Set M)ᶜ)} (c : Path.Homotopic.Quotient (T.sideMid q₀) z)
    (h : z' = z) :
    (⟨z', c.cast rfl h⟩ : Σ z : ↥((P : Set M)ᶜ), Path.Homotopic.Quotient (T.sideMid q₀) z) =
      ⟨z, c⟩ := by
  subst h
  simp

theorem coverPoint_self (p : Branch m T q₀) :
    coverPoint p (triangleMid p.side.2) = ⟨T.sideMid p.side, p.cls⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine (congrArg (Path.Homotopic.Quotient.trans p.cls)
    ((T.pathIn_mid p.side.1 p.side.2 p.side.2).trans (T.faceClass_self _ _))).trans ?_
  exact Path.Homotopic.Quotient.trans_refl _

theorem sigma_of_nil {x z : ↥((P : Set M)ᶜ)} {φ : Path.Homotopic.Quotient x z}
    (h : T.IsRoute x z [] φ) :
    (⟨z, φ⟩ : Σ w : ↥((P : Set M)ᶜ), Path.Homotopic.Quotient x w) = ⟨x, .refl x⟩ := by
  obtain rfl := h.eq_of_nil rfl
  rw [h.class_of_nil]

theorem extendClass_congr {c c' : Σ z : ↥((P : Set M)ᶜ), Path.Homotopic.Quotient (T.sideMid q₀) z}
    (hc : c = c') {f : F} {a y : idealTriangle} (h : c.1 = T.faceMap f a) :
    extendClass c f a y h = extendClass c' f a y (hc ▸ h) := by
  subst hc
  rfl

theorem extendClass_coverPoint (p : Branch m T q₀) (f : F) (a y : idealTriangle)
    (hf : p.side.1 = f) (h : (coverPoint p a).1 = T.faceMap f a) :
    extendClass (coverPoint p a) f a y h = coverPoint p y := by
  subst hf
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (Path.Homotopic.Quotient.trans_assoc _ _ _).trans
    (congrArg _ (T.pathIn_trans p.side.1 (p := T.sideMid p.side) rfl rfl rfl))

/-- A point on an exit side is the glued point of the branch behind it. -/
theorem coverPoint_next (p : Branch m T q₀) (b : Fin 3) {y y' : idealTriangle}
    (hy : (y : Fin 3 → ℝ) (p.side.2 + b + 2) = 0)
    (hy' : (y' : Fin 3 → ℝ) ((mate (p.side.1, p.side.2 + b)).2 + 2) = 0)
    (he : T.faceMap p.side.1 y = T.faceMap (mate (p.side.1, p.side.2 + b)).1 y') :
    coverPoint (p.next σ hmate b) y' = coverPoint p y := by
  obtain ⟨⟨f, k⟩, ψ, W⟩ := p
  dsimp only at hy hy' he
  have hm : T.IsMate (f, k + b) ((mate (f, k + b)).1, (mate (f, k + b)).2) := hmate _
  have h1 : coverPoint (Branch.next σ hmate ⟨(f, k), ψ, W⟩ b)
      (triangleMid (mate (f, k + b)).2) = coverPoint ⟨(f, k), ψ, W⟩ (triangleMid (k + b)) := by
    refine (coverPoint_self _).trans ((sigma_cast _ _).trans ?_)
    rfl
  have hb' : (coverPoint (Branch.next σ hmate ⟨(f, k), ψ, W⟩ b)
      (triangleMid (mate (f, k + b)).2)).1 =
      T.faceMap (mate (f, k + b)).1 (triangleMid (mate (f, k + b)).2) := rfl
  refine (extendClass_coverPoint _ _ _ y' rfl hb').symm.trans ((extendClass_congr h1 hb').trans ?_)
  refine Eq.trans ?_ (extendClass_coverPoint ⟨(f, k), ψ, W⟩ f (triangleMid (k + b)) y rfl rfl)
  have key : ∀ (z z' : ↥((P : Set M)ᶜ)) (hz : z' = z)
      (c : Path.Homotopic.Quotient (T.sideMid q₀) (T.faceMap f (triangleMid (k + b))))
      (d : Path.Homotopic.Quotient (T.faceMap f (triangleMid (k + b))) z)
      (d' : Path.Homotopic.Quotient (T.faceMap f (triangleMid (k + b))) z'),
      d' = d.cast rfl hz →
      (⟨z', c.trans d'⟩ : Σ z : ↥((P : Set M)ᶜ), Path.Homotopic.Quotient (T.sideMid q₀) z) =
        ⟨z, c.trans d⟩ := by
    rintro z z' rfl c d d' rfl
    simp
  refine key _ _ he.symm _ _ _ ?_
  have h2 := T.pathIn_mate hm hy hy' (p := T.faceMap (mate (f, k + b)).1 y')
    (q := T.faceMap f (triangleMid (k + b))) he.symm rfl rfl (T.sideMid_eq hm.1 hm.2)
  have h3 := (T.pathIn_symm f _ _).symm.trans
    ((congrArg Path.Homotopic.Quotient.symm h2).trans (T.pathIn_symm (mate (f, k + b)).1 _ _))
  refine Eq.trans h3.symm ?_
  exact (Path.Homotopic.Quotient.mk_cast _ _ _).symm.trans rfl

include hmate in
/-- The end of a reduced route is a point of a polygon. -/
theorem exists_halfNode_of_route {x₁ y : ↥((P : Set M)ᶜ)} {l : List (F × Fin 3 × Fin 3)}
    {φ : Path.Homotopic.Quotient x₁ y} (h : T.IsRoute x₁ y l φ)
    (hr : ∀ s ∈ l, s.2.1 ≠ s.2.2) (hl : l ≠ []) (p : Branch m T q₀)
    (hhead : ∀ s ∈ l.head?, IdealTriangulation.entry s = p.side) (hx : x₁ = T.sideMid p.side) :
    ∃ (n : ℕ) (p' : Branch m T q₀) (w : Fin 3 → ℕ) (b : Fin 3), b ≠ 0 ∧
      HalfNode σ hmate n p p' w ∧
      coverPoint p' (triangleMid (p'.side.2 + b)) = ⟨y, (p.cls.cast rfl hx).trans φ⟩ := by
  induction h generalizing p with
  | nil => exact absurd rfl hl
  | cons f a c hl' hφ ih =>
    rename_i y l φ
    obtain ⟨⟨f', k⟩, ψ, W⟩ := p
    have hs := hhead (f, a, c) rfl
    simp only [IdealTriangulation.entry, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have hac : c - a ≠ 0 := sub_ne_zero.2 (Ne.symm (hr (f, a, c) (List.mem_cons_self ..)))
    by_cases h0 : l = []
    · subst h0
      obtain rfl := hφ.eq_of_nil rfl
      obtain rfl := hφ.class_of_nil
      refine ⟨1, _, _, c - a, hac, Or.inl ⟨rfl, rfl⟩, ?_⟩
      show coverPoint _ (triangleMid (a + (c - a))) = _
      rw [add_sub_cancel]
      simp only [coverPoint, Path.Homotopic.Quotient.cast_rfl_rfl,
        Path.Homotopic.Quotient.trans_refl]
      rfl
    · obtain ⟨t, l', rfl⟩ := List.exists_cons_of_ne_nil h0
      have hb : a + (c - a) = c := add_sub_cancel a c
      set p₁ := Branch.next σ hmate (⟨(f, a), ψ, W⟩ : Branch m T q₀) (c - a)
      have hside : p₁.side = IdealTriangulation.entry t := by
        show mate (f, a + (c - a)) = _
        rw [hb]
        exact (hmate (f, c)).unique (hl' t rfl)
      have hx' : T.sideMid (f, c) = T.sideMid p₁.side := by
        rw [hside]
        exact T.sideMid_eq (hl' t rfl).1 (hl' t rfl).2
      obtain ⟨n, p', w, b, hb0, hnode, hpt⟩ :=
        ih (fun s hs => hr s (List.mem_cons_of_mem _ hs)) (List.cons_ne_nil _ _) p₁
          (fun s hs => by obtain rfl : s = t := by simpa [eq_comm] using hs
                          exact hside.symm) hx'
      refine ⟨n + 1, p', ?_⟩
      have hc : (p₁.cls.cast rfl hx').trans φ =
          ((ψ.cast rfl (rfl : T.sideMid (f, a) = _)).trans ((T.segClass f a c).trans φ)) := by
        rw [← Path.Homotopic.Quotient.trans_assoc]
        congr 1
        have gen : ∀ (c' : Fin 3) (hc' : c' = c) (h1 : T.sideMid p₁.side = T.sideMid (f, c'))
            (h2 : T.sideMid (f, c) = T.sideMid p₁.side),
            ((ψ.trans (T.segClass f a c')).cast rfl h1).cast rfl h2 =
              (ψ.cast rfl rfl).trans (T.segClass f a c) := by
          rintro c' rfl h1 h2
          simp
        exact gen _ hb _ _
      rcases (by revert hac; generalize c - a = d; revert d; decide :
          c - a = 1 ∨ c - a = 2) with h12 | h12
      · exact ⟨w, b, hb0, Or.inr (Or.inl (by rw [← h12]; exact hnode)), hpt.trans (by rw [hc])⟩
      · exact ⟨_, b, hb0, Or.inr (Or.inr ⟨w, by rw [← h12]; exact hnode, rfl⟩),
          hpt.trans (by rw [hc])⟩

include hmate in
variable (σ) in
/-- **Every class of paths reaches a polygon.** -/
theorem exists_polyNode (m : ℕ) (f : F) (y : idealTriangle)
    (c : Path.Homotopic.Quotient (T.sideMid q₀) (T.faceMap f y)) :
    ∃ (n : ℕ) (p : Branch m T q₀) (w : Fin 3 → ℕ), PolyNode σ hmate n p w ∧ p.side.1 = f ∧
      coverPoint p y = ⟨T.faceMap f y, c⟩ := by
  set c₀ : Path.Homotopic.Quotient (T.sideMid q₀) (T.sideMid (f, 0)) :=
    c.trans (T.faceClass f y (triangleMid 0))
  obtain ⟨l, hl, hr⟩ :=
    IdealTriangulation.exists_reducedRoute (T := T) (s := q₀) (s₀ := (f, 0)) c₀
  -- reduce to a point at the midpoint of the side
  suffices ∃ (n : ℕ) (p : Branch m T q₀) (w : Fin 3 → ℕ), PolyNode σ hmate n p w ∧ p.side.1 = f ∧
      coverPoint p (triangleMid 0) = ⟨T.sideMid (f, 0), c₀⟩ by
    obtain ⟨n, p, w, hp, rfl, hpt⟩ := this
    refine ⟨n, p, w, hp, rfl, ?_⟩
    refine (extendClass_coverPoint p _ (triangleMid 0) y rfl rfl).symm.trans
      ((extendClass_congr hpt rfl).trans ?_)
    refine Sigma.ext rfl (heq_of_eq ?_)
    show c₀.trans (T.pathIn p.side.1 (triangleMid 0) y rfl rfl) = c
    simp only [c₀]
    refine (Path.Homotopic.Quotient.trans_assoc _ _ _).trans ?_
    refine (congrArg _ ((T.pathIn_trans p.side.1 rfl rfl rfl).trans ?_)).trans
      (Path.Homotopic.Quotient.trans_refl c)
    exact T.faceClass_self _ _
  have root : PolyNode σ hmate 1 (rootBranch m T q₀) ![2 ^ 1, 0, 2 ^ 0] :=
    Or.inl (Or.inl ⟨rfl, rfl⟩)
  have back : ∃ w, PolyNode σ hmate 1 ((rootBranch m T q₀).next σ hmate 0) w :=
    ⟨_, Or.inr ⟨![2 ^ 1, 0, 2 ^ 0], Or.inl ⟨rfl, rfl⟩, rfl⟩⟩
  -- the branches behind a side with the same midpoint
  have conclude : ∀ (n : ℕ) (p : Branch m T q₀) (b : Fin 3),
      (∃ w, PolyNode σ hmate n p w) → (∃ w, PolyNode σ hmate (n + 1) (p.next σ hmate b) w) →
      coverPoint p (triangleMid (p.side.2 + b)) = ⟨T.sideMid (f, 0), c₀⟩ →
      ∃ (n : ℕ) (p : Branch m T q₀) (w : Fin 3 → ℕ), PolyNode σ hmate n p w ∧ p.side.1 = f ∧
        coverPoint p (triangleMid 0) = ⟨T.sideMid (f, 0), c₀⟩ := by
    rintro n p b ⟨w, hw⟩ ⟨w', hw'⟩ hpt
    rcases IdealTriangulation.eq_or_isMate_of_sideMid_eq
      (q := (p.side.1, p.side.2 + b)) (q' := (f, 0)) (congrArg Sigma.fst hpt) with h | h
    · simp only [Prod.mk.injEq] at h
      exact ⟨n, p, w, hw, h.1,
        (congrArg (fun a => coverPoint p (triangleMid a)) h.2).symm.trans hpt⟩
    · have hs : mate (p.side.1, p.side.2 + b) = (f, 0) := (hmate _).unique h
      refine ⟨n + 1, _, w', hw', congrArg Prod.fst hs, ?_⟩
      refine Eq.trans ?_ hpt
      refine coverPoint_next hmate p b (sideAt_add_two _ _) ?_ ?_
      · rw [hs]
        exact sideAt_add_two 0 (1 / 2)
      · rw [hs]
        exact T.sideMid_eq h.1 h.2
  rcases eq_or_ne l [] with rfl | hl0
  · refine conclude 1 (rootBranch m T q₀) 0 ⟨_, root⟩ ?_ ?_
    · obtain ⟨w, hw⟩ := back
      exact hw.exists_le hmate (Nat.le_succ 1)
    · show coverPoint _ (triangleMid (q₀.2 + 0)) = _
      rw [add_zero]
      exact (coverPoint_self _).trans (sigma_of_nil hl).symm
  · obtain ⟨s, l', rfl⟩ := List.exists_cons_of_ne_nil hl0
    rcases IdealTriangulation.eq_or_isMate_of_sideMid_eq (hl.start_eq (s := s) rfl) with h | h
    · obtain ⟨n, p, w, b, hb, hn, hpt⟩ := exists_halfNode_of_route (σ := σ) hmate hl hr
        (List.cons_ne_nil _ _) (rootBranch m T q₀) (fun t ht => by
          obtain rfl : t = s := by simpa [eq_comm] using ht
          exact h.symm) rfl
      refine conclude n p b ⟨w, Or.inl hn⟩ ?_ ?_
      · obtain ⟨u, hu⟩ := hn.exists_next hmate hb
        exact ⟨u, Or.inl hu⟩
      · rw [hpt]
        simp [rootBranch]
    · have hs : ((rootBranch m T q₀).next σ hmate 0).side = IdealTriangulation.entry s := by
        show mate (q₀.1, q₀.2 + 0) = _
        rw [add_zero]
        exact (hmate _).unique h
      obtain ⟨n, p, w, b, hb, hn, hpt⟩ := exists_halfNode_of_route (σ := σ) hmate hl hr
        (List.cons_ne_nil _ _) ((rootBranch m T q₀).next σ hmate 0) (fun t ht => by
          obtain rfl : t = s := by simpa [eq_comm] using ht
          exact hs.symm) (by rw [hs]; exact T.sideMid_eq h.1 h.2)
      refine conclude n p b ⟨_, Or.inr ⟨w, hn, rfl⟩⟩ ?_ ?_
      · obtain ⟨u, hu⟩ := hn.exists_next hmate hb
        exact ⟨_, Or.inr ⟨u, hu, rfl⟩⟩
      · rw [hpt]
        refine congrArg (Sigma.mk _) (Eq.trans ?_ (Path.Homotopic.Quotient.refl_trans c₀))
        congr 1
        show (((Path.Homotopic.Quotient.refl _).trans (T.segClass q₀.1 q₀.2 (q₀.2 + 0))).cast rfl
          _).cast rfl _ = _
        have gen : ∀ (k : Fin 3) (_ : k = q₀.2) (z : ↥((P : Set M)ᶜ))
            (h1 : z = T.sideMid (q₀.1, k)) (h2 : T.sideMid q₀ = z),
            (((Path.Homotopic.Quotient.refl _).trans (T.segClass q₀.1 q₀.2 k)).cast rfl h1).cast
              rfl h2 = Path.Homotopic.Quotient.refl (T.sideMid q₀) := by
          rintro k rfl z rfl h2
          simp only [show T.segClass q₀.1 q₀.2 q₀.2 = .refl _ from T.faceClass_self q₀.1 _,
            Path.Homotopic.Quotient.trans_refl]
          simp
        exact gen _ (add_zero _) _ _ _

/-! ### The flags at the vertices -/

variable {L : FramedLocalSystem K m P} {G : F → Fin 3 → Flag K m} {x : ChartIndex F E m → K}
  [T2Space M] (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
  (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
  (hgen : ∀ f, IsGenericTriple (G f))
  (hX : ∀ f a, x (.inl (f, a)) = vertexCoordinate (G f) a) (hL : HasCoordinates T σ L x)

include hG in
theorem isGlued_branchFlags : IsGlued hmate (branchFlags (q₀ := q₀) L G) σ := fun p b =>
  branchFlags_next (σ := σ) hmate hG p b

include hmate hσ hG hgen hX hL in
theorem exists_halfVertex_eq (hm : 0 < m) {R₀ : PGL(m, K)} : ∀ (n : ℕ) (p : Branch m T q₀),
    p.IsFramed L G x R₀ 0 → ∀ k,
      ∃ hA : ((halfVertex σ hmate (fun p i => (p.exitMat i).adjugate) n p k).map
          (coordHom x)).det ≠ 0,
        halfVertex σ hmate (branchFlags L G) n p k =
          R₀⁻¹ • ((GeneralLinearGroup.mkOfDetNeZero _ hA : GL (Fin m) K) : Flag K m)
  | 0, p, h, k => by
    simp only [halfVertex]
    split_ifs
    · exact (h.all hgen hX hm 1).flag_eq hgen hm
    · exact (h.all hgen hX hm 0).flag_eq hgen hm
  | n + 1, p, h, k => by
    simp only [halfVertex]
    split_ifs
    · exact exists_halfVertex_eq hm n _
        ((h.all hgen hX hm 1).next hmate hσ hG hgen hL hm) k
    · exact exists_halfVertex_eq hm n _
        ((h.all hgen hX hm 2).next hmate hσ hG hgen hL hm) _

include hmate hσ hG hgen hX hL in
/-- **The flags at the vertices of a polygon are given by fixed polynomial matrices.** -/
theorem exists_polyVertex_eq (hm : 0 < m) : ∃ R₀ : PGL(m, K), ∀ n k,
    ∃ hA : ((polyVertex σ hmate (fun (p : Branch m T q₀) i => (p.exitMat i).adjugate) n k).map
        (coordHom x)).det ≠ 0,
      polyVertex σ hmate (branchFlags (q₀ := q₀) L G) n k =
        R₀⁻¹ • ((GeneralLinearGroup.mkOfDetNeZero _ hA : GL (Fin m) K) : Flag K m) := by
  refine ⟨projFrame (branchFlags L G (rootBranch m T q₀)), fun n k => ?_⟩
  have h0 : (rootBranch m T q₀).IsFramed L G x
      (projFrame (branchFlags L G (rootBranch m T q₀))) 0 := by
    have e : ((rootBranch m T q₀).exitMat 0).map (coordHom x) = 1 := by
      simp [Branch.exitMat, rootBranch, Matrix.map_one]
    refine ⟨by simp [e], ?_⟩
    simp only [zero_add, e]
    rw [show GeneralLinearGroup.mkOfDetNeZero (1 : Matrix (Fin m) (Fin m) K) (by simp) = 1 from
      Units.ext rfl, map_one, one_mul]
  simp only [polyVertex]
  split_ifs
  · exact exists_halfVertex_eq hmate hσ hG hgen hX hL hm n _ h0 k
  · exact exists_halfVertex_eq hmate hσ hG hgen hX hL hm n _
      (h0.next hmate hσ hG hgen hL hm) _

/-! ### Positivity -/

/-- A matrix is a frame of a flag. -/
def IsFrameOf (g : Matrix (Fin m) (Fin m) K) (H : Flag K m) : Prop :=
  ∃ A : GL (Fin m) K, (A : Matrix (Fin m) (Fin m) K) = g ∧ (A : Flag K m) = H

theorem IsFrameOf.scale {g : Matrix (Fin m) (Fin m) K} {H : Flag K m} (h : IsFrameOf g H)
    {s : ℕ → K} (hs : ∀ r, s r ≠ 0) : IsFrameOf (scaleCols g s) H := by
  obtain ⟨A, rfl, rfl⟩ := h
  have hd : (Matrix.diagonal fun r : Fin m => s (r + 1) / s r).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun r _ => div_ne_zero (hs _) (hs _)
  refine ⟨A * GeneralLinearGroup.mkOfDetNeZero _ hd, rfl, QuotientGroup.eq.2 ?_⟩
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact (HigherTeichmuller.borelUpper m K).inv_mem (Matrix.blockTriangular_diagonal _)

theorem IsFrameOf.twist {g : Matrix (Fin m) (Fin m) K} {H : Flag K m} (h : IsFrameOf g H) :
    IsFrameOf (twistFrame g) H :=
  h.scale fun r => pow_ne_zero _ (pow_ne_zero _ (by norm_num))

theorem twistFrame_twistFrame (g : Matrix (Fin m) (Fin m) K) : twistFrame (twistFrame g) = g := by
  simp only [twistFrame, scaleCols, pow_succ, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  rw [show (fun r : Fin m => ((-1 : K) ^ (m - 1)) ^ (r : ℕ) * (-1) ^ (m - 1) /
      ((-1) ^ (m - 1)) ^ (r : ℕ) * (((-1) ^ (m - 1)) ^ (r : ℕ) * (-1) ^ (m - 1) /
      ((-1) ^ (m - 1)) ^ (r : ℕ))) = fun _ => 1 from funext fun r => by
    have h : ((-1 : K) ^ (m - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    rw [← pow_mul, mul_comm, pow_mul]
    simp]
  simp

theorem exists_frames {H : Fin 3 → Flag K m} {U X W : Matrix (Fin m) (Fin m) K}
    (hU : IsFrameOf U (H 0)) (hX : IsFrameOf X (H 1)) (hW : IsFrameOf W (H 2)) :
    ∃ g : Fin 3 → GL (Fin m) K, (fun i => (g i : Matrix (Fin m) (Fin m) K)) = ![U, X, W] ∧
      ∀ i, (g i : Flag K m) = H i := by
  obtain ⟨A, rfl, hA⟩ := hU
  obtain ⟨B, rfl, hB⟩ := hX
  obtain ⟨C, rfl, hC⟩ := hW
  refine ⟨![A, B, C], ?_, fun i => ?_⟩
  · funext i; fin_cases i <;> rfl
  · match i with
    | 0 => exact hA
    | 1 => exact hB
    | 2 => exact hC

variable {Q : Set K}

variable (L G) (mate) in
/-- The flag at the far corner of the triangle before a branch, in the fibre at the base. -/
def backFlag (p : Branch m T q₀) : Flag K m :=
  (classTransport L.localSystem p.cls)⁻¹ •
    classTransport L.localSystem (T.faceClass (mate p.side).1 triangleCentre
      (triangleMid (mate p.side).2)) • G (mate p.side).1 ((mate p.side).2 + 2)

omit [T2Space M] in
theorem backFlag_next (p : Branch m T q₀) (b : Fin 3) :
    backFlag mate L G (p.next σ hmate b) = branchFlags L G p (b + 2) := by
  have hmm : mate (mate (p.side.1, p.side.2 + b)) = (p.side.1, p.side.2 + b) :=
    (hmate _).unique (hmate _).symm
  simp only [backFlag, branchFlags, Branch.next]
  rw [hmm, classTransport_cast, classTransport_trans, _root_.mul_inv_rev, mul_smul]
  congr 1
  rw [inv_smul_eq_iff, smul_smul, show p.side.2 + (b + 2) = p.side.2 + b + 2 by abel]
  congr 1
  exact ((congrArg _ (T.faceClass_trans p.side.1 _ _ _).symm).trans
    (classTransport_trans _ _ _))

include hmate hσ hG hgen hX hL in
theorem exists_posHalf (hQ : IsPositivePart Q) (hx : ∀ i, x i ∈ Q) (hm : 0 < m) {ε : K}
    (hε : ε ≠ 0) : ∀ (n : ℕ) (p : Branch m T q₀) (C A X : Matrix (Fin m) (Fin m) K),
      IsFrameOf C (branchFlags L G p 1) → IsFrameOf A (branchFlags L G p 0) →
      IsFrameOf X (backFlag mate L G p) → IsPosTriple Q ε C A X →
      ∃ g : ℕ → Matrix (Fin m) (Fin m) K, g 0 = C ∧ g (2 ^ n) = A ∧
        (∀ k ≤ 2 ^ n, IsFrameOf (g k) (halfVertex σ hmate (branchFlags L G) n p k)) ∧
        IsPosWindow Q ε g 0 (2 ^ n)
  | 0, p, C, A, X, hC, hA, hXf, _ => by
    refine ⟨fun k => if k = 0 then C else A, by simp, by simp, fun k _ => ?_, isPosWindow_succ 0⟩
    simp only [halfVertex]
    split_ifs <;> assumption
  | n + 1, p, C, A, X, hC, hA, hXf, hpar => by
    obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (branchFlags L G p 2)
    set V₀ := (t : Matrix (Fin m) (Fin m) K)
    have hV₀ : IsFrameOf V₀ (branchFlags L G p 2) := ⟨t, rfl, ht⟩
    obtain ⟨g₃, hg₃, hg₃'⟩ := exists_frames (H := branchFlags L G p) hA hC.twist hV₀
    have hgen₃ : IsGenericFrames ![A, twistFrame C, V₀] := by
      rw [← hg₃, isGenericFrames_iff, funext hg₃']
      exact isGenericTriple_branchFlags hgen p
    have hv : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m →
        frameVertexRatio ![A, twistFrame C, V₀] a b c ∈ Q := fun a b c ha hb hc hs => by
      rw [← hg₃, vertexCoordinate_side hgen hX p.side
        ((classTransport L.localSystem p.cls)⁻¹ * classTransport L.localSystem
          (T.faceClass p.side.1 triangleCentre (triangleMid p.side.2))) ha hb hc hs g₃ fun i => by
          rw [hg₃', branchFlags, mul_smul]]
      simp only [vertexVar]
      split_ifs
      exacts [hx _, hQ.one_mem]
    have he : ∀ a b, 1 ≤ a → 1 ≤ b → a + b = m →
        frameEdgeFraction A X (twistFrame C) V₀ a b ∈ Q := fun a b ha hb hs => by
      obtain ⟨B, rfl, hB⟩ := hXf
      have e := fun i => congrFun hg₃ i
      have := frameEdgeFraction_side (mate := mate) hmate hσ hG hL p.side
        (classTransport L.localSystem p.cls)⁻¹ ha hb hs ![g₃ 0, B, g₃ 1, g₃ 2]
        ((hg₃' 0).trans (by simp only [branchFlags, add_zero])) hB
        ((hg₃' 1).trans rfl) ((hg₃' 2).trans rfl)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
      rw [show (g₃ 0 : Matrix (Fin m) (Fin m) K) = A from e 0,
        show (g₃ 1 : Matrix (Fin m) (Fin m) K) = twistFrame C from e 1,
        show (g₃ 2 : Matrix (Fin m) (Fin m) K) = V₀ from e 2] at this
      rw [this]
      simp only [edgeVar]
      split_ifs
      exacts [hx _, hx _, hQ.one_mem]
    obtain ⟨s, hs0, hs, hext⟩ :=
      (hpar.rotate).exists_extend hQ hε hm hgen₃ hv he
    set D := twistFrame (scaleCols V₀ s)
    have hD : IsFrameOf D (branchFlags L G p 2) := (hV₀.scale hs).twist
    have hCDA : IsPosTriple Q ε C D A := by
      refine isPosTriple_twist_iff.1 (isPosTriple_twist_iff.1 ?_)
      simp only [D, twistFrame_twistFrame]
      exact hext
    obtain ⟨hn1, hn1'⟩ := isGlued_branchFlags (σ := σ) hmate hG p 1
    obtain ⟨hn2, hn2'⟩ := isGlued_branchFlags (σ := σ) hmate hG p 2
    obtain ⟨g₁, g₁0, g₁e, g₁f, g₁w⟩ := exists_posHalf hQ hx hm hε n (p.next σ hmate 1) C D A
      (by rw [hn1']; exact hC) (by rw [hn1]; exact hD) (by rw [backFlag_next hmate]; exact hA) hCDA
    obtain ⟨g₂, g₂0, g₂e, g₂f, g₂w⟩ := exists_posHalf hQ hx hm hε n (p.next σ hmate 2) D A
      (twistFrame C) (by rw [hn2']; exact hD) (by rw [hn2]; exact hA)
      (by rw [backFlag_next hmate]; exact hC.twist) hCDA.rotate
    refine ⟨fun k => if k ≤ 2 ^ n then g₁ k else g₂ (k - 2 ^ n), by simp [g₁0], ?_, ?_, ?_⟩
    · have := Nat.two_pow_pos n
      simp only [pow_succ, show ¬ 2 ^ n * 2 ≤ 2 ^ n by omega, if_false,
        show 2 ^ n * 2 - 2 ^ n = 2 ^ n by omega, g₂e]
    · intro k hk
      simp only [halfVertex]
      split_ifs with h
      · exact g₁f k h
      · exact g₂f _ (by rw [pow_succ] at hk; omega)
    · have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
      have h3 := Nat.two_pow_pos n
      refine IsPosWindow.merge hQ (v := 2 ^ n) (by omega) (by omega) ?_ ?_ ?_
      · intro i j k h1 hij hjk hk
        simp only [show i ≤ 2 ^ n by omega, show j ≤ 2 ^ n by omega, hk, if_true]
        exact g₁w i j k h1 hij hjk hk
      · intro i j k h1 hij hjk hk
        have e : ∀ r, 2 ^ n ≤ r → (if r ≤ 2 ^ n then g₁ r else g₂ (r - 2 ^ n)) = g₂ (r - 2 ^ n) :=
          fun r hr => by
            split_ifs with h'
            · obtain rfl : r = 2 ^ n := le_antisymm h' hr
              rw [g₁e, Nat.sub_self, g₂0]
            · rfl
        simp only [e i h1, e j (by omega), e k (by omega)]
        exact g₂w _ _ _ (Nat.zero_le _) (by omega) (by omega) (by omega)
      · simp only [Nat.zero_le, le_rfl, if_true, show ¬ 2 ^ (n + 1) ≤ 2 ^ n by omega, if_false,
          show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by omega, g₁0, g₁e, g₂e]
        exact hCDA

include hmate hσ hG hgen hX hL in
/-- **Positive frames around a polygon.** -/
theorem exists_posCycle (hQ : IsPositivePart Q) (hx : ∀ i, x i ∈ Q) (hm : 0 < m) (n : ℕ) :
    ∃ (ε : K) (g : ℕ → Matrix (Fin m) (Fin m) K), ε ≠ 0 ∧
      (∀ k ≤ 2 ^ (n + 1), IsFrameOf (g k) (polyVertex σ hmate (branchFlags (q₀ := q₀) L G) n k)) ∧
      ∀ i j k, i < j → j < k → k ≤ 2 ^ (n + 1) → k < i + 2 ^ (n + 1) →
        IsPosTriple Q ε (g i) (g j) (g k) := by
  set p := rootBranch m T q₀
  choose g hg using fun i => QuotientGroup.mk_surjective (branchFlags L G p i)
  have hgen₀ : IsGenericFrames
      ![(g 1 : Matrix (Fin m) (Fin m) K), (g 2 : Matrix (Fin m) (Fin m) K), g 0] := by
    have e : (fun i => (g (1 + i) : Matrix (Fin m) (Fin m) K)) =
        ![(g 1 : Matrix (Fin m) (Fin m) K), (g 2 : Matrix (Fin m) (Fin m) K), g 0] := by
      funext i; fin_cases i <;> rfl
    rw [← e, isGenericFrames_iff, funext fun i => hg (1 + i)]
    exact (isGenericTriple_branchFlags hgen p).rotate 1
  have hv : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m →
      frameVertexRatio ![(g 1 : Matrix (Fin m) (Fin m) K), (g 2 : Matrix (Fin m) (Fin m) K), g 0]
        a b c ∈ Q := fun a b c ha hb hc hs => by
    have e : (fun i => (g (1 + i) : Matrix (Fin m) (Fin m) K)) =
        ![(g 1 : Matrix (Fin m) (Fin m) K), (g 2 : Matrix (Fin m) (Fin m) K), g 0] := by
      funext i; fin_cases i <;> rfl
    rw [← e, vertexCoordinate_side hgen hX (p.side.1, p.side.2 + 1)
      ((classTransport L.localSystem p.cls)⁻¹ * classTransport L.localSystem
        (T.faceClass p.side.1 triangleCentre (triangleMid p.side.2))) ha hb hc hs
      (fun i => g (1 + i)) fun i => by rw [hg, branchFlags, mul_smul, add_assoc]]
    simp only [vertexVar]
    split_ifs
    exacts [hx _, hQ.one_mem]
  obtain ⟨ε, t, r, u, hε, ⟨ht0, ht⟩, ⟨hr0, hr⟩, ⟨hu0, hu⟩, hpos⟩ :=
    exists_posTriple hQ hm hgen₀ hv
  set C := scaleCols (g 1 : Matrix (Fin m) (Fin m) K) t
  set D := scaleCols (g 2 : Matrix (Fin m) (Fin m) K) r
  set A := scaleCols (g 0 : Matrix (Fin m) (Fin m) K) u
  have hC : IsFrameOf C (branchFlags L G p 1) := IsFrameOf.scale ⟨g 1, rfl, hg 1⟩ ht
  have hD : IsFrameOf D (branchFlags L G p 2) := IsFrameOf.scale ⟨g 2, rfl, hg 2⟩ hr
  have hA : IsFrameOf A (branchFlags L G p 0) := IsFrameOf.scale ⟨g 0, rfl, hg 0⟩ hu
  obtain ⟨hb0, hb1⟩ := isGlued_branchFlags (σ := σ) hmate hG p 0
  obtain ⟨g₂, g₂0, g₂e, g₂f, g₂w⟩ := exists_posHalf hmate hσ hG hgen hX hL hQ hx hm hε n
    (p.next σ hmate 0) A (twistFrame C) (twistFrame D) (by rw [hb1]; exact hA)
    (by rw [hb0]; exact hC.twist) (by rw [backFlag_next hmate]; exact hD.twist)
    hpos.rotate.rotate
  -- the half on the side of the first branch
  obtain ⟨g₁, g₁0, g₁e, g₁f, g₁w⟩ : ∃ g₁ : ℕ → Matrix (Fin m) (Fin m) K, g₁ 0 = C ∧
      g₁ (2 ^ n) = A ∧
      (∀ k ≤ 2 ^ n, IsFrameOf (g₁ k) (halfVertex σ hmate (branchFlags L G) n p k)) ∧
      IsPosWindow Q ε g₁ 0 (2 ^ n) := by
    cases n with
    | zero =>
      refine ⟨fun k => if k = 0 then C else A, by simp, by simp, fun k _ => ?_, isPosWindow_succ 0⟩
      simp only [halfVertex]
      split_ifs <;> assumption
    | succ n =>
      obtain ⟨hn1, hn1'⟩ := isGlued_branchFlags (σ := σ) hmate hG p 1
      obtain ⟨hn2, hn2'⟩ := isGlued_branchFlags (σ := σ) hmate hG p 2
      obtain ⟨h₁, h₁0, h₁e, h₁f, h₁w⟩ := exists_posHalf hmate hσ hG hgen hX hL hQ hx hm hε n
        (p.next σ hmate 1) C D A (by rw [hn1']; exact hC) (by rw [hn1]; exact hD)
        (by rw [backFlag_next hmate]; exact hA) hpos
      obtain ⟨h₂, h₂0, h₂e, h₂f, h₂w⟩ := exists_posHalf hmate hσ hG hgen hX hL hQ hx hm hε n
        (p.next σ hmate 2) D A (twistFrame C) (by rw [hn2']; exact hD) (by rw [hn2]; exact hA)
        (by rw [backFlag_next hmate]; exact hC.twist) hpos.rotate
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
      have h3 := Nat.two_pow_pos n
      have e : ∀ r, 2 ^ n ≤ r → (if r ≤ 2 ^ n then h₁ r else h₂ (r - 2 ^ n)) = h₂ (r - 2 ^ n) :=
        fun r hr => by
          split_ifs with h'
          · obtain rfl : r = 2 ^ n := le_antisymm h' hr
            rw [h₁e, Nat.sub_self, h₂0]
          · rfl
      refine ⟨fun k => if k ≤ 2 ^ n then h₁ k else h₂ (k - 2 ^ n), by simp [h₁0], ?_, ?_, ?_⟩
      · simp only [show ¬ 2 ^ (n + 1) ≤ 2 ^ n by omega, if_false,
          show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by omega, h₂e]
      · intro k hk
        simp only [halfVertex]
        split_ifs with h
        · exact h₁f k h
        · exact h₂f _ (by omega)
      · refine IsPosWindow.merge hQ (v := 2 ^ n) (by omega) (by omega) ?_ ?_ ?_
        · intro i j k h1 hij hjk hk
          simp only [show i ≤ 2 ^ n by omega, show j ≤ 2 ^ n by omega, hk, if_true]
          exact h₁w i j k h1 hij hjk hk
        · intro i j k h1 hij hjk hk
          simp only [e i h1, e j (by omega), e k (by omega)]
          exact h₂w _ _ _ (Nat.zero_le _) (by omega) (by omega) (by omega)
        · simp only [Nat.zero_le, if_true, show ¬ 2 ^ (n + 1) ≤ 2 ^ n by omega, if_false,
            show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by omega, h₁0, h₂e, le_rfl, h₁e]
          exact hpos
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
  have h3 := Nat.two_pow_pos n
  let gg : ℕ → Matrix (Fin m) (Fin m) K := fun k =>
    if k ≤ 2 ^ n then g₁ k else g₂ (k - 2 ^ n)
  have e : ∀ r, 2 ^ n ≤ r → gg r = g₂ (r - 2 ^ n) := fun r hr => by
    simp only [gg]
    split_ifs with h'
    · obtain rfl : r = 2 ^ n := le_antisymm h' hr
      rw [g₁e, Nat.sub_self, g₂0]
    · rfl
  refine ⟨ε, gg, hε, fun k hk => ?_, IsPosWindow.close hQ (a := 2 ^ n) h3 ?_ ?_ ?_⟩
  · simp only [polyVertex, gg]
    split_ifs with h
    · exact g₁f k h
    · exact g₂f _ (by omega)
  · rw [e _ (by omega), show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by omega, g₂e]
    simp [gg, g₁0]
  · intro i j k h1 hij hjk hk
    simp only [gg, show i ≤ 2 ^ n by omega, show j ≤ 2 ^ n by omega, hk, if_true]
    exact g₁w i j k h1 hij hjk hk
  · intro i j k h1 hij hjk hk
    rw [e i h1, e j (by omega), e k (by omega)]
    exact g₂w _ _ _ (Nat.zero_le _) (by omega) (by omega) (by omega)

end FockGoncharov
