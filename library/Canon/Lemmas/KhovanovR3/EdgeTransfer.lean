/-
Comparing edges of two cubes of circles through common points.
-/
import Canon.Lemmas.Khovanov.CurlCube

/-!
# Comparing edges of two cubes of circles through common points

In a cube of circles (see `Canon.Lemmas.Khovanov.BigonCube`) the incidence number along an edge
is a structure constant of a product or of a coproduct, according to whether the edge merges two
circles or splits one, and it is read off from the circles through the two marked points of the
crossing that changes.  This file shows that the number depends only on the way the circles at
the two ends of the edge partition a set of points that meets every circle: if two edges, possibly
of two different cubes and at crossings with unrelated marked points, induce the same partitions
of a common set of points at both ends, then they have the same incidence numbers on generators
whose labels agree on the common points.

## Main definitions and results

* `KhovanovR3.Matches`: two assignments of circles to points induce the same partition of a
  common set of points that meets every circle.
* `KhovanovR3.edgeValue`: the unsigned coefficient of an edge, in a commutative ring.
* `KhovanovR3.edgeValue_eq_of_matches`, `KhovanovR3.edgeCoeff_eq_of_matches`: equality of the
  unsigned coefficients of two edges.
* `KhovanovR3.GenMatches`: two generators of two cubes correspond: the circles of their states
  match and their labels agree on the common points.
* `KhovanovR3.inc_eq_of_genMatches`: equality of the incidence numbers of two edges.
* `KhovanovR3.Matches.exists_gen`, `KhovanovR3.GenMatches.unique_right`: transport of generators.
-/

namespace KhovanovR3

open Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes

variable {Λ : Type*} [CommRing Λ]

section Partition

variable {X X' X'' Y A A' A'' : Type*}

/-- The maps `f` and `f'`, which send the points of two sets `X` and `X'` to their circles, match
along the common points `Y`: every circle of either passes through a common point, and two
common points lie on one circle of `f` exactly when they lie on one circle of `f'`. -/
structure Matches (φ : Y → X) (φ' : Y → X') (f : X → A) (f' : X' → A') : Prop where
  cover : ∀ x, ∃ y, f x = f (φ y)
  cover' : ∀ x, ∃ y, f' x = f' (φ' y)
  iff : ∀ y₁ y₂, f (φ y₁) = f (φ y₂) ↔ f' (φ' y₁) = f' (φ' y₂)

variable {φ : Y → X} {φ' : Y → X'} {φ'' : Y → X''} {f : X → A} {f' : X' → A'} {f'' : X'' → A''}

/-- Matching is symmetric. -/
theorem Matches.symm (h : Matches φ φ' f f') : Matches φ' φ f' f :=
  ⟨h.cover', h.cover, fun y₁ y₂ => (h.iff y₁ y₂).symm⟩

/-- Matching is transitive. -/
theorem Matches.trans (h : Matches φ φ' f f') (h' : Matches φ' φ'' f' f'') :
    Matches φ φ'' f f'' :=
  ⟨h.cover, h'.cover', fun y₁ y₂ => (h.iff y₁ y₂).trans (h'.iff y₁ y₂)⟩

/-- Labels of circles can be carried over along a matching. -/
theorem Matches.exists_label (h : Matches φ φ' f f') (hf' : Surjective f') (ℓ : A → Bool) :
    ∃ ℓ' : A' → Bool, ∀ y, ℓ' (f' (φ' y)) = ℓ (f (φ y)) := by
  classical
  have hex : ∀ C : A', ∃ y, f' (φ' y) = C := by
    intro C
    obtain ⟨x, rfl⟩ := hf' C
    obtain ⟨y, hy⟩ := h.cover' x
    exact ⟨y, hy.symm⟩
  refine ⟨fun C => ℓ (f (φ (Classical.choose (hex C)))), fun y => ?_⟩
  show ℓ (f (φ (Classical.choose (hex (f' (φ' y)))))) = ℓ (f (φ y))
  congr 1
  exact (h.iff _ _).2 (Classical.choose_spec (hex (f' (φ' y))))

/-- Two labellings that agree on the circles through the common points are equal. -/
theorem Matches.label_ext (h : Matches φ φ' f f') (hf' : Surjective f') {ℓ₁ ℓ₂ : A' → Bool}
    (h12 : ∀ y, ℓ₁ (f' (φ' y)) = ℓ₂ (f' (φ' y))) : ℓ₁ = ℓ₂ := by
  funext C
  obtain ⟨x, rfl⟩ := hf' C
  obtain ⟨y, hy⟩ := h.cover' x
  rw [hy, h12]

end Partition

section Value

variable {X A B : Type*} [Fintype X] [DecidableEq A]

/-- The unsigned coefficient of an edge of a cube of circles from the labelling `ℓ` to the
labelling `ℓ'`, for structure constants with values in a commutative ring: zero unless the labels
agree away from the crossing, and otherwise the structure constant of the split or of the merge
at the two marked points. -/
def edgeValue (f : X → A) (g : X → B) (p q : X) (m Δ : Bool → Bool → Bool → Λ)
    (ℓ : A → Bool) (ℓ' : B → Bool) : Λ :=
  if ∀ z : X, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z) then
    (if f p = f q then Δ (ℓ (f p)) (ℓ' (g p)) (ℓ' (g q))
      else m (ℓ (f p)) (ℓ (f q)) (ℓ' (g p)))
  else 0

end Value

section Edge

variable {X X' Y A A' B B' : Type*} [Fintype X] [Fintype X'] [DecidableEq A] [DecidableEq A']
  {f : X → A} {g : X → B} {p q : X} {f' : X' → A'} {g' : X' → B'} {p' q' : X'}
  {φ : Y → X} {φ' : Y → X'}

/-- **Comparison of two edges.**  Let two edges, with circles `f`, `g` and `f'`, `g'` at their
ends, each merge two circles or split one, and let the circles at the sources and at the targets
match along a common set of points.  If the structure constants `m` and `Δ` are symmetric, the
two edges have the same coefficient on labellings that agree on the common points, whatever the
marked points of the two crossings are. -/
theorem edgeValue_eq_of_matches (h : MergeOrSplit f g p q) (h' : MergeOrSplit f' g' p' q')
    (hf : Matches φ φ' f f') (hg : Matches φ φ' g g') {m Δ : Bool → Bool → Bool → Λ}
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b)
    {ℓ : A → Bool} {ℓ₁ : B → Bool} {ℓ' : A' → Bool} {ℓ₁' : B' → Bool}
    (hℓ : ∀ y, ℓ' (f' (φ' y)) = ℓ (f (φ y))) (hℓ₁ : ∀ y, ℓ₁' (g' (φ' y)) = ℓ₁ (g (φ y))) :
    edgeValue f' g' p' q' m Δ ℓ' ℓ₁' = edgeValue f g p q m Δ ℓ ℓ₁ := by
  unfold edgeValue
  rcases h with hr | hr
  · -- the edge merges the circles through `p` and `q`
    obtain ⟨yp, hyp⟩ := hf.cover p
    obtain ⟨yq, hyq⟩ := hf.cover q
    have hne : f (φ yp) ≠ f (φ yq) := by
      rw [← hyp, ← hyq]
      exact hr.1
    have hgeq : g (φ yp) = g (φ yq) := by
      rw [← hr.of_fine_eq hyp, ← hr.of_fine_eq hyq]
      exact hr.2.1
    have hne' : f' (φ' yp) ≠ f' (φ' yq) := fun e => hne ((hf.iff _ _).2 e)
    have hgeq' : g' (φ' yp) = g' (φ' yq) := (hg.iff _ _).1 hgeq
    have hr' : Refines f' g' p' q' := by
      rcases h' with hr' | hr'
      · exact hr'
      · exact absurd (hr'.of_fine_eq hgeq') hne'
    have hcase : (f' p' = f' (φ' yp) ∧ f' q' = f' (φ' yq)) ∨
        (f' p' = f' (φ' yq) ∧ f' q' = f' (φ' yp)) := by
      rcases (hr'.2.2 _ _).1 hgeq' with e | ⟨e1, e2⟩
      · exact absurd e hne'
      · rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
        · exact absurd (e1.trans e2.symm) hne'
        · exact Or.inl ⟨e1.symm, e2.symm⟩
        · exact Or.inr ⟨e2.symm, e1.symm⟩
        · exact absurd (e1.trans e2.symm) hne'
    have hagr : (∀ z, f z ≠ f p → f z ≠ f q → ℓ₁ (g z) = ℓ (f z)) ↔
        ∀ y, f (φ y) ≠ f (φ yp) → f (φ y) ≠ f (φ yq) → ℓ₁ (g (φ y)) = ℓ (f (φ y)) := by
      constructor
      · intro H y h1 h2
        exact H (φ y) (by rwa [hyp]) (by rwa [hyq])
      · intro H z h1 h2
        obtain ⟨y, hy⟩ := hf.cover z
        rw [hr.of_fine_eq hy, hy]
        exact H y (by rw [← hy, ← hyp]; exact h1) (by rw [← hy, ← hyq]; exact h2)
    have hagr' : (∀ z, f' z ≠ f' p' → f' z ≠ f' q' → ℓ₁' (g' z) = ℓ' (f' z)) ↔
        ∀ y, f' (φ' y) ≠ f' (φ' yp) → f' (φ' y) ≠ f' (φ' yq) →
          ℓ₁' (g' (φ' y)) = ℓ' (f' (φ' y)) := by
      constructor
      · intro H y h1 h2
        rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact H (φ' y) (by rwa [e1]) (by rwa [e2])
        · exact H (φ' y) (by rwa [e1]) (by rwa [e2])
      · intro H z h1 h2
        obtain ⟨y, hy⟩ := hf.cover' z
        rw [hr'.of_fine_eq hy, hy]
        rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact H y (by rw [← hy, ← e1]; exact h1) (by rw [← hy, ← e2]; exact h2)
        · exact H y (by rw [← hy, ← e2]; exact h2) (by rw [← hy, ← e1]; exact h1)
    have hiff : (∀ z, f' z ≠ f' p' → f' z ≠ f' q' → ℓ₁' (g' z) = ℓ' (f' z)) ↔
        (∀ z, f z ≠ f p → f z ≠ f q → ℓ₁ (g z) = ℓ (f z)) := by
      rw [hagr, hagr']
      refine forall_congr' fun y => ?_
      rw [hℓ, hℓ₁]
      exact imp_congr (hf.iff y yp).not.symm (imp_congr (hf.iff y yq).not.symm Iff.rfl)
    have hval : m (ℓ' (f' p')) (ℓ' (f' q')) (ℓ₁' (g' p')) = m (ℓ (f p)) (ℓ (f q)) (ℓ₁ (g p)) := by
      rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2, hr'.of_fine_eq e1, hℓ, hℓ, hℓ₁, ← hyp, ← hyq, ← hr.of_fine_eq hyp]
      · rw [e1, e2, hr'.of_fine_eq e1, hℓ, hℓ, hℓ₁, hm, ← hyp, ← hyq, ← hr.of_fine_eq hyq,
          ← hr.2.1]
    by_cases hA : ∀ z, f z ≠ f p → f z ≠ f q → ℓ₁ (g z) = ℓ (f z)
    · rw [if_pos hA, if_pos (hiff.2 hA), if_neg hr.1, if_neg hr'.1, hval]
    · rw [if_neg hA, if_neg (fun h => hA (hiff.1 h))]
  · -- the edge splits the circle through `p` and `q`
    obtain ⟨yp, hyp⟩ := hg.cover p
    obtain ⟨yq, hyq⟩ := hg.cover q
    have hne : g (φ yp) ≠ g (φ yq) := by
      rw [← hyp, ← hyq]
      exact hr.1
    have hfeq : f (φ yp) = f (φ yq) := by
      rw [← hr.of_fine_eq hyp, ← hr.of_fine_eq hyq]
      exact hr.2.1
    have hne' : g' (φ' yp) ≠ g' (φ' yq) := fun e => hne ((hg.iff _ _).2 e)
    have hfeq' : f' (φ' yp) = f' (φ' yq) := (hf.iff _ _).1 hfeq
    have hr' : Refines g' f' p' q' := by
      rcases h' with hr' | hr'
      · exact absurd (hr'.of_fine_eq hfeq') hne'
      · exact hr'
    have hcase : (g' p' = g' (φ' yp) ∧ g' q' = g' (φ' yq)) ∨
        (g' p' = g' (φ' yq) ∧ g' q' = g' (φ' yp)) := by
      rcases (hr'.2.2 _ _).1 hfeq' with e | ⟨e1, e2⟩
      · exact absurd e hne'
      · rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
        · exact absurd (e1.trans e2.symm) hne'
        · exact Or.inl ⟨e1.symm, e2.symm⟩
        · exact Or.inr ⟨e2.symm, e1.symm⟩
        · exact absurd (e1.trans e2.symm) hne'
    have hfp : f p = f (φ yp) := hr.of_fine_eq hyp
    have hfp' : f' p' = f' (φ' yp) := by
      rcases hcase with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact hr'.of_fine_eq e1
      · exact (hr'.of_fine_eq e1).trans hfeq'.symm
    have hagr : (∀ z, f z ≠ f p → f z ≠ f q → ℓ₁ (g z) = ℓ (f z)) ↔
        ∀ y, f (φ y) ≠ f (φ yp) → ℓ₁ (g (φ y)) = ℓ (f (φ y)) := by
      constructor
      · intro H y h1
        exact H (φ y) (by rwa [hfp]) (by rwa [← hr.2.1, hfp])
      · intro H z h1 _
        obtain ⟨y, hy⟩ := hg.cover z
        rw [hy, hr.of_fine_eq hy]
        exact H y (by rw [← hr.of_fine_eq hy, ← hfp]; exact h1)
    have hagr' : (∀ z, f' z ≠ f' p' → f' z ≠ f' q' → ℓ₁' (g' z) = ℓ' (f' z)) ↔
        ∀ y, f' (φ' y) ≠ f' (φ' yp) → ℓ₁' (g' (φ' y)) = ℓ' (f' (φ' y)) := by
      constructor
      · intro H y h1
        exact H (φ' y) (by rwa [hfp']) (by rwa [← hr'.2.1, hfp'])
      · intro H z h1 _
        obtain ⟨y, hy⟩ := hg.cover' z
        rw [hy, hr'.of_fine_eq hy]
        exact H y (by rw [← hr'.of_fine_eq hy, ← hfp']; exact h1)
    have hiff : (∀ z, f' z ≠ f' p' → f' z ≠ f' q' → ℓ₁' (g' z) = ℓ' (f' z)) ↔
        (∀ z, f z ≠ f p → f z ≠ f q → ℓ₁ (g z) = ℓ (f z)) := by
      rw [hagr, hagr']
      refine forall_congr' fun y => ?_
      rw [hℓ, hℓ₁]
      exact imp_congr (hf.iff y yp).not.symm Iff.rfl
    have hval : Δ (ℓ' (f' p')) (ℓ₁' (g' p')) (ℓ₁' (g' q')) =
        Δ (ℓ (f p)) (ℓ₁ (g p)) (ℓ₁ (g q)) := by
      rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [hfp', e1, e2, hℓ, hℓ₁, hℓ₁, ← hfp, ← hyp, ← hyq]
      · rw [hfp', e1, e2, hℓ, hℓ₁, hℓ₁, hΔ, ← hfp, ← hyp, ← hyq]
    by_cases hA : ∀ z, f z ≠ f p → f z ≠ f q → ℓ₁ (g z) = ℓ (f z)
    · rw [if_pos hA, if_pos (hiff.2 hA), if_pos hr.2.1, if_pos hr'.2.1, hval]
    · rw [if_neg hA, if_neg (fun h => hA (hiff.1 h))]

/-- The integer case of `KhovanovR3.edgeValue_eq_of_matches`, for the coefficients
`KhovanovB.CubeCommutes.edgeCoeff`. -/
theorem edgeCoeff_eq_of_matches (h : MergeOrSplit f g p q) (h' : MergeOrSplit f' g' p' q')
    (hf : Matches φ φ' f f') (hg : Matches φ φ' g g') {m Δ : Bool → Bool → Bool → ℤ}
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b)
    {ℓ : A → Bool} {ℓ₁ : B → Bool} {ℓ' : A' → Bool} {ℓ₁' : B' → Bool}
    (hℓ : ∀ y, ℓ' (f' (φ' y)) = ℓ (f (φ y))) (hℓ₁ : ∀ y, ℓ₁' (g' (φ' y)) = ℓ₁ (g (φ y))) :
    edgeCoeff f' g' p' q' m Δ ℓ' ℓ₁' = edgeCoeff f g p q m Δ ℓ ℓ₁ :=
  edgeValue_eq_of_matches h h' hf hg hm hΔ hℓ hℓ₁

end Edge

section Cube

variable {ι ι' X X' Y : Type*} [DecidableEq ι] [DecidableEq ι'] [Fintype X] [Fintype X']
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {m Δ : Bool → Bool → Bool → Λ} {sgn : (ι → Bool) → ι → Λ} {sgn' : (ι' → Bool) → ι' → Λ}
  {inc : Gen Circ → Gen Circ → Λ} {inc' : Gen Circ' → Gen Circ' → Λ}
  {φ : Y → X} {φ' : Y → X'}

omit [Fintype X'] [DecidableEq ι'] [∀ s, DecidableEq (Circ' s)] in
/-- Along an edge of the cube an incidence function is the sign of the edge times the unsigned
coefficient of the edge. -/
theorem eq_edgeValue (hI : IsCubeIncidence circ p q m Δ sgn inc) {x y : Gen Circ} {c : ι}
    (hc : x.1 c = false) (hy : y.1 = update x.1 c true) :
    inc x y = sgn x.1 c * edgeValue (circ x.1) (circ y.1) (p c) (q c) m Δ x.2 y.2 := by
  unfold edgeValue
  by_cases hag : Agree circ p q x y c
  · have hag' : ∀ z, circ x.1 z ≠ circ x.1 (p c) → circ x.1 z ≠ circ x.1 (q c) →
        y.2 (circ y.1 z) = x.2 (circ x.1 z) := hag
    rw [if_pos hag']
    by_cases hpq : circ x.1 (p c) = circ x.1 (q c)
    · rw [if_pos hpq]
      exact hI.split x y c hc hy hag hpq
    · rw [if_neg hpq]
      exact hI.merge x y c hc hy hag hpq
  · have hag' : ¬ ∀ z, circ x.1 z ≠ circ x.1 (p c) → circ x.1 z ≠ circ x.1 (q c) →
        y.2 (circ y.1 z) = x.2 (circ x.1 z) := hag
    rw [if_neg hag', mul_zero]
    exact hI.of_not_agree x y c hc hy hag

/-- The generator `x'` of the second cube corresponds to the generator `x` of the first: the
circles of their states match along the common points, and `x'` labels the circle through a
common point as `x` does. -/
def GenMatches (φ : Y → X) (φ' : Y → X') (circ : ∀ s, X → Circ s) (circ' : ∀ s, X' → Circ' s)
    (x : Gen Circ) (x' : Gen Circ') : Prop :=
  Matches φ φ' (circ x.1) (circ' x'.1) ∧ ∀ y, x'.2 (circ' x'.1 (φ' y)) = x.2 (circ x.1 (φ y))

omit [DecidableEq ι] [DecidableEq ι'] [Fintype X] [Fintype X'] [∀ s, DecidableEq (Circ s)]
  [∀ s, DecidableEq (Circ' s)] in
/-- Correspondence of generators is symmetric. -/
theorem GenMatches.symm {x : Gen Circ} {x' : Gen Circ'} (h : GenMatches φ φ' circ circ' x x') :
    GenMatches φ' φ circ' circ x' x :=
  ⟨h.1.symm, fun y => (h.2 y).symm⟩

omit [DecidableEq ι] [DecidableEq ι'] [Fintype X] [Fintype X'] [∀ s, DecidableEq (Circ s)]
  [∀ s, DecidableEq (Circ' s)] in
/-- A generator has a corresponding generator over every state whose circles match its own. -/
theorem Matches.exists_gen (hsurj' : ∀ s, Surjective (circ' s)) (x : Gen Circ) {t : ι' → Bool}
    (h : Matches φ φ' (circ x.1) (circ' t)) :
    ∃ x' : Gen Circ', x'.1 = t ∧ GenMatches φ φ' circ circ' x x' := by
  obtain ⟨ℓ', hℓ'⟩ := h.exists_label (hsurj' t) x.2
  exact ⟨⟨t, ℓ'⟩, rfl, h, hℓ'⟩

omit [DecidableEq ι] [DecidableEq ι'] [Fintype X] [Fintype X'] [∀ s, DecidableEq (Circ s)]
  [∀ s, DecidableEq (Circ' s)] in
/-- Two generators over the same state that correspond to the same generator are equal. -/
theorem GenMatches.unique_right (hsurj' : ∀ s, Surjective (circ' s)) {x : Gen Circ}
    {x' x'' : Gen Circ'} (h' : GenMatches φ φ' circ circ' x x')
    (h'' : GenMatches φ φ' circ circ' x x'') (hst : x'.1 = x''.1) : x' = x'' := by
  obtain ⟨s', L'⟩ := x'
  obtain ⟨s'', L''⟩ := x''
  dsimp only at hst
  subst hst
  congr
  exact h'.1.label_ext (hsurj' s') fun y => (h'.2 y).trans (h''.2 y).symm

/-- **Comparison of the incidence numbers of two edges.**  Let `x → y` be an edge at the
crossing `c` of one cube and `x' → y'` an edge at the crossing `c'` of another cube, both
merging two circles or splitting one and carrying the same sign.  If `x'` corresponds to `x` and
`y'` to `y` along a common set of points, and the structure constants are symmetric, the two
incidence numbers are equal. -/
theorem inc_eq_of_genMatches (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b)
    {x y : Gen Circ} {x' y' : Gen Circ'} {c : ι} {c' : ι'}
    (hc : x.1 c = false) (hy : y.1 = update x.1 c true)
    (hc' : x'.1 c' = false) (hy' : y'.1 = update x'.1 c' true)
    (hms : MergeOrSplit (circ x.1) (circ (update x.1 c true)) (p c) (q c))
    (hms' : MergeOrSplit (circ' x'.1) (circ' (update x'.1 c' true)) (p' c') (q' c'))
    (hx : GenMatches φ φ' circ circ' x x') (hyy : GenMatches φ φ' circ circ' y y')
    (hsgn : sgn' x'.1 c' = sgn x.1 c) : inc' x' y' = inc x y := by
  rw [eq_edgeValue hI hc hy, eq_edgeValue hI' hc' hy', hsgn]
  obtain ⟨sy, ly⟩ := y
  obtain ⟨sy', ly'⟩ := y'
  dsimp only at hy hy'
  subst hy
  subst hy'
  congr 1
  exact edgeValue_eq_of_matches hms hms' hx.1 hyy.1 hm hΔ hx.2 hyy.2

/-- Along an edge of the cube an incidence function with integer values is the sign of the edge
times the coefficient `KhovanovB.CubeCommutes.edgeCoeff` of the edge. -/
theorem eq_edgeCoeff {m Δ : Bool → Bool → Bool → ℤ} {sgn : (ι → Bool) → ι → ℤ}
    {inc : Gen Circ → Gen Circ → ℤ} (hI : IsCubeIncidence circ p q m Δ sgn inc) {x y : Gen Circ}
    {c : ι} (hc : x.1 c = false) (hy : y.1 = update x.1 c true) :
    inc x y = sgn x.1 c * edgeCoeff (circ x.1) (circ y.1) (p c) (q c) m Δ x.2 y.2 :=
  eq_edgeValue hI hc hy

end Cube

end KhovanovR3
