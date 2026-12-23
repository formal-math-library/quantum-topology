/-
Lemmas only: flipping squares of the sheets in the order of a tongue keeps exactness.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.Fan
import Canon.Lemmas.Grid.CubicalTiles.ExactSides

/-!
# Flips keep exactness

A tongue is pushed into a sheet by reversing, one after the other, the orientations of squares.
Reversing one square keeps the exactness on the cubes if its new negative cube reaches, round one
of its ends, a negative side of another square and if a fan at one of its even corners keeps its
old negative cube apart (`FloerLinks.exists_isCubeCoboundary_update`).
-/

open Grid.Cubical

namespace FloerLinks

variable {lo hi : Vertex} {sheets : Set Square} {neg : Square → Bool} {s₀ : Square}

/-- Every function on the squares that is round every odd vertex a coboundary, the squares of the
sheets seen from their negative sides, is one globally. -/
def IsCubeExact (lo hi : Vertex) (sheets : Set Square) (neg : Square → Bool) : Prop :=
  ∀ A : Square → ℚ,
    (∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
      IsCubeCoboundary lo hi sheets neg A u fun s => s.IsRowEnd b) →
    ∃ G : Vertex → ℚ, IsCubeCoboundary lo hi sheets neg A G fun _ => True

/-- The cube that becomes negative when the square is flipped reaches, round an end of it, the
negative side of another square. -/
def IsFlipJoined (lo hi : Vertex) (sheets : Set Square) (neg : Square → Bool) (s₀ : Square) :
    Prop :=
  ∃ b t, s₀.IsRowEnd b ∧ t ∈ sheets ∧ t ≠ s₀ ∧ t.IsRowEnd b ∧
    Relation.ReflTransGen (Joined lo hi sheets b) (s₀.cubeOn (!neg s₀)) (t.cubeOn (neg t))

/-- The square may be flipped: it is joined to a negative side and has a fan. -/
def IsFlippable (lo hi : Vertex) (sheets : Set Square) (neg : Square → Bool) (s₀ : Square) :
    Prop :=
  s₀ ∈ sheets ∧ IsFlipJoined lo hi sheets neg s₀ ∧ ∃ a Z, IsFan lo hi sheets neg s₀ a Z

/-- **Flipping one square keeps exactness.** -/
theorem exists_isCubeCoboundary_update (hinner : ∀ s ∈ sheets, s.IsInner lo hi)
    (hflip : IsFlippable lo hi sheets neg s₀)
    (hexact : IsCubeExact lo hi sheets neg)
    {neg' : Square → Bool} (h₀ : neg' s₀ = !neg s₀)
    (hother : ∀ t ∈ sheets, t ≠ s₀ → neg' t = neg t) {A : Square → ℚ}
    (hA : ∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
      IsCubeCoboundary lo hi sheets neg' A u fun s => s.IsRowEnd b) :
    ∃ G : Vertex → ℚ, IsCubeCoboundary lo hi sheets neg' A G fun _ => True := by

  obtain ⟨hs₀, ⟨b, t, hb, ht, hne, htb, hchain⟩, a, Z, hfan⟩ := hflip
  choose! u hu using hA
  obtain ⟨-, -, l₁, l₂⟩ := s₀.level_ends
  have hl : b.level % 2 = 1 := by rcases hb with rfl | rfl <;> assumption
  have heq := hfan.potential_eq hinner hs₀ hother hu
  set A₀ : Square → ℚ := Function.update A s₀ (u s₀.rowStart (s₀.cubeOn (neg s₀))) with hA₀
  have hA₀ne : ∀ s, s ≠ s₀ → A₀ s = A s := fun s h => Function.update_of_ne h _ _
  have hloc : ∀ v : Vertex, v.level % 2 = 1 →
      IsCubeCoboundary lo hi sheets neg A₀ (u v) fun s => s.IsRowEnd v := by
    intro v hv s hs hsv
    refine ⟨fun hns => ?_, fun hs' => ?_⟩
    · rw [hA₀ne s (ne_of_mem_of_not_mem hs₀ hns).symm]
      exact (hu v hv s hs hsv).1 hns
    · rcases eq_or_ne s s₀ with rfl | h
      · rw [hA₀, Function.update_self]
        rcases hsv with rfl | rfl
        exacts [rfl, heq.symm]
      · rw [hA₀ne s h, (hu v hv s hs hsv).2 hs', hother s hs' h]
  obtain ⟨G, hG⟩ := hexact A₀ fun v hv => ⟨u v, hloc v hv⟩
  have hconst : ∀ {c d}, Relation.ReflTransGen (Joined lo hi sheets b) c d →
      G c - u b c = G d - u b d := by
    intro c d hr
    induction hr with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨r, hr, hrin, hrb, up, rfl, rfl⟩ := h
      have h₁ := (hG r hrin trivial).1 hr
      have h₂ := (hloc b hl r hrin hrb).1 hr
      cases up <;> simp only [Bool.not_true, Bool.not_false] at * <;> linarith
  have hnew : A s₀ = G (s₀.cubeOn (!neg s₀)) := by
    have h₁ := (hG t (hinner t ht) trivial).2 ht
    have h₂ := (hloc b hl t (hinner t ht) htb).2 ht
    have h₃ := (hu b hl s₀ (hinner s₀ hs₀) hb).2 hs₀
    rw [h₀] at h₃
    have h₄ := hconst hchain
    linarith
  refine ⟨G, fun s hs _ => ⟨fun hns => ?_, fun hs' => ?_⟩⟩
  · rw [← hA₀ne s (ne_of_mem_of_not_mem hs₀ hns).symm]
    exact (hG s hs trivial).1 hns
  · rcases eq_or_ne s s₀ with rfl | h
    · rw [h₀, hnew]
    · rw [← hA₀ne s h, hother s hs' h]
      exact (hG s hs trivial).2 hs'

/-- Negating the sign of a square swaps its sides. -/
theorem negSide_neg (s : Square) (τ : ℤˣ) : s.negSide (-τ) = !s.negSide τ := by
  have ho : s.plane.orientation = 1 ∨ s.plane.orientation = -1 := by
    cases s.plane <;> simp [Plane.orientation]
  rcases Int.units_eq_one_or τ with rfl | rfl <;> rcases ho with e | e <;>
    simp [Square.negSide, e]

end FloerLinks
