/-
Lemmas only: simply connected regions between the sheets make the cubes exact.
-/
import Canon.Lemmas.Grid.CubicalTiles.CubeExactness
import Canon.Lemmas.Port.Topology.LocalPotential
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.Real

/-!
# Exactness of simply connected regions

The open box without the closed squares of the sheets is the union of the regions between the
sheets.  A function on the squares that is a coboundary round every odd vertex gives each short
path in it a value, the change along the cubes that it visits, so on a simply connected region it
is a coboundary.  When, moreover, the negative sides of sheets seen from one region are joined
through odd vertices, the potential can be taken zero there
(`Grid.Cubical.exists_isCubeCoboundary_of_simplyConnected`).
-/

open Set

namespace Grid.Cubical

variable {lo hi : Vertex}

/-- The closed square in space. -/
def Square.carrier (s : Square) : Set (ℝ × ℝ × ℝ) :=
  Icc (s.base.x : ℝ) s.top.x ×ˢ (Icc (s.base.y : ℝ) s.top.y ×ˢ Icc (s.base.z : ℝ) s.top.z)

/-- The open box without the squares of the sheets. -/
def cutSpace (lo hi : Vertex) (sheets : Set Square) : Set (ℝ × ℝ × ℝ) :=
  (Ioo (lo.x : ℝ) hi.x ×ˢ (Ioo (lo.y : ℝ) hi.y ×ˢ Ioo (lo.z : ℝ) hi.z)) \
    ⋃ s ∈ sheets, s.carrier

/-- The centre of a cube. -/
noncomputable def centre (c : Vertex) : ℝ × ℝ × ℝ := (c.x + 1 / 2, c.y + 1 / 2, c.z + 1 / 2)

/-- The cube of a point. -/
noncomputable def cubeAt (p : ℝ × ℝ × ℝ) : Vertex := ⟨⌊p.1⌋, ⌊p.2.1⌋, ⌊p.2.2⌋⟩

/-- The points whose cubes meet the point `p`. -/
noncomputable def starAt (p : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo ((⌈p.1⌉ : ℝ) - 1) (⌊p.1⌋ + 1) ×ˢ (Ioo ((⌈p.2.1⌉ : ℝ) - 1) (⌊p.2.1⌋ + 1) ×ˢ
    Ioo ((⌈p.2.2⌉ : ℝ) - 1) (⌊p.2.2⌋ + 1))

/-- A point lies in its star. -/
theorem mem_starAt_self (p : ℝ × ℝ × ℝ) : p ∈ starAt p := by
  have h₁ := fun t : ℝ => Int.ceil_lt_add_one t
  have h₂ := fun t : ℝ => Int.lt_floor_add_one t
  simp only [starAt, mem_prod, mem_Ioo]
  refine ⟨⟨?_, h₂ _⟩, ⟨?_, h₂ _⟩, ⟨?_, h₂ _⟩⟩ <;> linarith [h₁ p.1, h₁ p.2.1, h₁ p.2.2]

/-- The cube of a point near `t` meets `t`. -/
theorem floor_mem_Icc_of_mem_Ioo {t s : ℝ} (h : s ∈ Ioo ((⌈t⌉ : ℝ) - 1) (⌊t⌋ + 1)) :
    ⌊s⌋ ∈ Icc (⌈t⌉ - 1) ⌊t⌋ := by
  refine ⟨Int.le_floor.2 ?_, Int.lt_add_one_iff.1 (Int.floor_lt.2 ?_)⟩
  · push_cast
    exact h.1.le
  · push_cast
    exact h.2

/-- The cube of a centre. -/
theorem cubeAt_centre (c : Vertex) : cubeAt (centre c) = c := by
  have h : ∀ n : ℤ, ⌊(n : ℝ) + 1 / 2⌋ = n := fun n =>
    Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  ext <;> simp only [cubeAt, centre, h]

/-- A primitive of a function on the integers. -/
noncomputable def primitive (f : ℤ → ℚ) (a : ℤ) : ℚ :=
  ∑ i ∈ Finset.Ioc 0 a, f i - ∑ i ∈ Finset.Ioc a 0, f i

/-- The primitive grows by the function. -/
theorem primitive_add_one (f : ℤ → ℚ) (a : ℤ) :
    primitive f (a + 1) = primitive f a + f (a + 1) := by
  unfold primitive
  rcases le_or_gt 0 a with h | h
  · have e : Finset.Ioc 0 (a + 1) = insert (a + 1) (Finset.Ioc 0 a) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [e, Finset.sum_insert (by simp), Finset.Ioc_eq_empty (by omega : ¬ a + 1 < 0),
      Finset.Ioc_eq_empty (by omega : ¬ a < 0)]
    simp only [Finset.sum_empty]
    ring
  · have e : Finset.Ioc a 0 = insert (a + 1) (Finset.Ioc (a + 1) 0) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [e, Finset.sum_insert (by simp), Finset.Ioc_eq_empty (by omega : ¬ (0 : ℤ) < a + 1),
      Finset.Ioc_eq_empty (by omega : ¬ (0 : ℤ) < a)]
    simp only [Finset.sum_empty]
    ring

/-- The change of `A` along a line of cubes parallel to the first axis. -/
noncomputable def lineX (A : Square → ℚ) (y z : ℤ) : ℤ → ℚ :=
  primitive fun i => A ⟨⟨i, y, z⟩, .yz⟩

/-- The change of `A` along a line of cubes parallel to the second axis. -/
noncomputable def lineY (A : Square → ℚ) (x z : ℤ) : ℤ → ℚ :=
  primitive fun i => A ⟨⟨x, i, z⟩, .xz⟩

/-- The change of `A` along a line of cubes parallel to the third axis. -/
noncomputable def lineZ (A : Square → ℚ) (x y : ℤ) : ℤ → ℚ :=
  primitive fun i => A ⟨⟨x, y, i⟩, .xy⟩

/-- The change of `A` from one cube to another, along the three axes in turn. -/
noncomputable def change (A : Square → ℚ) (c d : Vertex) : ℚ :=
  (lineX A c.y c.z d.x - lineX A c.y c.z c.x) + (lineY A d.x c.z d.y - lineY A d.x c.z c.y) +
    (lineZ A d.x d.y d.z - lineZ A d.x d.y c.z)

variable {sheets : Set Square} {neg : Square → Bool} {A : Square → ℚ} {p : ℝ × ℝ × ℝ}

/-- The cubes meeting a point of the cut space are cubes of the box. -/
theorem isBoxCube_of_mem_cutSpace (hp : p ∈ cutSpace lo hi sheets) {c : Vertex}
    (hx : c.x ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋) (hy : c.y ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋)
    (hz : c.z ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋) : IsBoxCube lo hi c := by
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, ⟨h₅, h₆⟩⟩ := hp.1
  have := Int.lt_ceil.2 h₁
  have := Int.floor_lt.2 h₂
  have := Int.lt_ceil.2 h₃
  have := Int.floor_lt.2 h₄
  have := Int.lt_ceil.2 h₅
  have := Int.floor_lt.2 h₆
  simp only [mem_Icc] at hx hy hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A square between two cubes meeting a point of the cut space is an inner square off the
sheets. -/
theorem free_square (hp : p ∈ cutSpace lo hi sheets) {s : Square}
    (hx : ∀ up, (s.cubeOn up).x ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋)
    (hy : ∀ up, (s.cubeOn up).y ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋)
    (hz : ∀ up, (s.cubeOn up).z ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋) :
    s ∉ sheets ∧ s.IsInner lo hi := by
  refine ⟨fun hs => hp.2 (mem_biUnion hs ?_), fun up =>
    isBoxCube_of_mem_cutSpace hp (hx up) (hy up) (hz up)⟩
  have key : ∀ (t : ℝ) (lo hi : ℤ), lo ≤ ⌊t⌋ → ⌈t⌉ ≤ hi → t ∈ Icc (lo : ℝ) hi :=
    fun t lo hi h h' => ⟨(Int.cast_le.2 h).trans (Int.floor_le t),
      (Int.le_ceil t).trans (Int.cast_le.2 h')⟩
  obtain ⟨hx₁, hx₂⟩ := And.intro (hx true) (hx false)
  obtain ⟨hy₁, hy₂⟩ := And.intro (hy true) (hy false)
  obtain ⟨hz₁, hz₂⟩ := And.intro (hz true) (hz false)
  obtain ⟨⟨a, b, c⟩, pl⟩ := s
  cases pl <;>
    simp only [Square.cubeOn, Plane.normal, ↓reduceIte, sub_zero, Bool.false_eq_true, mem_Icc]
      at hx₁ hx₂ hy₁ hy₂ hz₁ hz₂ <;>
    refine ⟨?_, ?_, ?_⟩ <;> apply key <;> simp only [Square.top] <;> omega

section Cocycle

variable (hA : ∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
  IsCubeCoboundary lo hi sheets neg A u fun s => s.IsRowEnd b)
  (hp : p ∈ cutSpace lo hi sheets)

include hA hp

/-- Along the first two axes the change commutes. -/
theorem lineX_lineY_comm {a a' b b' c : ℤ}
    (ha : a ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋) (ha' : a' ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋)
    (hb : b ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋) (hb' : b' ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋)
    (hc : c ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋) :
    lineX A b c a' - lineX A b c a + (lineY A a' c b' - lineY A a' c b) =
      lineY A a c b' - lineY A a c b + (lineX A b' c a' - lineX A b' c a) := by
  simp only [mem_Icc] at ha ha' hb hb' hc
  have := Int.floor_le_ceil p.1
  have := Int.floor_le_ceil p.2.1
  rcases eq_or_ne a a' with rfl | hne
  · ring
  rcases eq_or_ne b b' with rfl | hne'
  · ring
  suffices h : ∀ x y : ℤ, x ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋ → x + 1 ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋ →
      y ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋ → y + 1 ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋ →
      lineX A y c (x + 1) - lineX A y c x + (lineY A (x + 1) c (y + 1) - lineY A (x + 1) c y) =
        lineY A x c (y + 1) - lineY A x c y + (lineX A (y + 1) c (x + 1) - lineX A (y + 1) c x) by
    rcases (show a' = a + 1 ∨ a = a' + 1 by omega) with rfl | rfl <;>
      rcases (show b' = b + 1 ∨ b = b' + 1 by omega) with rfl | rfl
    · exact h a b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩
    · linarith [h a b' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩]
    · linarith [h a' b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩]
    · linarith [h a' b' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩]
  intro x y hx hx' hy hy'
  obtain ⟨w, hw, hwl⟩ : ∃ w, (w = (⟨x + 1, y + 1, c⟩ : Vertex) ∨ w = ⟨x + 1, y + 1, c + 1⟩) ∧
      w.level % 2 = 1 := by
    by_cases h : (x + 1 + (y + 1) + c) % 2 = 1
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, by simp only [Vertex.level]; omega⟩
  obtain ⟨u, hu⟩ := hA w hwl
  have key : ∀ s : Square, (∀ up, (s.cubeOn up).x ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋ ∧
      (s.cubeOn up).y ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋ ∧ (s.cubeOn up).z = c) →
      (w = s.base ∨ w = s.top ∨ w = s.middle₁ ∨ w = s.middle₂) →
      A s = u (s.cubeOn true) - u (s.cubeOn false) := fun s h hv =>
    have hf := free_square hp (fun up => (h up).1) (fun up => (h up).2.1)
      fun up => by rw [(h up).2.2]; exact hc
    (hu s hf.2 (s.isRowEnd_of_vertex hwl hv)).1 hf.1
  have k₁ := key ⟨⟨x + 1, y, c⟩, .yz⟩
    (by intro up; cases up <;> simp [Square.cubeOn, Plane.normal, hx.1, hx.2, hx'.1, hx'.2, hy.1, hy.2])
    (by rcases hw with rfl | rfl <;> simp [Square.top, Square.middle₁, Square.middle₂])
  have k₂ := key ⟨⟨x + 1, y + 1, c⟩, .yz⟩
    (by intro up; cases up <;> simp [Square.cubeOn, Plane.normal, hx.1, hx.2, hx'.1, hx'.2, hy'.1, hy'.2])
    (by rcases hw with rfl | rfl <;> simp [Square.top, Square.middle₁, Square.middle₂])
  have k₃ := key ⟨⟨x + 1, y + 1, c⟩, .xz⟩
    (by intro up; cases up <;> simp [Square.cubeOn, Plane.normal, hx'.1, hx'.2, hy.1, hy.2, hy'.1, hy'.2])
    (by rcases hw with rfl | rfl <;> simp [Square.top, Square.middle₁, Square.middle₂])
  have k₄ := key ⟨⟨x, y + 1, c⟩, .xz⟩
    (by intro up; cases up <;> simp [Square.cubeOn, Plane.normal, hx.1, hx.2, hy.1, hy.2, hy'.1, hy'.2])
    (by rcases hw with rfl | rfl <;> simp [Square.top, Square.middle₁, Square.middle₂])
  simp only [lineX, lineY, primitive_add_one]
  simp [Square.cubeOn, Plane.normal] at k₁ k₂ k₃ k₄
  linarith

/-- Along the first and the third axis the change commutes. -/
theorem lineX_lineZ_comm {a a' b c c' : ℤ}
    (ha : a ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋) (ha' : a' ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋)
    (hb : b ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋)
    (hc : c ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋) (hc' : c' ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋) :
    lineX A b c a' - lineX A b c a + (lineZ A a' b c' - lineZ A a' b c) =
      lineZ A a b c' - lineZ A a b c + (lineX A b c' a' - lineX A b c' a) := by
  simp only [mem_Icc] at ha ha' hb hc hc'
  have := Int.floor_le_ceil p.1
  have := Int.floor_le_ceil p.2.2
  rcases eq_or_ne a a' with rfl | hne
  · ring
  rcases eq_or_ne c c' with rfl | hne'
  · ring
  suffices h : ∀ x z : ℤ, x ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋ → x + 1 ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋ →
      z ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋ → z + 1 ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋ →
      lineX A b z (x + 1) - lineX A b z x + (lineZ A (x + 1) b (z + 1) - lineZ A (x + 1) b z) =
        lineZ A x b (z + 1) - lineZ A x b z + (lineX A b (z + 1) (x + 1) - lineX A b (z + 1) x) by
    rcases (show a' = a + 1 ∨ a = a' + 1 by omega) with rfl | rfl <;>
      rcases (show c' = c + 1 ∨ c = c' + 1 by omega) with rfl | rfl
    · exact h a c ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩
    · linarith [h a c' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩]
    · linarith [h a' c ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩]
    · linarith [h a' c' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩]
  intro x z hx hx' hz hz'
  obtain ⟨w, hw, hwl⟩ : ∃ w, (w = (⟨x + 1, b, z + 1⟩ : Vertex) ∨ w = ⟨x + 1, b + 1, z + 1⟩) ∧
      w.level % 2 = 1 := by
    by_cases h : (x + 1 + b + (z + 1)) % 2 = 1
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, by simp only [Vertex.level]; omega⟩
  obtain ⟨u, hu⟩ := hA w hwl
  have key : ∀ s : Square, (∀ up, (s.cubeOn up).x ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋ ∧
      (s.cubeOn up).z ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋ ∧ (s.cubeOn up).y = b) →
      (w = s.base ∨ w = s.top ∨ w = s.middle₁ ∨ w = s.middle₂) →
      A s = u (s.cubeOn true) - u (s.cubeOn false) := fun s h hv =>
    have hf := free_square hp (fun up => (h up).1) (fun up => by rw [(h up).2.2]; exact hb)
      fun up => (h up).2.1
    (hu s hf.2 (s.isRowEnd_of_vertex hwl hv)).1 hf.1
  have k₁ := key ⟨⟨x + 1, b, z⟩, .yz⟩
    (by intro up; cases up <;> simp [Square.cubeOn, Plane.normal, hx.1, hx.2, hx'.1, hx'.2, hz.1, hz.2])
    (by rcases hw with rfl | rfl <;> simp [Square.top, Square.middle₁, Square.middle₂])
  have k₂ := key ⟨⟨x + 1, b, z + 1⟩, .yz⟩
    (by intro up; cases up <;> simp [Square.cubeOn, Plane.normal, hx.1, hx.2, hx'.1, hx'.2, hz'.1, hz'.2])
    (by rcases hw with rfl | rfl <;> simp [Square.top, Square.middle₁, Square.middle₂])
  have k₃ := key ⟨⟨x + 1, b, z + 1⟩, .xy⟩
    (by intro up; cases up <;> simp [Square.cubeOn, Plane.normal, hx'.1, hx'.2, hz.1, hz.2, hz'.1, hz'.2])
    (by rcases hw with rfl | rfl <;> simp [Square.top, Square.middle₁, Square.middle₂])
  have k₄ := key ⟨⟨x, b, z + 1⟩, .xy⟩
    (by intro up; cases up <;> simp [Square.cubeOn, Plane.normal, hx.1, hx.2, hz.1, hz.2, hz'.1, hz'.2])
    (by rcases hw with rfl | rfl <;> simp [Square.top, Square.middle₁, Square.middle₂])
  simp only [lineX, lineZ, primitive_add_one]
  simp [Square.cubeOn, Plane.normal] at k₁ k₂ k₃ k₄
  linarith

/-- Along the last two axes the change commutes. -/
theorem lineY_lineZ_comm {a b b' c c' : ℤ}
    (ha : a ∈ Icc (⌈p.1⌉ - 1) ⌊p.1⌋)
    (hb : b ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋) (hb' : b' ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋)
    (hc : c ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋) (hc' : c' ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋) :
    lineY A a c b' - lineY A a c b + (lineZ A a b' c' - lineZ A a b' c) =
      lineZ A a b c' - lineZ A a b c + (lineY A a c' b' - lineY A a c' b) := by
  simp only [mem_Icc] at ha hb hb' hc hc'
  have := Int.floor_le_ceil p.2.1
  have := Int.floor_le_ceil p.2.2
  rcases eq_or_ne b b' with rfl | hne
  · ring
  rcases eq_or_ne c c' with rfl | hne'
  · ring
  suffices h : ∀ y z : ℤ, y ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋ → y + 1 ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋ →
      z ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋ → z + 1 ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋ →
      lineY A a z (y + 1) - lineY A a z y + (lineZ A a (y + 1) (z + 1) - lineZ A a (y + 1) z) =
        lineZ A a y (z + 1) - lineZ A a y z + (lineY A a (z + 1) (y + 1) - lineY A a (z + 1) y) by
    rcases (show b' = b + 1 ∨ b = b' + 1 by omega) with rfl | rfl <;>
      rcases (show c' = c + 1 ∨ c = c' + 1 by omega) with rfl | rfl
    · exact h b c ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩
    · linarith [h b c' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩]
    · linarith [h b' c ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩]
    · linarith [h b' c' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩]
  intro y z hy hy' hz hz'
  obtain ⟨w, hw, hwl⟩ : ∃ w, (w = (⟨a, y + 1, z + 1⟩ : Vertex) ∨ w = ⟨a + 1, y + 1, z + 1⟩) ∧
      w.level % 2 = 1 := by
    by_cases h : (a + (y + 1) + (z + 1)) % 2 = 1
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, by simp only [Vertex.level]; omega⟩
  obtain ⟨u, hu⟩ := hA w hwl
  have key : ∀ s : Square, (∀ up, (s.cubeOn up).y ∈ Icc (⌈p.2.1⌉ - 1) ⌊p.2.1⌋ ∧
      (s.cubeOn up).z ∈ Icc (⌈p.2.2⌉ - 1) ⌊p.2.2⌋ ∧ (s.cubeOn up).x = a) →
      (w = s.base ∨ w = s.top ∨ w = s.middle₁ ∨ w = s.middle₂) →
      A s = u (s.cubeOn true) - u (s.cubeOn false) := fun s h hv =>
    have hf := free_square hp (fun up => by rw [(h up).2.2]; exact ha) (fun up => (h up).1)
      fun up => (h up).2.1
    (hu s hf.2 (s.isRowEnd_of_vertex hwl hv)).1 hf.1
  have k₁ := key ⟨⟨a, y + 1, z⟩, .xz⟩
    (by intro up; cases up <;> simp [Square.cubeOn, Plane.normal, hy.1, hy.2, hy'.1, hy'.2, hz.1, hz.2])
    (by rcases hw with rfl | rfl <;> simp [Square.top, Square.middle₁, Square.middle₂])
  have k₂ := key ⟨⟨a, y + 1, z + 1⟩, .xz⟩
    (by intro up; cases up <;> simp [Square.cubeOn, Plane.normal, hy.1, hy.2, hy'.1, hy'.2, hz'.1, hz'.2])
    (by rcases hw with rfl | rfl <;> simp [Square.top, Square.middle₁, Square.middle₂])
  have k₃ := key ⟨⟨a, y + 1, z + 1⟩, .xy⟩
    (by intro up; cases up <;> simp [Square.cubeOn, Plane.normal, hy'.1, hy'.2, hz.1, hz.2, hz'.1, hz'.2])
    (by rcases hw with rfl | rfl <;> simp [Square.top, Square.middle₁, Square.middle₂])
  have k₄ := key ⟨⟨a, y, z + 1⟩, .xy⟩
    (by intro up; cases up <;> simp [Square.cubeOn, Plane.normal, hy.1, hy.2, hz.1, hz.2, hz'.1, hz'.2])
    (by rcases hw with rfl | rfl <;> simp [Square.top, Square.middle₁, Square.middle₂])
  simp only [lineY, lineZ, primitive_add_one]
  simp [Square.cubeOn, Plane.normal] at k₁ k₂ k₃ k₄
  linarith

/-- Round a point of the cut space the change is a cocycle. -/
theorem change_add_change {a b c : ℝ × ℝ × ℝ} (ha : a ∈ starAt p) (hb : b ∈ starAt p)
    (hc : c ∈ starAt p) :
    change A (cubeAt a) (cubeAt b) + change A (cubeAt b) (cubeAt c) =
      change A (cubeAt a) (cubeAt c) := by
  obtain ⟨a₁, a₂, a₃⟩ := ha
  obtain ⟨b₁, b₂, b₃⟩ := hb
  obtain ⟨c₁, c₂, c₃⟩ := hc
  replace a₁ := floor_mem_Icc_of_mem_Ioo a₁
  replace a₂ := floor_mem_Icc_of_mem_Ioo a₂
  replace a₃ := floor_mem_Icc_of_mem_Ioo a₃
  replace b₁ := floor_mem_Icc_of_mem_Ioo b₁
  replace b₂ := floor_mem_Icc_of_mem_Ioo b₂
  replace b₃ := floor_mem_Icc_of_mem_Ioo b₃
  replace c₁ := floor_mem_Icc_of_mem_Ioo c₁
  replace c₂ := floor_mem_Icc_of_mem_Ioo c₂
  replace c₃ := floor_mem_Icc_of_mem_Ioo c₃
  have e₁ := lineX_lineZ_comm hA hp b₁ c₁ b₂ a₃ b₃
  have e₂ := lineX_lineY_comm hA hp b₁ c₁ a₂ b₂ a₃
  have e₃ := lineY_lineZ_comm hA hp c₁ b₂ c₂ a₃ b₃
  simp only [change, cubeAt]
  linarith

end Cocycle

/-- Two negative sides at a common odd vertex, joined there through squares off the sheets. -/
def NegativeJoined (lo hi : Vertex) (sheets : Set Square) (neg : Square → Bool)
    (s t : Square) : Prop :=
  ∃ b : Vertex, b.level % 2 = 1 ∧ s.IsRowEnd b ∧ t.IsRowEnd b ∧ t ∈ sheets ∧ t.IsInner lo hi ∧
    Relation.ReflTransGen (Joined lo hi sheets b) (s.cubeOn (neg s)) (t.cubeOn (neg t))

/-- The region of a cube: the component of its centre in the cut space. -/
noncomputable def regionOf (lo hi : Vertex) (sheets : Set Square) (c : Vertex) :
    Set (ℝ × ℝ × ℝ) :=
  connectedComponentIn (cutSpace lo hi sheets) (centre c)

/-- The centre of a cube of the box lies in the cut space. -/
theorem centre_mem_cutSpace {c : Vertex} (hc : IsBoxCube lo hi c) :
    centre c ∈ cutSpace lo hi sheets := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hc
  have hIoo : ∀ n l h : ℤ, l ≤ n → n < h → (n : ℝ) + 1 / 2 ∈ Ioo (l : ℝ) h := fun n l h hl hh => by
    have : (l : ℝ) ≤ n := Int.cast_le.2 hl
    have : (n : ℝ) + 1 ≤ h := by exact_mod_cast Int.add_one_le_iff.2 hh
    constructor <;> linarith
  refine ⟨⟨hIoo _ _ _ h₁ h₂, hIoo _ _ _ h₃ h₄, hIoo _ _ _ h₅ h₆⟩, ?_⟩
  simp only [mem_iUnion, not_exists]
  rintro ⟨⟨a, b, d⟩, pl⟩ - ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, ⟨hz, hz'⟩⟩
  have hne : ∀ n k : ℤ, (n : ℝ) + 1 / 2 ≤ k → (k : ℝ) ≤ n + 1 / 2 → False := by
    intro n k h h'
    have h₂ : ((2 * n + 1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_inj.1 h₂
    omega
  cases pl
  exacts [hne _ _ hz' hz, hne _ _ hy' hy, hne _ _ hx' hx]

/-- The centres on both sides of an inner square off the sheets are joined through its midpoint,
near that midpoint. -/
theorem exists_segment_subset {s : Square} (hs : s ∉ sheets) (hin : s.IsInner lo hi) :
    ∃ m, m ∈ segment ℝ (centre (s.cubeOn false)) (centre (s.cubeOn true)) ∧
      segment ℝ (centre (s.cubeOn false)) (centre (s.cubeOn true)) ⊆
        cutSpace lo hi sheets ∩ starAt m := by
  refine ⟨(1 / 2 : ℝ) • centre (s.cubeOn false) + (1 / 2 : ℝ) • centre (s.cubeOn true),
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩, ?_⟩
  rintro _ ⟨u, v, hu, hv, huv, rfl⟩
  obtain ⟨⟨⟨f₁, f₂⟩, ⟨f₃, f₄⟩, ⟨f₅, f₆⟩⟩, -⟩ :=
    centre_mem_cutSpace (sheets := sheets) (hin false)
  obtain ⟨⟨⟨t₁, t₂⟩, ⟨t₃, t₄⟩, ⟨t₅, t₆⟩⟩, -⟩ :=
    centre_mem_cutSpace (sheets := sheets) (hin true)
  obtain rfl : u = 1 - v := by linarith
  have conv : ∀ a b l h : ℝ, l < a → a < h → l < b → b < h → (1 - v) * a + v * b ∈ Ioo l h := by
    intro a b l h ha ha' hb hb'
    refine (convex_Ioo l h) ⟨ha, ha'⟩ ⟨hb, hb'⟩ hu hv (by ring)
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact conv _ _ _ _ f₁ f₂ t₁ t₂
  · exact conv _ _ _ _ f₃ f₄ t₃ t₄
  · exact conv _ _ _ _ f₅ f₆ t₅ t₆
  · simp only [mem_iUnion, not_exists]
    intro t ht hmem
    refine hs ?_
    suffices t = s from this ▸ ht
    obtain ⟨⟨a, b, c⟩, pl⟩ := s
    obtain ⟨⟨a', b', c'⟩, pl'⟩ := t
    obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, ⟨hz, hz'⟩⟩ := hmem
    have key : ∀ n k : ℤ, ∀ r : ℝ, (n : ℝ) ≤ r → r ≤ k → (⌊r⌋ : ℤ) ≥ n ∧ ⌈r⌉ ≤ k :=
      fun n k r h h' => ⟨Int.le_floor.2 h, Int.ceil_le.2 h'⟩
    have half : ∀ n : ℤ, ⌊(1 - v) * ((n : ℝ) + 1 / 2) + v * ((n : ℝ) + 1 / 2)⌋ = n ∧
        ⌈(1 - v) * ((n : ℝ) + 1 / 2) + v * ((n : ℝ) + 1 / 2)⌉ = n + 1 := fun n =>
      ⟨Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩,
        Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    have across : ∀ k : ℤ, k - 1 ≤ ⌊(1 - v) * (((k - 1 : ℤ) : ℝ) + 1 / 2) + v * ((k : ℝ) + 1 / 2)⌋ ∧
        ⌈(1 - v) * (((k - 1 : ℤ) : ℝ) + 1 / 2) + v * ((k : ℝ) + 1 / 2)⌉ ≤ k + 1 ∧
        ⌊(1 - v) * (((k - 1 : ℤ) : ℝ) + 1 / 2) + v * ((k : ℝ) + 1 / 2)⌋ ≤ k ∧
        k ≤ ⌈(1 - v) * (((k - 1 : ℤ) : ℝ) + 1 / 2) + v * ((k : ℝ) + 1 / 2)⌉ := fun k => by
      refine ⟨Int.le_floor.2 ?_, Int.ceil_le.2 ?_, Int.lt_add_one_iff.1 (Int.floor_lt.2 ?_),
        Int.le_of_sub_one_lt (Int.lt_ceil.2 ?_)⟩ <;> push_cast <;> linarith
    have h₁ := key _ _ _ hx hx'
    have h₂ := key _ _ _ hy hy'
    have h₃ := key _ _ _ hz hz'
    cases pl <;>
      simp only [Square.cubeOn, Plane.normal, centre, ↓reduceIte, sub_zero, Bool.false_eq_true,
        Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h₁ h₂ h₃ <;>
      cases pl' <;> simp only [Square.top] at h₁ h₂ h₃ <;>
      simp only [Square.mk.injEq, Vertex.mk.injEq, reduceCtorEq, and_false, and_true] <;>
      have := half a <;> have := half b <;> have := half c <;>
      have := across a <;> have := across b <;> have := across c <;> omega
  · have star : ∀ n : ℤ, (1 - v) * ((n : ℝ) + 1 / 2) + v * ((n : ℝ) + 1 / 2) ∈
        Ioo ((⌈(1 / 2 : ℝ) * ((n : ℝ) + 1 / 2) + 1 / 2 * ((n : ℝ) + 1 / 2)⌉ : ℝ) - 1)
          (⌊(1 / 2 : ℝ) * ((n : ℝ) + 1 / 2) + 1 / 2 * ((n : ℝ) + 1 / 2)⌋ + 1) := fun n => by
      rw [show (1 / 2 : ℝ) * ((n : ℝ) + 1 / 2) + 1 / 2 * ((n : ℝ) + 1 / 2) = n + 1 / 2 by ring,
        show (1 - v) * ((n : ℝ) + 1 / 2) + v * ((n : ℝ) + 1 / 2) = n + 1 / 2 by ring,
        show ⌈(n : ℝ) + 1 / 2⌉ = n + 1 from
          Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩,
        show ⌊(n : ℝ) + 1 / 2⌋ = n from Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
      push_cast
      constructor <;> linarith
    have starN : ∀ k : ℤ, (1 - v) * (((k - 1 : ℤ) : ℝ) + 1 / 2) + v * ((k : ℝ) + 1 / 2) ∈
        Ioo ((⌈(1 / 2 : ℝ) * (((k - 1 : ℤ) : ℝ) + 1 / 2) + 1 / 2 * ((k : ℝ) + 1 / 2)⌉ : ℝ) - 1)
          (⌊(1 / 2 : ℝ) * (((k - 1 : ℤ) : ℝ) + 1 / 2) + 1 / 2 * ((k : ℝ) + 1 / 2)⌋ + 1) := fun k => by
      rw [show (1 / 2 : ℝ) * (((k - 1 : ℤ) : ℝ) + 1 / 2) + 1 / 2 * ((k : ℝ) + 1 / 2) = (k : ℝ) by
        push_cast; ring, Int.ceil_intCast, Int.floor_intCast]
      push_cast
      constructor <;> linarith
    obtain ⟨⟨a, b, c⟩, pl⟩ := s
    cases pl <;>
      simp only [starAt, mem_prod, Square.cubeOn, Plane.normal, centre, ↓reduceIte, sub_zero,
        Bool.false_eq_true, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]
    exacts [⟨star a, star b, starN c⟩, ⟨star a, starN b, star c⟩, ⟨starN a, star b, star c⟩]

open Classical in
/-- **Simply connected regions are exact.**  If every component of the cut space is simply
connected and the negative sides seen from one component are joined through odd vertices, then a
function on the squares that is a coboundary round every odd vertex is one. -/
theorem exists_isCubeCoboundary_of_simplyConnected
    (hcon : ∀ c, IsBoxCube lo hi c → SimplyConnectedSpace (regionOf lo hi sheets c))
    (hneg : ∀ s ∈ sheets, s.IsInner lo hi → ∀ t ∈ sheets, t.IsInner lo hi →
      regionOf lo hi sheets (s.cubeOn (neg s)) = regionOf lo hi sheets (t.cubeOn (neg t)) →
      Relation.ReflTransGen (NegativeJoined lo hi sheets neg) s t)
    (hA : ∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
      IsCubeCoboundary lo hi sheets neg A u fun s => s.IsRowEnd b) :
    ∃ G : Vertex → ℚ, IsCubeCoboundary lo hi sheets neg A G fun _ => True := by
  -- a potential on each component
  have hpot : ∀ Y, ∃ ψ : ℝ × ℝ × ℝ → ℚ, ∀ c, IsBoxCube lo hi c → Y = regionOf lo hi sheets c →
      ∀ s : Square, s ∉ sheets → s.IsInner lo hi → centre (s.cubeOn false) ∈ Y →
        A s = ψ (centre (s.cubeOn true)) - ψ (centre (s.cubeOn false)) := by
    intro Y
    by_cases hY : ∃ c, IsBoxCube lo hi c ∧ Y = regionOf lo hi sheets c
    swap
    · exact ⟨0, fun c hc hYc => absurd ⟨c, hc, hYc⟩ hY⟩
    obtain ⟨c, hc, rfl⟩ := hY
    have := hcon c hc
    have hsub : regionOf lo hi sheets c ⊆ cutSpace lo hi sheets := connectedComponentIn_subset _ _
    obtain ⟨ψ, hψ⟩ := Port.exists_potential_of_localCocycle (G := Multiplicative ℚ)
      (U := fun z : regionOf lo hi sheets c => Subtype.val ⁻¹' starAt z.1)
      (fun z => (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage continuous_subtype_val)
      (fun z => mem_starAt_self z.1)
      (fun a b => Multiplicative.ofAdd (change A (cubeAt a.1) (cubeAt b.1)))
      (fun z a ha b hb d hd => by
        simp only [← ofAdd_add, change_add_change hA (hsub z.2) ha hb hd])
    refine ⟨fun q => if hq : q ∈ regionOf lo hi sheets c then (ψ ⟨q, hq⟩).toAdd else 0,
      fun c' _ _ s hs hin hY => ?_⟩
    obtain ⟨m, hm, hseg⟩ := exists_segment_subset hs hin
    have hin' : segment ℝ (centre (s.cubeOn false)) (centre (s.cubeOn true)) ⊆
        regionOf lo hi sheets c := by
      rw [regionOf, connectedComponentIn_eq hY]
      exact (convex_segment _ _).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ _ _) fun q hq => (hseg hq).1
    let γ : Path (⟨_, hY⟩ : regionOf lo hi sheets c) ⟨_, hin' (right_mem_segment ℝ _ _)⟩ :=
      { toFun := fun t => ⟨AffineMap.lineMap (centre (s.cubeOn false)) (centre (s.cubeOn true))
            (t : ℝ), hin' (by rw [segment_eq_image_lineMap]; exact ⟨t, t.2, rfl⟩)⟩
        continuous_toFun := (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
        source' := by simp
        target' := by simp }
    have hψs := hψ ⟨m, hin' hm⟩ _ _ γ (by
      rintro _ ⟨t, rfl⟩
      show AffineMap.lineMap (centre (s.cubeOn false)) (centre (s.cubeOn true)) (t : ℝ) ∈ starAt m
      exact (hseg (by rw [segment_eq_image_lineMap]; exact ⟨t, t.2, rfl⟩)).2)
    simp only [dif_pos hY, dif_pos (hin' (right_mem_segment ℝ _ _))]
    rw [← hψs, toAdd_mul, toAdd_ofAdd, cubeAt_centre, cubeAt_centre, add_sub_cancel_left]
    obtain ⟨⟨x, y, z⟩, pl⟩ := s
    cases pl <;>
      simp only [change, lineX, lineY, lineZ, Square.cubeOn, Plane.normal, ↓reduceIte, sub_zero,
        Bool.false_eq_true]
    · have := primitive_add_one (fun i => A ⟨⟨x, y, i⟩, .xy⟩) (z - 1)
      rw [sub_add_cancel] at this
      linarith
    · have := primitive_add_one (fun i => A ⟨⟨x, i, z - 0⟩, .xz⟩) (y - 1)
      simp only [sub_zero, sub_add_cancel] at this
      linarith
    · have := primitive_add_one (fun i => A ⟨⟨i, y, z⟩, .yz⟩) (x - 1)
      rw [sub_add_cancel] at this
      linarith
  choose ψ hψ using hpot
  let G₀ : Vertex → ℚ := fun c => ψ (regionOf lo hi sheets c) (centre c)
  have hsame : ∀ s : Square, s ∉ sheets → s.IsInner lo hi →
      regionOf lo hi sheets (s.cubeOn false) = regionOf lo hi sheets (s.cubeOn true) := by
    intro s hs hin
    obtain ⟨m, -, hseg⟩ := exists_segment_subset hs hin
    exact connectedComponentIn_eq ((convex_segment _ _).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ _ _) (fun q hq => (hseg hq).1) (right_mem_segment ℝ _ _))
  have hG₀ : ∀ s : Square, s ∉ sheets → s.IsInner lo hi →
      A s = G₀ (s.cubeOn true) - G₀ (s.cubeOn false) := fun s hs hin => by
    simp only [G₀, ← hsame s hs hin]
    exact hψ _ _ (hin false) rfl s hs hin
      (mem_connectedComponentIn (centre_mem_cutSpace (hin false)))
  -- the error on the negative sides is constant on a component
  let e : Square → ℚ := fun s => G₀ (s.cubeOn (neg s)) - A s
  have hstep : ∀ s t, s ∈ sheets → s.IsInner lo hi → NegativeJoined lo hi sheets neg s t →
      e s = e t := by
    rintro s t hs hin ⟨b, hb, hsb, htb, ht, htin, hchain⟩
    obtain ⟨u, hu⟩ := hA b hb
    have hconst : ∀ {c d}, Relation.ReflTransGen (Joined lo hi sheets b) c d →
        G₀ c - u c = G₀ d - u d := by
      intro c d hr
      induction hr with
      | refl => rfl
      | tail _ h ih =>
        obtain ⟨r, hr, hrin, hrb, up, rfl, rfl⟩ := h
        have h₁ := hG₀ r hr hrin
        have h₂ := (hu r hrin hrb).1 hr
        cases up <;> simp only [Bool.not_true, Bool.not_false] at * <;> linarith
    have h₁ := hconst hchain
    have h₂ := (hu s hin hsb).2 hs
    have h₃ := (hu t htin htb).2 ht
    simp only [e]
    linarith
  let k : Set (ℝ × ℝ × ℝ) → ℚ := fun Y =>
    if h : ∃ s, s ∈ sheets ∧ s.IsInner lo hi ∧ regionOf lo hi sheets (s.cubeOn (neg s)) = Y
    then e h.choose else 0
  refine ⟨fun c => G₀ c - k (regionOf lo hi sheets c), fun s hin _ => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · simp only [hsame s hs hin, hG₀ s hs hin]
    ring
  · have hex : ∃ t, t ∈ sheets ∧ t.IsInner lo hi ∧
        regionOf lo hi sheets (t.cubeOn (neg t)) = regionOf lo hi sheets (s.cubeOn (neg s)) :=
      ⟨s, hs, hin, rfl⟩
    obtain ⟨ht, htin, hreg⟩ := hex.choose_spec
    have : e hex.choose = e s := by
      have hr := hneg _ ht htin s hs hin hreg
      suffices ∀ t, Relation.ReflTransGen (NegativeJoined lo hi sheets neg) hex.choose t →
          t ∈ sheets ∧ t.IsInner lo hi ∧ e hex.choose = e t from (this s hr).2.2
      intro t hr
      induction hr with
      | refl => exact ⟨ht, htin, rfl⟩
      | tail _ h ih =>
        exact ⟨h.choose_spec.2.2.2.1, h.choose_spec.2.2.2.2.1,
          ih.2.2.trans (hstep _ _ ih.1 ih.2.1 h)⟩
    simp only [k, dif_pos hex, this, e]
    ring

end Grid.Cubical
