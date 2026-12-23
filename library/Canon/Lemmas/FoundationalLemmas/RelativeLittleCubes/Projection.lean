import Canon.Lemmas.AlgebraicTopology.RelativeLittleCubes
import Mathlib.Tactic.FinCases

/-!
# The projection of `Eₙ₊₁(X, *)` to `CₙX`

May's Lemma 6.7: when the subspace is the base point, the cubes of a point of `Eₙ₊₁(X, *)` with
labels other than the base point have pairwise disjoint images after the first coordinate is
forgotten, so that forgetting it gives a surjective based map `Eₙ₊₁(X, *) → CₙX`.  Here the map
is one of sets; its continuity is not proved.

## Main results

* `FoundationalLemmas.RelativeLittleCubes.mk_mem_carrier_singleton_iff`: for labels other than the
  base point, membership of `Eₙ₊₁(X, *)` is disjointness of the projected cubes.
* `FoundationalLemmas.RelativeLittleCubes.exists_projection`: the surjective based map
  `Eₙ₊₁(X, *) → CₙX` and its formula.
* `FoundationalLemmas.RelativeLittleCubes.exists_not_mem_carrier_singleton`: two cubes one behind
  the other in the first coordinate give a point of `Cₙ₊₁X` outside `Eₙ₊₁(X, *)`.
-/

open RelLittleCubes

namespace FoundationalLemmas.RelativeLittleCubes

variable {n j : ℕ} {X : Type*} {x₀ : X}

/-- The little `n`-cube formed by the coordinates of a little `n + 1`-cube other than the first. -/
def tail (c : Cube (n + 1)) : Cube n :=
  Cube.ofCorners (fun i => c.1.2 i.succ) (fun i => c.1.1 i.succ + c.1.2 i.succ) fun i =>
    ⟨c.zero_le_shift _, by have := c.2.1 i.succ; linarith, c.scale_add_shift_le_one _⟩

/-- The sides of the projected cube are those of the cube. -/
theorem tail_val (c : Cube (n + 1)) :
    (tail c).1 = ((fun i => c.1.1 i.succ), fun i => c.1.2 i.succ) := by
  simp [tail, Cube.ofCorners]

/-- Two projected cubes have disjoint images exactly when the cubes are separated in a coordinate
other than the first. -/
theorem disjoint_tail_iff (c d : Cube (n + 1)) :
    Disjoint (tail c).image (tail d).image ↔
      ∃ i, i ≠ 0 ∧ (c.1.1 i + c.1.2 i ≤ d.1.2 i ∨ d.1.1 i + d.1.2 i ≤ c.1.2 i) := by
  rw [Cube.disjoint_image_iff, tail_val, tail_val, Fin.exists_fin_succ]
  simp

/-- For labels other than the base point, a class lies in `Eₙ₊₁(X, *)` exactly when the projected
cubes have pairwise disjoint images. -/
theorem mk_mem_carrier_singleton_iff {c : Config (n + 1) j} {y : Fin j → X} (hy : ∀ r, y r ≠ x₀) :
    FreeSpace.mk x₀ c y ∈ carrier (n + 1) x₀ {x₀} ↔
      Pairwise fun r s => Disjoint (tail (c.1 r)).image (tail (c.1 s)).image := by
  rw [mk_mem_carrier_iff (Set.mem_singleton x₀)]
  constructor
  · intro h r s hrs
    rw [disjoint_tail_iff]
    rcases (Cube.disjoint_shadow_image_iff _ _).1 (h r s hrs.symm (by simpa using hy r) (hy s))
      with h₁ | h₁
    · rcases (Cube.disjoint_shadow_image_iff _ _).1 (h s r hrs (by simpa using hy s) (hy r))
        with h₂ | ⟨i, hi, h₂⟩
      · have := (c.1 r).2.1 0
        have := (c.1 s).2.1 0
        linarith
      · exact ⟨i, hi, h₂.symm⟩
    · exact h₁
  · intro h r s hsr _ _
    exact (Cube.disjoint_shadow_image_iff _ _).2 (Or.inr ((disjoint_tail_iff _ _).1 (h hsr.symm)))

/-- A little `n`-cube, extended by the whole interval in a new first coordinate. -/
def widen (d : Cube n) : Cube (n + 1) :=
  Cube.ofCorners (Fin.cons 0 fun i => d.1.2 i) (Fin.cons 1 fun i => d.1.1 i + d.1.2 i) <|
    Fin.cases (by simp) fun i => by
      simp only [Fin.cons_succ]
      exact ⟨d.zero_le_shift _, by have := d.2.1 i; linarith, d.scale_add_shift_le_one _⟩

/-- Forgetting the new coordinate of a widened cube gives the cube back. -/
theorem tail_widen (d : Cube n) : tail (widen d) = d :=
  Subtype.ext (by rw [tail_val]; ext i <;> simp [widen, Cube.ofCorners])

/-- The image of a widened cube determines the image of the cube. -/
theorem disjoint_widen {d e : Cube n} (h : Disjoint d.image e.image) :
    Disjoint (widen d).image (widen e).image := by
  obtain ⟨i, hi⟩ := (Cube.disjoint_image_iff _ _).1 h
  exact (Cube.disjoint_image_iff _ _).2 ⟨i.succ, by simpa [widen, Cube.ofCorners] using hi⟩

/-- The natural surjective based map `Eₙ₊₁(X, *) → CₙX`: on a representative without the base
point among its labels it forgets the first coordinate of every cube. -/
theorem exists_projection (n : ℕ) (x₀ : X) :
    ∃ ν : carrier (n + 1) x₀ {x₀} → FreeSpace n x₀,
      Function.Surjective ν ∧
      (∀ z : carrier (n + 1) x₀ {x₀}, z.1 = FreeSpace.base (n + 1) x₀ →
        ν z = FreeSpace.base n x₀) ∧
      ∀ (j : ℕ) (c : Config (n + 1) j) (y : Fin j → X) (h : FreeSpace.mk x₀ c y ∈ carrier _ _ _)
        (hy : ∀ r, y r ≠ x₀), ν ⟨FreeSpace.mk x₀ c y, h⟩ =
          FreeSpace.mk x₀ ⟨fun r => tail (c.1 r), (mk_mem_carrier_singleton_iff hy).1 h⟩ y := by
  have key : ∀ z : carrier (n + 1) x₀ {x₀}, ∃ (j : ℕ) (c : Config (n + 1) j) (y : Fin j → X),
      FreeSpace.mk x₀ c y = z.1 ∧ ∀ r, y r ≠ x₀ := fun z => by
    obtain ⟨j, c, y, hz⟩ := FreeSpace.exists_mk z.1
    obtain ⟨k, f, hf, h₁, h₂⟩ := FreeSpace.exists_reduced x₀ c y
    exact ⟨k, c.comp f hf, y ∘ f, h₁.trans hz, h₂⟩
  choose len cs ys hmk hne using key
  let ν : carrier (n + 1) x₀ {x₀} → FreeSpace n x₀ := fun z =>
    FreeSpace.mk x₀ ⟨fun r => tail ((cs z).1 r),
      (mk_mem_carrier_singleton_iff (hne z)).1 (hmk z ▸ z.2)⟩ (ys z)
  have hform : ∀ (j : ℕ) (c : Config (n + 1) j) (y : Fin j → X)
      (h : FreeSpace.mk x₀ c y ∈ carrier _ _ _) (hy : ∀ r, y r ≠ x₀),
      ν ⟨FreeSpace.mk x₀ c y, h⟩ =
        FreeSpace.mk x₀ ⟨fun r => tail (c.1 r), (mk_mem_carrier_singleton_iff hy).1 h⟩ y := by
    intro j c y h hy
    obtain ⟨h₁, h₂⟩ := FreeSpace.mk_eq_mk_iff.1 (hmk ⟨_, h⟩)
    refine FreeSpace.mk_eq_mk_iff.2 ⟨fun r hr => ?_, fun s hs => ?_⟩
    · exact (h₁ r hr).imp fun _ hs => ⟨congrArg tail hs.1, hs.2⟩
    · exact (h₂ s hs).imp fun _ hr => ⟨congrArg tail hr.1, hr.2⟩
  refine ⟨ν, fun w => ?_, fun z hz => ?_, hform⟩
  · obtain ⟨j, d, y, rfl⟩ := FreeSpace.exists_mk w
    obtain ⟨k, f, hf, h₁, h₂⟩ := FreeSpace.exists_reduced x₀ d y
    let c : Config (n + 1) k := ⟨fun r => widen (d.1 (f r)), fun r s hrs =>
      disjoint_widen (d.2 (hf.ne hrs))⟩
    have hc : FreeSpace.mk x₀ c (y ∘ f) ∈ carrier (n + 1) x₀ {x₀} :=
      (mk_mem_carrier_singleton_iff (y := y ∘ f) h₂).2 fun r s hrs => by
        simpa [c, tail_widen] using d.2 (hf.ne hrs)
    refine ⟨⟨_, hc⟩, (hform k c (y ∘ f) hc h₂).trans (Eq.trans ?_ h₁)⟩
    simp only [c, tail_widen]
    rfl
  · obtain ⟨z, hz'⟩ := z
    subst hz
    exact (hform 0 _ _ hz' fun r => r.elim0).trans
      (FreeSpace.mk_eq_mk_iff.2 ⟨fun r => r.elim0, fun r => r.elim0⟩)

/-- A point of `Cₙ₊₁X` outside `Eₙ₊₁(X, *)`: the two halves of the unit cube in the first
coordinate, both labelled by a point other than the base point. -/
theorem exists_not_mem_carrier_singleton (n : ℕ) {x : X} (hx : x ≠ x₀) :
    ∃ c : Config (n + 1) 2, FreeSpace.mk x₀ c (fun _ => x) ∉ carrier (n + 1) x₀ {x₀} := by
  refine ⟨Config.ofCorners (fun r => Fin.cons ((r : ℕ) / 2) 0)
    (fun r => Fin.cons (((r : ℕ) + 1) / 2) 1) (fun r => Fin.cases ?_ fun i => by simp)
    (fun r s hrs => ⟨0, ?sep⟩), fun h => ?not_mem⟩
  case sep => fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | norm_num
  case not_mem =>
    obtain ⟨i, hi, hi'⟩ := (disjoint_tail_iff _ _).1
      ((mk_mem_carrier_singleton_iff fun _ => hx).1 h (show (0 : Fin 2) ≠ 1 by decide))
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
    norm_num [Config.ofCorners, Cube.ofCorners] at hi'
  fin_cases r <;> norm_num

end FoundationalLemmas.RelativeLittleCubes
