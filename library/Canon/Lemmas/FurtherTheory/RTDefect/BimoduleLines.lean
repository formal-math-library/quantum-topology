/-
Lines between two walls of the same regions.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.BimodImage
import Canon.Lemmas.FurtherTheory.RTDefect.RegionLine
import Canon.Lemmas.FurtherTheory.RTDefect.WallEquivalence

/-!
# Lines between two walls

The labels of a line between two walls of the same regions are the bimodules over the algebras of
the walls in the product of the regions (`FurtherTheory.RTDefect.bimodLine`).  If the regions are
different, these are the bimodules in `C ⊠ D^rev`
(`FurtherTheory.RTDefect.exists_line_iff_exists_bimod`).
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect

noncomputable section

universe v

namespace FurtherTheory.RTDefect

attribute [local instance] regionPivotal

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {i j : ι}

/-- Two walls `A` and `D` between the regions `i` and `j`, as a loop around a line between them
crosses them. -/
abbrev parallelWalls (A D : SurfaceLabel (P i j)) : Fin 2 → WallLabel P × ℤˣ :=
  ![(⟨i, j, A⟩, 1), (⟨i, j, D⟩, -1)]

/-- A wall between two regions as a wall among the regions of this loop. -/
abbrev loopWall (A : SurfaceLabel (P i j)) : WallAmong P (loopRegions ![i, j, i]) :=
  ⟨⟨i, j, A⟩, mem_loopRegions ![i, j, i] 0, mem_loopRegions ![i, j, i] 1⟩

variable (A D : SurfaceLabel (P i j))
  (h : IsRibbon (regionProduct E (loopRegions ![i, j, i])).twist)

/-- The bimodules over the algebras of two walls in the product of the regions. -/
abbrev WallBimod :=
  Bimod ⟨((loopWall A).algebra E h).obj⟩ ⟨((loopWall D).algebra E h).obj⟩

/-- The multimodule of a bimodule. -/
def bimodEquiv :
    WallBimod A D h ≃ WallMultimodule _ h ![(loopWall A, 1), (loopWall D, -1)] :=
  (Equiv.ofBijective _ (CyclicMultimodule.bijective_toBimod (B := regionRibbon E _ h)
    (alg := fun w : WallAmong P (loopRegions ![i, j, i]) => ⟨(w.algebra E h).obj⟩)
    (a := loopWall A) (d := loopWall D))).symm

/-- The label of a line between two walls that is given by a bimodule. -/
def bimodLine (X : WallBimod A D h) : LineLabel P E :=
  let list : Fin 2 → WallAmong P _ × ℤˣ := ![(loopWall A, 1), (loopWall D, -1)]
  { size := 2
    region := ![i, j, i]
    region_last := rfl
    wall a := (list a).1
    sign a := (list a).2
    source_wall := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    target_wall := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    isRibbon := h
    multimodule := bimodEquiv A D h X }

theorem obj_bimodLine (X : WallBimod A D h) : (bimodLine A D h X).obj = X.X :=
  congrArg (fun Y : WallBimod A D h => Y.X) ((bimodEquiv A D h).symm_apply_apply X)

theorem bimodLine_injective : (bimodLine A D h).Injective := fun _ _ hXY =>
  (bimodEquiv A D h).injective (eq_of_heq (LineLabel.mk.inj hXY).2.2.2.2)

/-- Every label of a line between the two walls is one of these. -/
theorem exists_eq_bimodLine (x : LineLabel P E) (hn : x.size = 2)
    (hw : ∀ a, ((x.wall a).1, x.sign a) = parallelWalls A D (a.cast hn)) :
    ∃ X, x = bimodLine A D h X := by
  obtain ⟨n, region, h0, wall, sign, hs, ht, hE, M⟩ := x
  obtain rfl : n = 2 := hn
  obtain ⟨hA, hA'⟩ : (wall 0).1 = ⟨i, j, A⟩ ∧ sign 0 = 1 := Prod.mk.inj (hw 0)
  obtain ⟨hD, hD'⟩ : (wall 1).1 = ⟨i, j, D⟩ ∧ sign 1 = -1 := Prod.mk.inj (hw 1)
  have h₀ : region 0 = i := by simpa [hA, hA'] using (hs 0).symm
  have h₁ : region 1 = j := by simpa [hA, hA'] using (ht 0).symm
  obtain rfl : region = ![i, j, i] :=
    funext fun a => match a with
      | 0 => h₀
      | 1 => h₁
      | 2 => h0.trans h₀
  obtain rfl : wall = fun a => ((![(loopWall A, 1), (loopWall D, -1)] : Fin 2 → _ × ℤˣ) a).1 :=
    funext (Fin.forall_fin_two.2 ⟨Subtype.ext hA, Subtype.ext hD⟩)
  obtain rfl : sign = fun a => ((![(loopWall A, 1), (loopWall D, -1)] : Fin 2 → _ × ℤˣ) a).2 :=
    funext (Fin.forall_fin_two.2 ⟨hA', hD'⟩)
  obtain ⟨X, rfl⟩ := (bimodEquiv A D h).surjective M
  exact ⟨X, rfl⟩

include h in
/-- **Between two different regions** the lines between two walls are the bimodules over their
algebras in `C ⊠ D^rev`. -/
theorem exists_line_iff_exists_bimod (hij : i ≠ j) (X : (P i j).carrier) :
    (∃ (x : LineLabel P E) (hn : x.size = 2) (hi : i ∈ loopRegions x.region)
      (hj : j ∈ loopRegions x.region),
      (∀ a, ((x.wall a).1, x.sign a) = parallelWalls A D (a.cast hn)) ∧
        Nonempty ((wallFunctor P E _ hi hj).obj X ≅ x.obj)) ↔
      ∃ M : Bimod ⟨A.obj⟩ ⟨D.obj⟩, Nonempty (X ≅ M.X) := by
  let F := wallFunctor P E _ (mem_loopRegions ![i, j, i] 0) (mem_loopRegions ![i, j, i] 1)
  have : F.IsEquivalence := isEquivalence_wallFunctor P E hij fun a => by
    simp [Fin.exists_fin_succ, eq_comm, or_comm]
  refine Iff.trans ⟨?_, ?_⟩ (exists_bimod_map_iff F _ _ X)
  · rintro ⟨x, hn, hi, hj, hw, ⟨e⟩⟩
    obtain ⟨N, rfl⟩ := exists_eq_bimodLine A D h x hn hw
    exact ⟨N, ⟨e ≪≫ eqToIso (obj_bimodLine A D h N)⟩⟩
  · rintro ⟨N, ⟨e⟩⟩
    exact ⟨bimodLine A D h N, rfl, _, _, Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
      ⟨e ≪≫ eqToIso (obj_bimodLine A D h N).symm⟩⟩

end FurtherTheory.RTDefect

end
