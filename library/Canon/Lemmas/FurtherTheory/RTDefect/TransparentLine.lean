/-
Lines between transparent walls.
-/
import Canon.DefectTQFT.RTDefect.Labels
import Canon.Lemmas.DefectTQFT.RTDefect.UnitLabel
import Canon.Lemmas.FurtherTheory.RTDefect.UnitMultimodule

/-!
# Lines between transparent walls

Every loop of regions with signs carries lines whose walls are labelled by units.

* `FurtherTheory.RTDefect.transparentWall`: the wall of the unit between two regions.
* `FurtherTheory.RTDefect.transparentLine`: the line of the unit among such walls.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.RTDefect

noncomputable section

universe v

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

attribute [local instance] FrobeniusObj.instTensorUnit regionPivotal

/-- The wall of the unit between two regions. -/
def transparentWall {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) : WallAmong P S :=
  ⟨⟨i, j, { obj := 𝟙_ _
            isDeltaSeparableSymmetric := isDeltaSeparableSymmetric_tensorUnit (P i j).isTwist }⟩,
    hi, hj⟩

/-- The unit of the algebra of a transparent wall is an isomorphism. -/
theorem isIso_one_transparent {S : Finset ι} (h : IsRibbon (regionProduct E S).twist) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (s : ℤˣ) :
    IsIso η[(signedAlgebra (regionRibbon E S h) (fun w : WallAmong P S => ⟨(w.algebra E h).obj⟩)
      (transparentWall P hi hj, s)).X] := by
  refine isIso_one_signedAlgebra _ _ ?_
  let F := wallFunctor P E S hi hj
  exact (inferInstance : IsIso (Functor.LaxMonoidal.ε F ≫ F.map (𝟙 (𝟙_ _))))

/-- A line of the unit among transparent walls between given regions. -/
def transparentLine {n : ℕ} (r : Fin (n + 1) → ι) (h0 : r (Fin.last n) = r 0) (s : Fin n → ℤˣ)
    (h : IsRibbon (regionProduct E (loopRegions r)).twist) : LineLabel P E where
  size := n
  region := r
  region_last := h0
  wall i := transparentWall P (mem_loopRegions r (if s i = 1 then i.castSucc else i.succ))
    (mem_loopRegions r (if s i = 1 then i.succ else i.castSucc))
  sign := s
  source_wall _ := rfl
  target_wall _ := rfl
  isRibbon := h
  multimodule := .ofUnits (fun _ => isIso_one_transparent P E h _ _ _) (𝟙_ _)
    (fun _ _ _ => Iso.refl _) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ => (Iso.refl_trans _).symm)
    fun _ _ => Iso.ext (regionProduct E _).isTwist.app_unit.symm

end FurtherTheory.RTDefect

end
