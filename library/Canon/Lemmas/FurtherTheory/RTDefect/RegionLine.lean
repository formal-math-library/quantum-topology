/-
Lines inside one region.
-/
import Canon.DefectTQFT.RTDefect.Labels
import Canon.Lemmas.FurtherTheory.RTDefect.Multimodule
import Canon.Lemmas.FurtherTheory.RTDefect.RegionSlot

/-!
# Lines inside one region

With the same region on all sides a label of a line is a cyclic multimodule in the category of this
region.

* `FurtherTheory.RTDefect.bijective_regionFunctor_map`,
  `FurtherTheory.RTDefect.exists_regionFunctor_iso`: the product of one region is its category.
* `FurtherTheory.RTDefect.HasObject x X`: the object of the line `x` is the object `X` of a region.
* `FurtherTheory.RTDefect.regionLine`: the label of a cyclic multimodule in one region.
* `FurtherTheory.RTDefect.exists_eq_regionLine`: every label in one region is of this form.
* `FurtherTheory.RTDefect.bulkLine P E r X h hX`: the line without walls with the object `X`.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect

noncomputable section

universe v

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

section Single

variable {S : Finset ι} {r : ι} (hS : S = {r}) (hr : r ∈ S)

include hS

/-- The functor of a region to the product of this region alone is fully faithful. -/
theorem bijective_regionFunctor_map (X Y : C r) :
    Function.Bijective ((regionFunctor E S hr).map : (X ⟶ Y) → _) := by
  have key : ∀ (l : List ι) (_ : l = [r]) (a : Fin l.length) (h : l.get a = r),
      Function.Bijective ((factorFunctor E l.get a h).map : (X ⟶ Y) → _) := by
    rintro _ rfl a h
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact bijective_slot_map (E [r].get) X Y
  exact key _ (hS ▸ Finset.toList_singleton r) _ _

/-- If the region has finite direct sums, every object of the product comes from it. -/
theorem exists_regionFunctor_iso [Limits.HasFiniteBiproducts (C r)]
    (Z : (regionProduct E S).carrier) :
    ∃ X : C r, Nonempty ((regionFunctor E S hr).obj X ≅ Z) := by
  have key : ∀ (l : List ι) (_ : l = [r]) (a : Fin l.length) (h : l.get a = r)
      (Z : (E l.get).carrier), ∃ X : C r, Nonempty ((factorFunctor E l.get a h).obj X ≅ Z) := by
    rintro _ rfl a h Z
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    have : Limits.HasFiniteBiproducts (C ([r].get 0)) := ‹_›
    exact exists_slot_iso (E [r].get) Z
  exact key _ (hS ▸ Finset.toList_singleton r) _ _ Z

end Single

/-- The object of a line is the object `X` of one of its regions. -/
def HasObject (x : LineLabel P E) {r : ι} (X : C r) : Prop :=
  ∃ h : r ∈ loopRegions x.region, Nonempty ((regionFunctor E _ h).obj X ≅ x.obj)

attribute [local instance] regionPivotal

/-- The cyclic multimodules over a list of signed walls between the regions in `S`. -/
abbrev WallMultimodule (S : Finset ι) (h : IsRibbon (regionProduct E S).twist) {n : ℕ}
    (list : Fin n → WallAmong P S × ℤˣ) : Type (v + 1) :=
  CyclicMultimodule (regionRibbon E S h) (fun w : WallAmong P S => ⟨(w.algebra E h).obj⟩) list

/-- The label of a line whose different regions form the set `S`. -/
theorem exists_line_on {n : ℕ} (region : Fin (n + 1) → ι) (h0 : region (Fin.last n) = region 0)
    (sign : Fin n → ℤˣ) {S : Finset ι} (hS : loopRegions region = S)
    (wall : Fin n → WallAmong P S)
    (hs : ∀ i, (wall i).1.source = region (if sign i = 1 then i.castSucc else i.succ))
    (ht : ∀ i, (wall i).1.target = region (if sign i = 1 then i.succ else i.castSucc))
    (h : IsRibbon (regionProduct E S).twist) (M : WallMultimodule S h fun i => (wall i, sign i)) :
    ∃ (x : LineLabel P E) (hn : x.size = n), HEq x.obj M.obj ∧
      (∀ (r : ι) (X : C r), HasObject x X ↔
        ∃ hr : r ∈ S, Nonempty ((regionFunctor E S hr).obj X ≅ M.obj)) ∧
      ∀ i, (x.wall i).1 = (wall (i.cast hn)).1 ∧ x.sign i = sign (i.cast hn) := by
  subst hS
  exact ⟨⟨n, region, h0, wall, sign, hs, ht, h, M⟩, rfl, HEq.rfl, fun _ _ => Iff.rfl,
    fun _ => ⟨rfl, rfl⟩⟩

section Inside

variable (r : ι) (n : ℕ)

/-- The regions of a line with `n` walls inside the region `r`. -/
abbrev insideRegions : Finset ι :=
  loopRegions fun _ : Fin (n + 1) => r

theorem insideRegions_eq : insideRegions r n = {r} := by
  classical
  exact Finset.image_const Finset.univ_nonempty r

theorem mem_insideRegions : r ∈ insideRegions r n :=
  (insideRegions_eq r n).symm ▸ Finset.mem_singleton_self r

variable {r n}

theorem eq_of_mem_insideRegions {i : ι} (h : i ∈ insideRegions r n) : i = r :=
  Finset.mem_singleton.1 (insideRegions_eq r n ▸ h)

/-- The label of a line inside the region `r`. -/
def regionLine (h : IsRibbon (regionProduct E (insideRegions r n)).twist)
    (list : Fin n → WallAmong P (insideRegions r n) × ℤˣ) (M : WallMultimodule _ h list) :
    LineLabel P E where
  size := n
  region _ := r
  region_last := rfl
  wall i := (list i).1
  sign i := (list i).2
  source_wall i := eq_of_mem_insideRegions (list i).1.2.1
  target_wall i := eq_of_mem_insideRegions (list i).1.2.2
  isRibbon := h
  multimodule := M

/-- A label of a line that stays in one region is a cyclic multimodule there. -/
theorem exists_eq_regionLine (x : LineLabel P E) (r : ι) (hr : ∀ a, x.region a = r) :
    ∃ (n : ℕ) (h : IsRibbon (regionProduct E (insideRegions r n)).twist) (list : Fin n → _)
      (M : WallMultimodule _ h list), x = regionLine h list M := by
  obtain ⟨n, region, h0, wall, sign, hs, ht, h, M⟩ := x
  obtain rfl : region = fun _ => r := funext hr
  exact ⟨n, h, fun i => (wall i, sign i), M, rfl⟩

end Inside

variable (P E) in
/-- The line without walls with an object of trivial twist of the ribbon region `r`. -/
def bulkLine (r : ι) (X : C r) (h : IsRibbon (regionProduct E (insideRegions r 0)).twist)
    (hX : (θ r).hom.app X = 𝟙 X) : LineLabel P E :=
  regionLine h Fin.elim0 (.ofEmpty _ ((regionFunctor E _ (mem_insideRegions r 0)).obj X)
    ((twist_factorFunctor E _ _ _ X).trans
      ((congrArg _ hX).trans (CategoryTheory.Functor.map_id _ X))))

end FurtherTheory.RTDefect

end
