/-
Sums of the structure maps of a skew-commutative cube compose to zero.
-/
import Canon.Khovanov.SkewCube
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# The differential of a skew-commutative cube

Take direct sums of the objects of a skew cube over three families of subsets, each closed under
adding an element to a subset of the family before it.  A map between two consecutive sums that
sends the summand at `L` by the sum of the structure maps `ξ_a(L)`, the `a`-th term lying in the
summand at `La`, is a differential: two such maps compose to zero, because the two ways around
every square face cancel.  Its component from the summand at `L` to the summand at `La` is the
structure map, and its other components vanish.
-/

namespace KhovanovB.SkewCube

universe u v w

open CategoryTheory Limits

variable {I : Type u} [DecidableEq I]

/-- The pairs `(a, b)` of an element `a` outside `L` and an element `b` outside `La`, with `a`
and `b` exchanged. -/
def swapPair (L : Finset I) (x : Σ a : {a : I // a ∉ L}, {b : I // b ∉ insert a.1 L}) :
    Σ a : {a : I // a ∉ L}, {b : I // b ∉ insert a.1 L} :=
  ⟨⟨x.2.1, fun h => x.2.2 (Finset.mem_insert_of_mem h)⟩, ⟨x.1.1, fun h =>
    (Finset.mem_insert.1 h).elim (fun e => x.2.2 (Finset.mem_insert.2 (Or.inl e.symm))) x.1.2⟩⟩

/-- Exchanging the two elements of a pair twice gives the pair back: `swapPair L` is an involution.
-/
theorem swapPair_swapPair (L : Finset I)
    (x : Σ a : {a : I // a ∉ L}, {b : I // b ∉ insert a.1 L}) :
    swapPair L (swapPair L x) = x :=
  rfl

/-- No pair is fixed by `swapPair L`, because its two elements are distinct. -/
theorem swapPair_ne (L : Finset I) (x : Σ a : {a : I // a ∉ L}, {b : I // b ∉ insert a.1 L}) :
    swapPair L x ≠ x := fun h =>
  x.2.2 (Finset.mem_insert.2 (Or.inl (congrArg (fun y => y.1.1) h)))

/-- Adding an element to a subset with `i` elements gives a subset with `i + 1` elements. -/
theorem natCast_card_insert {L : Finset I} {a : I} (ha : a ∉ L) {i : ℤ} (h : (L.card : ℤ) = i) :
    ((insert a L).card : ℤ) = i + 1 := by
  rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, h]

variable [Fintype I] {B : Type v} [Category.{w} B] [Preadditive B] [HasFiniteBiproducts B]
  (V : SkewCube I B)

/-- Adding first `a` and then `b` to `L`, over all ordered pairs of distinct elements outside
`L`: the composites of the two structure maps, each followed by the inclusion of the summand at
`Lab`, add up to zero. -/
theorem sum_map_comp_map_comp_ι {R : Finset I → Prop} (L : Finset I)
    (hR : ∀ a b, a ∉ L → b ∉ insert a L → R (insert b (insert a L))) :
    ∑ a : {a : I // a ∉ L}, ∑ b : {b : I // b ∉ insert a.1 L},
      V.map L a.1 a.2 ≫ V.map (insert a.1 L) b.1 b.2 ≫
        biproduct.ι (fun L : {L : Finset I // R L} => V.obj L.1)
          ⟨insert b.1 (insert a.1 L), hR a.1 b.1 a.2 b.2⟩ = 0 := by
  rw [← Fintype.sum_sigma' fun (a : {a : I // a ∉ L}) (b : {b : I // b ∉ insert a.1 L}) =>
    V.map L a.1 a.2 ≫ V.map (insert a.1 L) b.1 b.2 ≫
      biproduct.ι (fun L : {L : Finset I // R L} => V.obj L.1)
        ⟨insert b.1 (insert a.1 L), hR a.1 b.1 a.2 b.2⟩]
  refine Finset.sum_ninvolution (swapPair L) (fun x => ?_) (fun x _ => swapPair_ne L x)
    (fun x => Finset.mem_univ _) (swapPair_swapPair L)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
  have hb' : b ∉ L := fun h => hb (Finset.mem_insert_of_mem h)
  have ha' : a ∉ insert b L := (swapPair L ⟨⟨a, ha⟩, ⟨b, hb⟩⟩).2.2
  have hι : biproduct.ι (fun L : {L : Finset I // R L} => V.obj L.1)
      ⟨insert a (insert b L), hR b a hb' ha'⟩ =
      eqToHom (congrArg V.obj (Finset.insert_comm a b L)) ≫
        biproduct.ι (fun L : {L : Finset I // R L} => V.obj L.1)
          ⟨insert b (insert a L), hR a b ha hb⟩ :=
    (biproduct.eqToHom_comp_ι (fun L : {L : Finset I // R L} => V.obj L.1)
      (j := ⟨insert a (insert b L), hR b a hb' ha'⟩) (j' := ⟨insert b (insert a L), hR a b ha hb⟩)
      (Subtype.ext (Finset.insert_comm a b L))).symm
  show V.map L a ha ≫ V.map (insert a L) b hb ≫
      biproduct.ι (fun L : {L : Finset I // R L} => V.obj L.1)
        ⟨insert b (insert a L), hR a b ha hb⟩ +
    V.map L b hb' ≫ V.map (insert b L) a ha' ≫
      biproduct.ι (fun L : {L : Finset I // R L} => V.obj L.1)
        ⟨insert a (insert b L), hR b a hb' ha'⟩ = 0
  rw [hι, ← Category.assoc, ← Category.assoc (V.map L b hb'), ← Category.assoc (V.map L b hb' ≫ _),
    ← Preadditive.add_comp, Category.assoc (V.map L b hb'), V.anticomm L a b ha hb' hb ha',
    zero_comp]

section Differential

variable {P Q R : Finset I → Prop}

/-- Two consecutive maps between direct sums of the objects of a skew cube, each sending the
summand at `L` by the sum of the structure maps `ξ_a(L)` into the summands at `La`, compose to
zero. -/
theorem comp_eq_zero_of_ι_comp (hPQ : ∀ L a, a ∉ L → P L → Q (insert a L))
    (hQR : ∀ L a, a ∉ L → Q L → R (insert a L))
    (d₁ : (⨁ fun L : {L : Finset I // P L} => V.obj L.1) ⟶
      ⨁ fun L : {L : Finset I // Q L} => V.obj L.1)
    (d₂ : (⨁ fun L : {L : Finset I // Q L} => V.obj L.1) ⟶
      ⨁ fun L : {L : Finset I // R L} => V.obj L.1)
    (h₁ : ∀ L : {L : Finset I // P L}, biproduct.ι _ L ≫ d₁ =
      ∑ a : {a : I // a ∉ L.1}, V.map L.1 a.1 a.2 ≫
        biproduct.ι (fun L : {L : Finset I // Q L} => V.obj L.1)
          ⟨insert a.1 L.1, hPQ L.1 a.1 a.2 L.2⟩)
    (h₂ : ∀ L : {L : Finset I // Q L}, biproduct.ι _ L ≫ d₂ =
      ∑ a : {a : I // a ∉ L.1}, V.map L.1 a.1 a.2 ≫
        biproduct.ι (fun L : {L : Finset I // R L} => V.obj L.1)
          ⟨insert a.1 L.1, hQR L.1 a.1 a.2 L.2⟩) :
    d₁ ≫ d₂ = 0 := by
  refine biproduct.hom_ext' _ _ fun L => ?_
  rw [comp_zero, ← Category.assoc, h₁, Preadditive.sum_comp]
  simp only [Category.assoc, h₂, Preadditive.comp_sum]
  exact V.sum_map_comp_map_comp_ι L.1 fun a b ha hb => hQR _ b hb (hPQ _ a ha L.2)

/-- The component at `(L, La)` of a map between direct sums of the objects of a skew cube that
sends the summand at `L` by the sum of the structure maps `ξ_a(L)` into the summands at `La`:
it is the structure map `ξ_a(L)`. -/
theorem ι_comp_π_insert (hPQ : ∀ L a, a ∉ L → P L → Q (insert a L))
    (d : (⨁ fun L : {L : Finset I // P L} => V.obj L.1) ⟶
      ⨁ fun L : {L : Finset I // Q L} => V.obj L.1)
    (h : ∀ L : {L : Finset I // P L}, biproduct.ι _ L ≫ d =
      ∑ a : {a : I // a ∉ L.1}, V.map L.1 a.1 a.2 ≫
        biproduct.ι (fun L : {L : Finset I // Q L} => V.obj L.1)
          ⟨insert a.1 L.1, hPQ L.1 a.1 a.2 L.2⟩)
    (L : {L : Finset I // P L}) (a : I) (ha : a ∉ L.1) :
    biproduct.ι _ L ≫ d ≫ biproduct.π (fun L : {L : Finset I // Q L} => V.obj L.1)
      ⟨insert a L.1, hPQ L.1 a ha L.2⟩ = V.map L.1 a ha := by
  rw [← Category.assoc, h, Preadditive.sum_comp,
    Finset.sum_eq_single_of_mem (⟨a, ha⟩ : {a : I // a ∉ L.1}) (Finset.mem_univ _)]
  · rw [Category.assoc, biproduct.ι_π_self, Category.comp_id]
  · rintro ⟨b, hb⟩ _ hne
    rw [Category.assoc, biproduct.ι_π_ne, comp_zero]
    intro e
    have e' : insert b L.1 = insert a L.1 := congrArg Subtype.val e
    have hba : b ∈ insert a L.1 := e' ▸ Finset.mem_insert_self b L.1
    exact hne (Subtype.ext ((Finset.mem_insert.1 hba).resolve_right hb))

/-- The component at `(L, L')` of such a map vanishes when `L'` is not `La` for an element `a`
outside `L`. -/
theorem ι_comp_π_eq_zero (hPQ : ∀ L a, a ∉ L → P L → Q (insert a L))
    (d : (⨁ fun L : {L : Finset I // P L} => V.obj L.1) ⟶
      ⨁ fun L : {L : Finset I // Q L} => V.obj L.1)
    (h : ∀ L : {L : Finset I // P L}, biproduct.ι _ L ≫ d =
      ∑ a : {a : I // a ∉ L.1}, V.map L.1 a.1 a.2 ≫
        biproduct.ι (fun L : {L : Finset I // Q L} => V.obj L.1)
          ⟨insert a.1 L.1, hPQ L.1 a.1 a.2 L.2⟩)
    (L : {L : Finset I // P L}) (L' : {L : Finset I // Q L})
    (hL' : ∀ a, a ∉ L.1 → insert a L.1 ≠ L'.1) :
    biproduct.ι _ L ≫ d ≫ biproduct.π (fun L : {L : Finset I // Q L} => V.obj L.1) L' = 0 := by
  rw [← Category.assoc, h, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Category.assoc, biproduct.ι_π_ne, comp_zero]
  exact fun e => hL' a.1 a.2 (congrArg Subtype.val e)

end Differential

end KhovanovB.SkewCube
