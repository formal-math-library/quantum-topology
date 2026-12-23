/-
The crossings of the arcs of a planar open book.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.UnderArc

/-!
# The crossings of the arcs of a planar open book

The vertical lines above the slots of a planar open book and the images under its monodromy of the
vertical lines below the slots cross each other in finitely many points. Here the crossings are
numbered and listed along both families of arcs. The numbering is shared by the link diagram and by
the Heegaard diagram which the open book gives.

## Main definitions

* `FurtherProofs.KuperbergHennings.ArcCrossings w κ d m`: a numbering of the crossings by `Fin m`.

## Main results

* `FurtherProofs.KuperbergHennings.exists_arcCrossings`: the crossings can be numbered.
-/

open Complex (I)
open Set

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- A numbering of the crossings of the vertical lines above the slots with the images under the
monodromy of the vertical lines below, at the distance `d` from the slots. The crossing `x` lies on
the line above the slot `line x` at the height `height x`; it is the image of the point at the depth
`depth x` on the line below the slot `image x`. -/
structure ArcCrossings (w : List (Fin (n - 1) × Bool)) (κ : Fin n → ℤ) (d : ℝ) (m : ℕ) where
  /-- The slot below a crossing. -/
  line : Fin m → Fin n
  /-- The slot whose line has its image through a crossing. -/
  image : Fin m → Fin n
  /-- The height of a crossing. -/
  height : Fin m → ℝ
  /-- The depth of the point which the monodromy moves to a crossing. -/
  depth : Fin m → ℝ
  /-- The labels on a vertical line, from the slot upwards. -/
  lineList : Fin n → List (Fin m)
  /-- The labels on the image of a line, towards the slot. -/
  imageList : Fin n → List (Fin m)
  height_pos : ∀ x, 0 < height x
  depth_pos : ∀ x, 0 < depth x
  underArc_eq : ∀ x, underArc w κ ((image x).val + d) (-depth x) = (line x).val + height x * I
  label_injective : ∀ x y, line x = line y → height x = height y → x = y
  exists_label : ∀ (j k : Fin n) (s t : ℝ), 0 < s → 0 < t →
    underArc w κ (k.val + d) (-t) = j.val + s * I →
      ∃ x, line x = j ∧ height x = s ∧ image x = k ∧ depth x = t
  pairwise_lineList : ∀ j, (lineList j).Pairwise fun x y => height x < height y
  mem_lineList : ∀ j x, x ∈ lineList j ↔ line x = j
  pairwise_imageList : ∀ k, (imageList k).Pairwise fun x y => depth y < depth x
  mem_imageList : ∀ k x, x ∈ imageList k ↔ image x = k

/-- The elements of a finite type with a property are listed in the order of a function which tells
them apart. -/
theorem exists_list_pairwise_lt {X : Type*} [Fintype X] (P : X → Prop) (f : X → ℝ)
    (hf : ∀ x y, P x → P y → f x = f y → x = y) :
    ∃ l : List X, l.Pairwise (fun x y => f x < f y) ∧ ∀ x, x ∈ l ↔ P x := by
  classical
  let r : X → X → Prop := fun x y => f x ≤ f y
  have : Std.Total r := ⟨fun x y => le_total _ _⟩
  have : IsTrans X r := ⟨fun x y z => le_trans⟩
  let l := (Finset.univ.filter P).toList.insertionSort r
  have hp := List.perm_insertionSort r (Finset.univ.filter P).toList
  have hl : ∀ x, x ∈ l ↔ P x := fun x => by
    rw [hp.mem_iff, Finset.mem_toList, Finset.mem_filter, and_iff_right (Finset.mem_univ x)]
  refine ⟨l, ?_, hl⟩
  have h1 : l.Pairwise r := List.pairwise_insertionSort r _
  have h2 : l.Nodup := hp.nodup_iff.2 (Finset.nodup_toList _)
  refine (h1.and h2).imp_of_mem fun {x y} hx hy h => lt_of_le_of_ne h.1 fun he => ?_
  exact h.2 (hf x y ((hl x).1 hx) ((hl y).1 hy) he)

variable {w : List (Fin (n - 1) × Bool)} {κ : Fin n → ℤ} {d : ℝ}

/-- **The crossings of transverse arcs can be numbered.** -/
theorem exists_arcCrossings (hd : 0 < d) (hd1 : d < 1) (h : ∀ (k j : Fin n) (s : ℝ),
    (underArc w κ (k.val + d) s).re = j.val → (deriv (underArc w κ (k.val + d)) s).re ≠ 0) :
    ∃ m, Nonempty (ArcCrossings w κ d m) := by
  classical
  let S : Set (Fin n × Fin n × ℝ) := {p | (underArc w κ (p.2.1.val + d) (-p.2.2)).re = p.1.val ∧
    0 < (underArc w κ (p.2.1.val + d) (-p.2.2)).im ∧ 0 < p.2.2}
  have hS : S.Finite := by
    refine (Set.finite_iUnion fun j : Fin n => Set.finite_iUnion fun k : Fin n =>
      ((finite_crossings hd hd1 h k j).image fun t => (j, k, -t))).subset ?_
    rintro ⟨j, k, t⟩ ht
    exact mem_iUnion₂.2 ⟨j, k, -t, ht.1, by simp⟩
  have : Fintype S := hS.fintype
  let e := Fintype.equivFin S
  have he : ∀ x : Fin (Fintype.card S),
      underArc w κ ((e.symm x).1.2.1.val + d) (-(e.symm x).1.2.2) =
      (e.symm x).1.1.val +
        ((underArc w κ ((e.symm x).1.2.1.val + d) (-(e.symm x).1.2.2)).im : ℝ) * I := fun x =>
    Complex.ext (by simpa using (e.symm x).2.1) (by simp)
  have hu : ∀ x y : Fin (Fintype.card S),
      underArc w κ ((e.symm x).1.2.1.val + d) (-(e.symm x).1.2.2) =
      underArc w κ ((e.symm y).1.2.1.val + d) (-(e.symm y).1.2.2) → x = y := fun x y hxy => by
    have h1 := eq_of_underArc_eq hxy
    have h2 : (e.symm x).1.1.val = (e.symm y).1.1.val := by
      have h3 := (e.symm x).2.1.symm.trans ((congrArg Complex.re hxy).trans (e.symm y).2.1)
      exact_mod_cast h3
    have h4 : (e.symm x).1.2.1.val = (e.symm y).1.2.1.val := by
      exact_mod_cast add_right_cancel h1.1
    exact e.symm.injective (Subtype.ext (Prod.ext (Fin.ext h2)
      (Prod.ext (Fin.ext h4) (neg_injective h1.2))))
  have hinj : ∀ x y : Fin (Fintype.card S), (e.symm x).1.1 = (e.symm y).1.1 →
      (underArc w κ ((e.symm x).1.2.1.val + d) (-(e.symm x).1.2.2)).im =
        (underArc w κ ((e.symm y).1.2.1.val + d) (-(e.symm y).1.2.2)).im → x = y := fun x y h1 h2 =>
    hu x y (by rw [he x, he y, h1, h2])
  choose lo hlo hlo' using fun j : Fin n => exists_list_pairwise_lt
    (fun x : Fin (Fintype.card S) => (e.symm x).1.1 = j)
    (fun x => (underArc w κ ((e.symm x).1.2.1.val + d) (-(e.symm x).1.2.2)).im)
    fun x y hx hy h2 => hinj x y (hx.trans hy.symm) h2
  choose lu hlu hlu' using fun k : Fin n => exists_list_pairwise_lt
    (fun x : Fin (Fintype.card S) => (e.symm x).1.2.1 = k) (fun x => -(e.symm x).1.2.2)
    fun x y hx hy h2 => hu x y (by rw [hx, hy, neg_injective h2])
  refine ⟨Fintype.card S, ⟨{
    line := fun x => (e.symm x).1.1
    image := fun x => (e.symm x).1.2.1
    height := fun x => (underArc w κ ((e.symm x).1.2.1.val + d) (-(e.symm x).1.2.2)).im
    depth := fun x => (e.symm x).1.2.2
    lineList := lo
    imageList := lu
    height_pos := fun x => (e.symm x).2.2.1
    depth_pos := fun x => (e.symm x).2.2.2
    underArc_eq := he
    label_injective := hinj
    exists_label := fun j k s t hs ht h1 => ?_
    pairwise_lineList := hlo
    mem_lineList := hlo'
    pairwise_imageList := fun k => (hlu k).imp fun h => neg_lt_neg_iff.1 h
    mem_imageList := hlu' }⟩⟩
  have h2 : (underArc w κ (k.val + d) (-t)).im = s := by rw [h1]; simp
  have hm : (j, k, t) ∈ S := ⟨by simp only [h1]; simp, by simp only [h2]; exact hs, ht⟩
  refine ⟨e ⟨_, hm⟩, ?_, ?_, ?_, ?_⟩ <;> simp only [e.symm_apply_apply]
  exact h2

end FurtherProofs.KuperbergHennings

end
