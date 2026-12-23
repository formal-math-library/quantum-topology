import Canon.Lemmas.Jacobi.Wheeling.ColouredWheel
import Canon.Lemmas.Jacobi.Wheeling.Doubling
import Canon.Lemmas.Jacobi.Wheeling.Kernel

/-!
# Doubling the colour of a wheel

The wheel with `n` spokes, placed with its legs at a plain colour `x`, is the coloured wheel whose
spokes all have the colour `x`. Doubling the colour `x` into `x` and `y` turns it into the sum of
the `2 ^ n` wheels whose spokes are coloured by `x` and `y` in all possible ways: the diagram
form of the expansion of `(x + y) ^ n` into words.
-/

noncomputable section

namespace Jacobi

open TangleDiagram Diagram

variable {S : Type} [DecidableEq S]

namespace TangleDiagram

/-- The legs of the wheel placed at the site `x` next to the empty diagram are those of the
coloured wheel whose spokes all have the colour `x`. -/
theorem legs_unionAt_wheelDiagram_empty (x t : S) (n : ℕ) :
    (List.finRange n).filter (fun _ => x = t)
      = ((if t = x then (List.finRange n).map Sum.inl else []) ++
          ([] : List Empty).map Sum.inr).map (Equiv.sumEmpty (Fin n) Empty) := by
  by_cases h : t = x
  · subst h
    simp [Function.comp_def]
  · have h' : ¬ x = t := fun e => h e.symm
    simp [h, h']

/-- The wheel with `n` spokes placed at the site `x` next to the empty diagram is identified
with the coloured wheel whose spokes all have the colour `x`. -/
theorem iso_unionAt_wheelDiagram_empty (κ : S → SiteKind) (x : S) (n : ℕ) :
    Iso κ (unionAt x (wheelDiagram n) (empty S)) (colouredWheel fun _ : Fin n => x) := by
  have key : ∀ z : HalfEdge (Fin n) (Fin n),
      halfEdgeEquiv (Equiv.sumEmpty (Fin n) Empty) (Equiv.sumEmpty (Fin n) Empty)
        (sumEquiv (Fin n) Empty (Fin n) Empty (Sum.inl z)) = z := by
    rintro (⟨e, i⟩ | l) <;> rfl
  refine Iso.of_pair (D := unionAt x (wheelDiagram n) (empty S))
    (E := colouredWheel fun _ : Fin n => x) (Equiv.sumEmpty (Fin n) Empty)
    (Equiv.sumEmpty (Fin n) Empty) (fun z => ?_) (fun t => ?_)
  · obtain ⟨z, rfl⟩ := (sumEquiv (Fin n) Empty (Fin n) Empty).surjective z
    rcases z with w | y
    · refine (congrArg _ (key w)).trans ?_
      refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.sumEmpty (Fin n) Empty)
        (Equiv.sumEmpty (Fin n) Empty)) (unionAt_pair_inl x (wheelDiagram n) (empty S) w).symm)
      exact (key _).symm
    · rcases y with ⟨v, _⟩ | l
      · exact v.elim
      · exact l.elim
  · exact SiteKind.SameLegs.of_eq _ (legs_unionAt_wheelDiagram_empty x t n)

/-- The legs at a site of the wheel all of whose spokes have the colour `x`, once the legs of a
set `T` have been moved to another colour `y`: the spokes whose new colour is the site. -/
theorem movedLegs_colouredWheel_const {x y : S} (hxy : x ≠ y) (n : ℕ) (T : Finset (Fin n))
    (s : S) :
    movedLegs (s = x) (s = y) T ((List.finRange n).filter fun _ => x = s)
        ((List.finRange n).filter fun _ => x = x)
      = (List.finRange n).filter fun i => (if i ∈ T then y else x) = s := by
  unfold movedLegs
  by_cases hsx : s = x
  · subst hsx
    have hsy : ¬ s = y := hxy
    simp only [hsy, if_false, List.append_nil, true_and, decide_true, List.filter_true]
    refine List.filter_congr fun i _ => ?_
    by_cases hi : i ∈ T
    · simp [hi, Ne.symm hxy]
    · simp [hi]
  · have hxs : ¬ x = s := fun e => hsx e.symm
    by_cases hsy : s = y
    · subst hsy
      simp only [hxs, decide_false, List.filter_false, if_true, decide_true, List.filter_true]
      refine List.filter_congr fun i _ => ?_
      by_cases hi : i ∈ T
      · simp [hi]
      · simp [hi, hxs]
    · have hys : ¬ y = s := fun e => hsy e.symm
      simp only [hxs, decide_false, List.filter_false, hsy, if_false]
      change _ = List.filter (fun i => decide ((if i ∈ T then y else x) = s)) (List.finRange n)
      symm
      rw [List.filter_nil, List.append_nil, List.filter_eq_nil_iff]
      intro i _
      by_cases hi : i ∈ T
      · simp [hi, hys]
      · simp [hi, hxs]

/-- Moving the legs of a set `T` of the wheel all of whose spokes have the colour `x` to another
colour `y` gives the coloured wheel whose spokes in `T` have the colour `y` and whose other
spokes have the colour `x`. -/
theorem iso_recolour_colouredWheel_const (κ : S → SiteKind) {x y : S} (hxy : x ≠ y) (n : ℕ)
    (T : Finset (Fin n)) :
    Iso κ (colouredWheel fun i : Fin n => if i ∈ T then y else x)
      ((colouredWheel fun _ : Fin n => x).recolour x y T) :=
  Iso.of_sameLegs rfl (fun s => SiteKind.SameLegs.of_eq _
    (movedLegs_colouredWheel_const hxy n T s)) ..

end TangleDiagram

namespace TangleSpace

variable {k : Type*} [CommRing k] (κ : S → SiteKind)

/-- The doubling of the wheel all of whose spokes have the colour `x` is the sum, over the sets
`T` of spokes, of the coloured wheels whose spokes in `T` have the colour `y` and whose other
spokes have the colour `x`. -/
theorem doubling_of_colouredWheel_const {x y : S} (hx : κ x = SiteKind.asterisk)
    (hy : κ y = SiteKind.asterisk) (hxy : x ≠ y) (n : ℕ) :
    doubling (k := k) κ x y hx hy (of k κ (colouredWheel fun _ : Fin n => x))
      = ∑ T : Finset (Fin n), of k κ (colouredWheel fun i : Fin n => if i ∈ T then y else x) := by
  have e : (List.toFinset ((colouredWheel fun _ : Fin n => x).legs x) : Finset (Fin n))
      = Finset.univ := by
    ext i
    exact ⟨fun _ => Finset.mem_univ i, fun _ =>
      List.mem_toFinset.mpr ((mem_colouredWheel_legs (fun _ : Fin n => x) x i).mpr rfl)⟩
  rw [doubling_of]
  change ∑ T ∈ (Finset.powerset (List.toFinset ((colouredWheel fun _ : Fin n => x).legs x)) :
    Finset (Finset (Fin n))), of k κ ((colouredWheel fun _ : Fin n => x).recolour x y T) = _
  rw [e, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun T _ => of_iso (iso_recolour_colouredWheel_const κ hxy n T)

/-- The doubling of the wheel all of whose spokes have the first of two colours is the sum of the
coloured wheels over all colourings of the spokes by the two colours. -/
theorem doubling_of_colouredWheel (col : Fin 2 → S) (h0 : κ (col 0) = SiteKind.asterisk)
    (h1 : κ (col 1) = SiteKind.asterisk) (h01 : col 0 ≠ col 1) (n : ℕ) :
    doubling (k := k) κ (col 0) (col 1) h0 h1 (of k κ (colouredWheel fun _ : Fin n => col 0))
      = ∑ w : Fin n → Fin 2, of k κ (colouredWheel (col ∘ w)) := by
  rw [doubling_of_colouredWheel_const κ h0 h1 h01]
  refine Fintype.sum_bijective (fun (T : Finset (Fin n)) (i : Fin n) => if i ∈ T then 1 else 0)
    ?_ _ _ fun T => ?_
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun w => Finset.univ.filter fun i => w i = 1, fun T => ?_, fun w => ?_⟩
    · ext i
      by_cases hi : i ∈ T <;> simp [hi]
    · funext i
      have h := Fin.exists_fin_two.mp ⟨w i, rfl⟩
      rcases h with h | h <;> simp [h]
  · congr 2
    funext i
    by_cases hi : i ∈ T <;> simp [hi]

variable (k) [Invertible (2 : k)]
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The wheel with `n` spokes with its legs at the plain colour `x` is the class of the coloured
wheel whose spokes all have the colour `x`. -/
theorem colourHom_wheel (x : S) (hx : κ x = SiteKind.asterisk) (n : ℕ) :
    colourHom k κ x hx (wheel k n) = of k κ (colouredWheel fun _ : Fin n => x) := by
  rw [colourHom_apply, stack_one_def]
  exact (union_of_of k κ x (Or.inl hx) (wheelDiagram n) (empty S)).trans
    (of_iso (iso_unionAt_wheelDiagram_empty κ x n)).symm

/-- The doubling of the wheel with `n` spokes with its legs at the first of two plain colours is
the sum of the coloured wheels over all colourings of the spokes by the two colours. -/
theorem doubling_colourHom_wheel (col : Fin 2 → S) (h0 : κ (col 0) = SiteKind.asterisk)
    (h1 : κ (col 1) = SiteKind.asterisk) (h01 : col 0 ≠ col 1) (n : ℕ) :
    doubling κ (col 0) (col 1) h0 h1 (colourHom k κ (col 0) h0 (wheel k n))
      = ∑ w : Fin n → Fin 2, of k κ (colouredWheel (col ∘ w)) := by
  rw [colourHom_wheel, doubling_of_colouredWheel κ col h0 h1 h01]

end TangleSpace

end Jacobi

end
