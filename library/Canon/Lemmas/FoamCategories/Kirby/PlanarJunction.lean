/-
Births, saddles and deaths of planar smoothings, and dots on them.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.SignedCrossing
import Canon.Lemmas.FoamCategories.Kirby.DottedSlide
import Canon.Lemmas.FoamCategories.Kirby.SurfaceDegree

/-!
# Maps between planar smoothings

The bare disks between two smoothings have the degree of their circles and generate without
torsion.  A saddle and the saddle back are the two dots.

## Main results

* `FoamCat.exists_eq_smul_of_hom_eq_bareDisks`: the bare disks generate.
* `FoamCat.homMk_saddle_comp_saddle`: neck cutting.
-/

open CategoryTheory BarNatan Finset
open BarNatan.Cobordism (lowPort)

noncomputable section

namespace FoamCat

variable {k : ℕ} {O O' O'' : Smoothing k}

/-- The bare disks have the degree of their circles. -/
theorem degree_bareDisks (O O' : Smoothing k) :
    (bareDisks O O').toCobordism.degree =
      arcCircles O O' + Fintype.card O.Loop + Fintype.card O'.Loop -
        #{i : Fin k | Even (i : ℕ)} := by
  refine (((bareDisks O O').toCobordism.degree_eq_sub).trans
    ((DottedCobordism.deg_ofCobordism _).symm.trans ?_)).trans (deg_bareDisks O O')
  rw [eq_bareDisks_of_degree_eq (bareDisks O O').toCobordism rfl rfl]

/-- Between equal pairings the bare disks count the loops. -/
theorem degree_bareDisks_of_pair_eq (h : O.pair = O'.pair) :
    (bareDisks O O').toCobordism.degree = Fintype.card O.Loop + Fintype.card O'.Loop := by
  rw [degree_bareDisks]
  have h1 := two_mul_arcCircles_of_pair_eq h
  have h2 := two_mul_card_even O
  omega

/-- Between pairings that differ in two arcs they count one less. -/
theorem degree_bareDisks_of_two_arcs {a b : Fin k} (hne : O.pair ≠ O'.pair)
    (h : ∀ i, i ≠ a → i ≠ O.pair a → i ≠ b → i ≠ O.pair b → O'.pair i = O.pair i) :
    (bareDisks O O').toCobordism.degree = Fintype.card O.Loop + Fintype.card O'.Loop - 1 := by
  rw [degree_bareDisks]
  have h1 := two_mul_arcCircles_of_two_arcs hne h
  have h2 := two_mul_card_even O
  omega

/-- The disks over a pairing are the product cobordism. -/
theorem bareDisks_self (O : Smoothing k) [IsEmpty O.Loop] :
    bareDisks O O = DottedCobordism.id O :=
  (eq_bareDisks_of_degree_eq (Cobordism.id O) rfl (by
    rw [Cobordism.degree_id, degree_bareDisks_of_pair_eq rfl, Fintype.card_eq_zero]
    rfl)).symm

/-- The disks with a dot on one circle are the bare disks with a dot. -/
theorem disksDotAt_eq_addDots (x : Port O O') :
    disksDotAt O O' x = (bareDisks O O').addDots x 1 :=
  DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => (Nat.zero_add _).symm) rfl

/-- Over a pairing they are the product cobordism with a dot. -/
theorem disksDotAt_self [IsEmpty O.Loop] (x : Port O O) : disksDotAt O O x = dotAt O x := by
  rw [disksDotAt_eq_addDots, bareDisks_self, dotAt]

section Composites

variable {R : Type} [CommRing R] {X Y Z : ShiftedDotted R k}

/-- The class of the bare disks is no torsion. -/
theorem eq_zero_of_smul_of_hom_eq_bareDisks {f : X ⟶ Y}
    (h : f.hom = Cob3Dotl.homMk R (bareDisks X.smoothing Y.smoothing)) {c : R} (hc : c • f = 0) :
    c = 0 := by
  let z : Cob3Dotl.of R X.smoothing ⟶ Cob3Dotl.of R Y.smoothing := f.hom
  have h' : c • z = 0 := congrArg InducedWideCategory.Hom.hom hc
  rw [show z = Cob3Dotl.homMk R (bareDisks X.smoothing Y.smoothing) from h] at h'
  exact smul_homMk_disks_eq_zero (fun _ => 0) (fun _ _ _ => rfl) R (fun _ => Nat.zero_le 1) h'

/-- Morphisms with the class of the bare disks generate. -/
theorem exists_eq_smul_of_hom_eq_bareDisks {f : X ⟶ Y}
    (hs : X.shift - Y.shift = (bareDisks X.smoothing Y.smoothing).deg)
    (h : f.hom = Cob3Dotl.homMk R (bareDisks X.smoothing Y.smoothing)) (g : X ⟶ Y) :
    ∃ c : R, g = c • f := by
  obtain ⟨D, hD, hspan, -⟩ := exists_generator_bareDisks X Y hs
  rw [WideSubcategory.hom_ext _ (h.trans hD.symm) (f := f) (g := D)]
  exact hspan g

end Composites

variable (R : Type) [CommRing R]

/-- **A saddle and the saddle back** are the dot on the one arc plus the dot on the other. -/
theorem homMk_saddle_comp_saddle [IsEmpty O.Loop] [IsEmpty O'.Loop] (C : Cobordism O O')
    (D : Cobordism O' O) (hC : C.closed = 0) (hD : D.closed = 0) (hCd : C.degree = -1)
    (hDd : D.degree = -1) {i j : Fin k} (hr : C.rel.r (.inl i) (.inl j)) (hij : j ≠ i)
    (hij' : j ≠ O.pair i) :
    Cob3Dotl.homMk R ((DottedCobordism.ofCobordism C).comp (DottedCobordism.ofCobordism D)) =
      Cob3Dotl.homMk R (dotAt O (.inl i)) + Cob3Dotl.homMk R (dotAt O (.inl j)) := by
  rw [← DottedCobordism.ofCobordism_comp, ← disksDotAt_self, ← disksDotAt_self]
  refine homMk_eq_add_of_degree_eq (C.comp D) R ?_ ?_ ?_ ?_
  · rw [(Cobordism.meetsBoundary_of_isEmpty C).closed_comp, hC, hD, add_zero]
  · rw [Cobordism.degree_comp, hCd, hDd, degree_bareDisks_of_pair_eq rfl, Fintype.card_eq_zero]
    rfl
  · exact fun h => ((O.sameCircle_self_iff i j).1 h).elim hij hij'
  · exact C.glue_lowPort D hr

end FoamCat

end
