/-
Across a saddle complex the dots at two points of one circle cancel up to homotopy.
-/
import Canon.Lemmas.FoamCategories.Kirby.BoundaryDot
import Canon.Lemmas.FoamCategories.Kirby.PlanarJunction

/-!
# Dots across a crossing

In the two-term complex of a saddle two boundary points on the one circle of the two pairings, on
different arcs in either of them, have dots whose sum is the saddle and the saddle back in either
order.  So the saddle back is a homotopy from this sum to zero: a dot changes its sign when it
passes a crossing.

## Main results

* `FoamCat.nonempty_homotopy_movedDot_add`: the two dots cancel up to homotopy.
-/

open CategoryTheory Limits BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n : ℕ}

section Reindex

variable (X : TangleKom k n) (h q : ℤ) (x y : Fin n)

/-- The sum of two moved dots is homotopic to zero once it is so on the summands. -/
theorem nonempty_homotopy_of_family
    (H : ∀ i j, (ShiftedDotted.shiftBy k n q).mapMat_.obj (X.1.X i) ⟶
      (ShiftedDotted.shiftBy k n (q + 2)).mapMat_.obj (X.1.X j))
    (hzero : ∀ i j, j + 1 ≠ i → H i j = 0)
    (heq : ∀ i j l, i + 1 = j → l + 1 = i →
      (matNatTrans (boundaryDot k x q)).app (X.1.X i) +
          (matNatTrans (boundaryDot k y q)).app (X.1.X i) =
        (ShiftedDotted.shiftBy k n q).mapMat_.map (X.1.d i j) ≫ H j i +
          H i l ≫ (ShiftedDotted.shiftBy k n (q + 2)).mapMat_.map (X.1.d l i)) :
    Nonempty (Homotopy (movedDot X x h q + movedDot X y h q) 0) :=
  ⟨{ hom := fun i j => H (i - h) (j - h)
     zero := fun i j hij => hzero _ _ fun e => hij (show j + 1 = i by omega)
     comm := fun i => (heq (i - h) (i + 1 - h) (i - 1 - h) (by omega) (by omega)).trans
       ((congrArg₂ (· + ·)
          (dNext_eq (C := (X.shift h q).1) (D := (X.shift h (q + 2)).1)
            (fun i j => H (i - h) (j - h))
            (show (ComplexShape.up ℤ).Rel i (i + 1) by simp)).symm
          (prevD_eq (C := (X.shift h q).1) (D := (X.shift h (q + 2)).1)
            (fun i j => H (i - h) (j - h))
            (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)).symm).trans (add_zero _).symm) }⟩

end Reindex

variable {A B : ShiftedDotted k n} {f : A ⟶ B} {x y : Fin n}

/-- **Across a saddle the dots at two points of one circle cancel up to homotopy.** -/
theorem nonempty_homotopy_movedDot_add (hf : ShiftedDotted.IsSaddleHom f) {p₀ p₁ : ℤ}
    (hpq : (ComplexShape.up ℤ).Rel p₀ p₁) (hA : IsEmpty A.smoothing.Loop)
    (hB : IsEmpty B.smoothing.Loop) (hs : A.shift + 1 = B.shift)
    (hc : A.smoothing.SameCircle B.smoothing x y) (hc' : B.smoothing.SameCircle A.smoothing x y)
    (hd : (bareDisks B.smoothing A.smoothing).toCobordism.degree = -1)
    (hyx : y ≠ x) (hyA : y ≠ A.smoothing.pair x) (hyB : y ≠ B.smoothing.pair x) (h q : ℤ) :
    Nonempty (Homotopy (movedDot ⟨twoTermOf f hpq, boundedAbove_twoTermOf f hpq⟩ x h q +
      movedDot ⟨twoTermOf f hpq, boundedAbove_twoTermOf f hpq⟩ y h q) 0) := by
  obtain ⟨C, hC, hCc, hCd, -⟩ := hf
  let D := (bareDisks B.smoothing A.smoothing).toCobordism
  have hDd : D.degree = -1 := hd
  have hCrel : C.rel.r (.inl x) (.inl y) :=
    (DottedCobordism.ofCobordism C).rel_of_onCircle (x := .inl x) (y := .inl y) hc
  have hDrel : D.rel.r (.inl x) (.inl y) :=
    (bareDisks B.smoothing A.smoothing).rel_of_onCircle (x := .inl x) (y := .inl y) hc'
  let S : (ShiftedDotted.shiftBy k n q).obj B ⟶ (ShiftedDotted.shiftBy k n (q + 2)).obj A :=
    ShiftedDotted.homMk k (Cob3Dotl.homMk k (DottedCobordism.ofCobordism D))
      (ShiftedDotted.homMk_mem_shiftedHom_of_deg _
        (((DottedCobordism.deg_eq_degree _).trans
          ((DottedCobordism.degree_ofCobordism D).trans hDd)).trans
          (show (-1 : ℤ) = B.shift + q - (A.shift + (q + 2)) by omega)))
  have hfS : (ShiftedDotted.shiftBy k n q).map f ≫ S =
      (boundaryDot k x q).app A + (boundaryDot k y q).app A := by
    refine WideSubcategory.hom_ext _ ?_
    change f.hom ≫ Cob3Dotl.homMk k (DottedCobordism.ofCobordism D) =
      Cob3Dotl.homMk k (dotAt A.smoothing (.inl x)) + Cob3Dotl.homMk k (dotAt A.smoothing (.inl y))
    exact (congrArg (· ≫ _) hC).trans ((Cob3Dotl.homMk_comp k _ _).trans
      (homMk_saddle_comp_saddle k C D hCc rfl hCd hDd hCrel hyx hyA))
  have hSf : S ≫ (ShiftedDotted.shiftBy k n (q + 2)).map f =
      (boundaryDot k x q).app B + (boundaryDot k y q).app B := by
    refine WideSubcategory.hom_ext _ ?_
    change Cob3Dotl.homMk k (DottedCobordism.ofCobordism D) ≫ f.hom =
      Cob3Dotl.homMk k (dotAt B.smoothing (.inl x)) + Cob3Dotl.homMk k (dotAt B.smoothing (.inl y))
    exact (congrArg (_ ≫ ·) hC).trans ((Cob3Dotl.homMk_comp k _ _).trans
      (homMk_saddle_comp_saddle k D C rfl hCc hDd hCd hDrel hyx hyB))
  have npq : p₀ ≠ p₁ := by
    have : p₀ + 1 = p₁ := hpq
    omega
  let F := (ShiftedDotted.shiftBy k n q).mapMat_
  let G := (ShiftedDotted.shiftBy k n (q + 2)).mapMat_
  let ι := (Mat_.embedding (ShiftedDotted k n))
  let K := twoTermOf f hpq
  let e₀ : K.X p₀ ≅ ι.obj A := HomologicalComplex.doubleXIso₀ _ hpq
  let e₁ : K.X p₁ ≅ ι.obj B := HomologicalComplex.doubleXIso₁ _ hpq npq
  let Sm : F.obj (ι.obj B) ⟶ G.obj (ι.obj A) := fun _ _ => S
  let H : ∀ i j, F.obj (K.X i) ⟶ G.obj (K.X j) := fun i j =>
    if hij : i = p₁ ∧ j = p₀ then
      F.map ((K.XIsoOfEq hij.1).hom ≫ e₁.hom) ≫ Sm ≫
        G.map (e₀.inv ≫ (K.XIsoOfEq hij.2).inv)
    else 0
  have hι : ∀ (z : Fin n) (P : ShiftedDotted k n),
      (matNatTrans (boundaryDot k z q)).app (ι.obj P) = fun _ _ => (boundaryDot k z q).app P := by
    intro z P
    funext u v
    exact (congrArg (fun g => (ShiftedDotted.shiftBy k n q).map g ≫ _)
      (Mat_.id_apply_self (ι.obj P) u)).trans
      ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _))
  have key₀ : F.map (ι.map f) ≫ Sm = (matNatTrans (boundaryDot k x q)).app (ι.obj A) +
      (matNatTrans (boundaryDot k y q)).app (ι.obj A) := by
    rw [hι, hι]
    funext u v
    exact ((Mat_.comp_apply _ _ _ _).trans (Fintype.sum_subsingleton _ PUnit.unit)).trans hfS
  have key₁ : Sm ≫ G.map (ι.map f) = (matNatTrans (boundaryDot k x q)).app (ι.obj B) +
      (matNatTrans (boundaryDot k y q)).app (ι.obj B) := by
    rw [hι, hι]
    funext u v
    exact ((Mat_.comp_apply _ _ _ _).trans (Fintype.sum_subsingleton _ PUnit.unit)).trans hSf
  have conj : ∀ (z : Fin n) {M : Mat_ (ShiftedDotted k n)} {P : ShiftedDotted k n}
      (e : M ≅ ι.obj P), (matNatTrans (boundaryDot k z q)).app M =
        F.map e.hom ≫ (matNatTrans (boundaryDot k z q)).app (ι.obj P) ≫ G.map e.inv := by
    intro z M P e
    rw [← (matNatTrans (boundaryDot k z q)).naturality e.inv, ← Category.assoc, ← Functor.map_comp,
      e.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have step : p₀ + 1 = p₁ := hpq
  refine nonempty_homotopy_of_family ⟨K, boundedAbove_twoTermOf f hpq⟩ h q x y H
    (fun i j hij => dif_neg fun e => hij (by omega)) fun i j l hij hli => ?_
  change (matNatTrans (boundaryDot k x q)).app (K.X i) +
      (matNatTrans (boundaryDot k y q)).app (K.X i) =
    F.map (K.d i j) ≫ H j i + H i l ≫ G.map (K.d l i)
  by_cases h₀ : i = p₀
  · subst h₀
    obtain rfl : j = p₁ := by omega
    rw [show H i l = 0 from dif_neg fun e => by omega, zero_comp, add_zero,
      show H j i = F.map e₁.hom ≫ Sm ≫ G.map e₀.inv from (dif_pos ⟨rfl, rfl⟩).trans (by
        simp [HomologicalComplex.XIsoOfEq]),
      show K.d i j = e₀.hom ≫ ι.map f ≫ e₁.inv from HomologicalComplex.double_d _ _ npq,
      conj x e₀, conj y e₀, ← Preadditive.comp_add, ← Preadditive.add_comp, ← key₀]
    simp only [Functor.map_comp, Category.assoc]
    rw [← F.map_comp_assoc e₁.inv, e₁.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  by_cases h₁ : i = p₁
  · subst h₁
    obtain rfl : l = p₀ := by omega
    rw [show H j i = 0 from dif_neg fun e => by omega, comp_zero, zero_add,
      show H i l = F.map e₁.hom ≫ Sm ≫ G.map e₀.inv from (dif_pos ⟨rfl, rfl⟩).trans (by
        simp [HomologicalComplex.XIsoOfEq]),
      show K.d l i = e₀.hom ≫ ι.map f ≫ e₁.inv from HomologicalComplex.double_d _ _ npq,
      conj x e₁, conj y e₁, ← Preadditive.comp_add, ← Preadditive.add_comp, ← key₁]
    simp only [Functor.map_comp, Category.assoc]
    rw [← G.map_comp_assoc e₀.inv, e₀.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  · exact ((Functor.map_isZero F (HomologicalComplex.isZero_double_X _ _ i h₀ h₁)).eq_of_src _ _)

end FoamCat

end
