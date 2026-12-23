import Canon.Lemmas.HigherCat.BaseChange
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Homotopy pullback squares compare homotopy fibre products

In a homotopy pullback square of Kan complexes with sides `b : W ⟶ Y` and `f : X ⟶ Z` over
`g : Y ⟶ Z`, the map from the homotopy fibre product of `b` with any `y : T ⟶ Y` to that of `f`
with `y ≫ g` is a weak homotopy equivalence. In particular the square compares homotopy fibres.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback`
-/

universe u

open CategoryTheory Simplicial Limits HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherFusion.Condensation

variable {W X Y Z T : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The comparison of homotopy fibre products along a strict pullback of a Kan fibration. -/
theorem isWeakEquivalence_hoPullback_map_of_isPullback [Fibration f] [SSet.KanComplex Y]
    [SSet.KanComplex Z] [SSet.KanComplex T] (h : IsPullback a b f g) (y : T ⟶ Y) :
    IsWeakEquivalence (hoPullback.map (f := b) (g := y) (f' := f) (g' := y ≫ g) a (𝟙 T) g
      h.w.symm (Category.id_comp _).symm) := by
  have key : ∀ {A B : SSet.{u}} (q : A ⟶ B) {T' : SSet.{u}} (t : T' ⟶ B),
      IsPullback (hoPullback.map (f := q) (g := t) (f' := 𝟙 B) (g' := t) q (𝟙 T') (𝟙 B)
          (by simp) (by simp))
        (hoPullback.fst q t) (hoPullback.fst (𝟙 B) t) q := by
    intro A B q T' t
    have : ∀ (q' : A ⟶ B) (e : q' ≫ 𝟙 B = q ≫ 𝟙 B),
        IsPullback (hoPullback.map (f := q') (g := t) (f' := 𝟙 B) (g' := t) q (𝟙 T') (𝟙 B)
            e (by simp))
          (hoPullback.fst q' t) (hoPullback.fst (𝟙 B) t) q := by
      intro q' e
      obtain rfl : q' = q ≫ 𝟙 B := by simpa using e
      exact isPullback_hoPullback_map_fst q (𝟙 B) t
    exact this q rfl
  have := kanComplex_hoPullback (𝟙 Y) y
  have := kanComplex_hoPullback (𝟙 Z) (y ≫ g)
  let φ : hoPullback (𝟙 Y) y ⟶ hoPullback (𝟙 Z) (y ≫ g) :=
    hoPullback.map g (𝟙 T) g (by simp) (Category.id_comp _).symm
  have hφ : IsWeakEquivalence φ := by
    refine IsWeakEquivalence.of_comp_right (g := hoPullback.snd (𝟙 Z) (y ≫ g))
      (isWeakEquivalence_hoPullback_snd_id _) ?_
    rw [hoPullback.map_snd, Category.comp_id]
    exact isWeakEquivalence_hoPullback_snd_id y
  obtain ⟨c, h₁, h₂⟩ := hφ.exists_homotopyInverse
  have sqZ := key f (y ≫ g)
  have : Fibration (hoPullback.map (f := f) (g := y ≫ g) (f' := 𝟙 Z) (g' := y ≫ g) f (𝟙 T) (𝟙 Z)
      (by simp) (by simp)) := fibration_of_isPullback sqZ.flip
  refine isWeakEquivalence_of_isPullback_of_homotopyInverse (f := φ) c h₁ h₂
    (p := hoPullback.map (f := f) (g := y ≫ g) (f' := 𝟙 Z) (g' := y ≫ g) f (𝟙 T) (𝟙 Z) rfl
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    (q := hoPullback.map (f := b) (g := y) (f' := 𝟙 Y) (g' := y) b (𝟙 T) (𝟙 Y) rfl
      (by simp)) ?_
  refine IsPullback.of_right ?_ ?_ sqZ.flip
  · simpa [φ] using (key b y).flip.paste_horiz h
  · exact hoPullback.hom_ext (by simp [φ, h.w]) (by simp [φ]) (by simp [φ])

/-- **A homotopy pullback square compares homotopy fibre products.** -/
theorem isWeakEquivalence_hoPullback_map_of_isHomotopyPullback [SSet.KanComplex W]
    [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex T]
    (h : IsHomotopyPullback a b f g) (y : T ⟶ Y) {y' : T ⟶ Z} (hy : y ≫ g = 𝟙 T ≫ y') :
    IsWeakEquivalence (hoPullback.map (f := b) (g := y) (f' := f) (g' := y') a (𝟙 T) g
      h.w.symm hy) := by
  obtain rfl : y' = y ≫ g := by rw [hy, Category.id_comp]
  have := fibration_hoPullback_fst (𝟙 Z) f
  have := kanComplex_hoPullback (𝟙 Z) f
  have hj : IsWeakEquivalence
      (hoPullback.lift (a := f) (b := 𝟙 X) (f := 𝟙 Z) (g := f) (by simp)) :=
    IsWeakEquivalence.of_comp_right (g := hoPullback.snd (𝟙 Z) f)
      (isWeakEquivalence_hoPullback_snd_id f)
      (by rw [hoPullback.lift_snd]; exact isWeakEquivalence_id X)
  set j := hoPullback.lift (a := f) (b := 𝟙 X) (f := 𝟙 Z) (g := f) (by simp) with hjdef
  have hjf : j ≫ hoPullback.fst (𝟙 Z) f = f := hoPullback.lift_fst _
  let sq := IsPullback.of_hasPullback (hoPullback.fst (𝟙 Z) f) g
  have : Fibration (pullback.snd (hoPullback.fst (𝟙 Z) f) g) := fibration_of_isPullback sq
  have : SSet.KanComplex (pullback (hoPullback.fst (𝟙 Z) f) g) :=
    isFibrant_of_fibration (pullback.snd (hoPullback.fst (𝟙 Z) f) g)
  let l : W ⟶ pullback (hoPullback.fst (𝟙 Z) f) g :=
    pullback.lift (a ≫ j) b (by rw [Category.assoc, hjf, h.w])
  have hl : IsWeakEquivalence l := by
    refine IsWeakEquivalence.of_comp_right (g := hoPullback.lift sq.w)
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq) ?_
    have e : l ≫ hoPullback.lift sq.w = hoPullback.lift h.w ≫
        hoPullback.map j (𝟙 Y) (𝟙 Z) (by simp [hjf]) (by simp) := by
      rw [hoPullback.comp_lift, hoPullback.lift_map]
      exact hoPullback.lift_congr _ (pullback.lift_fst _ _ _)
        ((pullback.lift_snd _ _ _).trans (Category.comp_id b).symm)
    rw [e]
    exact h.isWeakEquivalence_lift.comp
      (isWeakEquivalence_hoPullback_map hj (isWeakEquivalence_id _) _ _)
  have hM := isWeakEquivalence_hoPullback_map_of_isPullback sq y
  have hL : IsWeakEquivalence (hoPullback.map (f := b) (g := y)
      (f' := pullback.snd (hoPullback.fst (𝟙 Z) f) g) (g' := y) l (𝟙 T) (𝟙 Y)
      (by simp [l, pullback.lift_snd]) (by simp)) :=
    isWeakEquivalence_hoPullback_map hl (isWeakEquivalence_id _) _ _
  have hJ : IsWeakEquivalence (hoPullback.map (f := f) (g := y ≫ g)
      (f' := hoPullback.fst (𝟙 Z) f) (g' := y ≫ g) j (𝟙 T) (𝟙 Z) (by simp [hjf]) (by simp)) :=
    isWeakEquivalence_hoPullback_map hj (isWeakEquivalence_id _) _ _
  refine IsWeakEquivalence.of_comp_right hJ ?_
  have e : hoPullback.map (f := b) (g := y) (f' := f) (g' := y ≫ g) a (𝟙 T) g h.w.symm hy ≫
      hoPullback.map (f := f) (g := y ≫ g) (f' := hoPullback.fst (𝟙 Z) f) (g' := y ≫ g)
        j (𝟙 T) (𝟙 Z) (by simp [hjf]) (by simp) =
      hoPullback.map (f := b) (g := y) (f' := pullback.snd (hoPullback.fst (𝟙 Z) f) g) (g' := y)
          l (𝟙 T) (𝟙 Y) (by simp [l, pullback.lift_snd]) (by simp) ≫
        hoPullback.map (f := pullback.snd (hoPullback.fst (𝟙 Z) f) g) (g := y)
          (f' := hoPullback.fst (𝟙 Z) f) (g' := y ≫ g) (pullback.fst _ _) (𝟙 T) g
          sq.w.symm (Category.id_comp _).symm :=
    hoPullback.hom_ext (by simp [l, pullback.lift_fst]) (by simp) (by simp)
  rw [e]
  exact hL.comp hM

end HigherFusion.Condensation
