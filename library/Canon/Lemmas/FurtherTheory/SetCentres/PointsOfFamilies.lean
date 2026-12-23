import Canon.Lemmas.FurtherTheory.SetCentres.CoCartesianPoints

/-!
# Points of families of unions of points

The points of a family of unions of cubes of dimension zero are the morphisms from one point that
keep it.

## Main results

* `FurtherTheory.SetCentres.eq_of_comp_eq`: a morphism is injective on the points that it keeps.
* `FurtherTheory.SetCentres.exists_comp_eq`: a coCartesian morphism reaches every point.
-/

universe w

open CategoryTheory FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

/-- Morphisms from one point with the same image are equal. -/
theorem hom_ext_onePoint {K : RectFam.{w} 0} {h h' : singlePoints 1 ⟶ K} {i : Fin K.1.card}
    {ε ε' : Emb1 (Sum.inl 1) (K.1.piece i)} (e : h.1.1 (0 : Fin 1) = Sum.inr ⟨i, ε⟩)
    (e' : h'.1.1 (0 : Fin 1) = Sum.inr ⟨i, ε'⟩)
    (hp : ε.map ((0 : Fin 1), zeroCube) = ε'.map ((0 : Fin 1), zeroCube)) : h = h' := by
  obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes K
  obtain rfl : ε = ε' := emb1_zero_ext fun c => by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim _ _
    exact congrArg Prod.fst hp
  refine Subtype.ext (Subtype.ext (funext fun c => ?_))
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact e.trans e'.symm

/-- A morphism from one point that keeps it has an image. -/
theorem exists_slot_eq {K : RectFam.{w} 0} {h : singlePoints 1 ⟶ K}
    (hn : (RectFam.index 0).map h (0 : Fin 1) ≠ none) :
    ∃ i ε, h.1.1 (0 : Fin 1) = Sum.inr ⟨i, ε⟩ := by
  replace hn : (h.1.1 (0 : Fin 1)).index ≠ none := hn
  rcases hh : h.1.1 (0 : Fin 1) with x | ⟨i, ε⟩
  · exact absurd (congrArg FrFam.Slot.index hh) hn
  · exact ⟨i, ε, rfl⟩

/-- A morphism of families of unions of points is injective on the points that it keeps. -/
theorem eq_of_comp_eq {K K' : RectFam.{w} 0} (g : K ⟶ K') {h h' : singlePoints 1 ⟶ K}
    (e : h ≫ g = h' ≫ g) (hn : (RectFam.index 0).map (h ≫ g) (0 : Fin 1) ≠ none) : h = h' := by
  obtain ⟨m, ε, hε⟩ := exists_slot_eq hn
  obtain ⟨j, ε₁, ε₂, h₁, h₂, h₃⟩ := FrFam.Slot.comp_eq_inr
    (hε : FrFam.Slot.comp g.1.1 (h.1.1 (0 : Fin 1)) = _)
  have hε' : (h' ≫ g).1.1 (0 : Fin 1) = Sum.inr ⟨m, ε⟩ :=
    (congrArg (fun f : singlePoints 1 ⟶ K' => f.1.1 (0 : Fin 1)) e).symm.trans hε
  obtain ⟨j', ε₁', ε₂', h₁', h₂', h₃'⟩ := FrFam.Slot.comp_eq_inr
    (hε' : FrFam.Slot.comp g.1.1 (h'.1.1 (0 : Fin 1)) = _)
  have key : ε₂.map (ε₁.map ((0 : Fin 1), zeroCube)) =
      ε₂'.map (ε₁'.map ((0 : Fin 1), zeroCube)) :=
    congrArg (fun δ => δ.map ((0 : Fin 1), zeroCube)) (h₃.symm.trans h₃')
  obtain rfl : j = j' := by
    by_contra hne
    exact Set.disjoint_left.1 (g.1.2 j j' m ε₂ ε₂' hne h₂ h₂') ⟨_, rfl⟩ ⟨_, key.symm⟩
  obtain rfl : ε₂ = ε₂' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (h₂.symm.trans h₂'))).2
  exact hom_ext_onePoint h₁ h₁' (ε₂.injective_map key)

/-- Every point of a family is the image of a morphism from one point. -/
theorem exists_onePoint {K : RectFam.{w} 0} (i : Fin K.1.card) (x : (K.1.piece i).pts) :
    ∃ (h : singlePoints 1 ⟶ K) (ε : _), h.1.1 (0 : Fin 1) = Sum.inr ⟨i, ε⟩ ∧
      ε.map ((0 : Fin 1), zeroCube) = x := by
  obtain ⟨N, c, hc, -, -⟩ := exists_points K
  obtain ⟨p, e, y, he, hy⟩ := exists_point_of_rectCoCartesian hc i x
  let o : Fin 1 → Option (Fin N) := fun _ => some p
  refine ⟨pointHom o (fun a b _ _ _ => Subsingleton.elim a b) ≫ c, e.comp (Emb1.id _), ?_, ?_⟩
  · exact FrFam.Slot.comp_inr_inr c.1.1 p (Emb1.id _) he
  · obtain rfl : ((0 : Fin 1), zeroCube) = y :=
      Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subtype.ext (Subsingleton.elim _ _))
    exact hy

/-- A coCartesian morphism of families of unions of points reaches every point. -/
theorem exists_comp_eq {K K' : RectFam.{w} 0} {g : K ⟶ K'} (hg : rectCoCartesian 0 g)
    {h' : singlePoints 1 ⟶ K'} (hn : (RectFam.index 0).map h' (0 : Fin 1) ≠ none) :
    ∃ h, h ≫ g = h' := by
  obtain ⟨m, ε, hε⟩ := exists_slot_eq hn
  obtain ⟨i, e, x, he, hx⟩ := exists_point_of_rectCoCartesian hg m (ε.map ((0 : Fin 1), zeroCube))
  obtain ⟨h, δ, hδ, hp⟩ := exists_onePoint i x
  refine ⟨h, hom_ext_onePoint (i := m) (ε := e.comp δ) ?_ hε ((congrArg e.map hp).trans hx)⟩
  change FrFam.Slot.comp g.1.1 (h.1.1 (0 : Fin 1)) = _
  rw [hδ]
  exact FrFam.Slot.comp_inr_inr g.1.1 i δ he

end FurtherTheory.SetCentres

end
