import Canon.InfinityCat.Conservative
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.Stable.FullInclusion

/-!
# Limit cones are unique up to equivalence

The map from the cones over a diagram in a quasicategory to their apexes is conservative, so a
cone is a limit cone exactly when its comparison to a limit cone is invertible at the apex, and a
map of quasicategories that keeps one limit cone on a diagram keeps all of them.

## Main results

* `InfinityCat.isConservative_coneSpace_apex`: the map to apexes is conservative.
* `InfinityCat.IsFinalCone.iff_of_edge`: a cone with an edge to or from a limit cone is a limit
  cone exactly when that edge is invertible at the apex.
* `InfinityCat.IsFinalCone.comp_of_comp`: preservation of one limit cone gives it for all.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial SSet Opposite

namespace InfinityCat

variable {K X Y : SSet.{u}}

/-- A simplex with an inverse is an invertible edge. -/
theorem isInvertibleEdge_of_invStruct {x y : X _⦋0⦌} {e : Edge x y} (I : e.InvStruct) :
    IsInvertibleEdge e :=
  ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- A left fibration over a quasicategory is conservative. -/
theorem isConservative_of_leftFibrations [Quasicategory Y] {q : X ⟶ Y}
    (hq : leftFibrations q) : IsConservative q := by
  intro x y e he
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨J⟩ := leftFibrations.isInvertibleEdge_of_map hq (e := e.edge) ⟨I.ofEq rfl⟩
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl (isInvertibleEdge_of_invStruct J)

/-- **The map from cones to their apexes is conservative.** -/
theorem isConservative_coneSpace_apex [Quasicategory X] (p : K ⟶ X) :
    IsConservative (pullback.snd _ _ : coneSpace p ⟶ X) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  rw [← isConservative_opFunctor_map_iff]
  refine isConservative_of_leftFibrations ?_
  have : (leftFibrations.{u}).RespectsIso :=
    inferInstanceAs (MorphismProperty.rlp leftHornInclusions.{u}).RespectsIso
  rw [← coneOpIso_hom_snd, ← coconeSpaceToAltSlice_comp_proj]
  exact (MorphismProperty.cancel_left_of_respectsIso leftFibrations _ _).2
    ((MorphismProperty.cancel_left_of_respectsIso leftFibrations _ _).2
      (altSlice.leftFibrations_forget _))

/-- The source of an invertible edge into a strongly final vertex is strongly final. -/
theorem IsStronglyFinal.of_edge_to [Quasicategory X] {x y : X _⦋0⦌} (hy : IsStronglyFinal y)
    {e : Edge x y} (he : IsInvertibleEdge e) : IsStronglyFinal x := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨I⟩ := he.opEdge.nonempty_invStruct
  exact (isStronglyFinal_iff_isStronglyInitial_op x).2
    (((isStronglyFinal_iff_isStronglyInitial_op y).1 hy).of_invStruct I)

/-- The target of an invertible edge out of a strongly final vertex is strongly final. -/
theorem IsStronglyFinal.of_edge_from [Quasicategory X] {x y : X _⦋0⦌} (hx : IsStronglyFinal x)
    {e : Edge x y} (he : IsInvertibleEdge e) : IsStronglyFinal y := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact hx.of_edge_to (e := I.inv)
    ⟨e, e, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩

variable [Quasicategory X] {p : K ⟶ X}

/-- **A cone with an edge to or from a limit cone** is a limit cone exactly when that edge is
invertible at the apex. -/
theorem IsFinalCone.iff_of_edge {c₀ c : (coneSpace p) _⦋0⦌}
    (h₀ : IsFinalCone (coneCylinder c₀) (coneApex c₀)) (e : Edge c c₀ ⊕ Edge c₀ c) :
    IsFinalCone (coneCylinder c) (coneApex c) ↔
      Sum.elim (fun f => IsInvertibleEdge (f.map (pullback.snd _ _)))
        (fun f => IsInvertibleEdge (f.map (pullback.snd _ _))) e := by
  have := quasicategory_coneSpace p
  rw [← isStronglyFinal_iff_isFinalCone] at h₀ ⊢
  rcases e with f | f
  · exact ⟨fun h => (h.isInvertibleEdge h₀ f).map _,
      fun h => h₀.of_edge_to (isConservative_coneSpace_apex p f h)⟩
  · exact ⟨fun h => (h₀.isInvertibleEdge h f).map _,
      fun h => h₀.of_edge_from (isConservative_coneSpace_apex p f h)⟩

omit [Quasicategory X] in
/-- The cylinder of the image of a cone is the cylinder followed by the map. -/
theorem coneCylinder_coneSpaceMap (F : X ⟶ Y) (p : K ⟶ X) (c : (coneSpace p) _⦋0⦌) :
    coneCylinder ((coneSpaceMap F p).app _ c) = coneCylinder c ≫ F := by
  have e : SSet.yonedaEquiv.symm ((coneSpaceMap F p).app _ c) ≫ pullback.fst _ _ =
      (SSet.yonedaEquiv.symm c ≫ pullback.fst _ _) ≫ (ihom K).map ((ihom Δ[1]).map F) :=
    (congrArg (· ≫ pullback.fst _ _) (yonedaEquiv_symm_comp c (coneSpaceMap F p)).symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (SSet.yonedaEquiv.symm c ≫ ·) (pullback.lift_fst _ _ _)).trans
          (Category.assoc _ _ _).symm))
  have e' : uncurry (uncurry (SSet.yonedaEquiv.symm ((coneSpaceMap F p).app _ c) ≫
      pullback.fst _ _)) = uncurry (uncurry (SSet.yonedaEquiv.symm c ≫ pullback.fst _ _)) ≫ F :=
    (congrArg (fun t => uncurry (uncurry t)) e).trans
      ((congrArg uncurry (uncurry_natural_right _ _)).trans (uncurry_natural_right _ _))
  rw [coneCylinder, coneCylinder, coneSpaceCylinder, coneSpaceCylinder]
  simp only [Category.assoc]
  exact congrArg (fun t => _ ≫ _ ≫ t) e'

/-- Two limit cones on one diagram are joined by an edge of cones invertible at the apex. -/
theorem IsFinalCone.exists_comparison {h h' : K ⊗ Δ[1] ⟶ X} {x x' : X _⦋0⦌}
    (hp : ι₁ ≫ h = p) (hp' : ι₁ ≫ h' = p) (hx : ι₀ ≫ h = const x) (hx' : ι₀ ≫ h' = const x')
    (hh : IsFinalCone h x) (hh' : IsFinalCone h' x') :
    ∃ (c c' : (coneSpace p) _⦋0⦌) (e : Edge c c'),
      coneCylinder c = h ∧ coneApex c = x ∧ coneCylinder c' = h' ∧ coneApex c' = x' ∧
        IsInvertibleEdge (e.map (pullback.snd _ _ : coneSpace p ⟶ X)) := by
  obtain ⟨c, hc, hcx⟩ := exists_coneCylinder_eq h x hx hp
  obtain ⟨c', hc', hcx'⟩ := exists_coneCylinder_eq h' x' hx' hp'
  subst hc hcx hc' hcx'
  obtain ⟨e⟩ := ((isStronglyFinal_iff_isFinalCone c').2 hh').nonempty_edge c
  exact ⟨c, c', e, rfl, rfl, rfl, rfl, (hh'.iff_of_edge (.inl e)).1 hh⟩

/-- **A map that carries one limit cone on a diagram to a limit cone** carries all of them to
limit cones. -/
theorem IsFinalCone.comp_of_comp [Quasicategory Y] (F : X ⟶ Y) {h h' : K ⊗ Δ[1] ⟶ X}
    {x x' : X _⦋0⦌} (hd : ι₁ ≫ h = ι₁ ≫ h') (hx : ι₀ ≫ h = const x)
    (hx' : ι₀ ≫ h' = const x') (hh : IsFinalCone h x) (hh' : IsFinalCone h' x')
    (hF : IsFinalCone (h' ≫ F) (F.app _ x')) : IsFinalCone (h ≫ F) (F.app _ x) := by
  generalize hp : ι₁ ≫ h' = p at hd
  obtain ⟨c, c', e, rfl, rfl, rfl, rfl, he⟩ := hh.exists_comparison hd hp hx hx' hh'
  have hsnd : coneSpaceMap F p ≫ (pullback.snd _ _ : _ ⟶ Y) =
      (pullback.snd _ _ : coneSpace p ⟶ X) ≫ F := pullback.lift_snd _ _ _
  rw [← coneCylinder_coneSpaceMap, ← coneApex_coneSpaceMap] at hF ⊢
  refine (hF.iff_of_edge (.inl (e.map (coneSpaceMap F p)))).2 ?_
  refine isInvertibleEdge_of_edge_eq ?_ (he.map F)
  exact (congrArg (fun φ : coneSpace p ⟶ Y => φ.app _ e.edge) hsnd).symm

end InfinityCat
