import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.OverSliceColimit

/-!
# Jointly conservative families detect colimits and limits

Let a family of maps of quasicategories be jointly conservative.  If some colimit cocone on a
diagram is carried to colimit cocones by all of them, then a cocone on this diagram is a colimit
cocone exactly when all its images are; the same holds for limit cones (compare Lurie, *Higher
topos theory*, Proposition 5.1.2.2).

## Main results

* `InfinityCat.IsColimitCocone.iff_forall_comp`
* `InfinityCat.IsFinalCone.iff_forall_comp`
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K C : SSet.{u}} [Quasicategory C] {ι : Type v} {D : ι → SSet.{u}}
  [∀ i, Quasicategory (D i)] {G : ∀ i, C ⟶ D i}

/-- **A jointly conservative family detects colimit cocones** on a diagram with one colimit
cocone that all of its members keep. -/
theorem IsColimitCocone.iff_forall_comp
    (hG : ∀ {x y : C _⦋0⦌} (e : Edge x y),
      (∀ i, IsInvertibleEdge (e.map (G i))) → IsInvertibleEdge e)
    {h c : K ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌} (hh : IsColimitCocone h a)
    (hhG : ∀ i, IsColimitCocone (h ≫ G i) ((G i).app _ a)) (hc : ι₀ ≫ c = ι₀ ≫ h)
    (hb : ι₁ ≫ c = SSet.const b) :
    IsColimitCocone c b ↔ ∀ i, IsColimitCocone (c ≫ G i) ((G i).app _ b) := by
  obtain ⟨ha, ⟨e⟩⟩ := hh.exists_edge_coconeVertexOf hc hb
  have key : ∀ i, IsColimitCocone (c ≫ G i) ((G i).app _ b) ↔
      IsInvertibleEdge ((e.map (altSlice.forget (ι₀ ≫ h))).map (G i)) := fun i => by
    have ha' : ι₁ ≫ h ≫ G i = SSet.const ((G i).app _ a) := ι₁_comp_comp_eq_const (G i) ha
    have hb' : ι₁ ≫ c ≫ G i = SSet.const ((G i).app _ b) := ι₁_comp_comp_eq_const (G i) hb
    have hc' : ι₀ ≫ c ≫ G i = ι₀ ≫ h ≫ G i := by rw [← Category.assoc, hc, Category.assoc]
    have ea : (altSlice.postcomp (G i) (Category.assoc ι₀ h (G i))).app _
        (altSlice.coconeVertex h a ha) = altSlice.coconeVertex (h ≫ G i) ((G i).app _ a) ha' :=
      altSlice.postcomp_app_coconeVertex (G i) h a ha ha'
    have eb : (altSlice.postcomp (G i) (Category.assoc ι₀ h (G i))).app _
        (altSlice.coconeVertexOf c b hc hb) =
          altSlice.coconeVertexOf (c ≫ G i) ((G i).app _ b) hc' hb' :=
      Subtype.ext (Prod.ext (Category.assoc _ _ _) (const_comp b (G i)))
    let e' : Edge (altSlice.coconeVertex (h ≫ G i) ((G i).app _ a) ha')
        (altSlice.coconeVertexOf (c ≫ G i) ((G i).app _ b) hc' hb') :=
      Edge.mk (e.map (altSlice.postcomp (G i) (Category.assoc ι₀ h (G i)))).edge
        (((e.map _).src_eq).trans ea) (((e.map _).tgt_eq).trans eb)
    rw [(hhG i).iff_isInvertibleEdge ha' hc' hb' e']
    exact ⟨isInvertibleEdge_of_edge_eq (yonedaEquiv_comp e.edge.1.2 (G i)),
      isInvertibleEdge_of_edge_eq (yonedaEquiv_comp e.edge.1.2 (G i)).symm⟩
  simp only [key, hh.iff_isInvertibleEdge ha hc hb e]
  exact ⟨fun he i => he.map (G i), fun he => hG _ he⟩

/-- **A jointly conservative family detects limit cones** on a diagram with one limit cone that
all of its members keep. -/
theorem IsFinalCone.iff_forall_comp
    (hG : ∀ {x y : C _⦋0⦌} (e : Edge x y),
      (∀ i, IsInvertibleEdge (e.map (G i))) → IsInvertibleEdge e)
    {h c : K ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌} (ha : ι₀ ≫ h = SSet.const a) (hh : IsFinalCone h a)
    (hhG : ∀ i, IsFinalCone (h ≫ G i) ((G i).app _ a)) (hc : ι₁ ≫ c = ι₁ ≫ h)
    (hb : ι₀ ≫ c = SSet.const b) :
    IsFinalCone c b ↔ ∀ i, IsFinalCone (c ≫ G i) ((G i).app _ b) := by
  obtain ⟨p, hp⟩ : ∃ p, ι₁ ≫ h = p := ⟨_, rfl⟩
  obtain ⟨w₀, hw₀, hw₀x⟩ := exists_coneCylinder_eq (p := p) h a ha hp
  obtain ⟨w, hw, hwx⟩ := exists_coneCylinder_eq (p := p) c b hb (hc.trans hp)
  subst hw₀
  subst hw
  subst hw₀x
  subst hwx
  have := quasicategory_coneSpace p
  obtain ⟨e⟩ := ((isStronglyFinal_iff_isFinalCone w₀).2 hh).nonempty_edge w
  have key : ∀ i, IsFinalCone (coneCylinder w ≫ G i) ((G i).app _ (coneApex w)) ↔
      IsInvertibleEdge ((e.map (pullback.snd _ _ : coneSpace p ⟶ C)).map (G i)) := fun i => by
    let J := coneSpaceMap (G i) p
    have hJ : ∀ v, coneApex (J.app _ v) = (G i).app _ (coneApex v) := fun v =>
      congrArg (fun φ : coneSpace p ⟶ D i => φ.app _ v) (pullback.lift_snd _ _ _)
    have h₀ : IsFinalCone (coneCylinder (J.app _ w₀)) (coneApex (J.app _ w₀)) := by
      rw [coneCylinder_coneSpaceMap, hJ]
      exact hhG i
    have hi := IsFinalCone.iff_of_edge h₀ (.inl (e.map J))
    rw [coneCylinder_coneSpaceMap, hJ] at hi
    rw [hi]
    have he : ((e.map J).map (pullback.snd _ _ : _ ⟶ D i)).edge =
        ((e.map (pullback.snd _ _ : coneSpace p ⟶ C)).map (G i)).edge :=
      congrArg (fun φ : coneSpace p ⟶ D i => φ.app _ e.edge) (pullback.lift_snd _ _ _)
    exact ⟨isInvertibleEdge_of_edge_eq he, isInvertibleEdge_of_edge_eq he.symm⟩
  simp only [key, IsFinalCone.iff_of_edge hh (.inl e)]
  exact ⟨fun he i => he.map (G i), fun he => hG _ he⟩

end InfinityCat
