import Canon.InfinityCat.Localization
import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.CatTransfer.Localization
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Relative tensor products from a localisation of the bar construction

A balanced functor that localises the two-sided bar construction at its coCartesian edges is
universal among balanced functors if it has a section along which balanced functors restrict to
functors that preserve small colimits.

## Main results

* `FurtherTheory.exists_factor_of_isLocalization`,
  `FurtherTheory.areNaturallyEquivalent_of_section`: functors out of a localisation.
* `FurtherTheory.isEquivalence_balancedRestriction_of_isLocalization`: balanced localisations are
  universal.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite InfinityCat

namespace FurtherTheory

section Localization

variable {X Y E : SSet.{u}} {f : X ⟶ Y} {W : Set (X _⦋1⦌)}

/-- A localisation inverts the edges at which it localises. -/
theorem isInvertibleEdge_of_isLocalization
    (hf : IsLocalization f W) {e : X _⦋1⦌} (he : e ∈ W) :
    InfinityCat.IsInvertibleEdge (Edge.mk' (f.app _ e)) := by
  obtain ⟨R, hR, -⟩ := hf.2 Y hf.1
  have h := (CatTransfer.mem_invertingFunctors_iff _ _).1 ((vertex_mem_fullSubcomplex_iff _).1
    (R.app _ (homVertexEquiv Y Y (𝟙 Y))).2) e he
  have e₁ : (R.app _ (homVertexEquiv Y Y (𝟙 Y))).1 =
      ((pre f).app Y).app _ (homVertexEquiv Y Y (𝟙 Y)) :=
    congrArg (fun m => m.app _ (homVertexEquiv Y Y (𝟙 Y))) hR
  rw [e₁, homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply] at h
  exact h

/-- A functor that inverts the edges of a localisation factors through it. -/
theorem exists_factor_of_isLocalization [Quasicategory E] (hf : IsLocalization f W) {G : X ⟶ E}
    (hG : ∀ e ∈ W, InfinityCat.IsInvertibleEdge (Edge.mk' (G.app _ e))) :
    ∃ g : Y ⟶ E, AreNaturallyEquivalent (f ≫ g) G := by
  obtain ⟨R, hR, _, _, S, -, hS⟩ := hf.2 E inferInstance
  let v : (InfinityCat.fullSubcomplex ((ihom X).obj E) (invertingFunctors W E) : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv X E G, (vertex_mem_fullSubcomplex_iff _).2
      ((CatTransfer.mem_invertingFunctors_iff _ _).2 (by rwa [Equiv.symm_apply_apply]))⟩
  refine ⟨(homVertexEquiv Y E).symm (S.app _ v), ?_⟩
  have h := nonempty_hoIso_map
    (InfinityCat.fullSubcomplex ((ihom X).obj E) (invertingFunctors W E)).ι
    (vertexIso_app_of_areNaturallyEquivalent hS v)
  have e : (InfinityCat.fullSubcomplex ((ihom X).obj E) (invertingFunctors W E)).ι.app _
      ((S ≫ R).app _ v) = ((pre f).app E).app _ (S.app _ v) :=
    congrArg (fun m => m.app _ (S.app _ v)) hR
  rw [e, (Equiv.symm_apply_eq _).1 (homVertexEquiv_symm_pre_app f _)] at h
  exact areNaturallyEquivalent_iff_vertexIso.2 h

/-- A functor that inverts the edges of a localisation is determined by its restriction along a
section. -/
theorem areNaturallyEquivalent_of_section [Quasicategory E] (hf : IsLocalization f W) {σ : Y ⟶ X}
    (hσ : AreNaturallyEquivalent (σ ≫ f) (𝟙 Y)) {G : X ⟶ E}
    (hG : ∀ e ∈ W, InfinityCat.IsInvertibleEdge (Edge.mk' (G.app _ e))) :
    AreNaturallyEquivalent (f ≫ σ ≫ G) G := by
  have := hf.1
  obtain ⟨g, hg⟩ := exists_factor_of_isLocalization hf hG
  have h₁ := hg.symm.comp_left (f ≫ σ)
  have h₂ := (hσ.comp_left f).comp_right g
  simp only [Category.assoc, Category.id_comp] at h₁ h₂
  exact h₁.trans (h₂.trans hg)

end Localization

variable {A M N T E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
  {P : pullback r l ⟶ T}

/-- **Balanced localisations are universal.**  A balanced functor that localises the bar
construction at the coCartesian edges exhibits its target as the relative tensor product if it has
a section along which balanced functors restrict to functors that preserve small colimits. -/
theorem isEquivalence_balancedRestriction_of_isLocalization [Quasicategory T] [Quasicategory E]
    (hP : IsBalancedCocontinuous.{w} p r l P)
    (hloc : IsLocalization P {e | IsCoCartesianEdge (barToBase p r l) e}) {σ : T ⟶ pullback r l}
    (hσP : AreNaturallyEquivalent (σ ≫ P) (𝟙 T))
    (hσ : ∀ G : pullback r l ⟶ E, IsBalancedCocontinuous.{w} p r l G →
      SSet.PreservesSmallColimits.{w} (σ ≫ G)) :
    InfinityCat.IsEquivalence (balancedRestriction hP E) := by
  let B := balancedFunctors.{w} p r l E
  have hB : ∀ x : (B : SSet.{u}) _⦋0⦌,
      IsBalancedCocontinuous.{w} p r l ((homVertexEquiv _ _).symm x.1) := fun x =>
    (vertex_mem_fullSubcomplex_iff x.1).1 x.2
  have hL : Subcomplex.range (B.ι ≫ (pre σ).app E) ≤ cocontinuousFunctors.{w} T E := by
    refine range_le_fullSubcomplex _ fun x => ?_
    have := hσ _ (hB x)
    rw [← homVertexEquiv_symm_pre_app] at this
    exact (vertex_mem_fullSubcomplex_iff _).1 ((mem_cocontinuousFunctors_iff _).2 this)
  let L : (B : SSet.{u}) ⟶ (cocontinuousFunctors.{w} T E : SSet.{u}) :=
    Subcomplex.lift _ hL
  have hLι : L ≫ (cocontinuousFunctors.{w} T E).ι = B.ι ≫ (pre σ).app E := Subcomplex.lift_ι _ _
  have hR := balancedRestriction_ι hP E
  have hσP' : AreNaturallyEquivalent ((pre P).app E ≫ (pre σ).app E) (𝟙 ((ihom T).obj E)) := by
    have h := natEquiv_pre_app (E := E) (areNaturallyEquivalent_iff_natEquiv.1 hσP)
    rw [pre_id, NatTrans.id_app, pre_map, NatTrans.comp_app] at h
    exact areNaturallyEquivalent_iff_natEquiv.2 h
  refine ⟨inferInstance, inferInstance, L, areNaturallyEquivalent_of_comp_ι ?_,
    areNaturallyEquivalent_of_comp_ι ?_⟩
  · have h := hσP'.symm.comp_left (cocontinuousFunctors.{w} T E).ι
    rw [Category.comp_id, ← Category.assoc, ← hR, Category.assoc, ← hLι, ← Category.assoc] at h
    exact h
  · obtain ⟨R, hRι, _, _, S, hS, hS'⟩ := hloc.2 E inferInstance
    let I := InfinityCat.fullSubcomplex ((ihom (pullback r l)).obj E)
      (invertingFunctors {e | IsCoCartesianEdge (barToBase p r l) e} E)
    let j : (B : SSet.{u}) ⟶ (I : SSet.{u}) := Subcomplex.lift B.ι
      (range_le_fullSubcomplex _ fun x => (CatTransfer.mem_invertingFunctors_iff _ _).2 (hB x).1)
    have hj : j ≫ I.ι = B.ι := Subcomplex.lift_ι _ _
    have h₁ := (hσP'.comp_left S).symm.trans (by
      have := hS'.comp_right (I.ι ≫ (pre σ).app E)
      rw [Category.id_comp, Category.assoc, reassoc_of% hRι] at this
      exact this)
    rw [Category.comp_id] at h₁
    have h₂ := ((h₁.symm.comp_right R).trans hS').comp_left j |>.comp_right I.ι
    rw [Category.comp_id, hj, Category.assoc, Category.assoc, Category.assoc, hRι,
      reassoc_of% hj] at h₂
    change AreNaturallyEquivalent ((L ≫ balancedRestriction hP E) ≫ B.ι) (𝟙 _ ≫ B.ι)
    rw [Category.assoc, hR, reassoc_of% hLι, Category.id_comp]
    exact h₂

end FurtherTheory
