import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant

/-!
# Gluing colimits is natural

The two comparisons through which strongly initial vertices of fibre products of left fibrations
are found commute with maps of the data.  So a map of such fibre products over `F : C ⟶ D` keeps
strongly initial vertices if its three parts do and `F` preserves pushouts.  For slices under
diagrams this says that a map preserving pushouts and the colimits of two shapes and of their
intersection preserves the colimit of the union.

## Main results

* `InfinityCat.IsStronglyInitial.app_of_app`: images of strongly initial vertices.
* `InfinityCat.isStronglyInitial_app_of_isPullback`: the theorem.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A map that keeps one strongly initial vertex strongly initial keeps all of them so. -/
theorem IsStronglyInitial.app_of_app {X Y : SSet.{u}} [Quasicategory Y] {φ : X ⟶ Y} {x x' : X _⦋0⦌}
    (hx : IsStronglyInitial x) (hφ : IsStronglyInitial (φ.app _ x)) (hx' : IsStronglyInitial x') :
    IsStronglyInitial (φ.app _ x') := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one x x'
  obtain ⟨e⟩ := (boundary_one_extension_iff σ).1 (hx 0 σ h₀)
  rw [h₀, h₁] at e
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct ((hx.isInvertibleEdge hx' e).map φ)
  exact hφ.of_invStruct I

namespace altSlice

variable {K T S S' C : SSet.{u}}

/-- Postcompositions along a commutative square commute. -/
@[reassoc]
theorem postcomp_comm {F : T ⟶ S} {G : S ⟶ C} {F' : T ⟶ S'} {G' : S' ⟶ C} (w : F ≫ G = F' ≫ G')
    {p : K ⟶ T} {q : K ⟶ S} {q' : K ⟶ S'} {r : K ⟶ C} (hq : p ≫ F = q) (hr : q ≫ G = r)
    (hq' : p ≫ F' = q') (hr' : q' ≫ G' = r) :
    postcomp F hq ≫ postcomp G hr = postcomp F' hq' ≫ postcomp G' hr' := by
  ext n s
  exact altSlice.obj_ext ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) w).trans
      (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) w).trans (Category.assoc _ _ _).symm))

/-- Strong initiality of the image of a vertex does not depend on the name of the image
diagram. -/
theorem isStronglyInitial_postcomp_congr {F : T ⟶ C} {p : K ⟶ T} {p' : K ⟶ C} (h : p ≫ F = p')
    (c : (altSlice p) _⦋0⦌) :
    IsStronglyInitial ((postcomp F (rfl : p ≫ F = _)).app _ c) ↔
      IsStronglyInitial ((postcomp F h).app _ c) := by
  subst h
  rfl

end altSlice

open altSlice

namespace gluing

variable {C D T TB T' TB' : SSet.{u}} {π : T ⟶ TB} {π' : T' ⟶ TB'} (φT : T ⟶ T') (φB : TB ⟶ TB')
  (w : π ≫ φB = φT ≫ π') {t : T _⦋0⦌} {h : (Δ[1] : SSet.{u}) ⟶ TB}
  (hh : intervalOne ≫ h = const t ≫ π)

include w hh in
theorem intervalOne_comp :
    intervalOne ≫ h ≫ φB = (const (φT.app _ t) : (Δ[0] : SSet.{u}) ⟶ T') ≫ π' := by
  rw [reassoc_of% hh, w, ← Category.assoc, const_comp]

/-- The map of legs induced by a map of the data. -/
noncomputable abbrev legMap :
    legObjects π hh ⟶ legObjects π' (intervalOne_comp φT φB w hh) :=
  pullback.map _ _ _ _ (postcomp φT (const_comp _ _)) (postcomp φB (rfl : h ≫ φB = _))
    (postcomp φB (show ((const t : Δ[0] ⟶ T) ≫ π) ≫ φB = const (φT.app _ t) ≫ π' by
      rw [Category.assoc, w, ← Category.assoc, const_comp]))
    (postcomp_comm w _ _ _ _)
    (restrictTo_postcomp φB intervalOne hh rfl _)

theorem legMap_legVertex :
    legMap φT φB w hh ≫ legVertex π' (intervalOne_comp φT φB w hh) = legVertex π hh ≫ φT := by
  simp only [legMap, legVertex, Category.assoc, pullback.lift_fst_assoc]
  rw [postcomp_forget]

theorem legMap_legSource {z : (Δ[0] : SSet.{u}) ⟶ TB} (hz : intervalZero ≫ h = z)
    {z' : (Δ[0] : SSet.{u}) ⟶ TB'} (hz' : z ≫ φB = z') :
    legMap φT φB w hh ≫ legSource π' (intervalOne_comp φT φB w hh)
        (by rw [reassoc_of% hz, hz'] : intervalZero ≫ h ≫ φB = z') =
      legSource π hh hz ≫ postcomp φB hz' := by
  simp only [legMap, legSource, Category.assoc, pullback.lift_snd_assoc]
  rw [restrictTo_postcomp φB intervalZero hz (rfl : h ≫ φB = _) hz']

theorem legMap_legCylinder {πB : TB ⟶ C} {πB' : TB' ⟶ D} {F : C ⟶ D}
    (wB : πB ≫ F = φB ≫ πB') :
    legMap φT φB w hh ≫ legCylinder π' (intervalOne_comp φT φB w hh) πB' =
      legCylinder π hh πB ≫ postcomp F (show (h ≫ πB) ≫ F = (h ≫ φB) ≫ πB' by
        rw [Category.assoc, wB, Category.assoc]) := by
  simp only [legMap, legCylinder, Category.assoc, pullback.lift_snd_assoc]
  rw [postcomp_comm wB.symm]

end gluing

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {F : C ⟶ D}

/-- **Gluing colimits is natural.**  For a map over `F` of fibre products of left fibrations, if
`F` keeps colimit cocones of spans and the maps of the three parts keep their strongly initial
vertices strongly initial, the map of fibre products keeps strongly initial vertices strongly
initial. -/
theorem isStronglyInitial_app_of_isPullback
    (hF : ∀ (σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C) (c : (altSlice σ) _⦋0⦌),
      IsStronglyInitial c → IsStronglyInitial ((postcomp F (rfl : σ ≫ F = _)).app _ c))
    {E TA TB TD E' TA' TB' TD' : SSet.{u}} {pA : TA ⟶ TB} {pD : TD ⟶ TB} {πB : TB ⟶ C}
    {pA' : TA' ⟶ TB'} {pD' : TD' ⟶ TB'} {πB' : TB' ⟶ D}
    (hA : leftFibrations (pA ≫ πB)) (hB : leftFibrations πB) (hD : leftFibrations (pD ≫ πB))
    (hpD : leftFibrations pD) (hA' : leftFibrations (pA' ≫ πB')) (hB' : leftFibrations πB')
    (hD' : leftFibrations (pD' ≫ πB')) (hpD' : leftFibrations pD')
    {φA : TA ⟶ TA'} {φB : TB ⟶ TB'} {φD : TD ⟶ TD'} {φE : E ⟶ E'} (wA : pA ≫ φB = φA ≫ pA')
    (wD : pD ≫ φB = φD ≫ pD') (wB : πB ≫ F = φB ≫ πB')
    {a : TA _⦋0⦌} (ha : IsStronglyInitial a) (ha' : IsStronglyInitial (φA.app _ a))
    {b : TB _⦋0⦌} (hb : IsStronglyInitial b) (hb' : IsStronglyInitial (φB.app _ b))
    {d : TD _⦋0⦌} (hd : IsStronglyInitial d) (hd' : IsStronglyInitial (φD.app _ d))
    {e₁ : E ⟶ TA} {e₂ : E ⟶ TD} (sqE : IsPullback e₁ e₂ pA pD)
    {e₁' : E' ⟶ TA'} {e₂' : E' ⟶ TD'} (sqE' : IsPullback e₁' e₂' pA' pD')
    (w₁ : e₁ ≫ φA = φE ≫ e₁') (w₂ : e₂ ≫ φD = φE ≫ e₂')
    {e : E _⦋0⦌} (he : IsStronglyInitial e) : IsStronglyInitial (φE.app _ e) := by
  have := hA.innerFibration
  have := hB.innerFibration
  have := hD.innerFibration
  have := hA'.innerFibration
  have := hB'.innerFibration
  have := hD'.innerFibration
  have : Quasicategory TA := quasicategory_of_innerFibration (pA ≫ πB)
  have : Quasicategory TB := quasicategory_of_innerFibration πB
  have : Quasicategory TD := quasicategory_of_innerFibration (pD ≫ πB)
  have : Quasicategory TA' := quasicategory_of_innerFibration (pA' ≫ πB')
  have : Quasicategory TB' := quasicategory_of_innerFibration πB'
  have : Quasicategory TD' := quasicategory_of_innerFibration (pD' ≫ πB')
  have : InnerFibration e₁' := by
    rw [innerFibration_iff]
    exact MorphismProperty.of_isPullback sqE'.flip ((innerFibration_iff _).1 hpD'.innerFibration)
  have : Quasicategory E' := quasicategory_of_innerFibration e₁'
  obtain ⟨f, hf₀, hf₁⟩ := exists_edge_of_isStronglyInitial hb (const a ≫ pA)
  obtain ⟨g, hg₀, hg₁⟩ := exists_edge_of_isStronglyInitial hb (const d ≫ pD)
  have hz : (const b : (Δ[0] : SSet.{u}) ⟶ TB) ≫ φB = const (φB.app _ b) := const_comp _ _
  have hf₀' : intervalZero ≫ f ≫ φB = const (φB.app _ b) := by rw [reassoc_of% hf₀, hz]
  have hg₀' : intervalZero ≫ g ≫ φB = const (φB.app _ b) := by rw [reassoc_of% hg₀, hz]
  have hf₁' := gluing.intervalOne_comp φA φB wA hf₁
  have hg₁' := gluing.intervalOne_comp φD φB wD hg₁
  let Φ : gluing.pairs hf₀ hf₁ hg₀ hg₁ ⟶ gluing.pairs hf₀' hf₁' hg₀' hg₁' :=
    pullback.map _ _ _ _ (gluing.legMap φA φB wA hf₁) (gluing.legMap φD φB wD hg₁)
      (postcomp φB hz) (gluing.legMap_legSource φA φB wA hf₁ hf₀ hz).symm
      (gluing.legMap_legSource φD φB wD hg₁ hg₀ hz).symm
  have hσ : gluing.span πB hf₀ hg₀ ≫ F = gluing.span πB' hf₀' hg₀' := by
    apply pushout.hom_ext
    · rw [gluing.span, pushout.inl_desc_assoc, gluing.span, pushout.inl_desc, Category.assoc, wB,
        Category.assoc]
    · rw [gluing.span, pushout.inr_desc_assoc, gluing.span, pushout.inr_desc, Category.assoc, wB,
        Category.assoc]
  have hv : gluing.pairVertex hf₀ hf₁ hg₀ hg₁ sqE ≫ φE =
      Φ ≫ gluing.pairVertex hf₀' hf₁' hg₀' hg₁' sqE' := by
    apply sqE'.hom_ext
    · simp only [Φ, gluing.pairVertex, Category.assoc, IsPullback.lift_fst]
      rw [← w₁, IsPullback.lift_fst_assoc, pullback.lift_fst_assoc,
        Category.assoc (pullback.fst _ _) (gluing.legMap φA φB wA hf₁),
        gluing.legMap_legVertex φA φB wA hf₁]
      simp only [gluing.legVertex, Category.assoc]
    · simp only [Φ, gluing.pairVertex, Category.assoc, IsPullback.lift_snd]
      rw [← w₂, IsPullback.lift_snd_assoc, pullback.lift_snd_assoc,
        Category.assoc (pullback.snd _ _) (gluing.legMap φD φB wD hg₁),
        gluing.legMap_legVertex φD φB wD hg₁]
      simp only [gluing.legVertex, Category.assoc]
  have hc : gluing.pairCylinder πB hf₀ hf₁ hg₀ hg₁ ≫ postcomp F hσ =
      Φ ≫ gluing.pairCylinder πB' hf₀' hf₁' hg₀' hg₁' := by
    apply (gluing.isPullback_span πB' hf₀' hg₀').hom_ext
    · simp only [Φ, gluing.pairCylinder, Category.assoc, IsPullback.lift_fst]
      rw [← restrictTo_postcomp F _ (pushout.inl_desc _ _ _) hσ
          (show (f ≫ πB) ≫ F = (f ≫ φB) ≫ πB' by rw [Category.assoc, wB, Category.assoc]),
        IsPullback.lift_fst_assoc, pullback.lift_fst_assoc,
        Category.assoc (pullback.fst _ _) (gluing.legMap φA φB wA hf₁),
        gluing.legMap_legCylinder φA φB wA hf₁ wB]
      simp only [gluing.legCylinder, Category.assoc]
    · simp only [Φ, gluing.pairCylinder, Category.assoc, IsPullback.lift_snd]
      rw [← restrictTo_postcomp F _ (pushout.inr_desc _ _ _) hσ
          (show (g ≫ πB) ≫ F = (g ≫ φB) ≫ πB' by rw [Category.assoc, wB, Category.assoc]),
        IsPullback.lift_snd_assoc, pullback.lift_snd_assoc,
        Category.assoc (pullback.snd _ _) (gluing.legMap φD φB wD hg₁),
        gluing.legMap_legCylinder φD φB wD hg₁ wB]
      simp only [gluing.legCylinder, Category.assoc]
  have hV := gluing.trivialFibrations_pairVertex hf₀ hf₁ hg₀ hg₁ hpD ha hb hd sqE
  have hC := gluing.trivialFibrations_pairCylinder πB hf₀ hf₁ hg₀ hg₁ hA hB hD hpD
  have hV' := gluing.trivialFibrations_pairVertex hf₀' hf₁' hg₀' hg₁' hpD' ha' hb' hd' sqE'
  have hC' := gluing.trivialFibrations_pairCylinder πB' hf₀' hf₁' hg₀' hg₁' hA' hB' hD' hpD'
  obtain ⟨u, hu⟩ := (exists_isStronglyInitial_iff_of_trivialFibration hV).2 ⟨e, he⟩
  have hs := (isStronglyInitial_app_iff_of_trivialFibration hC u).2 hu
  have hs' : IsStronglyInitial ((postcomp F hσ).app _
      ((gluing.pairCylinder πB hf₀ hf₁ hg₀ hg₁).app _ u)) :=
    (isStronglyInitial_postcomp_congr hσ _).1 (hF _ _ hs)
  have hu' : IsStronglyInitial (Φ.app _ u) := by
    refine (isStronglyInitial_app_iff_of_trivialFibration hC' _).1 ?_
    rwa [← NatTrans.comp_app_apply, ← hc, NatTrans.comp_app_apply]
  refine ((isStronglyInitial_app_iff_of_trivialFibration hV u).2 hu).app_of_app ?_ he
  rw [← NatTrans.comp_app_apply, hv, NatTrans.comp_app_apply]
  exact (isStronglyInitial_app_iff_of_trivialFibration hV' _).2 hu'

end InfinityCat
