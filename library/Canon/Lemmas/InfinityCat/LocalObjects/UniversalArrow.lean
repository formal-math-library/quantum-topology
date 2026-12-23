import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.LocalObjects.MappingSpace
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Orthogonal edges are universal arrows

An edge `e : c ⟶ d` to an object of a full subcategory that is orthogonal to the fat slices over
all objects of the subcategory is a universal arrow to the inclusion.  The triangles of a
comparison map are squares of cocones under `e`, whose restrictions to the two ends of `e` are
the mapping space of the subcategory and the comparison map (compare Lurie, *Higher topos
theory*, Proposition 5.2.7.8).

## Main results

* `InfinityCat.isIso_mapSpaceSlice`: mapping spaces as cocones under a point.
* `InfinityCat.isHomotopyEquivalence_iff_isOrth`: the comparison map at one object.
* `InfinityCat.isUniversalArrow_of_isOrth`: the theorem.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C D : SSet.{u}}

/-- The image under `i` of a morphism, as a cocone under the image of its source. -/
noncomputable def mapSpaceSlice (i : D ⟶ C) (a b : D _⦋0⦌) :
    SSet.mapSpace D a b ⟶
      sliceOver (SSet.const (i.app _ b) : Δ[0] ⟶ C) (SSet.const (i.app _ a) : Δ[0] ⟶ C) :=
  sliceOver.hom (snd Δ[0] (SSet.mapSpace D a b) ▷ Δ[1] ≫ mapSpaceEval D a b ≫ i)
    (stdSimplex.isTerminalObj₀.from _)
    (by rw [ι₀_comp_assoc, reassoc_of% (MapSpace.ι₀_eval (C := D) (a := a) (b := b)), const_comp,
      comp_const, comp_const])
    (by rw [ι₁_comp_assoc, reassoc_of% (MapSpace.ι₁_eval (C := D) (a := a) (b := b)), const_comp,
      comp_const, comp_const, comp_const])

/-- Through a full inclusion the morphisms are all the cocones under a point. -/
theorem isIso_mapSpaceSlice {i : D ⟶ C} (hi : SSet.IsFullInclusion i) (a b : D _⦋0⦌) :
    IsIso (mapSpaceSlice i a b) := by
  have := hi.mono
  let Z := sliceOver (SSet.const (i.app _ b) : Δ[0] ⟶ C) (SSet.const (i.app _ a) : Δ[0] ⟶ C)
  obtain ⟨G, G₀, G₁, hG⟩ := sliceOver.exists_hom_eq (𝟙 Z)
  let sZ : Z ⟶ Δ[0] ⊗ Z :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Z) (𝟙 Z)
  let G' : Z ⊗ Δ[1] ⟶ C := sZ ▷ Δ[1] ≫ G
  have e₀ : ι₀ ≫ G' = SSet.const (i.app _ a) := by
    rw [ι₀_comp_assoc, G₀, comp_const, comp_const]
  have e₁ : ι₁ ≫ G' = SSet.const (i.app _ b) := by
    rw [ι₁_comp_assoc, G₁]
    simp only [comp_const]
  obtain ⟨g, hg⟩ := hi.exists_lift G' fun x => by
    obtain ⟨v, t⟩ := x
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases j
    · exact ⟨a, ((congrArg (fun φ : Z ⟶ C => φ.app _ v) e₀).trans (const_app_vertex _ v)).symm⟩
    · exact ⟨b, ((congrArg (fun φ : Z ⟶ C => φ.app _ v) e₁).trans (const_app_vertex _ v)).symm⟩
  obtain ⟨φ, hφ⟩ := MapSpace.exists_family_eq (a := a) (b := b) g
    (by rw [← cancel_mono i, Category.assoc, hg, e₀, const_comp])
    (by rw [← cancel_mono i, Category.assoc, hg, e₁, const_comp])
  have hcomp : ∀ {X : SSet.{u}} (χ : X ⟶ SSet.mapSpace D a b),
      (Δ[0] ◁ χ) ▷ Δ[1] ≫ snd Δ[0] (SSet.mapSpace D a b) ▷ Δ[1] ≫ mapSpaceEval D a b ≫ i =
        snd Δ[0] X ▷ Δ[1] ≫ MapSpace.family χ ≫ i := fun χ => by
    rw [← comp_whiskerRight_assoc, whiskerLeft_snd, comp_whiskerRight_assoc, MapSpace.family,
      Category.assoc]
  refine ⟨φ, MapSpace.hom_ext_family ((cancel_mono i).1 ?_), ?_⟩
  · rw [MapSpace.family_comp, hφ, Category.assoc, hg, MapSpace.family_id]
    let j := mapSpaceSlice i a b
    have hj := hG
    simp only [G']
    have key : (Δ[0] ◁ j) ▷ Δ[1] ≫ G =
        snd Δ[0] (SSet.mapSpace D a b) ▷ Δ[1] ≫ mapSpaceEval D a b ≫ i := by
      have h := congrArg (j ≫ ·) hj
      simp only [sliceOver.comp_hom] at h
      exact sliceOver.hom_inj h
    have hs : j ≫ sZ = CartesianMonoidalCategory.lift
        (stdSimplex.isTerminalObj₀.from (SSet.mapSpace D a b)) (𝟙 _) ≫ Δ[0] ◁ j :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
        simp [sZ]
        exact Category.comp_id _)
    rw [← comp_whiskerRight_assoc, hs, comp_whiskerRight_assoc, key, ← comp_whiskerRight_assoc,
      lift_snd, id_whiskerRight, Category.id_comp]
  · rw [mapSpaceSlice, sliceOver.comp_hom, ← hG]
    congr 1
    · rw [hcomp, hφ, hg]
      simp only [G']
      rw [← comp_whiskerRight_assoc,
        show snd Δ[0] Z ≫ sZ = 𝟙 _ from CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [sZ]),
        id_whiskerRight, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Restriction of cocones along an orthogonal map of diagrams is a weak equivalence. -/
theorem isWeakEquivalence_restrict_of_isOrth {A W : SSet.{u}} (z : C _⦋0⦌) (p : W ⟶ C)
    (i : A ⟶ W) {q : A ⟶ C} (hq : i ≫ p = q)
    (h : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) p i) :
    HigherCat.IsWeakEquivalence (sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) i hq) := by
  subst hq
  have hF : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) i (q' := i ≫ p) rfl) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (isOrth_iff_hasLiftingProperty_restrict z p i).1 h n
  exact CobordismLow.isWeakEquivalence_of_rlp fun j _ => hF j ‹_›

/-- The square onto the triangle that collapses the side at the time `1`. -/
noncomputable def collapseTopSide : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun x => if x.2 = 0 then x.1.castSucc else Fin.last 2, fun x y h => by
    dsimp only
    split_ifs with hx hy hy
    · exact Fin.castSucc_le_castSucc_iff.2 h.1
    · exact Fin.le_last _
    · exact absurd (le_antisymm (h.2.trans hy.le) (Fin.zero_le _)) hx
    · exact le_rfl⟩

/-- A comparison map of an edge to a full inclusion at an object `y` is a homotopy equivalence
exactly when the edge is orthogonal to the fat slice over `y`. -/
theorem isHomotopyEquivalence_iff_isOrth [Quasicategory C] [Quasicategory D] {i : D ⟶ C}
    (hi : SSet.IsFullInclusion i) {c : C _⦋0⦌} {d y : D _⦋0⦌} {e : Edge c (i.app _ d)}
    {φ : SSet.mapSpace D d y ⟶ SSet.mapSpace C c (i.app _ y)} (hφc : IsComparisonMap i e y φ) :
    InfinityFoundations.IsHomotopyEquivalence φ ↔
      IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm (i.app _ y) : Δ[0] ⟶ C))
        (SSet.yonedaEquiv.symm e.edge)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := hφc
  let M := SSet.mapSpace D d y
  let z : C _⦋0⦌ := i.app _ y
  let S : (Δ[1] ⊗ M) ⊗ Δ[1] ⟶ C := CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _)
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ collapseTopSide) ≫ σ
  have hS : ∀ m (t : (Δ[1] : SSet.{u}).obj m) (g : M.obj m) (s : (Δ[1] : SSet.{u}).obj m),
      S.app m ((t, g), s) = σ.app m (g, collapseTopSide.app m (t, s)) := fun _ _ _ _ => rfl
  have S₀ : ι₀ ≫ S = fst Δ[1] M ≫ SSet.yonedaEquiv.symm e.edge := by
    ext m ⟨t, g⟩
    refine (hS m t g _).trans (Eq.trans ?_
      (congrArg (fun φ : M ⊗ Δ[1] ⟶ C => φ.app m (g, t)) s₂))
    refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
    exact (Fin.succAbove_last_apply _).symm
  have hz : ∀ m (g : M.obj m) (t : (Δ[1] : SSet.{u}).obj m),
      σ.app m (g, collapseTopSide.app m (t, endSimplex m 1)) =
        (SSet.const z : M ⟶ C).app m g := fun m g t => by
    refine Eq.trans ?_ (congrArg (fun φ : M ⟶ C => φ.app m g)
      (show ι₁ ≫ (M ◁ stdSimplex.δ 0) ≫ σ = SSet.const z by
        rw [s₀, reassoc_of% (MapSpace.ι₁_eval (C := D)
          (a := d) (b := y)), const_comp]))
    refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
    rfl
  have S₁ : ι₁ ≫ S = snd Δ[1] M ≫ stdSimplex.isTerminalObj₀.from M ≫ SSet.const z := by
    rw [comp_const, comp_const]
    ext m ⟨t, g⟩
    exact (hS m t g _).trans (hz m g t)
  let s : M ⟶ sliceOver (SSet.const z : Δ[0] ⟶ C) (SSet.yonedaEquiv.symm e.edge) :=
    sliceOver.hom S (stdSimplex.isTerminalObj₀.from M) S₀ S₁
  let v₀ : Δ[0] ⟶ (Δ[1] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let v₁ : Δ[0] ⟶ (Δ[1] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  have hv₀ : v₀ ≫ SSet.yonedaEquiv.symm e.edge = SSet.const c :=
    (by rw [← ι₀_snd_edge e Δ[0], ι₀_snd_assoc])
  have hv₁ : v₁ ≫ SSet.yonedaEquiv.symm e.edge = SSet.const (i.app _ d) :=
    (by rw [← ι₁_snd_edge e Δ[0], ι₁_snd_assoc])
  -- restriction to the end of `e` is the mapping space of the subcategory
  have hr₁ : s ≫ sliceOver.restrict _ v₁ hv₁ = mapSpaceSlice i d y := by
    rw [sliceOver.hom_restrict, mapSpaceSlice]
    congr 1
    ext m ⟨⟨o, g⟩, t⟩
    refine (hS m _ g t).trans (Eq.trans ?_
      (congrArg (fun φ : M ⊗ Δ[1] ⟶ C => φ.app m (g, t)) s₀))
    refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
    change (if stdSimplex.asOrderHom t l = 0 then (1 : Fin 2).castSucc else Fin.last 2) =
      (0 : Fin 3).succAbove (stdSimplex.asOrderHom t l)
    generalize stdSimplex.asOrderHom t l = j
    fin_cases j <;> rfl
  -- restriction to the source of `e` is the comparison map
  have hr₀ : s ≫ sliceOver.restrict _ v₀ hv₀ = φ ≫ mapSpaceSlice (𝟙 C) c z := by
    rw [sliceOver.hom_restrict, mapSpaceSlice, sliceOver.comp_hom]
    congr 1
    ext m ⟨⟨o, g⟩, t⟩
    refine (hS m _ g t).trans (Eq.trans ?_
      (congrArg (fun φ : M ⊗ Δ[1] ⟶ C => φ.app m (g, t)) s₁))
    refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
    change (if stdSimplex.asOrderHom t l = 0 then (0 : Fin 2).castSucc else Fin.last 2) =
      (1 : Fin 3).succAbove (stdSimplex.asOrderHom t l)
    generalize stdSimplex.asOrderHom t l = j
    fin_cases j <;> rfl
  have := isIso_mapSpaceSlice hi d y
  have := isIso_mapSpaceSlice (i := 𝟙 C) (SSet.isFullInclusion_id C) c z
  have hs : HigherCat.IsWeakEquivalence s :=
    (isWeakEquivalence_restrict_of_isOrth z _ v₁ hv₁
      ((LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_const_one _)).of_comp_right
      (hr₁ ▸ HigherCat.isWeakEquivalence_of_isIso _)
  have := underObjects.kanComplex_mapSpace (C := D) d y
  have := underObjects.kanComplex_mapSpace (C := C) c z
  constructor
  · rintro ⟨g, ⟨H⟩, ⟨H'⟩⟩
    have hφ : HigherCat.IsWeakEquivalence φ :=
      HigherCat.isWeakEquivalence_of_homotopyInverse _ g (Quot.sound ⟨H⟩) (Quot.sound ⟨H'⟩)
    have hw : HigherCat.IsWeakEquivalence
        (sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) v₀ hv₀) :=
      hs.of_comp_left (hr₀ ▸ hφ.comp (show HigherCat.IsWeakEquivalence
        (mapSpaceSlice (𝟙 C) c z) from HigherCat.isWeakEquivalence_of_isIso _))
    have := kanComplex_sliceOver_point z (SSet.yonedaEquiv.symm e.edge)
    have := kanComplex_sliceOver_point z (SSet.const c : Δ[0] ⟶ C)
    obtain ⟨k, hk, hk'⟩ := hw.exists_homotopyInverse
    have key : ∀ (q : Δ[0] ⟶ C) (hq : v₀ ≫ SSet.yonedaEquiv.symm e.edge = q),
        InfinityFoundations.IsHomotopyEquivalence
          (sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) v₀ hq) →
        InfinityFoundations.IsHomotopyEquivalence
          (sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) v₀
            (q' := v₀ ≫ SSet.yonedaEquiv.symm e.edge) rfl) := by
      intro q hq h
      subst hq
      exact h
    have : Mono v₀ := IsSplitMono.mk' ⟨stdSimplex.isTerminalObj₀.from _,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩ |>.mono
    refine (isOrth_iff_hasLiftingProperty_restrict z _ v₀).2
      ((isHomotopyEquivalence_restrict_iff z _ v₀).1 (key _ hv₀ ⟨k, ?_, ?_⟩))
    · exact nonempty_homotopy_of_eqvGen (HigherCat.HomotopyClass.mk_eq_mk_iff.1 hk)
    · exact nonempty_homotopy_of_eqvGen (HigherCat.HomotopyClass.mk_eq_mk_iff.1 hk')
  · intro h
    have hφk : HigherCat.IsWeakEquivalence (φ ≫ mapSpaceSlice (𝟙 C) c z) :=
      hr₀ ▸ hs.comp (isWeakEquivalence_restrict_of_isOrth z _ v₀ hv₀ h)
    have hφ : HigherCat.IsWeakEquivalence φ :=
      (HigherCat.isWeakEquivalence_of_isIso _).of_comp_right hφk
    obtain ⟨g, hg, hg'⟩ := hφ.exists_homotopyInverse
    exact ⟨g, nonempty_homotopy_of_eqvGen (HigherCat.HomotopyClass.mk_eq_mk_iff.1 hg),
      nonempty_homotopy_of_eqvGen (HigherCat.HomotopyClass.mk_eq_mk_iff.1 hg')⟩

/-- **Orthogonal edges are universal arrows.**  An edge to an object of a full subcategory that
is orthogonal to the fat slices over all its objects is a universal arrow to the inclusion. -/
theorem isUniversalArrow_of_isOrth [Quasicategory C] {P : Set (C _⦋0⦌)} {c : C _⦋0⦌}
    {d : (fullSubcomplex C P : SSet.{u}) _⦋0⦌}
    (e : Edge c ((fullSubcomplex C P).ι.app _ d))
    (h : ∀ y : (fullSubcomplex C P : SSet.{u}) _⦋0⦌, IsOrth
      (altSliceOver.forget (SSet.yonedaEquiv.symm ((fullSubcomplex C P).ι.app _ y) : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm e.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsUniversalArrow (fullSubcomplex C P).ι e := by
  intro y
  obtain ⟨φ, hφc⟩ := exists_isComparisonMap e y
  exact ⟨φ, hφc, (isHomotopyEquivalence_iff_isOrth
    (SSet.isFullInclusion_infinityCat_fullSubcomplex P) hφc).2 (h y)⟩

end InfinityCat
