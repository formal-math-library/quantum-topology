import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.SliceLifting
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Objects under a vertex along a functor

For `G : D ⟶ C` and a vertex `c` of `C` the simplicial set `c / G` has as simplices a simplex of
`D` with a family of arrows from `c` to its image.  Its projection to `D` is a left fibration
when `C` is a quasicategory, and composing with a left fibration gives a trivial fibration
between the simplicial sets of objects under a vertex and under its image.

## Main definitions and results

* `InfinityCat.underObjects G c`: the simplicial set `c / G`.
* `InfinityCat.underObjects.leftFibrations_base`: its projection is a left fibration.
* `InfinityCat.underObjects.quasicategory`: it is a quasicategory.
* `InfinityCat.underObjects.trivialFibrations_postcomp`: the trivial fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {C D Z Z' : SSet.{u}}

/-- The simplicial set `c / G` of objects of `D` with an arrow from `c` to their image. -/
noncomputable abbrev underObjects (G : D ⟶ C) (c : C _⦋0⦌) : SSet.{u} :=
  Limits.pullback (lift (arrowEnd C 0) (arrowEnd C 1)) (lift (SSet.const c) G)

namespace underObjects

variable {G : D ⟶ C} {c : C _⦋0⦌}

/-- The object of `D` of an object under `c`. -/
noncomputable def base (G : D ⟶ C) (c : C _⦋0⦌) : underObjects G c ⟶ D :=
  Limits.pullback.snd _ _

/-- The family of arrows out of `c` of a map to `c / G`. -/
noncomputable def homotopy (f : Z ⟶ underObjects G c) : Z ⊗ Δ[1] ⟶ C :=
  lift (snd Z Δ[1]) (fst Z Δ[1]) ≫ uncurry (f ≫ Limits.pullback.fst _ _)

/-- The map of arrows of a family, with its ends. -/
theorem curry_swap_comp (H : Z ⊗ Δ[1] ⟶ C) :
    curry (lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ H) ≫ lift (arrowEnd C 0) (arrowEnd C 1) =
      lift (ι₀ ≫ H) (ι₁ ≫ H) := by
  rw [comp_lift, arrowsFrom.comp_arrowEnd, arrowsFrom.comp_arrowEnd]
  rfl

/-- The family of a map starts at `c` and ends at the image. -/
theorem homotopy_ends (f : Z ⟶ underObjects G c) :
    ι₀ ≫ homotopy f = SSet.const c ∧ ι₁ ≫ homotopy f = (f ≫ base G c) ≫ G := by
  have e : curry (lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ homotopy f) =
      f ≫ Limits.pullback.fst _ _ := by
    rw [homotopy, ← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd, Category.id_comp,
      curry_uncurry]
  have h := curry_swap_comp (homotopy f)
  rw [e, Category.assoc, Limits.pullback.condition] at h
  have h₀ := congrArg (· ≫ fst C C) h
  have h₁ := congrArg (· ≫ snd C C) h
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h₀ h₁
  exact ⟨h₀.symm, h₁.symm.trans (Category.assoc _ _ _).symm⟩

/-- The map to `c / G` of a map to `D` and a family of arrows from `c` to its image. -/
noncomputable def mk (g : Z ⟶ D) (H : Z ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = SSet.const c)
    (h₁ : ι₁ ≫ H = g ≫ G) : Z ⟶ underObjects G c :=
  Limits.pullback.lift (curry (lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ H)) g
    (by rw [curry_swap_comp, comp_lift, h₀, h₁, comp_const])

/-- The object of `D` of the map of a pair. -/
theorem mk_base (g : Z ⟶ D) (H : Z ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = SSet.const c)
    (h₁ : ι₁ ≫ H = g ≫ G) : mk g H h₀ h₁ ≫ base G c = g :=
  Limits.pullback.lift_snd _ _ _

/-- The family of the map of a pair. -/
theorem homotopy_mk (g : Z ⟶ D) (H : Z ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = SSet.const c)
    (h₁ : ι₁ ≫ H = g ≫ G) : homotopy (mk g H h₀ h₁) = H := by
  rw [homotopy, mk, Limits.pullback.lift_fst, uncurry_curry, ← Category.assoc, comp_lift,
    lift_fst, lift_snd, lift_fst_snd, Category.id_comp]

/-- The family of a restricted map is the restricted family. -/
theorem homotopy_comp (i : Z' ⟶ Z) (f : Z ⟶ underObjects G c) :
    homotopy (i ≫ f) = (i ▷ Δ[1]) ≫ homotopy f := by
  rw [homotopy, homotopy, Category.assoc, uncurry_natural_left, ← Category.assoc,
    ← Category.assoc]
  rfl

/-- A map is determined by its object of `D` and its family. -/
theorem hom_ext {f f' : Z ⟶ underObjects G c} (h : f ≫ base G c = f' ≫ base G c)
    (h' : homotopy f = homotopy f') : f = f' := by
  refine Limits.pullback.hom_ext (uncurry_injective ?_) h
  have := congrArg (lift (snd Δ[1] Z) (fst Δ[1] Z) ≫ ·) h'
  simpa only [homotopy, ← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd,
    Category.id_comp] using this

/-- `c / G` is the base change of `c / 𝟭` along `G`. -/
noncomputable def toArrowsUnder (G : D ⟶ C) (c : C _⦋0⦌) :
    underObjects G c ⟶ underObjects (𝟙 C) c :=
  mk (base G c ≫ G) (homotopy (𝟙 _)) (homotopy_ends _).1
    (by rw [(homotopy_ends _).2, Category.id_comp, Category.comp_id])

/-- `c / G` is a pullback of `c / 𝟭` along `G`. -/
theorem isPullback_toArrowsUnder (G : D ⟶ C) (c : C _⦋0⦌) :
    IsPullback (toArrowsUnder G c) (base G c) (base (𝟙 C) c) G := by
  refine IsPullback.of_right (h₁₂ := Limits.pullback.fst _ _) (h₂₂ := lift (SSet.const c) (𝟙 C))
    ?_ (mk_base _ _ _ _) (IsPullback.of_hasPullback (lift (arrowEnd C 0) (arrowEnd C 1)) _)
  rw [show toArrowsUnder G c ≫ Limits.pullback.fst (lift (arrowEnd C 0) (arrowEnd C 1))
      (lift (SSet.const c) (𝟙 C)) = Limits.pullback.fst _ _ from ?_,
    show G ≫ lift (SSet.const c) (𝟙 C) = lift (SSet.const c) G by
      rw [comp_lift, comp_const, Category.comp_id]]
  · exact IsPullback.of_hasPullback _ _
  · rw [toArrowsUnder, mk, Limits.pullback.lift_fst, homotopy, ← Category.assoc, comp_lift,
      lift_fst, lift_snd, lift_fst_snd, Category.id_comp, curry_uncurry, Category.id_comp]

/-- The projection of `c / G` to `D` is a left fibration. -/
theorem leftFibrations_base [Quasicategory C] (G : D ⟶ C) (c : C _⦋0⦌) :
    leftFibrations (base G c) := by
  suffices h : leftFibrations (base (𝟙 C) c) from
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (isPullback_toArrowsUnder G c) h
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c
  let toSlice : underObjects (𝟙 C) c ⟶ altSlice p :=
    altSlice.lift (((snd Δ[0] (underObjects (𝟙 C) c)) ▷ Δ[1]) ≫ homotopy (𝟙 _)) (base (𝟙 C) c)
      (by rw [ι₀_comp_assoc, (homotopy_ends _).1, comp_const, comp_const])
      (by rw [ι₁_comp_assoc, (homotopy_ends _).2, Category.id_comp, Category.comp_id])
  obtain ⟨G₁, v₁, h₀, h₁, hid⟩ := altSlice.exists_lift_eq (𝟙 (altSlice p))
  let r : altSlice p ⟶ Δ[0] ⊗ altSlice p := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let fromSlice : altSlice p ⟶ underObjects (𝟙 C) c :=
    mk v₁ ((r ▷ Δ[1]) ≫ G₁) (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const])
      (by rw [ι₁_comp_assoc, h₁, lift_snd_assoc, Category.id_comp, Category.comp_id])
  have hfs : fromSlice ≫ toSlice = 𝟙 _ := by
    rw [← hid, altSlice.comp_lift]
    congr 1
    · rw [← comp_whiskerRight_assoc, whiskerLeft_snd, comp_whiskerRight_assoc, ← homotopy_comp,
        Category.comp_id, homotopy_mk, ← comp_whiskerRight_assoc]
      convert Category.id_comp G₁
      rw [← id_whiskerRight]
      congr 1
      exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
    · exact mk_base _ _ _ _
  have hts : toSlice ≫ fromSlice = 𝟙 _ := by
    have e := congrArg (toSlice ≫ ·) hid
    simp only [altSlice.comp_lift, Category.comp_id] at e
    obtain ⟨eG, ev⟩ := altSlice.eq_of_lift_eq e
    refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, ev, Category.id_comp]
    · rw [homotopy_comp, homotopy_mk, ← comp_whiskerRight_assoc,
        show toSlice ≫ r = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (Δ[0] ◁ toSlice) from
          CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
            rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
              lift_snd_assoc, Category.id_comp]),
        comp_whiskerRight_assoc, eG, ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight,
        Category.id_comp]
  have : IsIso toSlice := ⟨fromSlice, hts, hfs⟩
  rw [show base (𝟙 C) c = toSlice ≫ altSlice.forget p from (altSlice.lift_forget' _ _ _ _).symm]
  exact leftFibrations.comp (MorphismProperty.of_isIso leftHornInclusions.{u}.rlp toSlice)
    (altSlice.leftFibrations_forget p)

/-- `c / G` is a quasicategory when `C` and `D` are. -/
theorem quasicategory [Quasicategory C] [Quasicategory D] (G : D ⟶ C) (c : C _⦋0⦌) :
    Quasicategory (underObjects G c) := by
  rw [quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from _) stdSimplex.isTerminalObj₀,
    show stdSimplex.isTerminalObj₀.from (underObjects G c) =
      base G c ≫ stdSimplex.isTerminalObj₀.from D from stdSimplex.isTerminalObj₀.hom_ext _ _]
  have := (leftFibrations_base G c).innerFibration
  have := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from D)
    stdSimplex.isTerminalObj₀).1 inferInstance
  exact ⟨MorphismProperty.comp_mem innerFibrations.{u} _ _
    (mem_innerFibrations (base G c)) (mem_innerFibrations _)⟩

/-- Composition with a map is a map between the simplicial sets of objects under a vertex and
under its image. -/
noncomputable def postcomp (q : D ⟶ C) (e : D _⦋0⦌) :
    underObjects (𝟙 D) e ⟶ underObjects (𝟙 C) (q.app _ e) :=
  mk (base _ _ ≫ q) (homotopy (𝟙 _) ≫ q)
    (by rw [← Category.assoc, (homotopy_ends _).1, const_comp])
    (by rw [← Category.assoc, (homotopy_ends _).2, Category.id_comp, Category.comp_id,
      Category.comp_id])

/-- Composition with a left fibration is a trivial fibration of objects under a vertex. -/
theorem trivialFibrations_postcomp {q : D ⟶ C} (hq : leftFibrations q) (e : D _⦋0⦌) :
    trivialFibrations (postcomp q e) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {f f'} sq => ?_⟩
  have hA : homotopy f ≫ q = (i ▷ Δ[1]) ≫ homotopy f' := by
    have h := congrArg homotopy sq.w
    rw [homotopy_comp, homotopy_comp, postcomp, homotopy_mk, ← Category.assoc,
      ← homotopy_comp, Category.comp_id] at h
    exact h
  obtain ⟨L, hLq, hLi, hL₀⟩ := hq.exists_homotopy_lift i (homotopy f') (homotopy f) (SSet.const e)
    hA (by rw [const_comp, (homotopy_ends _).1]) (by rw [comp_const, (homotopy_ends _).1])
  refine ⟨⟨⟨mk (ι₁ ≫ L) L hL₀ (Category.comp_id _).symm, hom_ext ?_ ?_, hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, mk_base, ← ι₁_comp_assoc, hLi, (homotopy_ends f).2, Category.comp_id]
  · rw [homotopy_comp, homotopy_mk, hLi]
  · rw [Category.assoc, postcomp, mk_base, ← Category.assoc, mk_base, Category.assoc, hLq,
      (homotopy_ends f').2, Category.comp_id]
  · rw [homotopy_comp, postcomp, homotopy_mk, ← Category.assoc, ← homotopy_comp,
      Category.comp_id, homotopy_mk, hLq]

end underObjects

end InfinityCat
