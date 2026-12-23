import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Affine
import Canon.Lemmas.InfinityCat.StructuredArrowDescent
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# The pointwise criterion along a functor of categories

For a functor `j : U ⥤ C` the comma of the nerve of `j` under an object `y` is the nerve of the
category of structured arrows from `y` to `j`.  So the pointwise criterion on pairs is read on
sections over these nerves: a map out of pairs into a left fibration over `U` compares the
sections of a left fibration over `C` with those of its target as soon as, at each object `y`, it
compares the arrows out of `y` with the sections over the structured arrows from `y`, as in the
pointwise formula for right Kan extensions.

## Main definitions and results

* `InfinityCat.structuredArrowPairsIso`: the comma is the nerve of structured arrows.
* `InfinityCat.isWeakEquivalence_pairsPush_nerve`: the criterion.
* `InfinityCat.isWeakEquivalence_pairsPush_nerve_vertex`: the form in which the sections of the
  target are their values at a vertex with left anodyne inclusion, such as an initial object.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {C U : Type max u v} [Category.{v} C] [Category.{v} U] {y : C} {j : U ⥤ C}

/-- The arrow of a chain of structured arrows at one of its objects. -/
theorem nerveHomotopy_app_const {n : ℕ} (c : ComposableArrows (StructuredArrow y j) n)
    (i : Fin (n + 1)) :
    (nerveHomotopy (structuredArrowHom y j)).app (op ⦋1⦌)
        (((nerve (StructuredArrow y j)).map (SimplexCategory.const ⦋1⦌ ⦋n⦌ i).op c,
          SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v})))) =
      ComposableArrows.mk₁ (c.obj i).hom :=
  ComposableArrows.ext₁ rfl rfl (by
    change (transformationFunctor (structuredArrowHom y j)).map
      (X := ((0 : Fin 2), c.obj i)) (Y := ((1 : Fin 2), c.obj i))
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide), c.map (𝟙 i)) = 𝟙 _ ≫ (c.obj i).hom ≫ 𝟙 _
    rw [c.map_id, Category.id_comp, Category.comp_id]
    simp [transformationFunctor, structuredArrowHom]
    exact Category.comp_id _)

/-- Maps to the nerve of structured arrows are determined by their targets and their arrows. -/
theorem structuredArrow_hom_ext {X : SSet.{max u v}} {a a' : X ⟶ nerve (StructuredArrow y j)}
    (h : a ≫ nerveMap (StructuredArrow.proj y j) = a' ≫ nerveMap (StructuredArrow.proj y j))
    (h' : (a ▷ Δ[1]) ≫ nerveHomotopy (structuredArrowHom y j) =
      (a' ▷ Δ[1]) ≫ nerveHomotopy (structuredArrowHom y j)) : a = a' := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  induction d using Opposite.rec with | _ d => ?_
  induction d using SimplexCategory.rec with | _ n => ?_
  let c : ComposableArrows (StructuredArrow y j) n := a.app _ z
  let c' : ComposableArrows (StructuredArrow y j) n := a'.app _ z
  have hc : c ⋙ StructuredArrow.proj y j = c' ⋙ StructuredArrow.proj y j :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h _) z
  have hr : ∀ i, (c.obj i).right = (c'.obj i).right := fun i ↦
    congrArg (fun F : ComposableArrows U n ↦ F.obj i) hc
  have hobj : ∀ i, c.obj i = c'.obj i := fun i ↦ by
    let s := (SimplexCategory.const ⦋1⦌ ⦋n⦌ i).op
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋1⦌))
      ((X.map s z, (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v})) : (Δ[1] : SSet.{max u v}) _⦋1⦌)) :
        (X ⊗ Δ[1] : SSet.{max u v}) _⦋1⦌)
    change (nerveHomotopy (structuredArrowHom y j)).app _ (a.app _ (X.map s z), _) =
      (nerveHomotopy (structuredArrowHom y j)).app _ (a'.app _ (X.map s z), _) at e
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at e
    obtain ⟨_, _, e'⟩ := (mk₁_eq_mk₁_iff _ _).1
      ((nerveHomotopy_app_const c i).symm.trans (e.trans (nerveHomotopy_app_const c' i)))
    refine StructuredArrow.obj_ext _ _ (hr i) ?_
    simp [e', eqToHom_map]
  refine CategoryTheory.Functor.ext hobj fun i i' f ↦ StructuredArrow.ext _ _ ?_
  refine (Functor.congr_hom hc f).trans ?_
  simp only [StructuredArrow.comp_right, StructuredArrow.eqToHom_right]
  rfl

variable (y j)

/-- A chain of structured arrows as a family of arrows out of `y` with their ends. -/
def structuredArrowToPairs : nerve (StructuredArrow y j) ⟶
    pullback (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)).hom (nerveMap j) :=
  pullback.lift
    (pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
      (toArrows (nerveHomotopy (structuredArrowHom y j)))
      ((SSet.comp_const _ _).trans (by
        rw [comp_source, toHomotopy_toArrows, ι₀_nerveHomotopy, nerveMap_const])))
    (nerveMap (StructuredArrow.proj y j))
    (by
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      rw [comp_target, toHomotopy_toArrows, ι₁_nerveHomotopy]
      rfl)

/-- The ends of a chain of structured arrows. -/
theorem structuredArrowToPairs_snd :
    structuredArrowToPairs y j ≫ pullback.snd _ _ = nerveMap (StructuredArrow.proj y j) :=
  pullback.lift_snd _ _ _

/-- The arrows of a chain of structured arrows. -/
theorem structuredArrowToPairs_fst :
    structuredArrowToPairs y j ≫ pullback.fst _ _ ≫ pullback.snd _ _ =
      toArrows (nerveHomotopy (structuredArrowHom y j)) :=
  (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

/-- The comma of the nerve of `j` under `y` consists of the chains of structured arrows. -/
theorem exists_inverse_structuredArrowToPairs :
    ∃ r, structuredArrowToPairs y j ≫ r = 𝟙 _ ∧ r ≫ structuredArrowToPairs y j = 𝟙 _ := by
  let O := outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)
  let g := pullback.fst O.hom (nerveMap j) ≫ pullback.snd _ _
  obtain ⟨r, hr, hr'⟩ := exists_lift_structuredArrow y j (pullback.snd O.hom (nerveMap j))
    (toHomotopy g)
    (by
      rw [← comp_source, Category.assoc, ← pullback.condition]
      exact (congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
    (by
      rw [← comp_target, Category.assoc]
      exact pullback.condition)
  have hg : toHomotopy (r ≫ toArrows (nerveHomotopy (structuredArrowHom y j))) = toHomotopy g := by
    rw [toHomotopy_comp, toHomotopy_toArrows, hr']
  refine ⟨r, structuredArrow_hom_ext ?_ ?_, pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_⟩
  · rw [Category.assoc, hr, structuredArrowToPairs_snd, Category.id_comp]
  · rw [comp_whiskerRight_assoc, hr', ← toHomotopy_comp, structuredArrowToPairs_fst,
      toHomotopy_toArrows, id_whiskerRight, Category.id_comp]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.id_comp, Category.assoc, Category.assoc, structuredArrowToPairs_fst]
    exact toHomotopy_injective hg
  · rw [Category.id_comp, Category.assoc, structuredArrowToPairs_snd, hr]

/-- The comma of the nerve of `j` under `y` is the nerve of the structured arrows. -/
def structuredArrowPairsIso : nerve (StructuredArrow y j) ≅
    pullback (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)).hom (nerveMap j) where
  hom := structuredArrowToPairs y j
  inv := (exists_inverse_structuredArrowToPairs y j).choose
  hom_inv_id := (exists_inverse_structuredArrowToPairs y j).choose_spec.1
  inv_hom_id := (exists_inverse_structuredArrowToPairs y j).choose_spec.2

variable {y j}

/-- Restriction of maps over the base along an isomorphism is a weak equivalence. -/
theorem mapOver.isWeakEquivalence_precomp_iso {B A A' X : SSet.{u}} (e : A ≅ A') {g : A ⟶ B}
    {g' : A' ⟶ B} (he : e.hom ≫ g' = g) (q : X ⟶ B) :
    HigherCat.IsWeakEquivalence (mapOver.precomp e.hom he q) := by
  have : IsIso (mapOver.precomp e.hom he q) :=
    ⟨mapOver.precomp e.inv (by rw [← he, e.inv_hom_id_assoc]) q,
      by
        rw [mapOver.precomp_comp]
        simp only [e.inv_hom_id]
        exact precomp_id (Over.mk g') (Over.mk q),
      by
        rw [mapOver.precomp_comp]
        simp only [e.hom_inv_id]
        exact precomp_id (Over.mk g) (Over.mk q)⟩
  exact HigherCat.isWeakEquivalence_of_isIso _

/-- **The pointwise criterion along a functor.**  If at every object `y` composition with `c₀`,
read on the sections over the structured arrows from `y`, is a weak equivalence, composition with
`c₀` is one on sections. -/
theorem isWeakEquivalence_pairsPush_nerve {M W : SSet.{max u v}} {m : M ⟶ nerve C}
    {p : W ⟶ nerve U} (hm : SSet.leftFibrations m) (hp : SSet.leftFibrations p)
    (c₀ : pullback m (nerveMap j) ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m (nerveMap j))
    (h : ∀ y : C, HigherCat.IsWeakEquivalence
      (pairsPush c₀ hc₀ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)) ≫
        mapOver.precomp (structuredArrowToPairs y j) (structuredArrowToPairs_snd y j) p)) :
    HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ (Over.mk (𝟙 (nerve C)))) := by
  refine isWeakEquivalence_pairsPush hm hp c₀ hc₀ fun x ↦ ?_
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective x
  exact (mapOver.isWeakEquivalence_precomp_iso (structuredArrowPairsIso y j)
    (structuredArrowToPairs_snd y j) p).of_comp_right (h y)

/-- **The criterion at a vertex.**  If moreover a vertex `w` of the nerve of `U` has left anodyne
inclusion, as an initial object has, the sections of `m` are the values at `w` of their images. -/
theorem isWeakEquivalence_pairsPush_nerve_vertex {M W : SSet.{max u v}} {m : M ⟶ nerve C}
    {p : W ⟶ nerve U} (hm : SSet.leftFibrations m) (hp : SSet.leftFibrations p)
    (c₀ : pullback m (nerveMap j) ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m (nerveMap j))
    (h : ∀ y : C, HigherCat.IsWeakEquivalence
      (pairsPush c₀ hc₀ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)) ≫
        mapOver.precomp (structuredArrowToPairs y j) (structuredArrowToPairs_snd y j) p))
    (w : Δ[0] ⟶ nerve U) (hw : SSet.leftAnodyne w) :
    HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ (Over.mk (𝟙 (nerve C))) ≫
      mapOver.precomp (pullback.lift (w ≫ nerveMap j) w (Category.comp_id _) :
        Δ[0] ⟶ pullback (Over.mk (𝟙 (nerve C))).hom (nerveMap j)) (pullback.lift_snd _ _ _) p) := by
  let graph : nerve U ⟶ pullback (Over.mk (𝟙 (nerve C))).hom (nerveMap j) :=
    pullback.lift (nerveMap j) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : IsIso graph :=
    ⟨pullback.snd _ _, pullback.lift_snd _ _ _, pullback.hom_ext
      (by
        rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← pullback.condition]
        exact Category.comp_id _)
      (by rw [Category.assoc, pullback.lift_snd, Category.id_comp, Category.comp_id])⟩
  have e : pullback.lift (w ≫ nerveMap j) w (Category.comp_id _) = w ≫ graph := by
    refine pullback.hom_ext ?_ ?_
    · exact (pullback.lift_fst _ _ _).trans ((congrArg (w ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
        (Category.assoc _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans ((Category.comp_id w).symm.trans
        ((congrArg (w ≫ ·) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm))
  have ha : SSet.leftAnodyne (pullback.lift (w ≫ nerveMap j) w (Category.comp_id _) :
      Δ[0] ⟶ pullback (Over.mk (𝟙 (nerve C))).hom (nerveMap j)) :=
    e ▸ (MorphismProperty.cancel_right_of_respectsIso SSet.leftAnodyne _ _).2 hw
  have : Mono (pullback.lift (w ≫ nerveMap j) w (Category.comp_id _) :
      Δ[0] ⟶ pullback (Over.mk (𝟙 (nerve C))).hom (nerveMap j)) := SplitMono.mono
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact (isWeakEquivalence_pairsPush_nerve hm hp c₀ hc₀ h).comp
    (hp.isWeakEquivalence_precomp _ ha _)

end InfinityCat
