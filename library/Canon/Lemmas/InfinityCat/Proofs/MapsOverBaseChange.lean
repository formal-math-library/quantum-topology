import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.KanExtension.Iterated
import Canon.Lemmas.InfinityCat.Proofs.MapsOverEquivalence

/-!
# Left Kan extensions over a base change

Let `p` be the base change of a map `q` along a map `g`.  Maps over the source of `g` to the total
space of `p` are maps over its target to the total space of `q`.  So maps `a` to the total space of
`q` that are left Kan extensions as sections of `p` are determined by their restrictions, although
they need not be left Kan extensions over the base of `q`.

## Main definitions and results

* `InfinityCat.mapsOverBaseChange`: maps over a base change.
* `InfinityCat.KanExtension.isEquivalence_mapsOverMap_of_isPullback`: left Kan extensions over a
  base change are determined by their restrictions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat.NerveCone

noncomputable section

namespace InfinityCat

variable {O B S X V : SSet.{u}} {top : X ⟶ V} {p : X ⟶ B} {q : V ⟶ S} {g : B ⟶ S}
  {v : O ⟶ B} {w : O ⟶ S}

theorem mapsOver_ι_comp_map (hw : v ≫ g = w) (A : Set (O ⟶ V)) :
    (mapsOver w q A).ι ≫ (ihom O).map q = SSet.const (homVertexEquiv O B v) ≫ (ihom O).map g := by
  subst hw
  rw [mapsOver_ι_comp, SSet.const_comp]
  rfl

/-- **Maps over a base change** are maps over the base. -/
def mapsOverBaseChange (sq : IsPullback top p q g) (hw : v ≫ g = w) (A : Set (O ⟶ V)) :
    (mapsOver v p {a | a ≫ top ∈ A} : SSet.{u}) ≅ (mapsOver w q A : SSet.{u}) where
  hom := Subcomplex.lift (Subcomplex.ι _ ≫ (ihom O).map top) (by
    subst hw
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun x => ?_)
    · rw [Category.assoc, ← (ihom O).map_comp, sq.w, (ihom O).map_comp, ← Category.assoc,
        mapsOver_ι_comp, SSet.const_comp]
      rfl
    · exact (congrArg (· ∈ A) (homVertexEquiv_symm_ihom_map top x.1)).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 x.2.2))
  inv := Subcomplex.lift ((sq.map (ihom O)).lift (Subcomplex.ι _)
    (SSet.const (homVertexEquiv O B v)) (mapsOver_ι_comp_map hw A)) (by
    refine le_inf (range_le_fibre _ _ _ ((sq.map (ihom O)).lift_snd _ _ _))
      (range_le_fullSubcomplex _ fun x => ?_)
    refine (congrArg (· ∈ A) ((homVertexEquiv_symm_ihom_map top _).symm.trans ?_)).mpr
      ((vertex_mem_fullSubcomplex_iff _).1 x.2.2)
    exact congrArg (fun f => (homVertexEquiv O V).symm (f.app (op ⦋0⦌) x))
      ((sq.map (ihom O)).lift_fst _ _ _))
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine (sq.map (ihom O)).hom_ext ?_ ?_
    · rw [Category.assoc, (sq.map (ihom O)).lift_fst, Subcomplex.lift_ι]
    · rw [Category.assoc, (sq.map (ihom O)).lift_snd, SSet.comp_const, mapsOver_ι_comp]
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, Category.id_comp,
      Subcomplex.lift_ι_assoc, (sq.map (ihom O)).lift_fst]

namespace KanExtension

variable {Q : Type u} [Category.{0} Q] {Y Z P : ObjectProperty Q}

/-- Cones at an object of a full subcategory, over a smaller one. -/
theorem isColimitOver_cone_fullSubcategory_iff (h : Y ≤ Z) (F : nerve Q ⟶ V)
    (w : Z.FullSubcategory) :
    IsColimitOver q (nerveMap (cone (fun a : Z.FullSubcategory => Y a.obj)
      (ComposableArrows.mk₀ w)) ≫ nerveMap Z.ι ≫ F) ↔
      IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ w.obj)) ≫ F) := by
  let R := belowMap (P := Y) (P' := fun a : Z.FullSubcategory => Y a.obj) Z.ι w fun _ ha _ => ha
  have hR : Function.Bijective R.obj := ⟨belowMap_obj_injective _ _ _ fun a b h =>
    ObjectProperty.FullSubcategory.ext h, fun a => exists_belowMap_obj_eq Z.ι w _ a
      ⟨⟨a.left.obj, h _ a.left.property⟩, a.left.property, rfl⟩⟩
  exact (congrArg (IsColimitOver q) (nerveMap_belowMap_comp_cone Z.ι w _ F).symm).to_iff.trans
    (isColimitOver_comp_iff R hR)

/-- **Left Kan extensions over a base change are determined by their restrictions.**  Let `p` be the
base change of `q` to the nerve of a category `Q`.  If the maps in `A` over the base of `q` are, as
sections of `p`, left Kan extensions from a full subcategory `Y`, then restriction to a larger full
subcategory `P` is an equivalence to the infinity-category of the maps that are equivalent to
restrictions of maps in `A`. -/
theorem isEquivalence_mapsOverMap_of_isPullback {p : X ⟶ nerve Q} {g : nerve Q ⟶ S}
    (sq : IsPullback top p q g) [InnerFibration q] (hYP : Y ≤ P)
    {g' : nerve P.FullSubcategory ⟶ S} (hg : nerveMap P.ι ≫ g = g')
    {A : Set (nerve Q ⟶ V)} {A' : Set (nerve P.FullSubcategory ⟶ V)}
    {h : ∀ a ∈ A, nerveMap P.ι ≫ a ≫ 𝟙 V ∈ A'}
    (hA : ∀ s : nerve Q ⟶ X, s ≫ top ∈ A → s ≫ p = 𝟙 _ → ∀ b, ¬ Y b →
      IsColimitOver p (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ s))
    (ess : ∀ a' ∈ A', a' ≫ q = g' →
      ∃ a ∈ A, a ≫ q = g ∧ AreNaturallyEquivalentOver q (nerveMap P.ι ≫ a) a') :
    IsEquivalence (mapsOverMap (nerveMap P.ι) (𝟙 V) hg (Category.id_comp q) h) := by
  have : InnerFibration p := ⟨MorphismProperty.of_isPullback sq ‹InnerFibration q›.1⟩
  have hE := isEquivalence_mapsOverMap_of_isColimitOver (q := p) hYP
    (v := 𝟙 (nerve Q)) (Category.comp_id (nerveMap P.ι)) (A := {a | a ≫ top ∈ A})
    (A' := {a | a ≫ top ∈ A'}) (h := fun a ha => by
      have := h _ ha
      rwa [Category.comp_id] at this ⊢) hA fun a' ha' hp => by
    obtain ⟨a, ha, haq, e⟩ := ess (a' ≫ top) ha'
      (by rw [Category.assoc, sq.w, reassoc_of% hp, hg])
    have hs : a ≫ q = 𝟙 _ ≫ g := by rw [haq, Category.id_comp]
    refine ⟨sq.lift a (𝟙 _) hs, ?_, sq.lift_snd _ _ _, .of_isPullback sq ?_ ?_⟩
    · exact (congrArg (· ∈ A) (sq.lift_fst a _ hs)).mpr ha
    · rw [Category.assoc, sq.lift_snd, hp, Category.comp_id]
    · rwa [Category.assoc, sq.lift_fst]
  have key := hE.iso_comp_iso (mapsOverBaseChange sq (Category.id_comp g) A).symm
    (mapsOverBaseChange sq hg A')
  refine (congrArg IsEquivalence ?_).mp key
  rw [Iso.symm_hom, Iso.inv_comp_eq, ← cancel_mono (Subcomplex.ι _)]
  rfl

end KanExtension

end InfinityCat
