import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.NerveSections
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# CoCartesian sections of a map of nerves

For functors `p : X ⥤ C` and `D : K ⥤ C` the coCartesian sections over the nerve of `K` of the
map of nerves of `p` are the nerve of the category of the sections of `p` along `D` that send
every arrow to one whose edge is coCartesian.

## Main definitions and results

* `InfinityCat.SectionCat.isCoCartesian p D`: the property of sections.
* `InfinityCat.nerveCoCartesianSections`: the map from the nerve of the category, an isomorphism,
  with `InfinityCat.nerveCoCartesianSections_eval` for its values.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {K X C : Type w} [SmallCategory K] [SmallCategory X] [SmallCategory C]
  (p : X ⥤ C) (D : K ⥤ C)

/-- The sections that send every arrow to a coCartesian one. -/
def SectionCat.isCoCartesian : ObjectProperty (SectionCat p D) :=
  fun s => ∀ {a b : K} (f : a ⟶ b),
    IsCoCartesianEdge (nerveMap p) (ComposableArrows.mk₁ (s.toFunctor.map f))

/-- The category of the sections that send every arrow to a coCartesian one. -/
abbrev CoCartesianSectionCat : Type w :=
  (SectionCat.isCoCartesian p D).FullSubcategory

/-- The family of maps of the coCartesian sections. -/
def nerveSectionsFamily : nerve (CoCartesianSectionCat p D) ⟶ (ihom (nerve K)).obj (nerve X) :=
  MonoidalClosed.curry ((nerveProdIso K (CoCartesianSectionCat p D)).inv ≫
    nerveMap ((𝟭 K).prod (SectionCat.isCoCartesian p D).ι ⋙ SectionCat.evalFunctor p D))

/-- The map classified by a simplex of the family. -/
theorem uncurry_nerveSectionsFamily {n : ℕ} (c : ComposableArrows (CoCartesianSectionCat p D) n) :
    MonoidalClosed.uncurry
        (SSet.yonedaEquiv.symm ((nerveSectionsFamily p D).app (op ⦋n⦌) c)) =
      ((sectionsToMapOver p D).app (op ⦋n⦌)
        (c ⋙ (SectionCat.isCoCartesian p D).ι)).1 := by
  rw [show SSet.yonedaEquiv.symm ((nerveSectionsFamily p D).app (op ⦋n⦌) c) =
      SSet.yonedaEquiv.symm (show (nerve (CoCartesianSectionCat p D)) _⦋n⦌ from c) ≫
        nerveSectionsFamily p D
    from (yonedaEquiv_symm_app (q := nerveSectionsFamily p D)
      (show (nerve (CoCartesianSectionCat p D)) _⦋n⦌ from c)).symm, nerveSectionsFamily,
    ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry]
  rfl

/-- The map at a vertex of the family is the nerve of the section. -/
theorem homVertexEquiv_nerveSectionsFamily (s : CoCartesianSectionCat p D) :
    (homVertexEquiv (nerve K) (nerve X)).symm
        ((nerveSectionsFamily p D).app (op ⦋0⦌) (nerveEquiv.symm s)) =
      nerveMap s.obj.toFunctor := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun c => ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change s.obj.toFunctor.map (c.map f) ≫ _ = s.obj.toFunctor.map (c.map f)
  exact (congrArg (fun g => s.obj.toFunctor.map (c.map f) ≫ g) rfl).trans (Category.comp_id _)

/-- The family with its parameter. -/
def nerveSectionsLift :
    nerve (CoCartesianSectionCat p D) ⟶ (ihom (nerve K)).obj (nerve X) ⊗ (Δ[0] : SSet.{w}) :=
  lift (nerveSectionsFamily p D) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

/-- The vertices of a simplex of the family send every edge to a coCartesian one. -/
theorem isCoCartesianEdge_nerveSectionsFamily {n : ℕ}
    (c : (nerve (CoCartesianSectionCat p D)) _⦋n⦌)
    (v : ⦋0⦌ ⟶ ⦋n⦌) (e : (nerve K) _⦋1⦌) :
    IsCoCartesianEdge (nerveMap p) (((homVertexEquiv (nerve K) (nerve X)).symm
      (((ihom (nerve K)).obj (nerve X)).map v.op
        ((nerveSectionsFamily p D).app (op ⦋n⦌) c))).app _ e) := by
  have nat : ∀ {A B : SSet.{w}} (g : A ⟶ B) (z : A _⦋n⦌),
      B.map v.op (g.app _ z) = g.app _ (A.map v.op z) := fun g z =>
    (NatTrans.naturality_apply g v.op z).symm
  rw [nat (nerveSectionsFamily p D) c]
  obtain ⟨s, hs⟩ : ∃ s, nerveEquiv.symm s = (nerve (CoCartesianSectionCat p D)).map v.op c :=
    ⟨nerveEquiv _, nerveEquiv.symm_apply_apply _⟩
  rw [← hs, homVertexEquiv_nerveSectionsFamily]
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge (nerveMap p)) ?_).mpr (s.property f)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The family lands in the coCartesian sections. -/
theorem range_nerveSectionsLift_le :
    Subcomplex.range (nerveSectionsLift p D) ≤
      coCartesianSections (nerveMap p) (fst (nerve K) (Δ[0] : SSet.{w}) ≫ nerveMap D) := by
  rintro ⟨⟨n⟩⟩ _ ⟨c, rfl⟩
  refine ⟨SSet.yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective ?_),
    fun v e => isCoCartesianEdge_nerveSectionsFamily p D c v e⟩
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (((ihom (nerve K)).map (nerveMap p)).app
      (op ⦋n⦌) ((nerveSectionsFamily p D).app _ c))) =
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm ((MonoidalClosed.curry
      (fst (nerve K) (Δ[0] : SSet.{w}) ≫ nerveMap D)).app (op ⦋n⦌)
        ((SSet.const (stdSimplex.obj₀Equiv.symm 0) :
          nerve (CoCartesianSectionCat p D) ⟶ Δ[0]).app _ c)))
  rw [← yonedaEquiv_symm_app, MonoidalClosed.uncurry_natural_right]
  refine (congrArg (· ≫ nerveMap p) (uncurry_nerveSectionsFamily p D c)).trans ?_
  rw [← yonedaEquiv_symm_app, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whiskerLeft_fst_assoc]
  exact ((sectionsToMapOver p D).app (op ⦋n⦌) _).2

/-- **The coCartesian sections of a map of nerves are the nerve of a category.** -/
def nerveCoCartesianSections :
    nerve (CoCartesianSectionCat p D) ⟶
      (coCartesianSections (nerveMap p) (fst (nerve K) (Δ[0] : SSet.{w}) ≫ nerveMap D) :
        SSet.{w}) :=
  Subcomplex.lift (nerveSectionsLift p D) (range_nerveSectionsLift_le p D)

/-- The comparison is bijective in every dimension. -/
theorem bijective_nerveCoCartesianSections_app (n : ℕ) :
    Function.Bijective ((nerveCoCartesianSections p D).app (op ⦋n⦌)) := by
  refine ⟨fun c c' h => ?_, fun x => ?_⟩
  · have h' : (nerveSectionsFamily p D).app (op ⦋n⦌) c = (nerveSectionsFamily p D).app _ c' :=
      congrArg (fun z => z.1.1) h
    have h'' := (bijective_sectionsToMapOver_app p D n).1 (Subtype.ext
      ((uncurry_nerveSectionsFamily p D c).symm.trans ((congrArg (fun z =>
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm z)) h').trans
          (uncurry_nerveSectionsFamily p D c'))))
    refine CategoryTheory.Functor.ext (fun i => ?_) fun i j f => ?_
    · exact ObjectProperty.FullSubcategory.ext (Functor.congr_obj h'' i)
    · refine (SectionCat.isCoCartesian p D).ι.map_injective ?_
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact Functor.congr_hom h'' f
  · obtain ⟨⟨φ, τ⟩, hφ⟩ := x
    let m : nerve K ⊗ Δ[n] ⟶ nerve X := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm φ)
    have hm : m ≫ nerveMap p = fst _ _ ≫ nerveMap D := by
      have h := congrArg (fun z => MonoidalClosed.uncurry (SSet.yonedaEquiv.symm z)) hφ.1
      change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (((ihom (nerve K)).map (nerveMap p)).app (op ⦋n⦌) φ)) =
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm ((MonoidalClosed.curry
          (fst (nerve K) (Δ[0] : SSet.{w}) ≫ nerveMap D)).app (op ⦋n⦌) τ)) at h
      rwa [← yonedaEquiv_symm_app, MonoidalClosed.uncurry_natural_right, ← yonedaEquiv_symm_app,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        whiskerLeft_fst_assoc] at h
    obtain ⟨d, hd⟩ := (bijective_sectionsToMapOver_app p D n).2 ⟨m, hm⟩
    have hd' : ((sectionsToMapOver p D).app (op ⦋n⦌) d).1 = m := congrArg Subtype.val hd
    have hcc : ∀ i, SectionCat.isCoCartesian p D (d.obj i) := fun i {a b} f => by
      have h := hφ.2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) (ComposableArrows.mk₁ f)
      refine (congrArg (IsCoCartesianEdge (nerveMap p)) ?_).mp h
      change ((homVertexEquiv (nerve K) (nerve X)).symm (((ihom (nerve K)).obj (nerve X)).map
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op φ)).app _ _ = _
      rw [show ((ihom (nerve K)).obj (nerve X)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
            φ =
          (SSet.yonedaEquiv.symm φ).app (op ⦋0⦌)
            (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) from
          (SSet.yonedaEquiv_symm_app_objEquiv_symm φ _).symm,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry,
        ← show m = MonoidalClosed.uncurry (SSet.yonedaEquiv.symm φ) from rfl, ← hd']
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact (congrArg (fun g => _ ≫ g) (congrArg (fun z : SectionCat.Hom _ _ => z.app.app _)
        (d.map_id _))).trans (Category.comp_id _)
    let c : ComposableArrows (CoCartesianSectionCat p D) n :=
      ObjectProperty.lift _ d hcc
    refine ⟨c, Subtype.ext (Prod.ext ?_ ?_)⟩
    · refine SSet.yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective ?_)
      exact (uncurry_nerveSectionsFamily p D c).trans hd'
    · exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The comparison is an isomorphism. -/
instance isIso_nerveCoCartesianSections : IsIso (nerveCoCartesianSections p D) := by
  have : ∀ d, IsIso ((nerveCoCartesianSections p D).app d) := fun d => by
    obtain ⟨⟨n⟩⟩ := d
    exact (isIso_iff_bijective _).2 (bijective_nerveCoCartesianSections_app p D n)
  exact NatIso.isIso_of_isIso_app _

/-- The value at an object of a coCartesian section. -/
theorem nerveCoCartesianSections_eval (s : CoCartesianSectionCat p D) (a : K) :
    (coCartesianSectionsEval (nerveMap p) (fst (nerve K) (Δ[0] : SSet.{w}) ≫ nerveMap D)
        (nerveEquiv.symm a)).app _
        ((nerveCoCartesianSections p D).app (op ⦋0⦌) (nerveEquiv.symm s)) =
      nerveEquiv.symm (s.obj.toFunctor.obj a) :=
  ComposableArrows.ext₀ rfl

end InfinityCat
