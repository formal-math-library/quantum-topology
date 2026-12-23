import Canon.Lemmas.HigherCat.HomotopyFibreComparison
import Canon.Lemmas.InfinityCat.NerveFibreComponents
import Canon.Lemmas.InfinityCat.NerveSectionsFibre
import Canon.Lemmas.InfinityCat.VertexRestriction

/-!
# Sections with a given value at an object, up to isomorphism

Let the maps over the nerve of a base from the nerve of a category be a Kan complex and restrict
them to an object.  If sections with a given value there have at most one map between them that
is the identity at the object, the loops of the fibre are points, and if any map between two such
sections can be changed into one that is the identity at the object, the components of the fibre
inject into those of all sections.

## Main results

* `InfinityCat.exists_isPullback_sectionEvaluationAt`
* `InfinityCat.isWeakEquivalence_toUnit_loops_fibre_restrictVertex`
* `InfinityCat.injective_mapπ₀_fibre_restrictVertex`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {K X C : Type (u + 1)} [Category.{u} K] [Category.{u} X] [Category.{u} C] {p : X ⥤ C}
  {D : K ⥤ C} {k₀ : K} {x₀ : X} {t : (nerve C) _⦋0⦌}
  (hk : SSet.const (X := Δ[0]) (nerveEquiv.symm k₀) ≫ nerveMap D = SSet.const t)
  {y : Δ[0] ⟶ pullback (nerveMap p) (SSet.const (X := Δ[0]) t)}
  (hy : y ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm x₀))

include hy in
/-- The fibre of restriction to an object is that of the values of sections. -/
theorem exists_isPullback_sectionEvaluationAt :
    ∃ Φ : nerve (SectionCat (smallMapFunctor p) (smallMapFunctor D)) ⟶
        mapOver (nerveMap D) (nerveMap p), IsIso Φ ∧
      IsPullback (pullback.fst (nerveMap (sectionEvaluationAt p D k₀))
          (SSet.const (X := Δ[0]) (nerveEquiv.symm (AsSmall.up.{u, u + 1, u + 1}.obj x₀))) ≫ Φ)
        (pullback.snd _ _)
        (mapOver.restrictVertex (nerveMap D) (nerveMap p) _ hk) y := by
  have : IsIso (nerveOfAsSmall X) := ⟨⟨nerveToAsSmall X, rfl, rfl⟩⟩
  obtain ⟨Φ, _, hΦ⟩ := exists_iso_sectionsMapOver p D k₀
  refine ⟨Φ, inferInstance, ?_⟩
  let ι := pullback.fst (nerveMap p) (SSet.const (X := Δ[0]) t)
  have : Mono (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ nerve C) :=
    SSet.stdSimplex.isTerminalObj₀.mono_from _
  have : Mono ι := pullback.fst_of_mono
  have hE := mapOver.restrictVertex_fst (nerveMap D) (nerveMap p) _ hk
  have hc : SSet.const (X := Δ[0])
        (nerveEquiv.symm (AsSmall.up.{u, u + 1, u + 1}.obj x₀)) ≫ nerveOfAsSmall X =
      SSet.const (nerveEquiv.symm x₀) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  have h : IsPullback (pullback.fst (nerveMap (sectionEvaluationAt p D k₀)) _ ≫ Φ) (pullback.snd _ _)
      (mapOver.restrictVertex (nerveMap D) (nerveMap p) _ hk ≫ ι) (y ≫ ι) :=
    (IsPullback.of_hasPullback (nerveMap (sectionEvaluationAt p D k₀))
      (SSet.const (X := Δ[0]) (nerveEquiv.symm (AsSmall.up.{u, u + 1, u + 1}.obj x₀)))).of_iso
      (Iso.refl _) (asIso Φ) (Iso.refl _) (asIso (nerveOfAsSmall X)) (by simp) (by simp)
      ((hΦ.symm.trans (congrArg (Φ ≫ ·) hE.symm)).trans rfl)
      ((hc.trans hy.symm).trans (Category.id_comp _).symm)
  refine ⟨⟨(cancel_mono ι).1 (by simp only [Category.assoc]; exact h.w)⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s => h.lift s.fst s.snd
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι) s.condition).trans
        (Category.assoc _ _ _))))
      (fun s => h.lift_fst _ _ _) (fun s => h.lift_snd _ _ _) fun s m h₁ h₂ => ?_⟩⟩
  exact h.hom_ext (h₁.trans (h.lift_fst _ _ _).symm) (h₂.trans (h.lift_snd _ _ _).symm)

include hy in
/-- **At most one map that is the identity at the object: the loops are points.** -/
theorem isWeakEquivalence_toUnit_loops_fibre_restrictVertex
    (h : ∀ (s s' : K ⥤ X) (hs : s ⋙ p = D) (hs' : s' ⋙ p = D) (h : s.obj k₀ = x₀)
      (h' : s'.obj k₀ = x₀) (f g : s ⟶ s'),
      (∀ k, p.map (f.app k) =
        eqToHom ((Functor.congr_obj hs k).trans (Functor.congr_obj hs' k).symm)) →
      (∀ k, p.map (g.app k) =
        eqToHom ((Functor.congr_obj hs k).trans (Functor.congr_obj hs' k).symm)) →
      f.app k₀ = eqToHom (h.trans h'.symm) → g.app k₀ = eqToHom (h.trans h'.symm) → f = g)
    (z : Δ[0] ⟶ pullback (mapOver.restrictVertex (nerveMap D) (nerveMap p) _ hk) y) :
    HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)) := by
  obtain ⟨Φ, _, sq⟩ := exists_isPullback_sectionEvaluationAt hk hy
  refine HigherCat.isWeakEquivalence_toUnit_loops_of_isIso sq.isoPullback.inv
    (isWeakEquivalence_toUnit_loops_fibre_nerveMap _ _ ?_) z
  intro a a' ha ha' f g hf hg
  rw [sectionEvaluationAt_map] at hf hg
  let down {s : SectionCat (smallMapFunctor p) (smallMapFunctor D)} : K ⥤ X :=
    AsSmall.up.{u, u + 1, u + 1} ⋙ s.toFunctor ⋙ AsSmall.down.{u, u + 1, u + 1}
  let downHom (f : a ⟶ a') : @down a ⟶ @down a' :=
    { app := fun x ↦ AsSmall.down.{u, u + 1, u + 1}.map
        (f.app.app (AsSmall.up.{u, u + 1, u + 1}.obj x))
      naturality := fun x x' m ↦ congrArg AsSmall.down.{u, u + 1, u + 1}.map
        (f.app.naturality (AsSmall.up.{u, u + 1, u + 1}.map m)) }
  have e := h (@down a) (@down a')
    (congrArg (fun G ↦ AsSmall.up.{u, u + 1, u + 1} ⋙ G ⋙ AsSmall.down.{u, u + 1, u + 1}) a.comp_eq)
    (congrArg (fun G ↦ AsSmall.up.{u, u + 1, u + 1} ⋙ G ⋙ AsSmall.down.{u, u + 1, u + 1}) a'.comp_eq)
    (congrArg AsSmall.down.{u, u + 1, u + 1}.obj ha)
    (congrArg AsSmall.down.{u, u + 1, u + 1}.obj ha') (downHom f) (downHom g)
    (fun x ↦ (congrArg AsSmall.down.{u, u + 1, u + 1}.map (f.w _)).trans (eqToHom_map _ _))
    (fun x ↦ (congrArg AsSmall.down.{u, u + 1, u + 1}.map (g.w _)).trans (eqToHom_map _ _))
    ((congrArg AsSmall.down.{u, u + 1, u + 1}.map hf).trans (eqToHom_map _ _))
    ((congrArg AsSmall.down.{u, u + 1, u + 1}.map hg).trans (eqToHom_map _ _))
  exact SectionCat.Hom.ext (NatTrans.ext (funext fun x ↦ congrArg AsSmall.up.{u, u + 1, u + 1}.map
    (congr_app e (AsSmall.down.{u, u + 1, u + 1}.obj x))))

include hy in
/-- **Maps of sections that can be made the identity at the object: the components inject.** -/
theorem injective_mapπ₀_fibre_restrictVertex [SSet.KanComplex (mapOver (nerveMap D) (nerveMap p))]
    (h : ∀ (s s' : K ⥤ X) (hs : s ⋙ p = D) (hs' : s' ⋙ p = D) (h : s.obj k₀ = x₀)
      (h' : s'.obj k₀ = x₀) (f : s ⟶ s'),
      (∀ k, p.map (f.app k) =
        eqToHom ((Functor.congr_obj hs k).trans (Functor.congr_obj hs' k).symm)) →
      ∃ g : s ⟶ s', (∀ k, p.map (g.app k) =
        eqToHom ((Functor.congr_obj hs k).trans (Functor.congr_obj hs' k).symm)) ∧
        g.app k₀ = eqToHom (h.trans h'.symm)) :
    Function.Injective (SSet.mapπ₀
      (pullback.fst (mapOver.restrictVertex (nerveMap D) (nerveMap p) _ hk) y)) := by
  obtain ⟨Φ, _, sq⟩ := exists_isPullback_sectionEvaluationAt hk hy
  intro c c' hcc
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨c', rfl⟩ := SSet.π₀.mk_surjective c'
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hcc
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ hcc
  let R := sectionEvaluationAt p D k₀
  let d := sq.isoPullback.inv.app (op ⦋0⦌) c
  let d' := sq.isoPullback.inv.app (op ⦋0⦌) c'
  let fstR := pullback.fst (nerveMap R)
    (SSet.const (X := Δ[0]) (nerveEquiv.symm (AsSmall.up.{u, u + 1, u + 1}.obj x₀)))
  have hd : ∀ b, (inv Φ).app (op ⦋0⦌) ((pullback.fst _ y).app _ b) =
      fstR.app _ (sq.isoPullback.inv.app (op ⦋0⦌) b) := fun b => by
    have h₀ : fstR = sq.isoPullback.hom ≫ pullback.fst _ y ≫ inv Φ := by
      rw [← Category.assoc, sq.isoPullback_hom_fst, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app, h₀, Iso.inv_hom_id_assoc]
  have hob : ∀ b, R.obj (nerveEquiv (fstR.app (op ⦋0⦌) b)) =
      AsSmall.up.{u, u + 1, u + 1}.obj x₀ := fun b =>
    congrArg (fun x : ComposableArrows (AsSmall.{u + 1} X) 0 => x.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := nerveMap R)
        (g := SSet.const (X := Δ[0]) (nerveEquiv.symm (AsSmall.up.{u, u + 1, u + 1}.obj x₀))))
        (op ⦋0⦌)) b)
  let f := nerve.homEquiv (e.map (inv Φ))
  let a := nerveEquiv ((inv Φ).app (op ⦋0⦌) ((pullback.fst _ y).app _ c))
  let a' := nerveEquiv ((inv Φ).app (op ⦋0⦌) ((pullback.fst _ y).app _ c'))
  have ha : R.obj a = AsSmall.up.{u, u + 1, u + 1}.obj x₀ :=
    (congrArg (fun z => R.obj (nerveEquiv z)) (hd c)).trans (hob d)
  have ha' : R.obj a' = AsSmall.up.{u, u + 1, u + 1}.obj x₀ :=
    (congrArg (fun z => R.obj (nerveEquiv z)) (hd c')).trans (hob d')
  obtain ⟨g, hg, hg₀⟩ := h
    (AsSmall.up.{u, u + 1, u + 1} ⋙ a.toFunctor ⋙ AsSmall.down.{u, u + 1, u + 1})
    (AsSmall.up.{u, u + 1, u + 1} ⋙ a'.toFunctor ⋙ AsSmall.down.{u, u + 1, u + 1})
    (congrArg (fun G ↦ AsSmall.up.{u, u + 1, u + 1} ⋙ G ⋙ AsSmall.down.{u, u + 1, u + 1}) a.comp_eq)
    (congrArg (fun G ↦ AsSmall.up.{u, u + 1, u + 1} ⋙ G ⋙ AsSmall.down.{u, u + 1, u + 1}) a'.comp_eq)
    (congrArg AsSmall.down.{u, u + 1, u + 1}.obj ha)
    (congrArg AsSmall.down.{u, u + 1, u + 1}.obj ha')
    { app := fun x ↦ AsSmall.down.{u, u + 1, u + 1}.map
        (f.app.app (AsSmall.up.{u, u + 1, u + 1}.obj x))
      naturality := fun x x' m ↦ congrArg AsSmall.down.{u, u + 1, u + 1}.map
        (f.app.naturality (AsSmall.up.{u, u + 1, u + 1}.map m)) }
    (fun x ↦ (congrArg AsSmall.down.{u, u + 1, u + 1}.map (f.w _)).trans (eqToHom_map _ _))
  let g' : a ⟶ a' :=
    ⟨{ app := fun x ↦ AsSmall.up.{u, u + 1, u + 1}.map (g.app (AsSmall.down.{u, u + 1, u + 1}.obj x))
       naturality := fun x x' m ↦ congrArg AsSmall.up.{u, u + 1, u + 1}.map
         (g.naturality (AsSmall.down.{u, u + 1, u + 1}.map m)) },
      fun x ↦ (congrArg AsSmall.up.{u, u + 1, u + 1}.map (hg _)).trans (eqToHom_map _ _)⟩
  have hh := π₀_mk_fibre_nerveMap_eq R (AsSmall.up.{u, u + 1, u + 1}.obj x₀) ha ha' g'
    ((sectionEvaluationAt_map p D k₀ g').trans
      ((congrArg AsSmall.up.{u, u + 1, u + 1}.map hg₀).trans (eqToHom_map _ _)))
    (c := d) (c' := d') ((hd c).symm.trans (nerveEquiv.symm_apply_apply _).symm)
    ((hd c').symm.trans (nerveEquiv.symm_apply_apply _).symm)
  have h₁ := congrArg (SSet.mapπ₀ sq.isoPullback.hom) hh
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁
  have hinv : ∀ b, sq.isoPullback.hom.app (op ⦋0⦌) (sq.isoPullback.inv.app (op ⦋0⦌) b) = b :=
    fun b => ConcreteCategory.congr_hom
      (NatTrans.congr_app sq.isoPullback.inv_hom_id (op ⦋0⦌)) b
  rwa [hinv, hinv] at h₁

end InfinityCat

end
