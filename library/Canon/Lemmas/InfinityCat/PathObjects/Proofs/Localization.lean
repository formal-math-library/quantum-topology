import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.PathObjects.Replacement
import Canon.Models.FurtherTheory.CoherentPowers.Powers

/-!
# Simplicial categories with functorial path objects as localisations

Let `C` be a simplicial category whose coherent nerve is a quasicategory and which has functorial
path objects, and let `W` be a class of maps that contains their projections and becomes invertible
in the coherent nerve.  Then the map from the nerve of the underlying category to the coherent nerve
is the localisation at `W`.

See more: Lurie, *Higher algebra*, 1.3.4.7; Dwyer and Kan, *Function complexes in homotopical
algebra*.

## Main results

* `CoherentNerve.PathObjects.isLocalizationAt_ofNerve`
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat InfinityCat.LocalizationExistence CobordismGeneral.Localisation
  FurtherTheory

noncomputable section

namespace CoherentNerve.PathObjects

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {V : SSet.{max u v}}
  [Quasicategory V] (P : PathObjects C) (g : nerve C ⟶ V)

/-- The family of maps out of frames given by a map out of the nerve. -/
def family : FrameFamily (SimplicialNerve C) V where
  map _ σ := frameNerveMap (P.frameFunctor σ) ≫ g
  naturality θ σ := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine congrArg (· ≫ g) (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_)
    exact congrArg (fun F => (c : ComposableArrows _ l.unop.len) ⋙ F)
      (P.frameFunctor_comp σ θ.toOrderHom).symm

variable (hP : ∀ (Y : C) (m : SimplexCategory) (t : Fin (m.len + 1)),
  V.IsInvertibleEdge (g.app (op ⦋1⦌) (ComposableArrows.mk₁ (P.proj Y m t))))

include hP in
/-- A map that inverts the projections inverts the edges of frames that fix the vertex. -/
theorem invertsEdges_family (n : SimplexCategory) (σ : (SimplicialNerve C).obj (op n)) :
    InvertsEdges (Frame.fixedEdges n.len) ((P.family g).map n σ) := by
  intro e he
  obtain ⟨⟨m₀, i⟩, ⟨m₁, i'⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : i = i' := he
  refine cast (congrArg V.IsInvertibleEdge ?_) (isInvertibleEdge_app_mk₁_of_comp g
    ((P.frameFunctor σ).map f) (P.proj _ m₁ 0) (hP _ _ _) ?_)
  · exact congrArg (g.app (op ⦋1⦌))
      (ComposableArrows.ext₁ (F := ComposableArrows.mk₁ ((P.frameFunctor σ).map f))
        (G := (frameNerveMap (P.frameFunctor σ)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · rw [P.frameFunctor_map_proj σ f 0]
    exact hP _ _ _

/-- The constants give a homotopy of families on the nerve. -/
def constFamilyHomotopy :
    FrameFamily.Homotopy (FrameFamily.ofMap (nerveMap P.replacement ≫ g))
      ((P.family g).comap (ofNerve C)) where
  map _ x := P.constHomotopy x ≫ g
  naturality θ x := by
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g) (P.nerveMap_whiskerRight_constHomotopy θ.toOrderHom x))
  ι₀_map m x := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (P.ι₀_constHomotopy x))).trans ?_
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (nerveMap P.replacement ≫ g)
      (stdSimplex.objEquiv ((Frame.toSimplex m.len).app l c)).op x)
    refine congrArg (g.app l) ?_
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl
  ι₁_map m x := by
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (P.ι₁_constHomotopy x))
  invertible m x a := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp, P.component_constHomotopy x a]
    refine isInvertibleEdge_app_mk₁_of_comp g
      (P.const ((x : ComposableArrows C _).obj a.index) a.len) (P.proj _ a.len 0) (hP _ _ _) ?_
    rw [P.const_proj]
    exact hP _ _ _

variable [Quasicategory (SimplicialNerve C)]

include hP in
/-- A map out of the nerve that inverts the projections factors through the coherent nerve. -/
theorem exists_natEquiv_ofNerve_comp :
    ∃ r : SimplicialNerve C ⟶ V, NatEquiv (ofNerve C ≫ r) g := by
  obtain ⟨r, hr⟩ := exists_extension
    (FramedSimplex.isLocalizationAt_toSimplicialSet (A := SimplicialNerve C)) ‹Quasicategory V›
    (P.family g).desc ((P.family g).invertsEdges_desc (P.invertsEdges_family g hP))
  have h₀ : NatEquiv (nerveMap P.replacement ≫ g) g := by
    have h := natEquiv_nerveMap_comp_of_app (loc := g)
      (T := fun X Y f => V.IsInvertibleEdge (g.app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
      (fun e he => by
        obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
        exact he) P.replacementProj fun Y => hP Y ⦋0⦌ 0
    exact h
  refine ⟨r, natEquiv_trans (natEquiv_of_comp
    (FramedSimplex.isLocalizationAt_toSimplicialSet (A := nerve C)) ‹Quasicategory V› ?_) h₀⟩
  have h₁ := natEquiv_comp_left (nerveMap (FrameFamily.functorAlong (ofNerve C))) hr
  rw [FrameFamily.nerveMap_functorAlong_desc, ← Category.assoc,
    FrameFamily.nerveMap_functorAlong_toSimplicialSet, Category.assoc] at h₁
  have h₂ := FrameFamily.natEquiv_desc (P.constFamilyHomotopy g hP)
  rw [FrameFamily.desc_ofMap] at h₂
  exact natEquiv_trans h₁ (natEquiv_symm h₂)

variable (r : SimplicialNerve C ⟶ V)
  (hS : ∀ (Y : C) (m : SimplexCategory) (t : Fin (m.len + 1)), (SimplicialNerve C).IsInvertibleEdge
    ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (P.proj Y m t))))

/-- The mixed simplices give a homotopy of families on the coherent nerve. -/
def mixFamilyHomotopy :
    FrameFamily.Homotopy (P.family (ofNerve C ≫ r)) (FrameFamily.ofMap r) where
  map _ σ := P.mix σ ≫ r
  naturality θ σ := by
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ r) (P.nerveMap_whiskerRight_mix σ θ.toOrderHom))
  ι₀_map m σ := by
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (P.ι₀_mix σ))).trans
      (Category.assoc _ _ _)
  ι₁_map m σ := by
    refine (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (P.ι₁_mix σ))).trans
      (Category.assoc _ _ _)).trans ?_
    refine congrArg (Frame.toSimplex m.len ≫ ·) ?_
    exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm))
  invertible m σ a := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp, P.component_mix σ a]
    exact isInvertibleEdge_app r (hS _ _ _)

include P hS in
/-- Maps out of the coherent nerve are naturally equivalent when their restrictions to the nerve
are. -/
theorem natEquiv_of_ofNerve_comp {r' : SimplicialNerve C ⟶ V}
    (h : NatEquiv (ofNerve C ≫ r) (ofNerve C ≫ r')) : NatEquiv r r' := by
  obtain ⟨K, K₀, K₁, hK⟩ := areNaturallyEquivalent_of_natEquiv h
  let H : FrameFamily.Homotopy (P.family (ofNerve C ≫ r)) (P.family (ofNerve C ≫ r')) :=
    { map := fun _ σ => frameNerveMap (P.frameFunctor σ) ▷ Δ[1] ≫ K
      naturality := fun θ σ => by
        rw [← comp_whiskerRight_assoc]
        refine congrArg (fun f => f ▷ Δ[1] ≫ K)
          (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_)
        exact congrArg (fun F => (c : ComposableArrows _ l.unop.len) ⋙ F)
          (P.frameFunctor_comp σ θ.toOrderHom).symm
      ι₀_map := fun m σ => by
        rw [ι₀_comp_assoc, K₀]
        rfl
      ι₁_map := fun m σ => by
        rw [ι₁_comp_assoc, K₁]
        rfl
      invertible := fun m σ x => (invertsEdge_iff (𝟙 V) _).1
        (hK ((frameNerveMap (P.frameFunctor σ)).app _ (nerveEquiv.symm x))) }
  have h₁ := FrameFamily.natEquiv_desc (P.mixFamilyHomotopy r hS)
  have h₂ := FrameFamily.natEquiv_desc (P.mixFamilyHomotopy r' hS)
  rw [FrameFamily.desc_ofMap] at h₁ h₂
  exact natEquiv_of_comp (FramedSimplex.isLocalizationAt_toSimplicialSet (A := SimplicialNerve C))
    ‹Quasicategory V› (natEquiv_trans (natEquiv_symm h₁)
      (natEquiv_trans (FrameFamily.natEquiv_desc H) h₂))

omit P g hP r hS in
/-- **Simplicial categories with functorial path objects as localisations.** The map from the nerve
of the underlying category to the coherent nerve is the localisation at a class of maps that
contains the projections of the path objects and becomes invertible in the coherent nerve. -/
theorem isLocalizationAt_ofNerve (P : PathObjects C) (W : MorphismProperty C)
    (hW : ∀ (Y : C) (m : SimplexCategory) (t : Fin (m.len + 1)), W (P.proj Y m t))
    (hinv : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      (SimplicialNerve C).IsInvertibleEdge
        ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    IsLocalizationAt (nerveEdges W) (ofNerve C) := by
  refine isLocalizationAt_of_extension ?_ ?_ ?_
  · intro e he
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact hinv f he
  · intro E _ g hg
    exact P.exists_natEquiv_ofNerve_comp g fun Y m t => hg _ (hW Y m t)
  · intro E _ r r' h
    exact P.natEquiv_of_ofNerve_comp r (fun Y m t => hinv _ (hW Y m t)) h

end CoherentNerve.PathObjects
