import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.Bridge.Proofs.InfinityCat.Presheaves.StrictPointsTriangle
import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.FurtherTheory.Yoneda.Proofs.SmallReplacement
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesInvariance
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowEquivalence
import Canon.Lemmas.InfinityCat.RelativeLocalization.FunctorialAttach
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.Tower
import Canon.Lemmas.FurtherNotions.YonedaRigid.CofreeFunctor
import Canon.Lemmas.FurtherNotions.YonedaRigid.FreeHomotopies
import Canon.Lemmas.FurtherNotions.YonedaRigid.ValueUniversal

/-!
# Universal elements of simplicial functors on a free simplicial category

Let `C` be a simplicial category that is free on a simplicial set `S`, and `f : S ⟶ K` an inner
anodyne map into a quasicategory.  Let `T` be a simplicial functor from `C` to Kan complexes with a
point `t` of its value at `x`, and `G` a functor from `K` to spaces that restricts on `S` to the one
that `T` gives.  If the maps `x ⟶ y` act on `t` by weak equivalences to `T y`, then `t` is a
universal element of `G`.  In particular this holds on a quasicategory that itself generates `C`.

The proof compares `T` with the functor `H` corepresented by `x`.  The element `t` gives a homotopy
from `H` to `T`.  On homotopy classes each of its components has an inverse on the left, by the
universal property of `H` for maps to a cofree functor, and one on the right, since the action on
`t` comes from maps to the values of `H`.  Restriction along `f` is an equivalence of functor
categories, so all this can be done on `S`.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1.

## Main results

* `FurtherNotions.YonedaRigid.isInvertibleTransformation_of_orbit`
* `FurtherNotions.YonedaRigid.isUniversalArrow_of_isFree_of_innerAnodyne`
* `FurtherNotions.YonedaRigid.isUniversalArrow_of_isFree`
-/

universe w

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite CoherentNerve
open SSet hiding Kan
open InfinityCat hiding Kan
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.SpacesProduct (Kan edgeOfHom homotopyHom_edgeOfHom_comp
  homotopyHom_comp_of_edgeOfHom)
open HigherCat (HomotopyClass)
open InfinityCat.DiscretePoints (ptKan)

noncomputable section

namespace FurtherNotions.YonedaRigid

variable {C : Type (w + 1)} [Category.{w} C] [SimplicialCategory C] {K : SSet.{w + 1}}
  {u : K ⟶ SimplicialNerve C}

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- The component of the homotopy of a natural family of morphisms is their edge. -/
theorem component_transformation {D : Type (w + 1)} [Category.{w} D] [SimplicialCategory D]
    {F₀ F₁ : EnrichedFunctor SSet.{w} C D} {η : ∀ z : C, F₀.obj z ⟶ F₁.obj z} (hη : IsNatural η)
    {k : K _⦋0⦌} {x : C} (hk : u.app _ k = objVertex x) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ u ▷ Δ[1] ≫ transformation η hη) =
      (nerveEdge (η x)).edge := by
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, const_comp, hk]
  refine ((TwoCells.component_eq_app (transformation η hη) _).trans
    (congrArg ((transformation η hη).app (op ⦋1⦌))
      (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))).trans
        (transformation_app_edge η hη (objVertex x))
  exact congrArg (fun f => (SimplicialNerve C).map (Quiver.Hom.op f) _)
    (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- Edges of composable maps of Kan complexes compose to the edge of the composite. -/
theorem exists_comp_edge {X Y Z : Kan.{w}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {p q r : infinityCategoryOfSpaces.{w} _⦋0⦌} (a : SSet.Edge p q) (b : SSet.Edge q r)
    (ha : a.edge = (edgeOfHom f).edge) (hb : b.edge = (edgeOfHom g).edge) :
    ∃ c : SSet.Edge p r, c.edge = (edgeOfHom (f ≫ g)).edge ∧
      homotopyHom a ≫ homotopyHom b = homotopyHom c := by
  let c : SSet.Edge p r := SSet.Edge.mk (edgeOfHom (f ≫ g)).edge
    ((edgeOfHom (f ≫ g)).src_eq.trans ((edgeOfHom f).src_eq.symm.trans
      ((congrArg _ ha.symm).trans a.src_eq)))
    ((edgeOfHom (f ≫ g)).tgt_eq.trans ((edgeOfHom g).tgt_eq.symm.trans
      ((congrArg _ hb.symm).trans b.tgt_eq)))
  exact ⟨c, rfl, homotopyHom_comp_of_edgeOfHom rfl a b c ha hb rfl⟩

/-- The edges of two maps of Kan complexes have the same class exactly when the maps are
homotopic. -/
theorem homotopyHom_eq_iff {X Y : Kan.{w}} {f g : X ⟶ Y} {p q : infinityCategoryOfSpaces.{w} _⦋0⦌}
    (a b : SSet.Edge p q) (ha : a.edge = (edgeOfHom f).edge) (hb : b.edge = (edgeOfHom g).edge) :
    homotopyHom a = homotopyHom b ↔ Nonempty (SSet.Homotopy f.hom g.hom) := by
  obtain rfl : CoherentNerve.vertexOf X = p :=
    (edgeOfHom f).src_eq.symm.trans ((congrArg _ ha.symm).trans a.src_eq)
  obtain rfl : CoherentNerve.vertexOf Y = q :=
    (edgeOfHom f).tgt_eq.symm.trans ((congrArg _ ha.symm).trans a.tgt_eq)
  obtain rfl : a = edgeOfHom f := SSet.Edge.ext ha
  obtain rfl : b = edgeOfHom g := SSet.Edge.ext hb
  exact DerivedGeometry.homotopyHom_edgeOfHom_eq_iff f g

/-- A homotopy `h` from `H` to `T` that takes a universal element `η` of `H` to an element on which
`C` acts by weak equivalences is invertible. -/
theorem isInvertibleTransformation_of_orbit (hu : IsFree u)
    {H T : EnrichedFunctor SSet.{w} C Kan.{w}} {h : K ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w}}
    (h₀ : ι₀ ≫ h = u ≫ mapOfEnriched H) (h₁ : ι₁ ≫ h = u ≫ mapOfEnriched T) {k : K _⦋0⦌} {x : C}
    (hk : u.app _ k = objVertex x) {η : ptKan ⟶ H.obj x} {a : H.obj x ⟶ T.obj x}
    (ha : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ h) = (nerveEdge a).edge)
    {η' : SSet.Edge kanComplexNerve.point.{w} ((u ≫ mapOfEnriched H).app _ k)}
    (hη' : η'.edge = (edgeOfHom η).edge)
    {ψ : SSet.Edge kanComplexNerve.point.{w} ((evalAt infinityCategoryOfSpaces.{w} k).app _
      (diagramVertex (u ≫ mapOfEnriched H)))} (hψ : ψ.edge = η'.edge)
    (hψu : IsUniversalArrow (evalAt infinityCategoryOfSpaces.{w} k) ψ)
    (ht : ∀ y, HigherCat.IsWeakEquivalence (orbit T (SSet.yonedaEquiv (η ≫ a).hom) y)) :
    IsInvertibleTransformation h := by
  intro l
  obtain ⟨y, hl⟩ := CoherentNerve.exists_eq_vertexOf (u.app _ l)
  replace hl : u.app _ l = objVertex y := hl
  obtain ⟨b, hb⟩ := exists_nerveEdge_eq_component h h₀ h₁ hl
  refine isInvertibleEdge_of_edge_eq (f := edgeOfHom b) hb ?_
  have := (H.obj y).property
  have := (T.obj y).property
  let φ := orbit T (SSet.yonedaEquiv (η ≫ a).hom) y
  have hφ : HigherCat.IsWeakEquivalence φ := ht y
  -- a map to `H y`
  obtain ⟨v, hv⟩ := exists_comp_eq_orbit hu h h₀ h₁ hk hl ha hb.symm (SSet.yonedaEquiv η.hom)
  replace hv : HomotopyClass.mk (v ≫ b.hom) = HomotopyClass.mk φ :=
    hv.trans (congrArg (fun t => HomotopyClass.mk (orbit T t y)) (SSet.yonedaEquiv_comp _ _).symm)
  -- a homotopy inverse on the right
  obtain ⟨s, hs⟩ := (hφ (H.obj y).obj).2 (HomotopyClass.mk v)
  obtain ⟨s, rfl⟩ := HomotopyClass.mk_surjective s
  have hsb : HomotopyClass.mk (s ≫ b.hom) = HomotopyClass.mk (𝟙 _) := by
    refine (hφ (T.obj y).obj).1 ?_
    refine Eq.trans (?_ : _ = HomotopyClass.mk (φ ≫ s ≫ b.hom)) ?_
    · rfl
    have h := (HomotopyClass.mk_comp_congr_left hs b.hom).trans hv
    rw [Category.assoc] at h
    exact h.trans (congrArg HomotopyClass.mk (Category.comp_id φ).symm)
  -- a homotopy inverse on the left
  obtain ⟨z, hz⟩ := (hφ (H.obj y).obj).2 (HomotopyClass.mk (orbit H (SSet.yonedaEquiv η.hom) y))
  obtain ⟨z, rfl⟩ := HomotopyClass.mk_surjective z
  have hbz : HomotopyClass.mk (b.hom ≫ z) = HomotopyClass.mk (𝟙 _) := by
    let W : Kan.{w} := H.obj y
    let z' : T.obj y ⟶ W := ObjectProperty.homMk z
    let β := toCofree T z'
    let ι := toCofree H (𝟙 W)
    have hβ : IsNatural β := isNatural_toCofree T z'
    have hι : IsNatural ι := isNatural_toCofree H (𝟙 W)
    let B : K ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w} := u ▷ Δ[1] ≫ transformation β hβ
    let I : K ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w} := u ▷ Δ[1] ≫ transformation ι hι
    have B₀ : ι₀ ≫ B = u ≫ mapOfEnriched T := by
      simp only [B]
      rw [ι₀_comp_assoc, ι₀_comp_transformation]
    have B₁ : ι₁ ≫ B = u ≫ mapOfEnriched (cofree y W) := by
      simp only [B]
      rw [ι₁_comp_assoc, ι₁_comp_transformation]
    have I₀ : ι₀ ≫ I = u ≫ mapOfEnriched H := by
      simp only [I]
      rw [ι₀_comp_assoc, ι₀_comp_transformation]
    have I₁ : ι₁ ≫ I = u ≫ mapOfEnriched (cofree y W) := by
      simp only [I]
      rw [ι₁_comp_assoc, ι₁_comp_transformation]
    obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq
      (MapEdge.cls h h₀ h₁ ≫ MapEdge.cls B B₀ B₁)
    have hcomp := fun m => MapEdge.homotopyHom_component_of_cls_comp hc.symm m
    obtain ⟨p₁, hp₁, e₁⟩ := exists_comp_edge η' (MapEdge.component h h₀ h₁ k) hη' ha
    obtain ⟨p₂, hp₂, e₂⟩ := exists_comp_edge p₁ (MapEdge.component B B₀ B₁ k) hp₁
      (component_transformation hβ hk)
    obtain ⟨q, hq, e₃⟩ := exists_comp_edge η' (MapEdge.component I I₀ I₁ k) hη'
      (component_transformation hι hk)
    have hpq : homotopyHom p₂ = homotopyHom q := by
      refine (homotopyHom_eq_iff p₂ q hp₂ hq).2 ?_
      refine nonempty_homotopy_of_mk_eq (g := φ ≫ z)
        (g' := orbit H (SSet.yonedaEquiv η.hom) y ≫ 𝟙 _)
        (hz.trans (congrArg HomotopyClass.mk (Category.comp_id _).symm)) ?_ ?_
      · exact (SSet.yonedaEquiv_comp (η ≫ a).hom (β x).hom).trans (toCofree_app_vertex T z' x _)
      · exact (SSet.yonedaEquiv_comp η.hom (ι x).hom).trans (toCofree_app_vertex H (𝟙 W) x _)
    have hl' := component_eq_of_comp_eq hψ hψu (a := c) (b := I) (a₀ := c₀) (a₁ := c₁) (b₀ := I₀)
      (b₁ := I₁) (by
        refine (congrArg (homotopyHom η' ≫ ·) (hcomp k).symm).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        exact (congrArg (· ≫ _) e₁).trans (e₂.trans (hpq.trans e₃.symm))) l
    obtain ⟨r, hr, e₄⟩ := exists_comp_edge (MapEdge.component h h₀ h₁ l)
      (MapEdge.component B B₀ B₁ l) hb.symm (component_transformation hβ hl)
    have hr' : homotopyHom r = homotopyHom (MapEdge.component I I₀ I₁ l) :=
      e₄.symm.trans ((hcomp l).trans hl')
    obtain ⟨G⟩ := (homotopyHom_eq_iff r (MapEdge.component I I₀ I₁ l) hr
      (component_transformation hι hl)).1 hr'
    have hG := HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_eq_of_homotopy G)
      (evalVertex (sId y (op ⦋0⦌)) W.obj)
    exact (congrArg (fun t => HomotopyClass.mk (b.hom ≫ t)) (toCofree_eval T z').symm).trans
      (hG.trans (congrArg HomotopyClass.mk (toCofree_eval H (𝟙 W))))
  have hsz : HomotopyClass.mk s = HomotopyClass.mk z := by
    have h₁ := HomotopyClass.mk_comp_congr_right s hbz
    have h₂ := HomotopyClass.mk_comp_congr_left hsb z
    rw [Category.comp_id] at h₁
    rw [Category.id_comp, Category.assoc] at h₂
    exact h₁.symm.trans h₂
  refine (CoreKan.isInvertibleEdge_iff_isIso (edgeOfHom b)).2
    ((SSet.isInvertibleEdge_iff_isIso_homMk (edgeOfHom b)).1 (isInvertibleEdge_ofNerve b
      ⟨z, HigherCat.nonempty_homotopy_of_mk_eq hbz, HigherCat.nonempty_homotopy_of_mk_eq
        ((HomotopyClass.mk_comp_congr_left hsz.symm b.hom).trans hsb)⟩))

/-- If a functor corepresents evaluation at the image of `s` under an inner anodyne map, then its
restriction along the map corepresents evaluation at `s`. -/
theorem exists_isUniversalArrow_evalAt_of_innerAnodyne {S K E : SSet.{w}} [Quasicategory E]
    {f : S ⟶ K} (hf : innerAnodyneExtensions f) {s : S _⦋0⦌} {H : K ⟶ E} {F : S ⟶ E}
    (hF : f ≫ H = F) {e : E _⦋0⦌} {ψ : SSet.Edge e ((evalAt E (f.app _ s)).app _ (diagramVertex H))}
    (hψ : IsUniversalArrow (evalAt E (f.app _ s)) ψ) :
    ∃ ψ' : SSet.Edge e ((evalAt E s).app _ (diagramVertex F)),
      ψ'.edge = ψ.edge ∧ IsUniversalArrow (evalAt E s) ψ' := by
  suffices key : ∀ (Q : (ihom K).obj E ⟶ E) (_ : Q = (MonoidalClosed.pre f).app E ≫ evalAt E s)
      (d : ((ihom S).obj E) _⦋0⦌)
      (_ : ((MonoidalClosed.pre f).app E).app _ (diagramVertex H) = d)
      (ψ : SSet.Edge e (Q.app _ (diagramVertex H))), IsUniversalArrow Q ψ →
      ∃ ψ' : SSet.Edge e ((evalAt E s).app _ d), ψ'.edge = ψ.edge ∧
        IsUniversalArrow (evalAt E s) ψ' from
    key _ (InfinityFoundations.pre_comp_evalAt f s).symm _
      ((SSet.pre_app_diagramVertex f H).trans (congrArg diagramVertex hF)) ψ hψ
  rintro _ rfl _ rfl ψ hψ
  exact ⟨ψ, rfl, hψ.of_isEquivalence_comp (FurtherTheory.isEquivalence_pre_of_innerAnodyne hf E)⟩

/-- **Universal elements of simplicial functors on a free simplicial category.**  Let `T` be a
simplicial functor to Kan complexes on a simplicial category free on `S`.  An element `t` of the
value of `T` at `x` is universal, for a functor `G` that extends `T` along an inner anodyne map of
`S` into a small quasicategory, if the maps out of `x` act on `t` by weak equivalences. -/
theorem isUniversalArrow_of_isFree_of_innerAnodyne {S : SSet.{w + 1}} {f : S ⟶ K}
    (hf : innerAnodyneExtensions f) [Quasicategory K] (hK : HasSmallSimplices.{w} K)
    {u : S ⟶ SimplicialNerve C} (hu : IsFree u) (T : EnrichedFunctor SSet.{w} C Kan.{w})
    {G : K ⟶ infinityCategoryOfSpaces.{w}} (hG : f ≫ G = u ≫ mapOfEnriched T) {s : S _⦋0⦌} {x : C}
    (hs : u.app _ s = objVertex x) {t : ptKan ⟶ T.obj x}
    (ht : ∀ y, HigherCat.IsWeakEquivalence (orbit T (SSet.yonedaEquiv t.hom) y))
    (θ : SSet.Edge kanComplexNerve.point.{w} (G.app _ (f.app _ s)))
    (hθ : θ.edge = (edgeOfHom t).edge) : IsUniversalArrow G θ := by
  obtain ⟨H', η', hη'⟩ : ∃ (H' : K ⟶ infinityCategoryOfSpaces.{w})
      (η' : SSet.Edge kanComplexNerve.point.{w} (H'.app _ (f.app _ s))),
      IsUniversalArrow H' η' := by
    obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding_of_hasSmallSimplices hK
    obtain ⟨el, -, hel⟩ := hj.exists_elements
    obtain ⟨⟨η', -, hη'⟩, -⟩ := hel (opObjEquiv.symm (f.app _ s))
    exact ⟨_, η', hη'⟩
  obtain ⟨H, hH, -⟩ := hu Kan.{w} (f ≫ H')
  have hx := (congrArg ((mapOfEnriched H).app _) hs).trans (map_app_objVertex H x)
  have hH's : H'.app _ (f.app _ s) = CoherentNerve.vertexOf (H.obj x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hH (op ⦋0⦌)) s).symm.trans hx
  obtain ⟨η, hη⟩ := exists_nerveEdge_eq (X := ptKan) (Y := H.obj x) (SSet.Edge.mk η'.edge
    (η'.src_eq.trans (CoherentNerve.eq_vertexOf_obj _)) (η'.tgt_eq.trans hH's))
  obtain ⟨ψ, hψ, hψu⟩ := exists_universalArrow_evalAt_of_isUniversalArrow (f.app _ s) H' η' hη'
    (hK.hasColimitsAlong_point _) fun d χ hχ ↦ isColimitCylinder_of_isWeakEquivalence_points _ _
      χ rfl ((HigherCat.Bridge.isWeakEquivalence_iff χ).1 hχ)
  obtain ⟨h, h₀, h₁, hh⟩ := exists_component_eq hψ hψu θ
  -- the comparison on `S`
  have h₀' : ι₀ ≫ f ▷ Δ[1] ≫ h = u ≫ mapOfEnriched H := by rw [ι₀_comp_assoc, h₀, hH]
  have h₁' : ι₁ ≫ f ▷ Δ[1] ≫ h = u ≫ mapOfEnriched T := by rw [ι₁_comp_assoc, h₁, hG]
  have hf' (l : S _⦋0⦌) : lift (SSet.const l) (𝟙 Δ[1]) ≫ f ▷ Δ[1] ≫ h =
      lift (SSet.const (f.app _ l)) (𝟙 Δ[1]) ≫ h := by
    rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, const_comp]
  obtain ⟨a, ha⟩ := exists_nerveEdge_eq_component _ h₀' h₁' hs
  obtain ⟨p, hp, e⟩ := exists_comp_edge η' (MapEdge.component h h₀ h₁ (f.app _ s)) hη.symm
    ((congrArg SSet.yonedaEquiv (hf' s)).symm.trans ha.symm)
  obtain ⟨P⟩ := (homotopyHom_eq_iff p θ hp hθ).1 (e.symm.trans hh)
  obtain ⟨ψ', hψ', hψu'⟩ := exists_isUniversalArrow_evalAt_of_innerAnodyne hf hH.symm hψu
  have hinv := isInvertibleTransformation_of_orbit hu h₀' h₁' hs ha.symm
    (η' := SSet.Edge.mk η'.edge η'.src_eq (η'.tgt_eq.trans (hH's.trans hx.symm))) hη.symm
    (hψ'.trans hψ) hψu' fun y => (ht y).of_homotopyClass_eq (mk_orbit_eq T P y).symm
  refine IsUniversalArrow.of_isInvertibleTransformation h₀ h₁ (fun k => ?_) hη'
    (η := MapEdge.component h h₀ h₁ (f.app _ s)) rfl hh
  obtain ⟨l, rfl⟩ := RelativeLocalization.surjective_app_of_innerAnodyne hf k
  exact hf' l ▸ hinv l

/-- An element `t` of the value of a simplicial functor `T` to Kan complexes is universal, for `T`
on a quasicategory `K` that freely generates the simplicial category, if the maps out of its object
act on it by weak equivalences. -/
theorem isUniversalArrow_of_isFree [Quasicategory K] (hK : HasSmallSimplices.{w} K) (hu : IsFree u)
    (T : EnrichedFunctor SSet.{w} C Kan.{w}) {k : K _⦋0⦌} {x : C} (hk : u.app _ k = objVertex x)
    {t : ptKan ⟶ T.obj x}
    (ht : ∀ y, HigherCat.IsWeakEquivalence (orbit T (SSet.yonedaEquiv t.hom) y))
    (θ : SSet.Edge kanComplexNerve.point.{w} ((u ≫ mapOfEnriched T).app _ k))
    (hθ : θ.edge = (edgeOfHom t).edge) : IsUniversalArrow (u ≫ mapOfEnriched T) θ :=
  isUniversalArrow_of_isFree_of_innerAnodyne (MorphismProperty.id_mem _ K) hK hu T
    (Category.id_comp _) hk ht θ hθ

end FurtherNotions.YonedaRigid
