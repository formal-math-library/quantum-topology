import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.OperadicNerveFactor
import Canon.Lemmas.FurtherNotions.YonedaRigid.CoCartesianNerve
import Canon.Lemmas.FurtherNotions.YonedaRigid.Orbits

/-!
# Homotopies of simplicial functors on a free simplicial category

Let `u : K ⟶ N C` be a map to the coherent nerve of a simplicial category `C` that is free on `K`,
as the simplicial category `ℭ[K]` is.  A homotopy on `K` between two simplicial functors `H` and `T`
from `C` to Kan complexes need not be natural for the maps `x ⟶ y` of `C`.  But the action of these
maps on the image in `T x` of a point of `H x` still comes, up to homotopy, from a map to `H y`.
For the proof the homotopy is lifted to the simplicial category of Kan fibrations, which replaces
`H` by a functor with a natural map to `T`.

## Main definitions and results

* `FurtherNotions.YonedaRigid.IsFree`: free simplicial categories.
* `FurtherNotions.YonedaRigid.exists_comp_eq_orbit`: homotopies and the action on points.
-/

universe w

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.SpacesProduct (Kan)

noncomputable section

namespace FurtherNotions.YonedaRigid

variable {C : Type (w + 1)} [Category.{w} C] [SimplicialCategory C]

/-- For a simplicial functor to fibrations, the action on a point of the source lies over the action
on its image. -/
theorem orbit_comp_mapOf (Q : EnrichedFunctor SSet.{w} C SpaceFibration.{w}) {x : C}
    (e : (source (Q.obj x).obj) _⦋0⦌) (y : C) :
    orbit (Q.comp SSet.{w} totalFunctor) e y ≫ mapOf (Q.obj y).obj =
      orbit (Q.comp SSet.{w} baseFunctor) ((mapOf (Q.obj x).obj).app _ e) y := by
  have h := (isPullback_whiskerMap (Q.obj x).obj (Q.obj y).obj).w
  have h₁ := congrArg (fun k => Q.map x y ≫ k ≫ evalVertex e _) h
  simp only [Category.assoc, postMap_evalVertex, sPrecomp_evalVertex] at h₁
  exact h₁

/-- The functor that sends a set to its identity map. -/
def idArrow : Type w ⥤ Arrow (Type w) where
  obj X := Arrow.mk (𝟙 X)
  map f := Arrow.homMk f f

/-- The simplicial functor that sends a Kan complex to its identity map. -/
abbrev idFibration : EnrichedFunctor SSet.{w} Kan.{w} SpaceFibration.{w} :=
  whiskerFunctor idArrow fun A h => ⟨h, by
    have : IsIso (mapOf (A ⋙ idArrow)) := inferInstanceAs (IsIso (𝟙 A))
    infer_instance⟩

/-- The base of the identity map. -/
theorem idFibration_comp_baseFunctor :
    idFibration.{w}.comp SSet.{w} baseFunctor = EnrichedFunctor.id SSet.{w} _ := by
  rfl

/-- The map of bases of a map of fibrations. -/
theorem underlying_baseFunctor_map {A B : SpaceFibration.{w}} (e : A ⟶ B) :
    ((underlying baseFunctor).map e).hom = Functor.whiskerRight e.hom Arrow.rightFunc := by
  rw [underlying_map]
  refine congrArg (fun f : baseFunctor.obj A ⟶ baseFunctor.obj B => f.hom) (?_ : _ =
    (ObjectProperty.homMk (Functor.whiskerRight e.hom Arrow.rightFunc) :
      baseFunctor.obj A ⟶ baseFunctor.obj B))
  refine (homEquiv' _ _).symm_apply_eq.2 (Functor.functorHom_ext fun c θ => ?_)
  rfl

/-- A map to the coherent nerve of a simplicial category is free if every map to a coherent nerve
is its composite with that of exactly one simplicial functor. -/
def IsFree {K : SSet.{w + 1}} (u : K ⟶ SimplicialNerve C) : Prop :=
  ∀ (E : Type (w + 1)) [Category.{w} E] [SimplicialCategory E] (f : K ⟶ SimplicialNerve E),
    ∃! F : EnrichedFunctor SSet.{w} C E, u ≫ mapOfEnriched F = f

/-- The base functor gives a coCartesian fibration of coherent nerves. -/
theorem isCoCartesianFibration_baseFunctor :
    InfinityCat.IsCoCartesianFibration (mapOfEnriched baseFunctor.{w}) :=
  isCoCartesianFibration_of_lifting baseFunctor fibration_baseFunctor_map
    exists_lifting_baseFunctor

open HigherCat in
/-- A coCartesian map out of the identity of a Kan complex `A` to a fibration `E ⟶ X`: every map
to `E` is homotopic, over `X`, to one from `A`. -/
theorem exists_comp_of_isCoCartesianEdge {A : Kan.{w}} {B : SpaceFibration.{w}}
    (g : idFibration.obj A ⟶ B)
    (hg : InfinityCat.IsCoCartesianEdge (mapOfEnriched baseFunctor.{w}) (nerveEdge g).edge)
    {S : SSet.{w}} (s : S ⟶ source B.obj) : ∃ v : S ⟶ A.obj,
      HomotopyClass.mk (v ≫ ((underlying baseFunctor).map g).hom) =
        HomotopyClass.mk (s ≫ mapOf B.obj) := by
  let X : Kan.{w} := baseFunctor.obj B
  let a : A ⟶ X := (underlying baseFunctor).map g
  obtain ⟨E, i, p, hip, hi, hp⟩ := CobordismProgram.exists_anodyne_fibration a.hom
  let B' : SpaceFibration.{w} := ⟨ofMap p, X.property, hp⟩
  let e : idFibration.obj A ⟶ B' := ObjectProperty.homMk
    { app := fun d => Arrow.homMk (i.app d) (a.hom.app d) (NatTrans.congr_app hip d)
      naturality := fun d d' θ => CommaMorphism.ext (i.naturality θ) (a.hom.naturality θ) }
  have he : (underlying baseFunctor).map e = a :=
    ObjectProperty.hom_ext _ (underlying_baseFunctor_map e)
  let τ := SSet.Edge.CompStruct.compId (nerveEdge a)
  obtain ⟨m, hm₁, hm₀, hm⟩ := hg.exists_edge (nerveEdge e).edge
    ((nerveEdge e).src_eq.trans (nerveEdge g).src_eq.symm) τ.simplex
    (τ.d₂.trans (nerveEdge_map _ g).symm)
    (τ.d₁.trans ((congrArg (fun f : A ⟶ X => (nerveEdge f).edge) he).symm.trans
      (nerveEdge_map _ e).symm))
  obtain ⟨f, hf⟩ := exists_nerveEdge_eq (SSet.Edge.mk m (hm₁.trans (nerveEdge g).tgt_eq)
    (hm₀.trans (nerveEdge e).tgt_eq))
  have hf' : (underlying baseFunctor).map f = 𝟙 X := nerveEdge_injective
    (((nerveEdge_map _ f).symm.trans (congrArg _ hf)).trans (hm.trans
      (τ.d₀.trans (nerveEdge_id X).symm)))
  have hfr : Functor.whiskerRight f.hom Arrow.rightFunc = 𝟙 (target B.obj) :=
    (underlying_baseFunctor_map f).symm.trans (congrArg (fun f : X ⟶ X => f.hom) hf')
  have := X.property
  have := A.property
  have : KanComplex E := CobordismProgram.kanComplex_of_fibration p
  obtain ⟨r, -, hr⟩ := (IsWeakEquivalence.of_anodyneExtensions hi).exists_homotopyInverse
  let l : source B.obj ⟶ E := Functor.whiskerRight f.hom Arrow.leftFunc
  have hl : l ≫ p = mapOf B.obj := (mapOf_naturality f.hom).trans
    ((congrArg (mapOf B.obj ≫ ·) hfr).trans (Category.comp_id _))
  refine ⟨s ≫ l ≫ r, ?_⟩
  have h := HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_comp_congr_right (s ≫ l) hr) p
  rw [Category.comp_id, Category.assoc s l p, hl] at h
  exact (congrArg (fun k => HomotopyClass.mk ((s ≫ l ≫ r) ≫ k)) hip.symm).trans h

/-- The edge of a homotopy at a vertex is that of a morphism. -/
theorem exists_nerveEdge_eq_component {K : SSet.{w + 1}} {u : K ⟶ SimplicialNerve C}
    {D : Type (w + 1)} [Category.{w} D] [SimplicialCategory D]
    {F₀ F₁ : EnrichedFunctor SSet.{w} C D} (G : K ⊗ Δ[1] ⟶ SimplicialNerve D)
    (h₀ : ι₀ ≫ G = u ≫ mapOfEnriched F₀) (h₁ : ι₁ ≫ G = u ≫ mapOfEnriched F₁) {k : K _⦋0⦌}
    {x : C} (hk : u.app _ k = objVertex x) : ∃ g : F₀.obj x ⟶ F₁.obj x,
      (nerveEdge g).edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ G) := by
  have hx : ∀ F : EnrichedFunctor SSet.{w} C D,
      (u ≫ mapOfEnriched F).app _ k = objVertex (F.obj x) := fun F =>
    (congrArg ((mapOfEnriched F).app _) hk).trans (map_app_objVertex F x)
  exact exists_nerveEdge_eq (SSet.Edge.mk (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ G))
    ((InfinityCat.δ_one_component G k).trans (h₀ ▸ hx F₀))
    ((InfinityCat.δ_zero_component G k).trans (h₁ ▸ hx F₁)))

open HigherCat in
/-- A homotopy `h` between simplicial functors `H` and `T` on a free simplicial category commutes,
up to homotopy, with the action of the maps `x ⟶ y` on a point of `H x`: the maps of `T` on the
image of the point come from a map to `H y`. -/
theorem exists_comp_eq_orbit {K : SSet.{w + 1}} {u : K ⟶ SimplicialNerve C} (hu : IsFree u)
    {H T : EnrichedFunctor SSet.{w} C Kan.{w}} (h : K ⊗ Δ[1] ⟶ SimplicialNerve Kan.{w})
    (h₀ : ι₀ ≫ h = u ≫ mapOfEnriched H) (h₁ : ι₁ ≫ h = u ≫ mapOfEnriched T) {k k' : K _⦋0⦌}
    {x y : C} (hk : u.app _ k = objVertex x) (hk' : u.app _ k' = objVertex y)
    {a : H.obj x ⟶ T.obj x} {b : H.obj y ⟶ T.obj y}
    (ha : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ h) = (nerveEdge a).edge)
    (hb : SSet.yonedaEquiv (lift (SSet.const k') (𝟙 _) ≫ h) = (nerveEdge b).edge)
    (η : (H.obj x).obj _⦋0⦌) :
    ∃ v : sHom x y ⟶ (H.obj y).obj,
      HomotopyClass.mk (v ≫ b.hom) = HomotopyClass.mk (orbit T (a.hom.app _ η) y) := by
  have hp := isCoCartesianFibration_baseFunctor.{w}
  obtain ⟨G, hG, hG₀, hGe⟩ := hp.exists_coCartesian_homotopy
    (u ≫ mapOfEnriched (H.comp SSet.{w} idFibration)) h (by
      rw [Category.assoc, ← mapOfEnriched_comp]
      exact h₀)
  obtain ⟨Q, hQ, -⟩ := hu _ (ι₁ ≫ G)
  obtain rfl : Q.comp SSet.{w} baseFunctor = T := by
    obtain ⟨_, -, h'⟩ := hu _ (u ≫ mapOfEnriched T)
    refine (h' _ ?_).trans (h' _ rfl).symm
    change u ≫ mapOfEnriched (Q.comp SSet.{w} baseFunctor) = _
    rw [mapOfEnriched_comp, reassoc_of% hQ, hG, h₁]
  have key : ∀ {z : K _⦋0⦌} {c : C} (_ : u.app _ z = objVertex c)
      {f : H.obj c ⟶ baseFunctor.obj (Q.obj c)}
      (_ : SSet.yonedaEquiv (lift (SSet.const z) (𝟙 _) ≫ h) = (nerveEdge f).edge),
      ∃ g : idFibration.obj (H.obj c) ⟶ Q.obj c,
        InfinityCat.IsCoCartesianEdge (mapOfEnriched baseFunctor.{w}) (nerveEdge g).edge ∧
          f = (underlying baseFunctor).map g := by
    intro z c hz f hf
    obtain ⟨g, hg⟩ := exists_nerveEdge_eq_component G hG₀ hQ.symm hz
    refine ⟨g, hg ▸ hGe z, nerveEdge_injective (hf.symm.trans ?_)⟩
    refine Eq.trans ?_ (nerveEdge_map _ g)
    rw [hg, ← hG, ← SSet.yonedaEquiv_comp, Category.assoc]
  obtain ⟨g, -, rfl⟩ := key hk ha
  obtain ⟨g', hg', rfl⟩ := key hk' hb
  let e : (source (Q.obj x).obj) _⦋0⦌ := (Functor.whiskerRight g.hom Arrow.leftFunc).app _ η
  obtain ⟨v, hv⟩ := exists_comp_of_isCoCartesianEdge g' hg'
    (orbit (Q.comp SSet.{w} totalFunctor) e y)
  have he : (mapOf (Q.obj x).obj).app _ e = ((underlying baseFunctor).map g).hom.app _ η := by
    rw [underlying_baseFunctor_map]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (mapOf_naturality g.hom) _) η
  exact ⟨v, hv.trans (congrArg HomotopyClass.mk ((orbit_comp_mapOf Q e y).trans
    (congrArg (fun t => orbit (Q.comp SSet.{w} baseFunctor) t y) he)))⟩

end FurtherNotions.YonedaRigid
