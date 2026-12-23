import Canon.Lemmas.HigherCat.UnderlyingSegalComponents
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Nerve
import Canon.Lemmas.HigherFusion.Ribbon.Strata.RigidSquare
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Parts

/-!
# Full parts of the simplicial spaces of constructible bundles

The families of constructible bundles with a property that restrictions keep, and all isomorphisms
between them, form a part of the simplicial groupoids of constructible bundles.  This part is full
if the property is one of the fibres over the vertices and isomorphisms keep it.

## Main definitions

* `HigherFusion.ConstructibleBundle.StableProperty`: the properties that restrictions keep.
* `HigherFusion.fullBundles p`: the part of the bundles with the property `p`.

## Main results

* `HigherFusion.isFullyFaithfulAt_fullBundlesMap`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram.Bisimplicial
open CobordismSingularities.Pullback (isHomotopyPullback_flip_iff)
open FurtherProofs.FiniteSets (fibration_of_isComponentwiseMono isHomotopyPullback_of_fibration)

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex)
open Region (simplexMap isSmooth_simplexMap toVertexHom)

namespace ConstructibleBundle

/-- A property of families over simplices of constructible bundles that restrictions keep. -/
structure StableProperty where
  /-- The families with the property. -/
  holds : ∀ {l n : ℕ}, ConstructibleBundle (simplex l) n → Prop
  pull : ∀ {l l' n : ℕ} (α : Fin (l' + 1) →o Fin (l + 1)) {X : ConstructibleBundle (simplex l) n},
    holds X → holds (X.pull (simplexMap α) (isSmooth_simplexMap α))
  reindex : ∀ {l m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) {X : ConstructibleBundle (simplex l) n},
    holds X → holds (X.reindex θ)

/-- The chains of `a` isomorphisms of families over simplices of constructible bundles over the
`n`-simplex with the property `p`. -/
def fullChains (p : StableProperty) (a n : ℕ) : (chains a n).Subcomplex where
  obj _ := {c | ∀ d, p.holds (Chain.bundle c d)}
  map α _ hc d := p.pull α.unop.toOrderHom (hc d)

end ConstructibleBundle

open ConstructibleBundle

/-- The part of the nerves of the groupoids of constructible bundles over the simplices that
consists of the bundles with the property `p`. -/
def fullBundles (p : StableProperty) : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun A => fullChains p A.unop.len N.unop.len
      map := fun β =>
        { app := fun _ => TypeCat.ofHom fun c =>
            ⟨Chain.select β.unop.toOrderHom c.1, fun _ => c.2 _⟩
          naturality := fun _ _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun c =>
            ⟨Chain.reindex θ.unop.toOrderHom c.1, fun d => p.reindex _ (c.2 d)⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id N := by
    ext A L c : 5
    exact Subtype.ext (Chain.reindex_id c.1)
  map_comp θ φ := by
    ext A L c : 5
    exact Subtype.ext (Chain.reindex_comp θ.unop.toOrderHom c.1 φ.unop.toOrderHom)

variable {p q : StableProperty}

/-- A map to the nerves of the groupoids of constructible bundles whose values have the property
`p`, as a map to the part that they form. -/
def fullBundlesLift {X : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (f : X ⟶ constructibleBundles) (hf : ∀ N A L (x : ((X.obj N).obj A).obj L),
      ((f.app N).app A).app L x ∈ (fullChains p A.unop.len N.unop.len).obj L) :
    X ⟶ fullBundles p where
  app N :=
    { app := fun A => SSet.Subcomplex.lift ((f.app N).app A) fun L _ ⟨x, hx⟩ => hx ▸ hf N A L x
      naturality := fun A A' β => by
        ext L x : 4
        exact Subtype.ext (congrArg (fun t => t.app L x) ((f.app N).naturality β)) }
  naturality N N' θ := by
    ext A L x : 5
    exact Subtype.ext (congrArg (fun t => (t.app A).app L x) (f.naturality θ))

/-- The inclusion of the bundles with the property `p` into those with the property `q`. -/
def fullBundlesMap (h : ∀ {l n : ℕ} {X : ConstructibleBundle (simplex l) n},
    p.holds X → q.holds X) : fullBundles p ⟶ fullBundles q where
  app _ :=
    { app := fun _ => SSet.Subcomplex.homOfLE fun _ _ hc d => h (hc d)
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

section Full

variable (h : ∀ {l n : ℕ} {X : ConstructibleBundle (simplex l) n}, p.holds X → q.holds X)

/-- If the property `p` is one of the fibres over the vertices, the chains of bundles with this
property are all those whose restrictions to the vertices have it. -/
theorem isPullback_fullBundlesMap (hv : ∀ {l n : ℕ} {X : ConstructibleBundle (simplex l) n},
    q.holds X → (∀ v : Fin (n + 1), p.holds (X.reindex (toVertexHom v))) → p.holds X)
    (N : SimplexCategoryᵒᵖ) :
    IsPullback ((Functor.whiskerRight (fullBundlesMap h) diag).app N)
      ((toVertexObjects (fullBundles p ⋙ diag)).app N)
      ((toVertexObjects (fullBundles q ⋙ diag)).app N)
      ((vertexPower.obj N).map ((Functor.whiskerRight (fullBundlesMap h) diag).app (op ⦋0⦌))) := by
  refine .of_forall_isPullback_app fun L => (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact NatTrans.congr_app (toVertexObjects_naturality _ N) L
  · exact fun x y h => Subtype.ext (Subtype.mk.inj h.1)
  · intro c r hr
    have hv' : ∀ v, Chain.reindex (toVertexHom v) c.1 = (r v).1 := fun v =>
      congrArg Subtype.val (congrFun hr v)
    exact ⟨⟨c.1, fun d => hv (c.2 d) fun v => (congrArg (fun c => p.holds (Chain.bundle c d))
      (hv' v)).mpr ((r v).2 d)⟩, rfl, funext fun v => Subtype.ext (hv' v)⟩

/-- **Full faithfulness.**  If the property `p` is one of the fibres over the vertices, and one that
isomorphisms and the fibres over a simplex share, the bundles with this property are full. -/
theorem isFullyFaithfulAt_fullBundlesMap (hv : ∀ {l n : ℕ} {X : ConstructibleBundle (simplex l) n},
    q.holds X → (∀ v : Fin (n + 1), p.holds (X.reindex (toVertexHom v))) → p.holds X)
    (hc : ∀ {l a : ℕ} (c : Chain (simplex l) a 0), (∀ d, q.holds (c.bundle d)) →
      ∀ (i : Fin (l + 1)) (d : Fin (a + 1)), p.holds ((c.bundle d).pull (simplexMap (toVertexHom i))
        (isSmooth_simplexMap _)) → ∀ e, p.holds (c.bundle e)) (N : SimplexCategoryᵒᵖ) :
    IsFullyFaithfulAt (Functor.whiskerRight (fullBundlesMap h) diag) N := by
  have hm : IsComponentwiseMono ((Functor.whiskerRight (fullBundlesMap h) diag).app (op ⦋0⦌)) := by
    refine ⟨fun L x y h => Subtype.ext (Subtype.mk.inj h), fun L c v ⟨r, hr⟩ => ?_⟩
    rw [SimplexCategory.eq_const_of_zero v] at hr
    refine ⟨⟨c.1, hc c.1 c.2 (v.toOrderHom 0) (v.toOrderHom 0) ?_⟩, rfl⟩
    exact (congrArg (fun c => p.holds (Chain.bundle c 0)) (Subtype.ext_iff.1 hr)).mp (r.2 0)
  have := fibration_of_isComponentwiseMono (hm.vertexPower N)
  exact (isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_of_fibration (isPullback_fullBundlesMap h hv N).flip)

end Full

end HigherFusion

end
