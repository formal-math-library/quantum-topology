import Canon.Lemmas.HigherFusion.Ribbon.Bun.Nerve
import Canon.Lemmas.HigherFusion.Ribbon.Bun.TotalMaps

/-!
# The total spaces of resolved bundles, with their isomorphisms

The isomorphisms of resolved bundles are smooth maps of their total spaces.  So the total spaces
give a map from the simplicial space of the resolved bundles to that of the constructible bundles.

## Main definitions

* `HigherFusion.WalledBundle.Chain.total`: the total spaces of a chain of resolved bundles.
* `HigherFusion.toBun`: the map of simplicial spaces.
-/

open CategoryTheory

noncomputable section

namespace HigherFusion

open ParameterSpace (IsSmooth)

variable {P Q : ParameterSpace} {m n q : ℕ}

namespace WalledBundle.Chain

/-- The total spaces of the bundles of a chain, with their isomorphisms. -/
def total (c : Chain P q n) (h : ∀ a, (c.bundle a).HasConstructibleLinks) :
    SmoothSpace.Chain P q n where
  bundle a := (c.bundle a).smoothSpace
  iso := c.placeMap
  isConstructibleBundle a := (h a).isConstructibleBundle
  isSmoothMap := c.isSmoothMap_placeMap
  refl a _ := c.placeMap_refl a
  trans a b d _ := c.placeMap_trans a b d

/-- The maps of the total spaces for a restriction of a chain. -/
theorem placeMap_pull_reindex (c : Chain Q q n) {g : P.Point → Q.Point} (hg : IsSmooth g)
    (θ : Fin (m + 1) →o Fin (n + 1)) (a b : Fin (q + 1)) (x : P.Places m) :
    ((c.pull g hg).reindex θ).placeMap a b x =
      c.placeMap a b (Prod.map g (stdSimplex.map θ) x.1, x.2) := by
  have hc := ((c.pull g hg).reindex θ).isSmoothMap_placeMap a b
  by_cases hx : x ∈ (((c.pull g hg).reindex θ).bundle a).smoothSpace.space
  · obtain ⟨z, rfl⟩ := hx
    have hb : toPlaces ((c.bundle a).totalBelow hg θ z) =
        (Prod.map g (stdSimplex.map θ) (base z), (toPlaces z).2) :=
      Prod.ext ((c.bundle a).base_totalBelow hg θ z) rfl
    have h₁ := congrArg Prod.snd (((c.pull g hg).reindex θ).placeMap_toPlaces a b z)
    have h₂ := congrArg Prod.snd (c.placeMap_toPlaces a b ((c.bundle a).totalBelow hg θ z))
    refine h₁.trans (.trans ?_ (h₂.symm.trans (congrArg (c.placeMap a b) hb)))
    exact congrArg (Sigma.mk _) ((c.pull g hg).reindexIso_of_mem θ a b z.2.2.1)
  · refine (hc.eq_default x hx).trans
      ((c.isSmoothMap_placeMap a b).eq_default _ fun ⟨z, hz⟩ => hx ?_).symm
    obtain ⟨z', -, h'⟩ := (c.bundle a).exists_totalBelow_eq hg θ hz
    exact ⟨z', h'⟩

/-- The total spaces of the restrictions of the bundles to other parameters. -/
theorem total_pull (c : Chain Q q n) (h : ∀ a, (c.bundle a).HasConstructibleLinks)
    {g : P.Point → Q.Point} (hg : IsSmooth g) :
    (c.pull g hg).total (fun a => (h a).pull hg) = (c.total h).pull g hg := by
  refine SmoothSpace.Chain.ext (funext fun a => (c.bundle a).smoothSpace_pull hg)
    (funext fun a => funext fun b => funext fun x => ?_)
  have := c.placeMap_pull_reindex hg OrderHom.id a b x
  rw [reindex_id] at this
  exact this.trans (congrArg (fun s => c.placeMap a b ((g x.1.1, s), x.2))
    (stdSimplex.map_id_apply x.1.2))

/-- The total spaces of the restrictions of the bundles to another simplex. -/
theorem total_reindex (θ : Fin (m + 1) →o Fin (n + 1)) (c : Chain P q n)
    (h : ∀ a, (c.bundle a).HasConstructibleLinks) :
    (c.reindex θ).total (fun a => (h a).reindex θ) = (c.total h).reindex θ :=
  SmoothSpace.Chain.ext (funext fun a => (c.bundle a).smoothSpace_reindex θ)
    (funext fun a => funext fun b => funext fun x =>
      c.placeMap_pull_reindex (g := id) P.contDiff_vec_retract θ a b x)

end WalledBundle.Chain

/-- The total spaces of the resolved bundles. -/
def toBun : walledBundles ⟶ bun where
  app N :=
    { app := fun A =>
        { app := fun L => TypeCat.ofHom fun c => WalledBundle.Chain.total c.1 c.2
          naturality := fun L L' α => by
            ext c : 3
            exact WalledBundle.Chain.total_pull c.1 c.2 _ }
      naturality := fun _ _ _ => rfl }
  naturality N N' θ := by
    ext A L c : 5
    exact WalledBundle.Chain.total_reindex _ c.1 c.2

end HigherFusion

end
