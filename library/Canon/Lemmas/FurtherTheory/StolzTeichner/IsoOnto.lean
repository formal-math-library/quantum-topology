import Canon.Lemmas.FurtherTheory.StolzTeichner.GlobalFunctions
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalCoords

/-!
# Morphisms that are locally isomorphisms onto open subsets

## Main results

* `FurtherTheory.CSManifold.Hom.isIsoOnto_of_injective`: if such a morphism is injective, then it is
  an isomorphism onto an open subset.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {M N : CSManifold.{u}} {g : Hom N M}

theorem Hom.onOpen_restrict {U : Opens M.space} (hg : ∀ x, g x ∈ U) (a : M.functions ⊤) :
    g.onOpen U hg (M.restrict le_top a) = g.onGlobal a :=
  g.restrict_pullback _ _ a

/-- An isomorphism onto an open subset identifies the functions on it with all functions. -/
theorem Hom.IsIsoOnto.bijective_onOpen {U : Opens M.space} (h : g.IsIsoOnto U) :
    Function.Bijective (g.onOpen U h.1) :=
  (N.restrictEquiv (top_le_iff.1 (top_le_comap h.1)).symm).bijective.comp
    (h.bijective_pullback le_rfl)

/-- An injective morphism that is near each point an isomorphism onto an open subset is one. -/
theorem Hom.isIsoOnto_of_injective (hg : Function.Injective g)
    (h : ∀ x, ∃ W : Opens N.space, x ∈ W ∧ ∃ U, (g.comp (N.incl W)).IsIsoOnto U) :
    ∃ U : Opens M.space, g.IsIsoOnto U := by
  choose W hxW U hU using h
  have he : IsOpenEmbedding g := by
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective
      (isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ?_) hg
    exact ⟨W x, (W x).2.mem_nhds (hxW x), (hU x).isOpenEmbedding.1⟩
  have hinj : ∀ V : Opens M.space, (V : Set M.space) ⊆ range g →
      Function.Injective (g.pullback V) := fun V hV a b hab => eq_of_locally_eq fun m hm => by
    obtain ⟨x, rfl⟩ := hV hm
    refine ⟨V ⊓ U x, inf_le_left, ⟨hm, (hU x).1 ⟨x, hxW x⟩⟩,
      ((hU x).bijective_pullback inf_le_right).1 (congrArg ((N.incl (W x)).pullback _) ?_)⟩
    exact (g.pullback_restrict _ _).trans
      ((congrArg (N.restrict _) hab).trans (g.pullback_restrict _ _).symm)
  refine ⟨_, g.isIsoOnto_of_bijective he fun V hV => ⟨hinj V hV, fun b => ?_⟩⟩
  have hW : ∀ x, Opens.comap g.toContinuousMap (V ⊓ U x) ≤ W x := fun x y hy => by
    obtain ⟨z, hz⟩ := (hU x).isOpenEmbedding.2.symm.subset hy.2
    exact hg (hz : g z.1 = g y) ▸ z.2
  have hs : ∀ x, ∃ a : M.functions (V ⊓ U x), g.pullback _ a =
      N.restrict (OrderHomClass.mono (Opens.comap g.toContinuousMap) inf_le_left) b := fun x => by
    obtain ⟨a, ha⟩ := ((hU x).bijective_pullback inf_le_right).2 ((N.incl (W x)).pullback _
      (N.restrict (OrderHomClass.mono (Opens.comap g.toContinuousMap) inf_le_left) b))
    exact ⟨a, ((isIsoOnto_incl N (W x)).bijective_pullback (hW x)).1 ha⟩
  choose s hs using hs
  obtain ⟨a, ha, -⟩ := existsUnique_glue (U := V) (W := fun x : Opens.comap g.toContinuousMap V =>
    V ⊓ U x) (fun x => inf_le_left) (fun m hm => by
      obtain ⟨x, rfl⟩ := hV hm
      exact ⟨⟨x, hm⟩, hm, (hU x).1 ⟨x, hxW x⟩⟩) (fun x => s x) fun x y =>
        hinj ((V ⊓ U x) ⊓ (V ⊓ U y)) (fun m hm => hV hm.1.1) (by
          rw [g.pullback_restrict, g.pullback_restrict, hs, hs, N.restrict_restrict,
            N.restrict_restrict])
  refine ⟨a, eq_of_locally_eq fun x hx => ⟨Opens.comap g.toContinuousMap (V ⊓ U x),
    OrderHomClass.mono (Opens.comap g.toContinuousMap) inf_le_left,
    ⟨hx, (hU x).1 ⟨x, hxW x⟩⟩, ?_⟩⟩
  exact (g.pullback_restrict inf_le_left a).symm.trans
    ((congrArg (g.pullback _) (ha ⟨x, hx⟩)).trans (hs x))

end FurtherTheory.CSManifold

end
