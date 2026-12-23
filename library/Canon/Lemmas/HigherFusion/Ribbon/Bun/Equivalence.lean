import Canon.Lemmas.HigherCat.VertexLifting
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Copies
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Full
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Resolution
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar

/-!
# The simplicial space of resolved bundles is that of constructible bundles

Over every simplex of parameters the total spaces of the resolved bundles give an equivalence of
groupoids: every constructible bundle is isomorphic to a total space, and the isomorphisms of total
spaces are those of the resolutions.  So the simplicial space of the resolved bundles is equivalent
to that of the constructible bundles.

## Main results

* `HigherFusion.isWeakEquivalence_toBun`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Filter Topology
open CobordismProgram.Bisimplicial HigherCat SatakeTheory.AnimatedEquivalence

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex)

variable {P : ParameterSpace} {l n q : ℕ}

/-- Every constructible bundle over a simplex of parameters has a copy that is the total space of a
resolved bundle. -/
theorem SmoothSpace.IsConstructibleBundle.exists_copy {X : SmoothSpace (simplex l) n}
    (h : X.IsConstructibleBundle) : ∃ (r : X.Copy) (B : WalledBundle (simplex l) n),
      B.HasConstructibleLinks ∧ r.bundle = B.smoothSpace := by
  obtain ⟨B, hB, f, g, hf, hg, hgf, hfg⟩ := h.exists_resolution
  exact ⟨⟨B.smoothSpace, f, g, hB.isConstructibleBundle, hf, hg, hgf, hfg⟩, B, hB, rfl⟩

open SmoothSpace

/-- The homotopy that takes the bundles of a chain to total spaces of resolved bundles. -/
def toTotalSpaces (N L : SimplexCategoryᵒᵖ) :
    (bun.obj N).flip.obj L ⊗ Δ[1] ⟶ (bun.obj N).flip.obj L where
  app _ := ↾fun z => Chain.copy z.1 fun a => if SSet.stdSimplex.asOrderHom z.2 a = 0 then
    Chain.selfCopy z.1 a else (Chain.isConstructibleBundle z.1 a).exists_copy.choose
  naturality _ _ _ := rfl

/-- Chains of the same resolved bundles with the same isomorphisms of total spaces are equal. -/
theorem WalledBundle.Chain.ext_total {c d : WalledBundle.Chain (simplex l) q n}
    {hc : ∀ a, (c.bundle a).HasConstructibleLinks} {hd : ∀ a, (d.bundle a).HasConstructibleLinks}
    (h : c.bundle = d.bundle) (h' : c.total hc = d.total hd) : c = d :=
  congrArg Subtype.val ((existsUnique_total_eq d.bundle hd (d.total hd) fun _ => rfl).unique
    (y₁ := ⟨c, h⟩) (y₂ := ⟨d, rfl⟩) h' rfl)

/-- **The simplicial space of the resolved bundles is equivalent to that of the constructible
bundles.** -/
theorem isWeakEquivalence_toBun (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((Functor.whiskerRight toBun diag).app N) := by
  refine isWeakEquivalence_diag_map_of_flip (toBun.app N) fun L => ?_
  refine isWeakEquivalence_of_vertices (fun K x y h => ?_) (toTotalSpaces N L) ?_ fun y => ?_
  · obtain ⟨⟨d, hd⟩, hdy, hu⟩ := WalledBundle.Chain.existsUnique_total_eq
      (fun i => WalledBundle.Chain.bundle (x i).1 0) (fun i => (x i).2 0) y
        fun i => (congrArg (fun c => Chain.bundle c 0) (h i)).symm
    have hL a : (d.bundle a).HasConstructibleLinks := (congrFun hd a).symm ▸ (x a).2 0
    refine ⟨⟨d, hL⟩, ⟨fun i => ?_, hdy⟩, fun z hz => ?_⟩
    · refine Subtype.ext (WalledBundle.Chain.ext_total (hc := fun _ => hL i) (hd := (x i).2)
        (funext fun a => ?_) ?_)
      · exact (congrFun hd i).trans (congrArg _ (Subsingleton.elim (α := Fin 1) 0 a))
      · exact (congrArg (Chain.select fun _ => i) hdy).trans (h i).symm
    · have hb : WalledBundle.Chain.bundle z.1 = fun i => WalledBundle.Chain.bundle (x i).1 0 :=
        funext fun i => congrArg (fun c => WalledBundle.Chain.bundle (Subtype.val c) 0) (hz.1 i)
      have hz' := congrArg Subtype.val (hu ⟨z.1, hb⟩ hz.2)
      exact Subtype.ext hz'
  · ext A c
    exact Chain.copy_selfCopy c
  · obtain ⟨B, hB, h⟩ := (Chain.isConstructibleBundle y 0).exists_copy.choose_spec
    obtain ⟨⟨d, hd⟩, hdy, -⟩ := WalledBundle.Chain.existsUnique_total_eq (fun _ => B) (fun _ => hB)
      ((SSet.ι₁ ≫ toTotalSpaces N L).app _ y) fun a => by
        obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) a 0
        exact (congrArg Copy.bundle (if_neg one_ne_zero)).trans h
    exact ⟨⟨d, fun a => (congrFun hd a).symm ▸ hB⟩, hdy⟩

end HigherFusion

end
