import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FromRegions
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Nerve

/-!
# Bundles with regions as fibres among the constructible bundles

The bundles over the simplex whose fibres are regions of `ℝ³` give constructible bundles.  The
restriction along operators of the simplex and of the parameters is the same for both.

## Main definitions

* `HigherFusion.Region.toConstructibleBundles V`: the map from the bundles whose fibres are regions
  with labels given by `V` to the constructible bundles.
-/

open CategoryTheory Opposite Set

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube simplex IsSmooth)

variable {P Q : ParameterSpace} {a m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))

/-- The constructible bundle given by a restriction along an operator of the simplex. -/
theorem SimplexBundle.toConstructible_reindex (b : SimplexBundle P n)
    (h : ∀ j, (b.fibre j).IsBoundedManifold) :
    (b.reindex θ).toConstructible (fun j => h (θ j)) = (b.toConstructible h).reindex θ := by
  have hj : ∀ (j : Fin (m + 1)) {w : (P.prod (cube j)).Space}, w.2 ∈ overCube P j →
    w.2.2 ∈ face j j := fun j w hw => ⟨hw, fun h => absurd h (lt_irrefl _)⟩
  refine ConstructibleBundle.ext_of_mem _ (hY := rfl) (fun j w => ?_) (fun j w => ?_)
    (fun j w hw => ?_) fun i j hij w hw hi => ?_
  · exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1.1⟩, fun h => ⟨h.1.1, hj j h.2, h.1.2⟩⟩
  · exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1.1⟩, fun h => ⟨h.1.1, hj j h.2, h.1.2⟩⟩
  · rw [indicator_of_mem hw.2]
    exact (unzip_frame (U := b.reindexSet θ j j) ⟨hw.1.1, hj j hw.2, hw.1.2⟩).trans
      (unzip_frame hw.1).symm
  · have h₁ := b.reindex_of_mem θ hij (x := w) ⟨hi, hw.1.2⟩
    have h₂ := (b.toConstructible h).reindex_of_mem θ hij (w := w) ⟨hw.1, hi⟩
    exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩

/-- The isomorphisms of constructible bundles given by a restriction along an operator of the
simplex. -/
theorem BundleChain.toConstructible_reindex (c : BundleChain P a n)
    (h : ∀ d j, ((c.bundle d).fibre j).IsBoundedManifold) :
    (c.reindex θ).toConstructible (fun d j => h d (θ j)) = (c.toConstructible h).reindex θ := by
  have hi := fun d => (c.bundle d).toConstructible_reindex θ (h d)
  have hs : ∀ (d : Fin (a + 1)) (j : Fin (m + 1)), (c.bundle d).reindexSet θ j j =
      (c.toConstructible h).reindexSpace θ d j := fun d j => Set.ext fun w =>
    ⟨fun hw => ⟨⟨((c.bundle d).subset _ _ hw.2).1, hw.2⟩, hw.1.1⟩,
      fun hw => ⟨⟨hw.2, fun h => absurd h (lt_irrefl _)⟩, hw.1.2⟩⟩
  refine ConstructibleBundle.Chain.ext (funext hi) (heq_of_eq ?_) (heq_of_eq ?_)
  · exact funext fun d => funext fun e => funext fun j => congrArg (fun S : Set _ =>
      S.indicator fun w => c.iso d e (θ j) (SimplexBundle.unzipPoint θ j w)) (hs d j)
  · exact funext fun d => funext fun e => funext fun j => congrArg (fun S : Set _ =>
      S.indicator fun w => c.isoFrame d e (θ j) (SimplexBundle.unzipPoint θ j w)) (hs d j)

variable {O : SSet.{0}} (V : O ⟶ regions)
  (hV : ∀ L (l : O.obj L), IsBoundedManifold (V.app L l : Region (simplex L.unop.len)))

/-- The bundles over the simplices whose fibres are given regions, as constructible bundles. -/
def toConstructibleBundles : bundles V ⟶ constructibleBundles where
  app N :=
    { app := fun A =>
        { app := fun L => TypeCat.ofHom fun c : LabelledChain V A.unop.len N.unop.len L =>
            c.chain.toConstructible fun d j => c.fibre d j ▸ hV L (c.label d j)
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality N N' θ := by
    ext A L c : 5
    exact BundleChain.toConstructible_reindex θ.unop.toOrderHom (LabelledChain.chain c) _

end HigherFusion.Region

end
