import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentLifts

/-!
# Lifts of the tangent functor along chains of isomorphisms

A chain of isomorphisms of constructible bundles of solidly framed manifolds with walls is a chain
without frames, together with lifts of the tangent functors of its bundles and with homotopies of
frames of its isomorphisms.

## Main results

* `HigherFusion.WalledFamily.IsSmoothMap.isLinkMap`: isomorphisms are link maps.
* `HigherFusion.ConstructibleBundle.Chain.equivTangentLift`
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P Q : ParameterSpace} {n q : ℕ}

/-- Smooth maps that are inverse to each other are link maps. -/
theorem WalledFamily.IsSmoothMap.isLinkMap {W W' : WalledFamily Q} {C : Set Q.Point}
    {f : Q.Points W.dim → Fin W'.dim → ℝ} {g : Q.Points W'.dim → Fin W.dim → ℝ}
    (hf : W.IsSmoothMap W' id C f) (hg : W'.IsSmoothMap W id C g)
    (hgf : ∀ w ∈ W.space, w.2 ∈ C → g (f w, w.2) = w.1)
    (hfg : ∀ z ∈ W'.space, z.2 ∈ C → f (g z, z.2) = z.1) : W.IsLinkMap W' id C f := by
  have hf' : (W.withFrame 0).IsSmoothMap (W'.withFrame 0) C f :=
    ⟨fun w hw => hf.mapsTo w hw.1 hw.2, hf.mapsTo_wall, hf.contDiffOn⟩
  have hg' : (W'.withFrame 0).IsSmoothMap (W.withFrame 0) C g :=
    ⟨fun w hw => hg.mapsTo w hw.1 hw.2, hg.mapsTo_wall, hg.contDiffOn⟩
  have hwall : ∀ z ∈ W'.space, z.2 ∈ C → ((g z, z.2) ∈ W.wall ↔ z ∈ W'.wall) := fun z hz hC =>
    ⟨fun h => (congrArg (fun y => (y, z.2) ∈ W'.wall) (hfg z hz hC)).mp (hf.mapsTo_wall _ h hC),
      fun h => hg.mapsTo_wall z h hC⟩
  refine ⟨hf, fun w hw hC => ?_, fun K hK hKc => ?_⟩
  · have hm := hf.mapsTo w hw hC
    obtain ⟨L, hL⟩ := hf'.exists_hasFDerivWithinAt (w := w) ⟨hw, hC⟩
    obtain ⟨L', hL'⟩ := hg'.exists_hasFDerivWithinAt (w := (f w, w.2)) ⟨hm, hC⟩
    have e : g (f w, w.2) = w.1 := hgf w hw hC
    refine ⟨L, hL, fun v hv => ⟨L' v, ?_, ?_⟩⟩
    · have hs : MapsTo (fun y => g (y, w.2)) (W'.stratum (f w, w.2)) (W.stratum w) := fun y hy =>
        ⟨hg.mapsTo (y, w.2) hy.1 hC, ((hwall (y, w.2) hy.1 hC).trans (hy.2.trans
          (hwall _ hm hC).symm)).trans (iff_of_eq (congrArg (fun y => (y, w.2) ∈ W.wall) e))⟩
      have := tangentConeAt_mono hs.image_subset
        ((hL'.mono fun y hy => hy.1).mapsTo_tangent_cone hv)
      rwa [e] at this
    · exact (hg'.apply_mem_tangent (fun z hz => hfg z hz.1 hz.2) ⟨hm, hC⟩ hL' (e.symm ▸ hL)
        (tangentConeAt_mono (fun y hy => hy.1) hv)).2
  · have h : {w ∈ W.space | w.2 ∈ C ∧ (f w, w.2) ∈ K} = (fun z => (g z, z.2)) '' K := by
      refine Subset.antisymm (fun w hw => ⟨_, hw.2.2, Prod.ext (hgf w hw.1 hw.2.1) rfl⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hg.mapsTo z (hK hz).1 (hK hz).2, (hK hz).2,
        (congrArg (fun y => (y, z.2) ∈ K) (hfg z (hK hz).1 (hK hz).2)).mpr hz⟩
    rw [h]
    exact hKc.image_of_continuousOn ((hg'.continuousOn.mono hK).prodMk continuous_snd.continuousOn)

/-- The isomorphisms of a chain are link maps. -/
theorem WalledBundle.Chain.isLinkMap (c : WalledBundle.Chain P q n) (a b : Fin (q + 1))
    (j : Fin (n + 1)) : ((c.bundle a).unzip j).IsLinkMap ((c.bundle b).unzip j) id (overCube P j)
      (c.iso a b j) :=
  (c.isSmoothMap a b j).isLinkMap (c.isSmoothMap b a j)
    (fun w hw _ => (c.trans a b a j w hw).trans (c.refl a j w hw))
      fun w hw _ => (c.trans b a b j w hw).trans (c.refl b j w hw)

/-- A lift of the tangent functor along a chain of isomorphisms: lifts for the bundles, with
homotopies of frames of the isomorphisms. -/
@[ext]
structure WalledBundle.Chain.TangentLift (c : WalledBundle.Chain P q n) where
  /-- The lifts for the bundles. -/
  lift : ∀ a : Fin (q + 1), (c.bundle a).TangentLift
  /-- The homotopies of frames of the isomorphisms. -/
  homotopy : ∀ (a _ : Fin (q + 1)) (j : Fin (n + 1)),
    (P.prod (cube j)).Points ((c.bundle a).unzip j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  isFrameHomotopy : ∀ a b j,
    (((c.bundle a).unzip j).withFrame ((lift a).frame j)).IsFrameHomotopy
      (((c.bundle b).unzip j).withFrame ((lift b).frame j)) id (overCube P j) (c.iso a b j)
        (homotopy a b j)
  refl : ∀ a j, ∀ w ∈ ((c.bundle a).unzip j).space, ∀ t, homotopy a a j w t = 1
  trans : ∀ a b d j, ∀ w ∈ ((c.bundle a).unzip j).space, ∀ t,
    homotopy b d j (c.iso a b j w, w.2) t * homotopy a b j w t = homotopy a d j w t
  link : ∀ a b (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ ((c.bundle a).unzip j).space,
    w.2.2 ∈ face i j → ∀ t, (lift b).homotopy i j h (c.iso a b j w, w.2) t * homotopy a b j w t =
      homotopy a b i ((c.bundle a).link i j h w, w.2.1, lower h w.2.2) t *
        (lift a).homotopy i j h w t

namespace ConstructibleBundle.Chain

/-- **Chains of isomorphisms of solidly framed bundles** are chains of isomorphisms of bundles
together with a lift of the tangent functor. -/
def equivTangentLift : Chain P q n ≃ Σ c : WalledBundle.Chain P q n, c.TangentLift where
  toFun c := ⟨c.shape, {
    lift := fun a => (ConstructibleBundle.equivTangentLift (c.bundle a)).2
    homotopy := c.isoFrame
    isFrameHomotopy := fun a b j => (c.isFramedMap a b j).isFrameHomotopy
    refl := fun a j w hw => (c.refl a j w hw).2
    trans := fun a b d j w hw => (c.trans a b d j w hw).2
    link := fun a b i j h w hw hi => (c.link a b i j h w hw hi).2 }⟩
  invFun Y := {
    bundle := fun a => ConstructibleBundle.equivTangentLift.symm ⟨Y.1.bundle a, Y.2.lift a⟩
    iso := Y.1.iso
    isoFrame := Y.2.homotopy
    isFramedMap := fun a b j => (Y.2.isFrameHomotopy a b j).isFramedMap
      (((Y.1.bundle a).isManifold j).withFrame ((Y.2.lift a).isFraming j))
        (((Y.1.bundle b).isManifold j).withFrame ((Y.2.lift b).isFraming j))
          (Y.1.isLinkMap a b j)
    refl := fun a j w hw => ⟨Y.1.refl a j w hw, Y.2.refl a j w hw⟩
    trans := fun a b d j w hw => ⟨Y.1.trans a b d j w hw, Y.2.trans a b d j w hw⟩
    link := fun a b i j h w hw hi => ⟨Y.1.link a b i j h w hw hi, Y.2.link a b i j h w hw hi⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

end ConstructibleBundle.Chain

end HigherFusion

end
