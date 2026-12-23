/-
The surface of a splitting off a primitive curve carries the group of the handlebody.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.SurfaceGenerates
import Canon.Lemmas.FloerLinks.Greene.Recognition.PrimitiveWinding
import Canon.Lemmas.FloerLinks.Greene.Recognition.Proofs.SeparatingDegree
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoHandle
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FurtherTheorems.BergeKnots.Proofs.CurveComplement
import Canon.Lemmas.FurtherTheorems.BergeKnots.SurfaceCollar

/-!
# The surface off a primitive curve

Let a knot on the surface of a splitting of genus two be primitive in the first handlebody.  Then
the surface off the knot maps onto the fundamental group of the handlebody.  With this
`FurtherProofs.LensRecognition.exists_solidTorus_of_primitive` makes a solid torus of the
handlebody and a two-handle along the knot, without further hypotheses.

## Main results

* `FurtherTheorems.BergeKnots.exists_surjective_map_compl_curve`
-/

open Set Function Topology Manifold3 FundamentalGroup FloerLinks.Greene
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheorems.BergeKnots

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {H₁ H₂ : Set M} {k : Knot.Link (𝓡 3) M 1} {U : Knot.Tube k}

/-- **The surface off a primitive curve carries the group** of the handlebody. -/
theorem exists_surjective_map_compl_curve (h : IsSmoothHeegaardSplitting 2 H₁ H₂)
    (hprim : IsPrimitiveCurve H₁ k) (hU : IsSurfaceTube H₁ H₂ U) :
    ∃ (hsub : frontier H₁ \ k.carrier ⊆ H₁) (x : ↥(frontier H₁ \ k.carrier)),
      Surjective (FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
        C(↥(frontier H₁ \ k.carrier), H₁)) x) := by
  obtain ⟨e⟩ := h.isHeegaardSplitting.nonempty_homeomorph_inter_standard
  set Φ₀ : Circle × ℝ → ↥(H₁ ∩ H₂) := fun p =>
    ⟨U 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)), (hU _ _).1.2 (by simp), (hU _ _).2.2 (by simp)⟩
  have hΦ : IsOpenEmbedding (e ∘ Φ₀) :=
    e.isOpenEmbedding.comp (isOpenEmbedding_surfaceCollar hU)
  let k' : C(Circle, Surface.standard 2) :=
    ⟨fun z => e (Φ₀ (z, 0)), hΦ.continuous.comp (by fun_prop)⟩
  let s : C(↥(H₁ ∩ H₂), H₁) := ContinuousMap.inclusion inter_subset_left
  let ι : C(Surface.standard 2, H₁) := s.comp (e.symm : C(Surface.standard 2, ↥(H₁ ∩ H₂)))
  have hι : ∀ x, Surjective (FundamentalGroup.map ι x) := fun x b => by
    obtain ⟨c, rfl⟩ := FarTopology.SkeinFloer.Splitting.surjective_map_surface_fst
      h.isHeegaardSplitting (e.symm x) b
    obtain ⟨d, rfl⟩ := (mulEquivOfHomotopyEquiv e.symm.toHomotopyEquiv x).surjective c
    exact ⟨d, map_comp_apply s (e.symm : C(Surface.standard 2, ↥(H₁ ∩ H₂))) x d⟩
  have hk : ∀ t, (ι (k' (Circle.exp t)) : M) = k 0 t := fun t => by
    show ((s (e.symm (e (Φ₀ (Circle.exp t, 0)))) : H₁) : M) = _
    rw [e.symm_apply_apply]
    show U 0 (Complex.arg (Circle.exp t : ℂ), ((0 : ℝ) : ℂ)) = _
    rw [Complex.ofReal_zero, U.apply_arg_exp, U.core]
  have hrange : (e ∘ Φ₀) '' {z | z.2 = 0} = range k' := by
    ext y
    constructor
    · rintro ⟨⟨z, _⟩, rfl, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 0), rfl, rfl⟩
  have hcon : IsPathConnected ((e ∘ Φ₀) '' {z | z.2 = 0})ᶜ := by
    have : LocallyPathConnectedSpace (Surface.standard 2) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    have hinj : Injective k' := fun z w hzw =>
      (Prod.ext_iff.1 (hΦ.injective (a₁ := (z, 0)) (a₂ := (w, 0)) hzw)).1
    obtain ⟨u, hu⟩ := exists_degree_ne_zero_of_isPrimitiveCurve h.isSmoothHandlebody_fst hprim
      (γ := ι.comp k') hk
    have hne : ((e ∘ Φ₀) '' {z | z.2 = 0})ᶜ.Nonempty := ⟨(e ∘ Φ₀) (1, 1), fun ⟨z, hz, h⟩ => by
      rw [mem_ofPred_eq, hΦ.injective h] at hz
      exact one_ne_zero hz⟩
    rw [hrange] at hne ⊢
    refine ((isCompact_range k'.continuous).isClosed.isOpen_compl.isConnected_iff_isPathConnected).1
      ⟨hne, by_contra fun hsep => hu ?_⟩
    exact degree_eq_zero_of_not_isPreconnected_compl
      (k'.continuous.isClosedEmbedding hinj).isEmbedding hsep (u.comp ι)
  obtain ⟨x, hx⟩ := exists_surjective_map_compl_core hΦ hcon ι hι (k := k') (fun _ => rfl)
    fun x a ⟨q, hq⟩ => by
      obtain ⟨hmem, hp⟩ := hprim
      have key : ∀ (y : H₁) (p : Path y y), (∀ t : unitInterval, (p t : M) = k 0 (2 * π * t)) →
          IsFreeGroup.IsPrimitiveElement (fromPath (Path.Homotopic.Quotient.mk p)) := by
        intro y p hpt
        obtain rfl : y = ⟨k 0 0, hmem 0⟩ := Subtype.ext (by simpa using hpt 0)
        rwa [show p = curveLoop H₁ k hmem from Path.ext (funext fun t => Subtype.ext (hpt t))]
      obtain ⟨κ, b, i, hb⟩ := key _ (circleLoop (ι.comp k')) fun t => hk _
      exact ⟨κ, b.map (fundamentalGroupMulEquivOfPath q).symm, i, by
        rw [FreeGroupBasis.map_apply, hb, ← hq, MulEquiv.symm_apply_apply]⟩
  -- the surface off the knot
  have hFH : frontier H₁ = H₁ ∩ H₂ := h.inter_eq_frontier_fst.symm
  have hcarrier : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∈ k.carrier → e y ∈ range k' := fun y hy => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hy
    obtain rfl := Subsingleton.elim i 0
    exact ⟨Circle.exp t, e.symm.injective (by
      rw [e.symm_apply_apply]
      exact Subtype.ext ((hk t).trans ht))⟩
  have hsub : frontier H₁ \ k.carrier ⊆ H₁ := fun y hy => (hFH ▸ hy.1 : y ∈ H₁ ∩ H₂).1
  let f : C(↥((e ∘ Φ₀) '' {z | z.2 = 0})ᶜ, ↥(frontier H₁ \ k.carrier)) :=
    ⟨fun y => ⟨(e.symm y).1, hFH.symm ▸ (e.symm y).2, fun hy => y.2 (by
      have := hcarrier _ hy
      rwa [e.apply_symm_apply, ← hrange] at this)⟩, by fun_prop⟩
  refine ⟨hsub, f x, fun b => ?_⟩
  obtain ⟨c, hc⟩ := hx b
  exact ⟨FundamentalGroup.map f x c, (map_comp_apply _ f x c).symm.trans hc⟩

end FurtherTheorems.BergeKnots
