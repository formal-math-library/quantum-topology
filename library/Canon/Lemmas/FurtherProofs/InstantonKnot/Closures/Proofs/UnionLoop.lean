/-
Loops of an odd surface are added to its curve.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AdaptedCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.LabelExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Signs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights
import Canon.Lemmas.Surface.TypeCompact

/-!
# Loops of an odd surface

A loop of a surface on which the bundle is odd is homotopic to a knot beside the surface.  When this
knot is added to the curve of the bundle, the values of double covers on the curve are multiplied by
those on the loop.

## Main result

* `FurtherProofs.InstantonKnot.IsOddSurface.exists_union_loop`: the new curve.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A loop of an odd surface** can be added to the curve. -/
theorem IsOddSurface.exists_union_loop {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]
    (o : Manifold.Orientation (𝓡 3) Z) {κ : Set Z} {θ : Z → ℂ} {g : ℕ} (h : IsOddSurface κ θ g)
    (c : C(Circle, Z)) (hc : ∀ z, θ (c z) = 1) {K : Set Z} (hK : IsClosed K)
    (hKθ : ∀ z ∈ K, θ z ≠ 1) :
    ∃ κ', IsOddSurface κ' θ g ∧ (∀ z ∈ K, z ∈ κ' ↔ z ∈ κ) ∧ ∀ ρ ε, HasSign ρ κ ε →
      HasSign ρ κ' (ε * ρ.toFun (FundamentalGroup.circleLoop c)) := by
  obtain ⟨S, _, _, _, _, _, _, -, u, P, hs, hu, hd, -, hP, huK⟩ := exists_adaptedCollar o
    h.toIsCircleMap (fun y hy => h.toIsCircleMap.angularForm_ne_zero (h.mfderiv_ne_zero y hy))
    (isConnected_iff_connectedSpace.2 h.isOfType.connectedSpace) h.isTransverseCurve hK hKθ
  have hPf : P.Finite := by
    have h1 : (κ ∩ {z | θ z = 1}).Finite := finite_of_ncard_ne_zero fun h1 => by
      simpa [h1] using h.odd_ncard
    refine (h1.preimage (hu.injective.comp (Prod.mk_left_injective (0 : ℝ))).injOn).subset
      fun p hp => ⟨?_, (hd.eq_one_iff _).2 ⟨p, rfl⟩⟩
    exact (hP ▸ ⟨hp, trivial⟩ : (p, (0 : ℝ)) ∈ u ⁻¹' κ)
  -- the loop in the surface
  let v : C(S, Z) := ⟨fun p => u (p, 0), hu.continuous.comp (by fun_prop)⟩
  have hv : IsEmbedding v := hu.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hr (z) : c z ∈ range v := (hd.eq_one_iff _).1 (hc z)
  let b : C(Circle, S) := ⟨fun z => hv.toHomeomorph.symm ⟨c z, hr z⟩,
    hv.toHomeomorph.symm.continuous.comp (c.continuous.subtype_mk hr)⟩
  have hb : v.comp b = c := ContinuousMap.ext fun z =>
    congrArg Subtype.val (hv.toHomeomorph.apply_symm_apply ⟨c z, hr z⟩)
  obtain ⟨η, hη, hη'⟩ := exists_isLabel v
    (χ := fun ρ => ρ.toFun (FundamentalGroup.circleLoop c)) (fun _ _ => rfl)
    (fun ρ hρ => hb ▸ hρ b) hPf (e := fun _ => -1) contMDiff_const (by simp)
    fun p hp => absurd hp (by norm_num)
  obtain ⟨h1, h2, h3⟩ := hη.isTransverseCurve_union hu hs hd h.isTransverseCurve hP
  refine ⟨κ ∪ u '' range η, ⟨h.toIsCircleMap, h.mfderiv_ne_zero, h.isOfType, h1, h2 ▸ h.odd_ncard⟩,
    fun z hz => or_iff_left fun h4 => disjoint_right.1 huK hz (image_subset_range _ _ h4),
    fun ρ ε hε => ?_⟩
  have h4 := hη.hasSign hu ρ (c := ⟨fun z => (η z).1, hη.contMDiff.continuous.fst⟩) (j := v)
    (fun _ => rfl) fun _ => rfl
  rw [hη' ρ _ fun _ => rfl] at h4
  exact hε.union h4 h3

end FurtherProofs.InstantonKnot
