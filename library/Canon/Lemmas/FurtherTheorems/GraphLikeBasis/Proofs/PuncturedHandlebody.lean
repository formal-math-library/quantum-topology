/-
A handlebody in a thickened surface which goes round a vertical line.
-/
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Puncture
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedHandlebody
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedProduct
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatPresentation

/-!
# A handlebody round a puncture

A manifold is embedded in a thickened surface as `{(x, t) | v x * t² ≤ f x}`, where `v` is zero in
one point of the surface only and `f` is negative there.  Over the surface without this point it is
a rounded product.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_puncturedHandlebody`.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {v f : F → ℝ} {q : F}

/-- **A handlebody round a puncture.**  The manifold `{(x, t) | v x * t² ≤ f x}` is a rounded
product over the surface without the zero of `v`.  If the surface is a disc with `g` holes, the
manifold is a handlebody of genus `g + 1`. -/
theorem exists_puncturedHandlebody (o : Manifold.Orientation (𝓡 2) F) {g : ℕ}
    (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ v) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hv0 : ∀ x, x ≠ q → 0 < v x) (hq : v q = 0) (hfq : f q < 0)
    (hc : ∀ s, IsCompact {x | s * v x ≤ f x})
    (h0 : ∀ x, x ≠ q → f x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => f x / v x) x ≠ 0)
    {S E : ExtendedSurface} (H : ExtendedBordismB E S) {ν : H.toBordismB.carrier → F × ℝ}
    (hν : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ ν) (hi : Injective ν)
    (ho : H.toBordismB.orientation.Preserves (Skein.thickenedOrientation o) ν)
    (hr : range ν = {p | p.2 ^ 2 * v p.1 ≤ f p.1}) :
    ∃ κ : H.toBordismB.carrier → punctured q × ℝ,
      (∀ y, ((κ y).1 : F) = (ν y).1 ∧ (κ y).2 = (ν y).2) ∧
      Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody (g + 1)) ∧
      ∀ {nV nE : ℕ} (G : Skein.StripGraph (punctured q) nV nE) (point : Fin nV → ℕ),
        G.pointEnds = ∅ → (∀ x ∈ G.pointSurface, 0 < f x) →
          IsFlatPresentation G (o.restrictOpens (punctured q)) point (.empty S) H κ := by
  have hne : ∀ y, (ν y).1 ≠ q := fun y h => by
    have h1 : (ν y).2 ^ 2 * v (ν y).1 ≤ f (ν y).1 := hr.subset (mem_range_self y)
    rw [h, hq, mul_zero] at h1
    exact h1.not_gt hfq
  let κ : H.toBordismB.carrier → punctured q × ℝ := fun y => (⟨(ν y).1, hne y⟩, (ν y).2)
  let ρ : punctured q → ℝ := fun x => f x / v x
  have hpos : ∀ x : punctured q, 0 < v x := fun x => hv0 x x.2
  have hle : ∀ (x : punctured q) (c : ℝ), c ≤ ρ x ↔ c * v x ≤ f x := fun x c => le_div_iff₀ (hpos x)
  have hval : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : punctured q → F) := contMDiff_subtype_val
  have hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ := (hf.comp hval).div₀ (hv.comp hval) fun x => (hpos x).ne'
  have hρc : ∀ c, IsCompact {x | c ≤ ρ x} := fun c => by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hc c using 1
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, fun h => ?_⟩, (hle _ _).2 hx, rfl⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hle _ _).1 hy
    · obtain rfl : x = q := h
      have h1 : c * v x ≤ f x := hx
      rw [hq, mul_zero] at h1
      exact h1.not_gt hfq
  have hρ0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0 := fun x hx h => by
    have h1 : f x ≤ 0 := by
      by_contra h1
      exact (div_pos (not_le.1 h1) (hpos x)).not_ge hx
    have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun x => f x / v x) (x : F) :=
      ((hf x).div₀ (hv x) (hpos x).ne').mdifferentiableAt (by simp)
    rw [show ρ = (fun x => f x / v x) ∘ (Subtype.val : punctured q → F) from rfl,
      mfderiv_comp x h2 (hval.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val] at h
    exact h0 x x.2 h1 h
  have hκ : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ :=
    (Manifold.contMDiff_opens_iff.2 (contMDiff_fst.comp hν)).prodMk (contMDiff_snd.comp hν)
  have hκi : Injective κ := fun y z h => hi (Prod.ext (congrArg (fun p => (p.1 : F)) h)
    (show (κ y).2 = (κ z).2 by rw [h]))
  have hκr : range κ = {p | p.2 ^ 2 ≤ ρ p.1} := by
    ext p
    rw [mem_ofPred_eq, hle]
    constructor
    · rintro ⟨y, rfl⟩
      exact hr.subset (mem_range_self y)
    · intro h
      obtain ⟨y, hy⟩ := hr.superset
        (show ((p.1 : F), p.2) ∈ {p : F × ℝ | p.2 ^ 2 * v p.1 ≤ f p.1} from h)
      exact ⟨y, Prod.ext (Subtype.ext (congrArg Prod.fst hy))
        (show (ν y).2 = p.2 by rw [hy])⟩
  have hκo : H.toBordismB.orientation.Preserves
      (Skein.thickenedOrientation (o.restrictOpens (punctured q))) κ := fun y => by
    have h1 : (Skein.thickenedOrientation (o.restrictOpens (punctured q))).PreservesAt
        (Skein.thickenedOrientation o) (Prod.map (Subtype.val : punctured q → F) (id : ℝ → ℝ))
          (κ y) :=
      Manifold.Orientation.PreservesAt.prodMap (o.restrictOpens_preserves _ _)
        (Manifold.Orientation.preservesAt_id _ _) (hval.mdifferentiableAt (by simp))
        mdifferentiableAt_id
    exact h1.of_comp_left (ho y) ((hval.prodMap contMDiff_id).mdifferentiableAt (by simp))
      (hκ.mdifferentiableAt (by simp))
  refine ⟨κ, fun y => ⟨rfl, rfl⟩, ?_, fun G point hG hGf => ?_⟩
  · obtain ⟨e⟩ := nonempty_homeomorph_punctured o hF q
    exact nonempty_homeomorph_roundedHandlebody (o.restrictOpens (punctured q))
      ((Checks.Handlebody.isOfType_interior_discWithHoles (g + 1)).of_homeomorph e.symm)
      hρ hρc hρ0 hκ.continuous hκi hκr
  · refine ⟨hκ, hκi, hκo, ⟨ρ, hρ, hκr, hρc, hρ0⟩, fun x hx => ?_, fun i => i.elim0, fun h hh => ?_,
      ⟨1, one_pos, fun i => i.elim0⟩, fun i => i.elim0⟩
    · have h1 : (0 : ℝ) ^ 2 < ρ x := by
        rw [zero_pow two_ne_zero]
        exact div_pos (hGf x hx) (hpos x)
      obtain ⟨y, hy⟩ := hκr.superset (show (x, (0 : ℝ)) ∈ {p | p.2 ^ 2 ≤ ρ p.1} from h1.le)
      refine ⟨y, hy, fun hb => ?_⟩
      exact absurd hb (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint y |>.1
        ((isInteriorPoint_iff_sq_lt hκ hκi (fun y => (hκo y).bijective_mfderiv) hρ hκr hρ0 y).2
          (by rw [hy]; exact h1)))
    · rw [hG] at hh
      exact absurd hh (Finset.notMem_empty _)

end FurtherTheorems.GraphLikeBasis
