/-
The homology of the cellular chains of surfaces with incoming circles.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.ImageHomology
import Canon.Lemmas.ChainFactorization.ClosedSector.ShiftHomology
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.SeveralCircles
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.CapEntries
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Ends
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.OpenCircles

/-!
# Surfaces with incoming circles

The cellular chains of surfaces between any boundaries have the homology of those of the open
surfaces whose intervals in place of circles are alone on their boundary circles.

## Main results

* `FurtherNotions.CircleCap.IsOpening.exists_isHomologyIso`: the quasi-isomorphism.
* `FurtherNotions.CircleCap.hasHomology_cellChains_iff`
-/

open CategoryTheory ChainFactorization ChainFactorization.ClosedSector
open ChainFactorization.DerivedExtension
open ChainFactorization.CellList (boundaryChain glueChain)

universe u

namespace FurtherNotions.CircleCap

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {α β γ δ : OpenClosedBoundary L}
  {H : ℤ → ModuleCat.{u} K}

/-- Caps at outgoing circles. -/
theorem exists_isHomologyIso_caps {b : L} {J : Set (Fin γ.numOpen)} {n : ℕ}
    {ε : SurfaceChains K d β γ} (hα : α.numClosed = 0) (hε : IsCaps b J n ε)
    (I : Set (Fin α.numOpen)) :
    ∃ g : (entriesProjection K β (d := d) I).image.carrier →ₗ[K]
        (endsProjection K d I J).image.carrier,
      (∀ x, (g x).1 = glueChain K d α β γ x.1 ε) ∧
        IsHomologyIso (entriesProjection K β (d := d) I).image.d
          (GComplex.koszul K (n * d) • (endsProjection K d I J).image.d) g := by
  obtain ⟨r, hr, hq⟩ : ∃ r : SurfaceChains K d α β →ₗ[K]
      (rimsSummand (K := K) (d := d) J).functor.obj ⟨⟨α⟩, hα⟩, (∀ y, (r y).1 =
        glueChain K d α β γ y ε) ∧ IsHomologyIso (boundaryChain K d α β)
          ((shiftFunctor (rimsSummand J).functor (n * d)).d ⟨⟨α⟩, hα⟩) r :=
    let ⟨X, hX, h⟩ := hε
    IsRimCap.of_isRenumbering h (isRimCap_stripsCaps X b n hX) ⟨⟨α⟩, hα⟩
  have h₁ (x : SurfaceChains K d α β) :
      (r (entriesProj I x)).1 = (endsProjection K d I J).proj (r x).1 := by
    refine Eq.trans ?_ (isInvariant_hasRims.proj_and (isInvariant_hasEntries I) _).symm
    have h := (rimsSummand J).mem_range.1 (r (entriesProj I x)).2
    rw [hr] at h ⊢
    rw [hr]
    exact h.symm.trans (congrArg _ (entriesProj_glueChain hα hε.keepsColours I x).symm)
  obtain ⟨g, hg, hg'⟩ := GComplex.Projection.exists_isHomologyIso_image
    (P := entriesProjection K β (d := d) I) (Q := endsProjection K d I J)
    (S := (rimsSummand (K := K) (d := d) J).complexProj ⟨⟨α⟩, hα⟩) (c := GComplex.koszul K (n * d))
    (fun y ⟨x, hx⟩ => ⟨entriesProj I x, (isInvariant_hasRims.proj_and _ x).symm.trans hx⟩) h₁ hq
  exact ⟨g, fun x => (hg x).trans (hr x.1), hg'⟩

/-- **Intervals in place of circles** on both sides give a quasi-isomorphism to the cellular chains
of the surfaces whose new intervals are alone on their boundary circles. -/
theorem IsOpening.exists_isHomologyIso {I : Set (Fin γ.numOpen)}
    {T : ∀ β, SurfaceChains K d α β →ₗ[K] SurfaceChains K d γ β} (hT : IsOpening I T)
    (hγ : γ.numClosed = 0) {b : L} {J : Set (Fin δ.numOpen)} {n : ℕ} {ε : SurfaceChains K d β δ}
    (hε : IsCaps b J n ε) :
    ∃ g : SurfaceChains K d α β →ₗ[K] (endsProjection K d I J).image.carrier,
      (∀ x, (g x).1 = glueChain K d γ β δ (T β x) ε) ∧ IsHomologyIso (boundaryChain K d α β)
        (GComplex.koszul K (n * d) • (endsProjection K d I J).image.d) g := by
  let P := entriesProjection K β (d := d) I
  let f : SurfaceChains K d α β →ₗ[K] P.image.carrier :=
    (T β).codRestrict _ fun x => hT.range_eq β ▸ LinearMap.mem_range_self (T β) x
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => hT.injective β (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hT.range_eq β).ge y.2
    exact ⟨x, Subtype.ext hx⟩
  have hq : IsHomologyIso (boundaryChain K d α β) P.image.d f :=
    .of_bijective (LinearMap.ext fun x => Subtype.ext (hT.boundary_eq β x).symm) hf
  obtain ⟨g, hg, hg'⟩ := exists_isHomologyIso_caps hγ hε I
  exact ⟨g ∘ₗ f, fun x => hg (f x), hq.comp hg'⟩

/-- **The cellular chains of surfaces between any boundaries** have the homology of those of open
surfaces with intervals in place of the circles, which are alone on their boundary circles. -/
theorem hasHomology_cellChains_iff (hγ : γ.numClosed = 0)
    (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.numOpen) (b : L)
    (h₁ : ∀ k, γ.src (e (.inl k)) = b ∧ γ.tgt (e (.inl k)) = b)
    (h₂ : ∀ k, γ.src (e (.inr k)) = α.src k ∧ γ.tgt (e (.inr k)) = α.tgt k)
    {J : Set (Fin δ.numOpen)} {n : ℕ} {ε : SurfaceChains K d β δ} (hε : IsCaps b J n ε) :
    HasHomology (CellChains K d L) (α, β) H ↔ HasHomology (endsProjection K d
      (Set.range fun k => e (.inl k)) J).image.toFamily () fun i => H (i + n * d) := by
  obtain ⟨T, hT⟩ := exists_isOpening (K := K) (d := d) hγ e b h₁ h₂
  obtain ⟨g, hg, hg'⟩ := hT.exists_isHomologyIso hγ hε
  refine hasHomology_shift_iff (fun {i x} hx => ?_) hg'
  exact (congrArg (· ∈ chainsOfDegree K d γ δ (i - n * d)) (hg x)).mpr
    (glueChain_mem (hT.mem hx) hε.mem)

end FurtherNotions.CircleCap
