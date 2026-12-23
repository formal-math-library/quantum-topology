/-
The relative skein module of a region maps to that of a larger region.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Class
import Canon.Lemmas.Skein.Relative.Inclusion
import Canon.Lemmas.FurtherNotions.TransverseEnds.Classes

/-!
# Inclusions of regions and the relative skein module

Let the region `N` be contained in the region `N'`, and let the two regions agree near the framed
points.  Then relative framed links of `N` are relative framed links of `N'`, isotopies and skein
relations in `N` are such in `N'`, and there is a linear map of relative skein modules.

## Main definitions

* `Skein.IsEnlargement I N N' ξ`: the region `N'` contains `N` and agrees with it near the framed
  points.

## Main results

* `Skein.IsEnlargement.inclusion`, `Skein.IsEnlargement.inclusion_mk`: the linear map.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open FurtherNotions.TransverseEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N N' : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

variable (I) in
/-- The region `N'` *contains* the region `N` and *agrees with it near the framed points* `ξ`, which
lie on the boundary of both. -/
structure IsEnlargement (N N' : Set W) (ξ : Fin k → ℝ → W) : Prop where
  /-- The region `N` is contained in `N'`. -/
  subset : N ⊆ N'
  /-- The framed points lie on the boundary of `N'`. -/
  isFramedPoints : IsFramedPoints I N' ξ
  /-- The two regions agree near the framed points. -/
  exists_isOpen : ∃ V, IsOpen V ∧ (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ V) ∧ N ∩ V = N' ∩ V

/-- The bands of a relative framed link in a region are such bands in a larger region. -/
theorem IsRelBandSystem.of_isEnlargement (h : IsRelBandSystem I N ξ b a)
    (hN : IsEnlargement I N N' ξ) : IsRelBandSystem I N' ξ b a := by
  obtain ⟨V, hV, hVξ, hNV⟩ := hN.exists_isOpen
  obtain ⟨⟨δ, hδ, hp⟩, ht⟩ := h
  have hp' := hp.of_subset hN.subset (isFramedPoints_turn hN.isFramedPoints hδ)
  have hm : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i (δ i * t) ∈ V := fun i t ht => hVξ i _ <|
    abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht)
  exact ⟨⟨δ, hδ, hp'⟩, ht.of_inter_subset hp hp' hV hNV hm inter_subset_left⟩

/-- A relative framed link in a region is a relative framed link in a larger region. -/
theorem IsRelLink.of_isEnlargement {L : Set W} (h : IsRelLink I N ξ L)
    (hN : IsEnlargement I N N' ξ) :
    IsRelLink I N' ξ L := by
  obtain ⟨n, m, b, a, hp, hL⟩ := h
  exact ⟨n, m, b, a, hp.of_isEnlargement hN, hL⟩

/-- An isotopy of bands in a region is an isotopy of bands in a larger region. -/
theorem RelBandIsotopic.of_isEnlargement {L L' : Set W} (h : RelBandIsotopic I N ξ L L')
    (hN : IsEnlargement I N N' ξ) : RelBandIsotopic I N' ξ L L' := by
  obtain ⟨n, m, b, a, hb, ha, hp, hL, hL'⟩ := h
  exact ⟨n, m, b, a, hb, ha, fun u hu => (hp u hu).of_isEnlargement hN, hL, hL'⟩

variable {o : Manifold.Orientation I W}

/-- A skein triple in a region is a skein triple in a larger region. -/
theorem IsRelSkeinTriple.of_isEnlargement {Lp L0 Li : Set W} (h : IsRelSkeinTriple o N ξ Lp L0 Li)
    (hN : IsEnlargement I N N' ξ) : IsRelSkeinTriple o N' ξ Lp L0 Li := by
  obtain ⟨h0, hi, φ, hφ, hφN, ⟨n, m, b, a, hp, hstrips⟩, hpieces⟩ := h
  exact ⟨h0.of_isEnlargement hN, hi.of_isEnlargement hN, φ, hφ, hφN.trans (interior_mono hN.subset),
    ⟨n, m, b, a, hp.of_isEnlargement hN, hstrips⟩, hpieces⟩

/-- The union of a relative framed link with a trivial framed knot in a region is such a union in a
larger region. -/
theorem IsRelTrivialUnion.of_isEnlargement {L L' : Set W} (h : IsRelTrivialUnion o N ξ L L')
    (hN : IsEnlargement I N N' ξ) : IsRelTrivialUnion o N' ξ L L' := by
  obtain ⟨hL, hL', φ, hφ, hφN, hunion⟩ := h
  exact ⟨hL.of_isEnlargement hN, hL'.of_isEnlargement hN, φ, hφ,
    hφN.trans (interior_mono hN.subset), hunion⟩

namespace IsEnlargement

variable (o) (R : Type*) [CommRing R] (A : Rˣ)

/-- The linear map of relative skein modules induced by an inclusion of regions which agree near the
framed points: it sends the class of a relative framed link to the class of the same link in the
larger region, see `Skein.IsEnlargement.inclusion_mk`. -/
def inclusion (hN : IsEnlargement I N N' ξ) :
    RelSkeinModule o N ξ R A →ₗ[R] RelSkeinModule o N' ξ R A :=
  RelSkeinModule.lift (RelSkeinModule.mk o N' ξ R A)
    (fun _ _ h => RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N' ξ R A (h.of_isEnlargement hN))
    (fun _ _ _ h => RelSkeinModule.mk_eq_of_isRelSkeinTriple o N' ξ R A (h.of_isEnlargement hN))
    (fun _ _ h => RelSkeinModule.mk_eq_of_isRelTrivialUnion o N' ξ R A (h.of_isEnlargement hN))

/-- The map induced by an inclusion of regions sends the class of a relative framed link to its
class in the larger region. -/
theorem inclusion_mk (hN : IsEnlargement I N N' ξ) {L : Set W} (hL : IsRelLink I N ξ L) :
    hN.inclusion o R A (RelSkeinModule.mk o N ξ R A L) = RelSkeinModule.mk o N' ξ R A L :=
  RelSkeinModule.lift_mk _ _ _ _ hL

end IsEnlargement

end Skein
