/-
Functions on the links which respect the directions of the framed points.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.ModuleMap
import Canon.Lemmas.Skein.RelativeKauffman.TurnBands

/-!
# The skein module of directed bands, presented by its transverse links

The skein module `Skein.Directed.RelSkeinModule` has all links of directed bands as generators,
whatever their contact with the boundary.  In a region which can be pushed inwards near the framed
points a linear map on it is given by its values on the links which are transverse to the boundary:
isotopies, skein triples and unions with a trivial knot can be made transverse, so it is enough that
the values satisfy the relations between transverse links.

## Main results

* `FurtherNotions.TransverseEnds.isRelSkeinTriple_directed`: a skein triple of links which respect the
  directions is one of links of directed bands.
* `FurtherNotions.TransverseEnds.IsPushable.exists_linearMap_directed`: the linear map.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N K : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **Skein triples of links which respect the directions** are such triples for a parametrisation
which respects them. -/
theorem isRelSkeinTriple_directed {o : Manifold.Orientation I W} (hξ : IsFramedPoints I N ξ)
    {Lp L0 Li : Set W} (hp : IsDirectedRelLink I N ξ Lp) (h0 : IsDirectedRelLink I N ξ L0)
    (hi : IsDirectedRelLink I N ξ Li) (h : IsRelSkeinTriple o N ξ Lp L0 Li) :
    Directed.IsRelSkeinTriple o N ξ Lp L0 Li := by
  obtain ⟨-, -, φ, hφ, hφN, ⟨n, m, b, a, h1, h2, h3, h4⟩, h⟩ := h
  obtain ⟨_, _, _, _, g1, g2, g⟩ := exists_isRelLinkParam_of_isRelBandSystem hξ hp.2
    (p := fun s => s = overStrip ∨ s = underStrip)
    ⟨n, m, b, a, h1, h2, by rintro s (rfl | rfl); exacts [h3, h4]⟩
  exact ⟨h0.2, hi.2, φ, hφ, hφN, ⟨_, _, _, _, g1, g2, g _ (Or.inl rfl), g _ (Or.inr rfl)⟩, h⟩

/-- **Linear maps on the skein module of directed bands.**  A function on the links which respect
the directions of the framed points is induced by a linear map on the skein module of directed bands
if it is invariant under isotopy and satisfies the skein relations between these links. -/
theorem IsPushable.exists_linearMap_directed [FiniteDimensional ℝ E] (hN : IsPushable I N K)
    (hξ : IsFramedPoints I N ξ) (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) {M : Type*} [AddCommGroup M]
    [Module R M] (f : Set W → M)
    (hiso : ∀ L L', IsDirectedRelLink I N ξ L → IsDirectedRelLink I N ξ L' →
      RelBandIsotopic I N ξ L L' → f L = f L')
    (hskein : ∀ Lp L0 Li, IsDirectedRelLink I N ξ Lp → IsDirectedRelLink I N ξ L0 →
      IsDirectedRelLink I N ξ Li → IsRelSkeinTriple o N ξ Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
    (htriv : ∀ L L', IsDirectedRelLink I N ξ L → IsDirectedRelLink I N ξ L' →
      IsRelTrivialUnion o N ξ L L' →
      f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L)) :
    ∃ G : Directed.RelSkeinModule o N ξ R A →ₗ[R] M, ∀ L, IsDirectedRelLink I N ξ L →
      G (Directed.RelSkeinModule.mk o N ξ R A L) = f L := by
  classical
  have hone : ∀ i, |(1 : Fin k → ℝ) i| = 1 := by simp
  have e : (fun i t => ξ i ((1 : Fin k → ℝ) i * t)) = ξ := by simp
  -- the function on the isotopy classes of transverse links
  let g : RelLinkClass I N ξ → M := Quot.lift
    (fun L => if Directed.IsRelLink I N ξ L.1 then f L.1 else 0) fun L L' h => by
      induction h with
      | rel L L' h =>
        by_cases hL : Directed.IsRelLink I N ξ L.1
        · have hL' := (h.toDirected hξ hL).isRelLink.2
          simp only [if_pos hL, if_pos hL', hiso _ _ ⟨L.2, hL⟩ ⟨L'.2, hL'⟩ h]
        · simp only [if_neg hL, if_neg fun h' => hL (h.reverse.toDirected hξ h').isRelLink.2]
      | refl L => rfl
      | symm L L' _ ih => exact ih.symm
      | trans L L' L'' _ _ ih ih' => exact ih.trans ih'
  have hc := hN.exists_classMap hξ hK hone
  rw [e] at hc
  obtain ⟨c, hc⟩ := hc
  -- the value at a link of directed bands is that of a transverse link isotopic to it
  let Φ : Set W → M := fun L =>
    if h : Directed.IsRelLink I N ξ L then g (c (Quot.mk _ ⟨L, h⟩)) else 0
  have hΦ : ∀ L L', Directed.RelBandIsotopic I N ξ L L' → IsRelLink I N ξ L' →
      Φ L = f L' ∧ IsDirectedRelLink I N ξ L' := fun L L' h hL' => by
    have h1 : c (Quot.mk _ ⟨L, h.isRelLink.1⟩) = Quot.mk _ ⟨L', hL'⟩ := by
      rw [← hc ⟨L', h.isRelLink.2⟩ hL']
      exact congrArg c (Quot.sound (.rel _ _ h))
    refine ⟨?_, hL', h.isRelLink.2⟩
    simp only [Φ, dif_pos h.isRelLink.1, h1, g, if_pos h.isRelLink.2]
  refine ⟨Directed.RelSkeinModule.lift Φ (fun L L' h => ?_) (fun Lp L0 Li h => ?_)
    fun L L' h => ?_, fun L hL => ?_⟩
  · simp only [Φ, dif_pos h.isRelLink.1, dif_pos h.isRelLink.2]
    exact congrArg (fun x => g (c x)) (Quot.sound (.rel _ _ h))
  · have h' := hN.exists_isRelSkeinTriple hξ hK hone (o := o) (Lp := Lp) (L0 := L0) (Li := Li)
    rw [e] at h'
    obtain ⟨Q, hQ, hp, h0, hi⟩ := h' h
    obtain ⟨ep, dp⟩ := hΦ _ _ hp hQ.isRelLink_pos
    obtain ⟨e0, d0⟩ := hΦ _ _ h0 hQ.1
    obtain ⟨ei, di⟩ := hΦ _ _ hi hQ.2.1
    rw [ep, e0, ei, hskein _ _ _ dp d0 di hQ]
  · have h' := hN.exists_isRelTrivialUnion hξ hK hone (o := o) (L := L) (L' := L')
    rw [e] at h'
    obtain ⟨Q, hQ, h0, h1⟩ := h' h
    obtain ⟨e0, d0⟩ := hΦ _ _ h0 hQ.1
    obtain ⟨e1, d1⟩ := hΦ _ _ h1 hQ.2.1
    rw [e0, e1, htriv _ _ d0 d1 hQ]
  · have hL' : Directed.IsRelLink I N ξ L := hL.2
    rw [Directed.RelSkeinModule.lift_mk _ _ _ _ hL']
    simp only [Φ, dif_pos hL', hc ⟨L, hL'⟩ hL.1, g, if_pos hL']

end FurtherNotions.TransverseEnds
