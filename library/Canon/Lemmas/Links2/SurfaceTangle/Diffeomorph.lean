/-
Diffeomorphisms of surfaces carry the tangles of thickened surfaces to tangles.
-/
import Canon.Lemmas.Skein.MullerInclusion

/-!
# Tangles of a thickened surface under diffeomorphisms of the surface

A diffeomorphism `f` of surfaces, which need not be orientable, gives the diffeomorphism
`(x, t) ↦ (f x, t)` of the thickened surfaces.  It carries the stated boundary tangles with end
locus `X` to the stated boundary tangles with end locus `f '' X`, and isotopies to isotopies.

## Main statements

* `Skein.IsBandSystem.map_diffeomorph`: a diffeomorphism carries systems of bands to systems of
  bands.
* `Skein.IsTangleParam.map_diffeomorph`: the images of the bands of a tangle form a tangle.
* `Skein.IsStatedTangle.image_diffeomorph`: the image of a stated tangle is a stated tangle.
* `Skein.StatedTangle.IsotopicB.image_diffeomorph`: isotopic tangles have isotopic images.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']

/-- A diffeomorphism carries a system of disjoint bands to a system of disjoint bands. -/
theorem IsBandSystem.map_diffeomorph {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {J' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] (F : M ≃ₘ^∞⟮J, J'⟯ M') {n m : ℕ} {c : Fin n → ℝ × ℝ → M}
    {a : Fin m → ℝ × ℝ → M} (h : IsBandSystem J c a) :
    IsBandSystem J' (fun i => F ∘ c i) (fun k => F ∘ a k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hd (x : M) : Function.Injective (mfderiv J J' F x) :=
    (F.mfderivToContinuousLinearEquiv (by simp) x).injective
  refine ⟨h1.comp_of_injOn F.contMDiff F.injective.injOn (fun x _ => hd x) fun x hx => ?_,
    fun k => F.contMDiff.comp_contMDiffOn (h2 k), fun k p hp => ?_,
    fun k k' p hp p' hp' heq => h4 k k' p hp p' hp' (F.injective heq), fun k p hp =>
      ((F.isLocalDiffeomorph _).isBoundaryPoint_iff (by simp)).symm.trans (h5 k p hp), ?_⟩
  · obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact ((F.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 (h1.2.2.2.2 i s t ht)
  · rw [mfderiv_comp_mfderivWithin p (F.contMDiff.mdifferentiableAt (by simp))
      (((h2 k).mdifferentiableOn (by simp)) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (hd _).comp (h3 k p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff F.injective).2 h6

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  (f : S ≃ₘ^∞⟮I, I'⟯ S') {X : Set S}

/-- A diffeomorphism `f` of surfaces carries a boundary tangle with end locus `X` to a boundary
tangle with end locus `f '' X`. -/
theorem IsTangleParam.map_diffeomorph {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) :
    IsTangleParam I' (f '' X) (fun i => Prod.map f (id : ℝ → ℝ) ∘ c i)
      (fun k => Prod.map f (id : ℝ → ℝ) ∘ a k) := by
  have hends := h.2.1
  refine ⟨h.1.map_diffeomorph (f.prodCongr (.refl 𝓘(ℝ, ℝ) ℝ ∞)), fun k t ht s hs => ?_, h.2.2.1, ?_⟩
  · exact ⟨mem_image_of_mem f (hends k t ht s hs).1, congrArg f (hends k t ht s hs).2⟩
  · rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hh
    have hb (p : S × ℝ) (hp : Prod.map f (id : ℝ → ℝ) p ∈ (I'.prod 𝓘(ℝ, ℝ)).boundary (S' × ℝ)) :
        p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
      (((f.prodCongr (.refl 𝓘(ℝ, ℝ) ℝ ∞)).isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).2 hp
    have hX (p : S × ℝ) (hp : p ∈ bandSystemSet c a)
        (hpb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) : p.1 ∈ X := by
      obtain ⟨k, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hpb
      exact (hends k t ht s hs).1
    have hc (p : S × ℝ) (hp : p.1 ∈ X) :
        connectedComponentIn (f '' X) (f p.1) = f '' connectedComponentIn X p.1 :=
      (f.toHomeomorph.image_connectedComponentIn hp).symm
    rw [h.2.2.2 p hp q hq (hb p hpb) (hb q hqb) ?_ hh]
    have := hc p (hX p hp (hb p hpb)) ▸ hc q (hX q hq (hb q hqb)) ▸ hpq
    exact f.injective.image_injective this

variable {L : Type*}

/-- The image of a stated boundary tangle under a diffeomorphism of surfaces is a stated boundary
tangle. -/
theorem IsStatedTangle.image_diffeomorph {T : Set (S × ℝ) × (L → Set (S × ℝ))}
    (hT : IsStatedTangle I X L T.1 T.2) :
    IsStatedTangle I' (f '' X) L (Skein.tangleImage f T).1 (Skein.tangleImage f T).2 := by
  obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := hT
  obtain rfl : T = (bandSystemSet c a, bandEnds a σ) := Prod.ext hB he
  exact ⟨n, m, _, _, σ, hc.map_diffeomorph f, by rw [tangleImage_bandSystem],
    by rw [tangleImage_bandSystem]⟩

/-- Isotopic stated tangles have isotopic images under a diffeomorphism of surfaces. -/
theorem StatedTangle.IsotopicB.image_diffeomorph {X' : Set S'} (hX : f '' X = X')
    {T T' : StatedTangle I X L} (h : T.IsotopicB T') {U U' : StatedTangle I' X' L}
    (hU : U.1 = tangleImage f T.1) (hU' : U'.1 = tangleImage f T'.1) : U.IsotopicB U' := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, h0, h1⟩ := h
  have hF : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map f (id : ℝ → ℝ)) :=
    f.contMDiff.prodMap contMDiff_id
  refine ⟨n, m, fun u i => Prod.map f (id : ℝ → ℝ) ∘ c u i,
    fun u k => Prod.map f (id : ℝ → ℝ) ∘ a u k, σ,
    ⟨fun i => hF.comp (hsm.1 i), fun k => hF.comp_contMDiffOn (hsm.2 k)⟩,
    fun u hu => hX ▸ (hpar u hu).map_diffeomorph f, ?_, ?_⟩
  · rw [hU, h0, tangleImage_bandSystem]
  · rw [hU', h1, tangleImage_bandSystem]

end Skein
