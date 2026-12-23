/-
A small isotopic translate depends only on the points of the two circles.
-/
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.Reparametrisation
import Canon.Published2.SmallTranslate

/-!
# The points of a small isotopic translate

Whether a circle is a small isotopic translate of another one depends only on the points of the two
circles: a smoothly embedded circle with the same points differs by a diffeomorphism of the circle,
which changes the signs of both crossings or of neither.

## Main results

* `Published2.IsSmallTranslate.of_range_eq`: other parametrisations of the two circles.
-/

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace Published2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Small translates and parametrisations.**  If `c'` is a small isotopic translate of `c`, then
so is every smoothly embedded circle with the points of `c'` of every one with the points of
`c`. -/
theorem IsSmallTranslate.of_range_eq {avoid : Set S} {c c' d d' : Circle → S}
    (h : IsSmallTranslate avoid c c') (hd : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ d)
    (hd' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ d') (hr : range d = range c)
    (hr' : range d' = range c') : IsSmallTranslate avoid d d' := by
  obtain ⟨hc, hc'⟩ := h.isSmoothEmbedding
  obtain ⟨F, hF, h0, h1, hE⟩ := h.isotopic
  obtain ⟨p, q, hpq, hp, hq⟩ := h.crossings
  -- the changes of parameter
  obtain ⟨ε, hε, hv⟩ := FloerTheory.MirrorDegree.exists_sign_velocity hc hd hr
  obtain ⟨ε', hε', hv'⟩ := FloerTheory.MirrorDegree.exists_sign_velocity hc' hd' hr'
  choose t r ht hr₁ hv using hv
  choose t' r' ht' hr₁' hv' using hv'
  have hsign : ∀ x : Circle × Circle, crossingSign d d' x.1 x.2 =
      ((ε * ε' : SignType) : ℤ) * crossingSign c c' (t x.1) (t' x.2) := fun x => by
    rw [crossingSign, crossingSign, hv, hv', map_mul, Complex.conj_ofReal,
      mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.im_ofReal_mul, sign_mul, sign_mul, hr₁,
      hr₁', ← SignType.coe_mul]
  have hbij : ∀ {a b : Circle → S} {u : Circle → Circle},
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a → Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b →
      range b = range a → (∀ s, b s = a (u s)) → Function.Bijective u := fun {a b u} ha hb hab hu =>
    ⟨fun s s' hs => hb.isEmbedding.injective (by rw [hu, hu, hs]), fun s => by
      obtain ⟨s', hs'⟩ := hab.ge (mem_range_self s)
      exact ⟨s', ha.isEmbedding.injective ((hu s').symm.trans hs')⟩⟩
  have hT := (hbij hc hd hr ht).prodMap (hbij hc' hd' hr' ht')
  obtain ⟨p, rfl⟩ := hT.surjective p
  obtain ⟨q, rfl⟩ := hT.surjective q
  have hset : {x : Circle × Circle | d x.1 = d' x.2} = {p, q} := by
    rw [← preimage_image_eq {p, q} hT.injective, image_pair, ← hpq]
    ext x
    simp [ht, ht']
  have hp₁ := hsign p
  have hq₁ := hsign q
  simp only [Prod.map_fst, Prod.map_snd] at hp hq
  rw [hp] at hp₁
  rw [hq] at hq₁
  refine ⟨⟨hd, hd'⟩, ⟨F, hF, h0.trans ?_, h1.trans ?_, hE⟩, ?_⟩
  · exact congrArg range (funext fun _ => hr.symm)
  · exact congrArg range (funext fun _ => hr'.symm)
  · have hεε : ε * ε' = 1 ∨ ε * ε' = -1 := by
      revert hε hε'
      cases ε <;> cases ε' <;> decide
    rcases hεε with he | he
    · exact ⟨p, q, hset, by simpa [he] using hp₁, by simpa [he] using hq₁⟩
    · exact ⟨q, p, hset.trans (pair_comm p q), by simpa [he] using hq₁, by simpa [he] using hp₁⟩

end Published2
