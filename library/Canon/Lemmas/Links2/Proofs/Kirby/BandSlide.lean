/-
Handle slides along a band.
-/
import Canon.Lemmas.Links2.Proofs.Kirby.OrientedSlide

/-!
# Handle slides along a band

The proofs on surgery slide one component of a framed link of `ℝ³` over another along a band that is
flat in a chart, `Canon.SpatialFramedLink.IsBandSlide`; the framings are vector fields.  Officially
this is the handle slide `Kirby.IsHandleSlide` of framed links of the 3-sphere whose framings are
integers.

## Main results

* `Published2.Links.KirbyMoves.exists_isHandleSlide_of_isBandSlide`: a slide along a band is an
  official handle slide, up to an isotopy of the new link.
* `Published2.Links.KirbyMoves.exists_isHandleSlide_iff_isBandSlide`: up to isotopy, the official
  handle slides are the slides along a band.
-/

open scoped Manifold ContDiff
open Canon Function Metric
open Published2.Links.SpatialFramedLink (sphereLink)

noncomputable section

namespace Published2.Links.KirbyMoves

open Published2.KirbyMoves

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {k l m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 m} {L' : Knot.IntFramedLink (𝓡 3) S3 n}

/-- After a reversal of the component that slides, the new component runs along it. -/
private theorem exists_isOrientedHandleSlide {e : Fin m ≃ Fin n} {i j : Fin m}
    (h : Kirby.IsHandleSlideAt e i j L L') :
    ∃ δ : Fin m → Bool, IsOrientedHandleSlide e i j ⟨L.toLink.reorient δ, L.framing⟩ L' := by
  obtain ⟨hij, hkeep, ε, T, b, hT, hmiss, htube, hsum, hleft, hright, hf⟩ := h
  let δ : Fin m → Bool := update (fun _ => false) i (ε i)
  have hδ : (L.toLink.reorient δ).component i = (L.toLink.reorient ε).component i :=
    Knot.Link.ext fun _ t => congrArg (fun b => L.toLink i (Knot.Link.flip b t)) (update_self ..)
  refine ⟨δ, L', ⟨hij, fun k hk => ⟨?_, (hkeep k hk).2⟩, fun k => xor (δ k) (ε k), ?_⟩, ?_, .refl _,
    rfl⟩
  · funext t
    have hδk : δ k = false := update_of_ne hk _ _
    change L'.toLink (e k) t = L.toLink k (Knot.Link.flip (δ k) t)
    rw [(hkeep k hk).1, hδk]
    rfl
  · rw [Knot.Link.reorient_reorient_xor]
    refine ⟨T, b, hT, ?_, htube, hsum, hleft, hright, hf⟩
    rintro p hp k hk ⟨t, ht⟩
    exact hmiss p hp k hk ⟨Knot.Link.flip (δ k) t, ht⟩
  · rwa [hδ]

/-- The two links of a handle slide may be moved by isotopies, if one is allowed after the slide. -/
theorem exists_isHandleSlide_of_isotopicB {L₁ : Knot.IntFramedLink (𝓡 3) S3 k}
    {L₂ : Knot.IntFramedLink (𝓡 3) S3 l} (h₁ : L₁.IsotopicB L) (h : Kirby.IsHandleSlide L L')
    (h₂ : L'.IsotopicB L₂) :
    ∃ N : Knot.IntFramedLink (𝓡 3) S3 l, Kirby.IsHandleSlide L₁ N ∧ N.IsotopicB L₂ := by
  obtain rfl : l = n := by simpa using Fintype.card_congr h₂.choose
  obtain ⟨e, i, j, h⟩ := h
  obtain ⟨δ, h⟩ := exists_isOrientedHandleSlide h
  have hδ : L.IsotopicB ⟨L.toLink.reorient δ, L.framing⟩ :=
    ⟨Equiv.refl _, δ, .refl _, fun _ => rfl⟩
  obtain ⟨c, ε, hiso, hf⟩ := h₁.trans hδ
  have hL₁ : (⟨(((L₁.toLink.sublink c.toEmbedding).reorient ε).reorient ε).sublink
      c.symm.toEmbedding, L.framing ∘ c.symm⟩ : Knot.IntFramedLink (𝓡 3) S3 k) = L₁ := by
    refine congrArg₂ Knot.IntFramedLink.mk (Knot.Link.ext fun a t => ?_)
      (funext fun a => (hf _).trans (congrArg L₁.framing (c.apply_symm_apply a)))
    exact congrArg₂ L₁.toLink (c.apply_symm_apply a) (Knot.Link.flip_flip _ t)
  obtain ⟨N, hN, -, hiso', hf'⟩ := isOrientedHandleSlide_sublink (isOrientedHandleSlide_reorient
    (isOrientedHandleSlide_of_isotopicB_left
      (L₁ := ⟨(L₁.toLink.sublink c.toEmbedding).reorient ε, L.framing⟩) hiso rfl h) ε) c.symm
    (Equiv.refl _)
  have hN' : N.IsotopicB L' := ⟨Equiv.refl _, ε ∘ e.symm, (hiso'.reorient _).trans
    (.of_eq (Knot.Link.ext fun a t => congrArg (L'.toLink a) (Knot.Link.flip_flip _ t))),
    fun j => (congrFun hf' j).symm⟩
  exact ⟨N, ⟨_, _, _, hL₁ ▸ hN⟩, hN'.trans h₂⟩

variable {A B : SpatialFramedLink}

/-- **A slide along a band is a handle slide** of the framed links of the 3-sphere, up to an isotopy
of the new link. -/
theorem exists_isHandleSlide_of_isBandSlide (h : A.IsBandSlide B) :
    ∃ N : Knot.IntFramedLink (𝓡 3) S3 B.numComponents, Kirby.IsHandleSlide (sphereLink A) N ∧
      N.IsotopicB (sphereLink B) := by
  obtain ⟨e, i, j, ε, φ, h⟩ := h
  obtain ⟨L, eA, D, c, d, M, f, r, r', hc, hd, ha, hva, hb, hvb, hM, hAL, hBM, -, -⟩ :=
    h.exists_sumLink_via
  obtain ⟨N, M', g, f', hLN, hMM', h⟩ :=
    SpatialFramedLink.exists_isHandleSlide_of_isSumLink hM hc hd ha hva hb hvb
  have iso {F G : SpatialFramedLink} {m n : ℕ} (a : Fin m ≃ Fin F.numComponents)
      (b : Fin n ≃ Fin G.numComponents) :=
    Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere a b
  exact exists_isHandleSlide_of_isotopicB
    (((iso (Equiv.refl _) (Equiv.refl _)).1 ⟨r, eA, hAL⟩).trans ((iso _ g).1 hLN)) h
    (((iso (Equiv.refl _) f').1 hMM').symm.trans ((iso (Equiv.refl _) _).1 ⟨r', _, hBM⟩).symm)

/-- **The handle slides are the slides along a band**, up to isotopy: a framed link `L'` of the
3-sphere is isotopic to one that arises from the framed link `L` by an official handle slide exactly
when the two are isotopic to framed links of `ℝ³` of which the second arises from the first by a
slide along a band. -/
theorem exists_isHandleSlide_iff_isBandSlide :
    (∃ N : Knot.IntFramedLink (𝓡 3) S3 n, Kirby.IsHandleSlide L N ∧ N.IsotopicB L') ↔
      ∃ A B : SpatialFramedLink, L.IsotopicB (sphereLink A) ∧ A.IsBandSlide B ∧
        (sphereLink B).IsotopicB L' := by
  constructor
  · rintro ⟨N, ⟨e, i, j, h⟩, hN⟩
    obtain ⟨δ, A, B, a, b, -, hA, hAf, hB, hBf, w, φ, hAB, -⟩ := h.exists_isOrientedBandSlide
    have hLA : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a).toSphere :=
      ⟨Equiv.refl _, update (fun _ => false) i δ, hA, fun k => (hAf k).symm⟩
    have hLB : N.IsotopicB (Knot.IntFramedLink.ofPeriodOne B b).toSphere :=
      Knot.IntFramedLink.isotopicB_of_toLink hB fun k => (hBf k).symm
    exact ⟨A, B, Kirby.isotopicB_numbering hLA (Equiv.refl _), ⟨_, _, _, w, φ, hAB⟩,
      (Kirby.isotopicB_numbering hLB (Equiv.refl _)).symm.trans hN⟩
  · rintro ⟨A, B, hA, hAB, hB⟩
    obtain ⟨N, h, hN⟩ := exists_isHandleSlide_of_isBandSlide hAB
    exact exists_isHandleSlide_of_isotopicB hA h (hN.trans hB)

end Published2.Links.KirbyMoves
