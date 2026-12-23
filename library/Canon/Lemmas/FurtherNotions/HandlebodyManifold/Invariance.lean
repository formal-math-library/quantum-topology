/-
Total spaces of relative 2-handlebodies with diffeomorphic attaching data.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.IsotopyExtension
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TotalSpace
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Transport

/-!
# Isotopies of the attaching maps do not change the total space

The total space of a relative 2-handlebody depends only on the 4-manifold of its 1-handles and on
the framed link in the boundary of this 4-manifold.  An isotopy of the attaching maps induces a
diffeomorphism of the 4-manifolds of the 1-handles that carries the framed links to each other.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsTotalSpace.map`: a diffeomorphism of the 4-manifolds
  of the 1-handles that carries the framed link of `W` to that of `W'` makes the total space of `W`
  the total space of `W'`.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsIsotopic.exists_isTotalSpace`: the total space of `W`
  is the total space of every isotopic handlebody.
-/

open Set Function Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Handlebody

section Map

variable {s t s' t' : ℕ} {W : Handlebody s t} {W' : Handlebody s' t'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
  {o : Manifold.Orientation (𝓡∂ 4) X} {n : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}
  {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}

/-- A diffeomorphism of the 4-manifolds of the 1-handles that carries the framed links to each other
makes the total space of `W` the total space of `W'`. -/
theorem IsTotalSpace.map (hX : W.IsTotalSpace o T f h)
    (Ψ : W.region.Body ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.region.Body)
    (hΨ : W.region.bodyOrientation.Preserves W'.region.bodyOrientation Ψ)
    (hlink : Ψ '' (W.region.frontFace '' W.link) = W'.region.frontFace '' W'.link) :
    W'.IsTotalSpace o (fun i => Ψ ∘ T i) (f ∘ Ψ.symm) h where
  isHalfTubeFamily := hX.isHalfTubeFamily.map Ψ
  link_eq := by
    rw [← hlink, hX.link_eq]
    ext x
    constructor
    · rintro ⟨_, ⟨i, u, r, hr, rfl⟩, rfl⟩
      exact ⟨i, u, r, hr, rfl⟩
    · rintro ⟨i, u, r, hr, rfl⟩
      exact ⟨_, ⟨i, u, r, hr, rfl⟩, rfl⟩
  isTwoHandleAttachment := hX.isTwoHandleAttachment.map Ψ
  preservesAt y hy := by
    obtain ⟨x, rfl⟩ : ∃ x, Ψ x = y := Ψ.surjective y
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    refine (hΨ x).of_comp_right ?_ (((hX.isTwoHandleAttachment.map Ψ).isLocalDiffeomorphAt _
      hy).mdifferentiableAt hn) (Ψ.contMDiff.mdifferentiable hn x)
    have e : (f ∘ Ψ.symm) ∘ Ψ = f := funext fun b => congrArg f (Ψ.symm_apply_apply b)
    rw [e]
    exact hX.preservesAt x (mt (apply_mem_attachingCircles_iff Ψ).2 hy)

end Map

variable {s t : ℕ} {W W' : Handlebody s t}

/-- An isotopy of the framed link in the front boundary extends to the 4-manifold. -/
theorem exists_diffeomorph_of_isotopicB {L : FramedLink (𝓡 3) W.region.Front}
    (h : W.link.IsotopicB L) : ∃ Φ : W.region.Body ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W.region.Body,
      W.region.bodyOrientation.Preserves W.region.bodyOrientation Φ ∧
      Φ '' (W.region.frontFace '' W.link) = W.region.frontFace '' L := by
  obtain ⟨n, b, hb, hbL⟩ := W.link.exists_bands
  have hbL : (W.link : Set W.region.Front) = bandSet b := hbL
  obtain ⟨G, hG, hband, hG0, hG1⟩ := h.exists_band_family (by simp) hb hbL
  obtain ⟨Φ, hΦ, -, hΦG⟩ := exists_diffeomorph_of_band_family W.region.contMDiff_frontFace
    W.region.injective_frontFace W.region.injective_mfderiv_frontFace
    (fun x => W.region.boundary_body.ge ⟨x, rfl⟩) hG (fun u _ => hband u) isOpen_univ
    fun _ _ _ _ _ _ => mem_univ _
  refine ⟨Φ, hΦ _, ?_⟩
  rw [← hG1, hbL, ← hG0]
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, s, t, ht, rfl⟩, (hΦG i s t ht).symm⟩
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩, hΦG i s t ht⟩

/-- **Isotopies of the attaching maps** induce diffeomorphisms of the 4-manifolds of the
1-handles. -/
theorem IsIsotopic.exists_diffeomorph (h : W.IsIsotopic W') :
    ∃ Φ : W.region.Body ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.region.Body,
      W.region.bodyOrientation.Preserves W'.region.bodyOrientation Φ ∧
      Φ '' (W.region.frontFace '' W.link) = W'.region.frontFace '' W'.link := by
  obtain ⟨F, hF, h1, h2, hW⟩ | ⟨L, hL, rfl⟩ := h
  · exact exists_diffeomorph_of_isFaceIsotopy hF ⟨h1, h2⟩ hW
  · exact exists_diffeomorph_of_isotopicB hL

/-- The total space of a handlebody is the total space of every isotopic handlebody. -/
theorem IsIsotopic.exists_isTotalSpace {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
    {o : Manifold.Orientation (𝓡∂ 4) X} {n : ℕ}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}
    {k : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X} (h : W.IsIsotopic W')
    (hX : W.IsTotalSpace o T f k) :
    ∃ (T' : Fin n → Circle × EuclideanHalfSpace 3 → W'.region.Body) (f' : W'.region.Body → X),
      W'.IsTotalSpace o T' f' k := by
  obtain ⟨Φ, hΦ, hlink⟩ := h.exists_diffeomorph
  exact ⟨_, _, hX.map Φ hΦ hlink⟩

end FurtherNotions.RelativeHandlebody.Handlebody

end
