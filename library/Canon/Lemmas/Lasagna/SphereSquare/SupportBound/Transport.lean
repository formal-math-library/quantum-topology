/-
Vanishing of the homology of a link shown by a framed link, from a plane record.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Lasagna.ShellLaw
import Canon.Lemmas.Lasagna.SphereSquare.NormalForm
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.Isotopy

/-!
# The homology of a shown link

A link of the sphere that is shown by a framed link `Lf` has, in a theory of `gl₂`
Khovanov–Rozansky homology, the group of any plane record of a downward framed representative of
`Lf`: transport along the diffeomorphism, along the framed isotopy, and the isomorphism of the
theory.

## Main results

* `Lasagna.SphereSquare.IsShownBy.exists_preserves_isMappedTo`: a shown link is carried to the
  image of every framed link isotopic to the one showing it.
* `Lasagna.SphereSquare.IsShownBy.subsingleton_space`: if the Khovanov group of a plane record of
  a downward framed representative vanishes, so does that of the shown link.
-/

open scoped Manifold ContDiff TensorProduct
open Metric

noncomputable section

namespace Lasagna.SphereSquare

variable {n : ℕ}

/-- The mirror images of isotopic framed links are isotopic. -/
private theorem isotopicB_mapEquiv {M M' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : M.IsotopicB M') (e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (M.mapEquiv e).IsotopicB (M'.mapEquiv e) := by
  obtain ⟨G, hG, hG', rfl, rfl⟩ := h
  exact ⟨fun u => (G u).mapEquiv e, fun i => e.contDiff.comp (hG i),
    fun i => e.contDiff.comp (hG' i), rfl, rfl⟩

/-- A link shown by `Lf` is carried, by an orientation-preserving diffeomorphism, to the image of
the mirror of every framed link isotopic to `Lf`. -/
theorem IsShownBy.exists_preserves_isMappedTo {K : SphereLink}
    {Lf M : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hK : IsShownBy K Lf) (h : Lf.IsotopicB M) {K₁ : SphereLink}
    (hK₁ : IsSphereImage K₁ (M.mapEquiv Knot.mirrorMap)) :
    ∃ (g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (K₀ : SphereLink),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g' ∧
      K.IsMappedTo g K₀ ∧ K₀.IsMappedTo g' K₁ := by
  obtain ⟨g, K₀, hg, hgK, ht, hf⟩ := hK
  have hK₀ : IsSphereImage K₀ (Lf.mapEquiv Knot.mirrorMap) := by
    refine ⟨?_, hf⟩
    simp only [toSphere_velocity] at ht
    exact ht
  obtain ⟨g', hg', hgK'⟩ := hK₀.exists_preserves_isMappedTo hK₁ (isotopicB_mapEquiv h _)
  exact ⟨g, g', K₀, hg, hg', hgK, hgK'⟩

/-- The image of the mirror of a downward framed link is the vertical mirror of its link, in
whatever numbering of the components. -/
theorem isVerticalMirror_of_isSphereImage {m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {M : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (σ : Fin m ≃ Fin n)
    (hM : ∀ i t, M.toFun (σ i) t = L i t ∧
      M.framing (σ i) t = -EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    {K : SphereLink} (hK : IsSphereImage K (M.mapEquiv Knot.mirrorMap)) :
    IsVerticalMirror K L := by
  have hfun : ∀ i, (M.mapEquiv Knot.mirrorMap).toFun (σ i) = L.mirror i := fun i =>
    funext fun t => congrArg Knot.mirrorMap (hM i t).1
  have hfr : ∀ i t, (M.mapEquiv Knot.mirrorMap).framing (σ i) t =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := fun i t => by
    rw [Knot.FramedLink.mapEquiv_framing, (hM i t).2, Knot.mirrorMap_apply]
    ext j
    fin_cases j <;> simp
  constructor
  · rw [hK.1]
    simp only [toSphere_velocity]
    refine Set.ext fun v => ⟨?_, ?_⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      obtain ⟨i, rfl⟩ := σ.surjective i
      exact ⟨i, t, a, ha, by rw [hfun]⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨σ i, t, a, ha, by rw [hfun]⟩
  · rw [hK.2]
    refine Set.ext fun v => ⟨?_, ?_⟩
    · rintro ⟨i, t, rfl⟩
      obtain ⟨i, rfl⟩ := σ.surjective i
      exact ⟨i, t, by rw [hfun, hfr]⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨σ i, t, by rw [hfun, hfr]⟩

/-- **The homology of a shown link vanishes with the group of a plane record.**  Let `K` be shown
by `Lf`, let `Lf` be isotopic to the framed link `G` whose link is the link of the frame `F` of
the plane record `D` and whose field points down.  If the group of `D` in the bidegree `p`
vanishes, so does the part of bidegree `p` of `K`. -/
theorem IsShownBy.subsingleton_space {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) {K : SphereLink} {Lf G : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hK : IsShownBy K Lf)
    (hiso : Lf.IsotopicB G) {D : BarNatan.OrientedTangleDiagram []} {F : Knot.Frame D.toCode}
    (hF : D.IsPlaneRecord F) (σ : Fin F.n ≃ Fin n)
    (hG : ∀ i t, G.toFun (σ i) t = F.link i t ∧
      G.framing (σ i) t = -EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    {p : ℤ × ℤ} (h : ∀ so : StateOrders, khRTwoPart so D p = ⊥) :
    Subsingleton (A.space K p) := by
  obtain ⟨K₁, hK₁⟩ := exists_isSphereImage (G.mapEquiv Knot.mirrorMap)
  obtain ⟨g, g', K₀, hg, hg', hgK, hgK'⟩ := hK.exists_preserves_isMappedTo hiso hK₁
  let so : StateOrders := fun Z => LinearOrder.lift'
    (Fintype.equivFin (Fin Z.numCrossings → Bool)) (Equiv.injective _)
  obtain ⟨e, -⟩ := hA.shellLaw so
  have hv := isVerticalMirror_of_isSphereImage σ hG hK₁
  have : Subsingleton ((khRTwoPart so D p).baseChange k) := by
    rw [h so, Submodule.baseChange_bot]
    infer_instance
  exact ((A.transport g hg K K₀ hgK p).trans ((A.transport g' hg' K₀ K₁ hgK' p).trans
    (e D F hF K₁ hv p))).toEquiv.subsingleton

end Lasagna.SphereSquare
