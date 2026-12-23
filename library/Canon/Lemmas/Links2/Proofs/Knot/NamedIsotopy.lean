import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.OrderedLinkAmbient
import Canon.Lemmas.Checks.Proofs.OrientedLinkEquivalence
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Knot.OrientedAmbientStereographic
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Topology.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Matched

/-!
# Isotopy of links with named components

Two smooth links of `ℝ³` whose components are named are isotopic in the sense of the proofs,
`Canon.Link.IsIsotopicMatching`, when a smooth isotopy of the space carries each component onto the
one with the same name, directions included.  An isotopy by homeomorphisms,
`Knot.OrderedLinkAmbientIsotopic`, relates the same links: a homeomorphism between links may be made
smooth along them.

## Main results

* `Published2.Links.NamedIsotopy.orderedLinkAmbientIsotopic_iff_isotopicB`: for smooth links of
  `ℝ³` isotopy by homeomorphisms is smooth isotopy.
* `Published2.Links.NamedIsotopy.isIsotopicMatching_iff`: links whose components are numbered.
* `Published2.Links.NamedIsotopy.isIsotopicMatching_iff_exists`: any names, several of which may
  belong to one component.
-/

open scoped Manifold ContDiff unitInterval
open Set Metric Real

namespace Published2.Links.NamedIsotopy

variable {n : ℕ}

/-- An isotopy of `ℝ³` by homeomorphisms extends to the 3-sphere. -/
theorem orderedLinkAmbientIsotopic_toSphere
    {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : Knot.OrderedLinkAmbientIsotopic K.toFun K'.toFun) :
    Knot.OrderedLinkAmbientIsotopic K.toSphere.toFun K'.toSphere.toFun := by
  obtain ⟨g, θ, ⟨F⟩, hθ, h⟩ := h
  have hFs : ∀ t, IsHomeomorph fun x => F (t, x) := fun t => F.prop' t
  obtain ⟨H, hH, hHx, hHP⟩ := Knot.exists_sphereFamily_of_euclidean
    (fun t => (hFs t).homeomorph _) F.continuous
  refine ⟨H 1, θ, ⟨⟨⟨⟨fun p => H p.1 p.2, hH⟩, fun x => ?_, fun x => rfl⟩,
    fun t => (H t).isHomeomorph⟩⟩, hθ, fun i t => ?_⟩
  · show H 0 x = x
    by_cases hx : x = Knot.spherePole
    · rw [hx, hHP]
    · obtain ⟨y, rfl⟩ : x ∈ range Knot.stereoInv := by
        rw [Knot.range_stereoInv_eq_compl_pole]; exact hx
      rw [hHx]
      exact congrArg Knot.stereoInv (F.apply_zero y)
  · show H 1 (Knot.stereoInv (K i t)) = Knot.stereoInv (K' i (θ i t))
    rw [hHx]
    exact congrArg Knot.stereoInv ((F.apply_one _).trans (h i t))

/-- Smooth links of the 3-sphere with numbered components that an isotopy of homeomorphisms carries
to each other, with the numbers and the directions of the components, are smoothly isotopic. -/
theorem isotopicB_of_orderedLinkAmbientIsotopic_sphere
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Knot.OrderedLinkAmbientIsotopic K.toFun K'.toFun) : K.IsotopicB K' := by
  obtain ⟨g, θ, hg, hθ, h⟩ := h
  obtain ⟨B⟩ := Knot.Tube.nonempty_sphere K
  obtain ⟨A⟩ := Knot.Tube.nonempty_sphere K'
  obtain ⟨D, η, hη, hD, hDh⟩ := Checks.OrientedLinkEquivalence.exists_diffeomorph B A
    Function.injective_id g hθ h
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast (by simp : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) 0 zero_le_one)
  have hDo := (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves D).2
    ((Knot.homeomorphPreserves_of_isotopicB_refl hg).of_homotopic (m := 2) one_le_two hDh.symm)
  have hs := fun i => Checks.OrientedLinkEquivalence.contDiff_of_comp A (K := K.mapDiffeo D)
    (i := i) (k := i) (hD i)
  have he : K.mapDiffeo D = K'.reparam (fun i => η i) (fun i => (hs i).1) (fun i => (hs i).2) hη :=
    Knot.Link.ext hD
  exact (K.isotopicB_mapDiffeo_sphere D hDo).symm.trans
    (he ▸ (K'.isotopic_reparam _ _ _ _).symm)

/-- **Topological isotopy of smooth links.**  Two smooth links of `ℝ³` with numbered components are
carried to each other by an isotopy of homeomorphisms, with the numbers and the directions of the
components, exactly when they are smoothly isotopic. -/
theorem orderedLinkAmbientIsotopic_iff_isotopicB
    {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    Knot.OrderedLinkAmbientIsotopic K.toFun K'.toFun ↔ K.IsotopicB K' := by
  refine ⟨fun h => Knot.Link.isotopic_of_isotopic_toSphere
    (isotopicB_of_orderedLinkAmbientIsotopic_sphere (orderedLinkAmbientIsotopic_toSphere h)),
    fun h => ?_⟩
  obtain ⟨φ, hφ, -, h0, h1⟩ := Knot.Link.IsotopicB.exists_homeomorph_family h
  refine ⟨φ 1, fun _ => OrderIso.refl ℝ, Homeomorph.isotopic_iff.2
    ⟨⟨fun p => φ p.1 p.2, hφ.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)⟩, fun x => ?_, fun x => ?_, fun t => (φ t).isHomeomorph⟩,
    fun _ _ => rfl, h1⟩
  · simpa using h0 x
  · simp

/-- Links whose components are numbered by `e` and `e'` are isotopic in the sense of the proofs,
each component going to the one with its number, exactly when the numbered links are isotopic. -/
theorem isIsotopicMatching_iff {M M' : Canon.Link} (e : Fin n ≃ Fin M.numComponents)
    (e' : Fin n ≃ Fin M'.numComponents) :
    M.IsIsotopicMatching M' e e' ↔ Knot.OrderedLinkAmbientIsotopic
      (Knot.Link.ofPeriodOne M e).toFun (Knot.Link.ofPeriodOne M' e').toFun := by
  have hc : (2 * π : ℝ) ≠ 0 := by positivity
  rw [orderedLinkAmbientIsotopic_iff_isotopicB]
  constructor
  · rintro ⟨E, ψ, r, h, hE⟩
    refine Knot.Link.isotopicB_ofPeriodOne e' ψ (fun i => r (e i)) fun (i : Fin n) t => ?_
    rw [← hE, ← h]
    exact congrArg (fun s => ψ.toFun 1 (M.curve (e i) s)) (inv_mul_cancel_left₀ hc t)
  · rintro ⟨F, hF, h0, h1⟩
    refine Canon.Link.isIsotopicMatching_of_family (H := fun i u t => F u i (2 * π * t)) (a := 0)
      (b := 1) (fun i => ?_) (fun u _ => ⟨(F u).toPeriodOne, Equiv.refl _, fun i => rfl⟩)
      e (fun i => funext fun t => ?_) e' (fun i => funext fun t => ?_)
    · have h := hF i
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h.contDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
    · rw [h0, Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ hc]
    · rw [h1, Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ hc]

/-- Isotopy of links with named components, where `f` and `g` say which component has a given name:
for some numbering of the second link by the components of the first that agrees with the names, the
numbered links are isotopic. -/
theorem isIsotopicMatching_iff_exists {α : Type*} {M M' : Canon.Link} (f : α → Fin M.numComponents)
    (g : α → Fin M'.numComponents) :
    M.IsIsotopicMatching M' f g ↔ ∃ e : Fin M.numComponents ≃ Fin M'.numComponents,
      (∀ a, e (f a) = g a) ∧ Knot.OrderedLinkAmbientIsotopic
        (Knot.Link.ofPeriodOne M (Equiv.refl _)).toFun (Knot.Link.ofPeriodOne M' e).toFun := by
  simp only [← isIsotopicMatching_iff]
  constructor
  · rintro ⟨e, ψ, r, h, he⟩
    exact ⟨e, he, e, ψ, r, h, fun _ => rfl⟩
  · rintro ⟨e, he, E, ψ, r, h, hE⟩
    exact ⟨E, ψ, r, h, fun a => (hE (f a)).trans (he a)⟩

end Published2.Links.NamedIsotopy
