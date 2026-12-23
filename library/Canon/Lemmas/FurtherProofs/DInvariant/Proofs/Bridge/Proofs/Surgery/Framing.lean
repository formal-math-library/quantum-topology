import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.Surgery.LayeredWord
import Canon.Knot.IntFramed
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surgery.VectorFramed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.Sphere
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# Framed links with integers and framed links with a vector field of period one

A framed link `Canon.SpatialFramedLink` gives the integer-framed link
`FurtherProofs.DInvariant.Knot.IntFramedLink.ofPeriodOne` of its framing numbers. Every
integer-framed link of `ℝ³` arises in this way, and every one of the 3-sphere up to isotopy;
unoriented isotopy of the framed links is isotopy of the integer-framed links, in space and in the
sphere. The linking matrices, and their numbers of positive and of negative eigenvalues, agree. -/

noncomputable section

open scoped Manifold ContDiff

open Real Set Function Metric

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

open FurtherProofs.DInvariant

namespace IntFramedLink

open _root_.Knot.IntFramedLink

variable {m n : ℕ}

/-- A framed link of period one as a link of period `2π` with integer framings, its components
numbered by an equivalence: the framing of a component is its framing number. -/
def ofPeriodOne (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents) :
    IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n where
  toLink := Link.ofPeriodOne F.toLink e
  framing i := F.framingNumber (e i)

/-- The link of a framed link read off one of period one. -/
@[simp] theorem ofPeriodOne_toLink (F : Canon.SpatialFramedLink)
    (e : Fin n ≃ Fin F.numComponents) :
    (ofPeriodOne F e).toLink = Link.ofPeriodOne F.toLink e := rfl

/-- Its framings are the framing numbers. -/
@[simp] theorem ofPeriodOne_framing (F : Canon.SpatialFramedLink)
    (e : Fin n ≃ Fin F.numComponents) (i : Fin n) :
    (ofPeriodOne F e).framing i = F.framingNumber (e i) := rfl

/-- Framed links of space are isotopic in the sphere exactly when they are isotopic in space. -/
theorem isotopicB_toSphere {L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    L.toSphere.IsotopicB L'.toSphere ↔ L.IsotopicB L' := by
  constructor
  · rintro ⟨e, ε, h, hf⟩
    refine ⟨e, ε, Link.isotopic_toSphere_iff.1 ?_, hf⟩
    rw [Link.toSphere_reorient, Link.toSphere_sublink]
    exact h
  · rintro ⟨e, ε, h, hf⟩
    have h' := Link.IsotopicB.toSphere h
    rw [Link.toSphere_reorient, Link.toSphere_sublink] at h'
    exact ⟨e, ε, h', hf⟩

/-- Unoriented isotopic framed links of period one give isotopic integer-framed links, whatever
the numberings of their components. -/
theorem isotopicB_of_isIsotopicUnoriented {F G : Canon.SpatialFramedLink}
    (h : F.IsIsotopicUnoriented G) (a : Fin m ≃ Fin F.numComponents)
    (b : Fin n ≃ Fin G.numComponents) : (ofPeriodOne F a).IsotopicB (ofPeriodOne G b) := by
  obtain ⟨(r : Fin F.numComponents → Bool), e, he⟩ := h
  let e' : Fin n ≃ Fin m := b.trans ((e : Fin F.numComponents ≃ _).symm.trans a.symm)
  refine ⟨e', fun j => r (a (e' j)), ?_, fun j => ?_⟩
  · have h1 := ((FramedLink.isotopicB_ofPeriodOneFramed
        (n := m) he a).toLink).sublink e'.toEmbedding
    have eL : ((ofPeriodOne F a).toLink.sublink e'.toEmbedding).reorient (fun j => r (a (e' j))) =
        (FramedLink.ofPeriodOneFramed (n := m) (F.reverseComponents r) a).toLink.sublink
          e'.toEmbedding := by
      refine Link.ext fun j t => ?_
      show F.curve (a (e' j)) ((2 * π)⁻¹ * Link.flip (r (a (e' j))) t) =
        if r (a (e' j)) then F.curve (a (e' j)) (-((2 * π)⁻¹ * t))
          else F.curve (a (e' j)) ((2 * π)⁻¹ * t)
      cases r (a (e' j)) <;> simp [Link.flip]
    have eR : (ofPeriodOne G b).toLink =
        (FramedLink.ofPeriodOneFramed G (a.trans e)).toLink.sublink e'.toEmbedding := by
      refine Link.ext fun j t => ?_
      have h2 : e (a (e' j)) = b j :=
        (congrArg e (a.apply_symm_apply _)).trans (e.apply_symm_apply (b j))
      show G.curve (b j) ((2 * π)⁻¹ * t) = G.curve (e (a (e' j))) ((2 * π)⁻¹ * t)
      rw [h2]
    rw [eL, eR]
    exact h1
  · obtain ⟨ψ, g, H, K⟩ := he
    have h1 := Canon.SpatialFramedLink.framingNumber_eq_of_isotopy e ψ g H K (a (e' j))
    have h2 : e (a (e' j)) = b j :=
      (congrArg e (a.apply_symm_apply _)).trans (e.apply_symm_apply (b j))
    rw [h2, Canon.SpatialFramedLink.framingNumber_reverseComponents] at h1
    exact h1

/-- Framed links of period one with isotopic integer-framed links are unoriented isotopic. -/
theorem isIsotopicUnoriented_of_isotopicB {F G : Canon.SpatialFramedLink}
    {a : Fin m ≃ Fin F.numComponents} {b : Fin n ≃ Fin G.numComponents}
    (h : (ofPeriodOne F a).IsotopicB (ofPeriodOne G b)) : F.IsIsotopicUnoriented G := by
  obtain ⟨e, ε, ⟨Φ, hΦ, h0, h1⟩, hf⟩ := h
  let e₀ : Fin F.numComponents ≃ Fin G.numComponents := (a.symm.trans e.symm).trans b
  let r : Fin F.numComponents → Bool := fun k => ε (e.symm (a.symm k))
  have hH : ∀ i, ContDiff ℝ ∞ (uncurry fun u t => Φ u i (2 * π * t)) := fun i => by
    have h := hΦ i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hfam : ∀ u ∈ uIcc (0 : ℝ) 1, ∃ (M : Canon.Link) (c : Fin n ≃ Fin M.numComponents),
      ∀ i, M.curve (c i) = fun t => Φ u i (2 * π * t) :=
    fun u _ => ⟨(Φ u).toPeriodOne, Equiv.refl (Fin n), fun i => rfl⟩
  obtain ⟨ψ, hψ⟩ := Canon.Link.exists_ambientIsotopy_of_family
    (H := fun i u t => Φ u i (2 * π * t)) hH (a := 0) (b := 1) hfam
  refine ⟨r, e₀, Canon.SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
    (F := F.reverseComponents r) e₀ ψ (fun _ => .id) (fun (k : Fin F.numComponents) t => ?_)
    fun (k : Fin F.numComponents) => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, a (e j) = k := ⟨e.symm (a.symm k), by simp⟩
    have hr : r (a (e j)) = ε j := by simp [r]
    have he₀ : e₀ (a (e j)) = b j := by simp [e₀]
    show ψ.toFun 1 (if r (a (e j)) then F.curve (a (e j)) (-t) else F.curve (a (e j)) t) =
      G.curve (e₀ (a (e j))) t
    have := hψ j t
    rw [h0, h1] at this
    rw [hr, he₀]
    have hs : ∀ s : ℝ, (2 * π)⁻¹ * (2 * π * s) = s := fun s =>
      inv_mul_cancel_left₀ (by positivity) s
    convert this using 2
    · show _ = F.curve (a (e j)) ((2 * π)⁻¹ * Link.flip (ε j) (2 * π * t))
      cases ε j <;> simp only [Link.flip, cond_true, cond_false, Bool.false_eq_true, if_false,
        if_true, mul_neg, hs]
    · rw [ofPeriodOne_toLink, Link.ofPeriodOne_apply, hs]
  · obtain ⟨j, rfl⟩ : ∃ j, a (e j) = k := ⟨e.symm (a.symm k), by simp⟩
    have he₀ : e₀ (a (e j)) = b j := by simp [e₀]
    refine (congrArg G.framingNumber he₀).trans ((hf j).trans ?_)
    exact (Canon.SpatialFramedLink.framingNumber_reverseComponents F r (a (e j))).symm

/-- **Unoriented isotopy of framed links of period one is isotopy of their integer-framed
links.** -/
theorem isIsotopicUnoriented_iff_isotopicB {F G : Canon.SpatialFramedLink}
    (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents) :
    F.IsIsotopicUnoriented G ↔ (ofPeriodOne F a).IsotopicB (ofPeriodOne G b) :=
  ⟨fun h => isotopicB_of_isIsotopicUnoriented h a b, isIsotopicUnoriented_of_isotopicB⟩

/-- Unoriented isotopy of framed links of period one is isotopy of their integer-framed links
seen in the 3-sphere. -/
theorem isIsotopicUnoriented_iff_isotopicB_toSphere {F G : Canon.SpatialFramedLink}
    (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents) :
    F.IsIsotopicUnoriented G ↔
      (ofPeriodOne F a).toSphere.IsotopicB (ofPeriodOne G b).toSphere :=
  (isIsotopicUnoriented_iff_isotopicB a b).trans isotopicB_toSphere.symm

end IntFramedLink

end FurtherProofs.DInvariant.Knot
