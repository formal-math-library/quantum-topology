import Canon.Lemmas.FurtherTheory.SphereLinkValue.ClosedTangles
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Tangle.SkeletonLink
import Canon.Lyubashenko.SphereLink

/-!
# The framed links of space that present a link of the sphere

Two framed links of space that present one framed link of the sphere are isotopic, as framed
links, when some components of both are reversed.

## Main definitions and results

* `FurtherTheory.reorient`: a framed link with some components reversed.
* `FurtherTheory.exists_isotopicB_of_presentsSphereLink`
-/

open scoped Manifold ContDiff Topology
open Set Metric Knot TangleB

namespace FurtherTheory

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The field of a framed link is not tangent to a component run backwards. -/
theorem not_tangent_comp_flip (K : Knot.FramedLink F n) (i : Fin n) (t c : ℝ) : ∀ b : Bool,
    K.framing i (Link.flip b t) ≠ c • deriv (fun t => K.toFun i (Link.flip b t)) t
  | false => K.not_tangent i t c
  | true => fun h => K.not_tangent i (-t) (-c) (h.trans (by
      show c • deriv (fun t => K.toFun i (-t)) t = _
      rw [deriv_comp_neg, smul_neg, neg_smul]))

/-- The framed link `K` with the components `i` for which `ε i` is true run backwards. -/
noncomputable def reorient (K : Knot.FramedLink F n) (ε : Fin n → Bool) : Knot.FramedLink F n :=
  Knot.FramedLink.withFraming (K.toLink.reorient ε) (fun i t => K.framing i (Link.flip (ε i) t))
    (fun i => (K.contDiff_framing i).comp (Link.contMDiff_flip (ε i)).contDiff)
    (fun i t => by
      cases h : ε i
      · exact K.periodic_framing i t
      · show K.framing i (-(t + 2 * Real.pi)) = K.framing i (-t)
        rw [neg_add, ← sub_eq_add_neg]
        exact (K.periodic_framing i).sub_eq (-t))
    fun i t c => not_tangent_comp_flip K i t c (ε i)

/-- Reversing components does not change the Gauss linking integrals of the components with their
push-offs. -/
theorem linkingIntegral_pushoff_reorient (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (ε : Fin n → Bool) (i : Fin n) (δ : ℝ) :
    linkingIntegral ((reorient K ε).toFun i) ((reorient K ε).pushoff i δ) =
      linkingIntegral (K.toFun i) (K.pushoff i δ) := by
  refine (linkingIntegral_comp_cond (K.toLink.periodic i) (K.periodic_pushoff i δ) (ε i)
    (ε i)).trans ?_
  cases ε i <;> simp

/-- The self-linking numbers of the components as Gauss linking integrals. -/
theorem eventually_linkingIntegral_eq {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    {f : Fin n → ℤ} (h : ∀ i, (K.component i).IsSelfLinkingNumber (f i)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i,
      linkingIntegral (K.toFun i) (K.pushoff i δ) = 4 * Real.pi * f i := by
  refine Filter.eventually_all.2 fun i => ?_
  obtain ⟨δ₀, h₀, hi⟩ := h i
  refine Filter.mem_of_superset (Ioc_mem_nhdsGT h₀) fun δ hδ => ?_
  obtain ⟨P, hP0, hP1, hz⟩ := hi δ hδ.1 hδ.2
  have e := P.linkingIntegral_eq_four_pi_mul_linkingNumber (i := 0) (j := 1) (by decide)
  rw [hP0, hP1, hz] at e
  exact e

/-- An isotopy of framed links is carried along by an affine map. -/
theorem isotopicB_affineImage {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K K' : Knot.FramedLink F n} (h : K.IsotopicB K') (e : F ≃L[ℝ] G) (b : G) :
    (affineImage K e b).IsotopicB (affineImage K' e b) := by
  obtain ⟨H, h1, h2, rfl, rfl⟩ := h
  exact ⟨fun u => affineImage (H u) e b, fun i => (e.contDiff.comp (h1 i)).add contDiff_const,
    fun i => e.contDiff.comp (h2 i), rfl, rfl⟩

/-- **Framed links of space that present one framed link of the sphere are isotopic when some
components of both are reversed.** -/
theorem exists_isotopicB_of_presentsSphereLink {K₁ K₂ : Knot.FramedLink (ℝ × ℝ × ℝ) n}
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h₁ : K₁.PresentsSphereLink L) (h₂ : K₂.PresentsSphereLink L) :
    ∃ (σ₁ σ₂ : Equiv.Perm (Fin n)) (ε₁ ε₂ : Fin n → Bool),
      (reorient (K₁.reindex σ₁) ε₁).IsotopicB (reorient (K₂.reindex σ₂) ε₂) := by
  obtain ⟨K₁', f₁, hc₁, hv₁, hf₁, σ₁, ε₁, hi₁, he₁⟩ := h₁
  obtain ⟨K₂', f₂, hc₂, hv₂, hf₂, σ₂, ε₂, hi₂, he₂⟩ := h₂
  have key : (reorient (K₁'.reindex σ₁) ε₁).IsotopicB (reorient (K₂'.reindex σ₂) ε₂) := by
    refine Knot.FramedLink.isotopic_iff_toLink_and_linkingIntegral_eq.2
      ⟨Link.isotopic_toSphere_iff.1 (hi₁.trans hi₂.symm), ?_⟩
    obtain ⟨δ₀, h₀, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      ((eventually_linkingIntegral_eq hf₁).and (eventually_linkingIntegral_eq hf₂))
    refine ⟨δ₀, h₀, fun δ h h' i => ?_⟩
    rw [linkingIntegral_pushoff_reorient, linkingIntegral_pushoff_reorient]
    exact ((hδ ⟨h, h'⟩).1 (σ₁ i)).trans ((congrArg (fun z : ℤ => 4 * Real.pi * (z : ℝ))
      ((he₁ i).symm.trans (he₂ i))).trans ((hδ ⟨h, h'⟩).2 (σ₂ i)).symm)
  have back : ∀ (K : Knot.FramedLink (ℝ × ℝ × ℝ) n)
      (K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (σ : Equiv.Perm (Fin n))
      (ε : Fin n → Bool),
      (∀ i t, K'.toFun i t = !₂[(K.toFun i t).1, (K.toFun i t).2.1, (K.toFun i t).2.2]) →
      (∀ i t, K'.framing i t = !₂[(K.framing i t).1, (K.framing i t).2.1, (K.framing i t).2.2]) →
      affineImage (reorient (K'.reindex σ) ε) tripleOfEuclid 0 = reorient (K.reindex σ) ε := by
    intro K K' σ ε hc hv
    refine Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_
    · refine (add_zero _).trans ((congrArg tripleOfEuclid (hc _ _)).trans ?_)
      rw [tripleOfEuclid_vec]
      rfl
    · refine (congrArg tripleOfEuclid (hv _ _)).trans ?_
      rw [tripleOfEuclid_vec]
      rfl
  refine ⟨σ₁, σ₂, ε₁, ε₂, ?_⟩
  rw [← back K₁ K₁' σ₁ ε₁ hc₁ hv₁, ← back K₂ K₂' σ₂ ε₂ hc₂ hv₂]
  exact isotopicB_affineImage key _ _

end FurtherTheory
