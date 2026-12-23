/-
The limit set of a discrete group beside two invariant regions.
-/
import Canon.Hyperbolic.LimitSet
import Canon.Lemmas.Kleinian.Uniformisation.Cocompact
import Canon.Lemmas.Kleinian.Uniformisation.Dynamics
import Canon.Lemmas.Kleinian.Uniformisation.JordanSphere
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps

/-!
# The limit set beside two invariant regions

A discrete subgroup of `PSL(2, ℂ)` that keeps two open regions of the sphere, with a compact set of
the first meeting all its orbits there and the frontier of the first as what the two leave, has
that frontier as limit set.  When the regions are the images of the two halves of the sphere under
a homeomorphism, the limit set is the image of the completed real line, a Jordan curve.

## Main results

* `Kleinian.Uniformisation.pslLimitSet_eq_frontier`: the limit set is the frontier.
* `Kleinian.Uniformisation.pslLimitSet_eq_image_realCircle`: the case of images of the halves.
-/

open Set Filter Topology Hyperbolic OnePoint Complex
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Uniformisation

/-- The matrices over a discrete subgroup of `PSL(2, ℂ)` form a discrete subgroup. -/
theorem discreteTopology_comap_coe {G : Subgroup PSL(2, ℂ)} (hG : DiscreteTopology G) :
    DiscreteTopology (G.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))) := by
  obtain ⟨U, hU, hU1⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set G))
  refine discreteTopology_of_isOpen_singleton_one (isOpen_induced_iff.2
    ⟨QuotientGroup.mk ⁻¹' U ∩ {-1}ᶜ,
      (hU.preimage continuous_quot_mk).inter isClosed_singleton.isOpen_compl,
      Set.ext fun γ => ⟨?_, ?_⟩⟩)
  · rintro ⟨hγU, hγ⟩
    have h1 : (⟨_, γ.2⟩ : G) ∈ ({1} : Set G) := hU1 ▸ hγU
    rcases (Pleated.coe_eq_coe_iff 1 γ.1).1 (congrArg Subtype.val h1).symm with h | h
    · exact Subtype.ext h
    · exact absurd h hγ
  · rintro rfl
    have h1 : (1 : G) ∈ (Subtype.val ⁻¹' U : Set G) := hU1.symm ▸ mem_singleton (1 : G)
    refine ⟨h1, fun h => ?_⟩
    have h2 := congrArg (fun A : SL(2, ℂ) => A 0 0) (show (1 : SL(2, ℂ)) = -1 from h)
    norm_num at h2

/-- **The limit set is the frontier** of one of two invariant regions that leave nothing else,
when a compact set of it meets every orbit. -/
theorem pslLimitSet_eq_frontier {G : Subgroup PSL(2, ℂ)} (hG : DiscreteTopology G)
    {W₁ W₂ K : Set (OnePoint ℂ)} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hout₁ : W₁ᶜ.Nontrivial) (hout₂ : W₂ᶜ.Nontrivial)
    (hinv₁ : ∀ γ : SL(2, ℂ), (γ : PSL(2, ℂ)) ∈ G → ∀ x, moebiusAtInfinity γ x ∈ W₁ ↔ x ∈ W₁)
    (hinv₂ : ∀ γ : SL(2, ℂ), (γ : PSL(2, ℂ)) ∈ G → ∀ x, moebiusAtInfinity γ x ∈ W₂ ↔ x ∈ W₂)
    (hfront : (W₁ ∪ W₂)ᶜ = frontier W₁) (hK : IsCompact K) (hKW : K ⊆ W₁)
    (hcover : ∀ w ∈ W₁, ∃ γ : SL(2, ℂ), (γ : PSL(2, ℂ)) ∈ G ∧
      ∃ k ∈ K, moebiusAtInfinity γ k = w) :
    pslLimitSet G = frontier W₁ := by
  have := discreteTopology_comap_coe hG
  ext x
  rw [← frequently_orbit_iff (Γ := G.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))))
    hW₁ hW₂ hout₁ hout₂ hinv₁ hinv₂ hfront hK hKW hcover (UpperHalfSpace.mk 0 1 one_pos) x]
  show (∃ᶠ q in idealNhds x, ∃ e ∈ ((G.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))).map moebius :
      Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)), e (UpperHalfSpace.mk 0 1 one_pos) = q) ↔ _
  refine frequently_congr (Eventually.of_forall fun q => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, he⟩
    exact ⟨γ, hγ, he⟩
  · rintro ⟨γ, hγ, he⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, he⟩

/-- The completed real line is a Jordan curve, and so is its image by a homeomorphism. -/
theorem isSimpleClosedCurve_image_realCircle (F : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    Surface.IsSimpleClosedCurve (F '' realCircle) := by
  refine ⟨fun t : Circle => F ((sphereMoebius cayley).symm (t : ℂ)), ?_, ?_⟩
  · exact F.isEmbedding.comp ((sphereMoebius cayley).symm.isEmbedding.comp
      (OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal))
  · have h : (sphereMoebius cayley).symm '' ((↑) '' Metric.sphere (0 : ℂ) 1) = realCircle := by
      rw [← image_cayley_realCircle, image_image]
      simp
    rw [← h, image_image, image_image]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, mem_sphere_zero_iff_norm.2 t.norm_coe, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩

/-- **The limit set is the image of the completed real line**, for a discrete group that keeps the
images of the two halves of the sphere under a homeomorphism, with a compact set of the first
meeting all orbits in it. -/
theorem pslLimitSet_eq_image_realCircle {G : Subgroup PSL(2, ℂ)} (hG : DiscreteTopology G)
    (F : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hinv₁ : ∀ γ : SL(2, ℂ), (γ : PSL(2, ℂ)) ∈ G →
      ∀ x, moebiusAtInfinity γ x ∈ F '' upperSphere ↔ x ∈ F '' upperSphere)
    (hinv₂ : ∀ γ : SL(2, ℂ), (γ : PSL(2, ℂ)) ∈ G →
      ∀ x, moebiusAtInfinity γ x ∈ F '' lowerSphere ↔ x ∈ F '' lowerSphere)
    {K : Set (OnePoint ℂ)} (hK : IsCompact K) (hKW : K ⊆ F '' upperSphere)
    (hcover : ∀ w ∈ F '' upperSphere, ∃ γ : SL(2, ℂ), (γ : PSL(2, ℂ)) ∈ G ∧
      ∃ k ∈ K, moebiusAtInfinity γ k = w) :
    pslLimitSet G = F '' realCircle ∧
      (pslLimitSet G)ᶜ = F '' upperSphere ∪ F '' lowerSphere := by
  have hf : frontier upperSphere = realCircle := frontier_coe_upper
  have hcompl : (upperSphere ∪ lowerSphere)ᶜ = realCircle := by
    ext p
    induction p using OnePoint.rec with
    | infty => exact iff_of_true (by simp) infty_mem_realCircle
    | coe z => simp [le_antisymm_iff]
  have hnt : ∀ {V : Set (OnePoint ℂ)}, Disjoint V realCircle → (F '' V)ᶜ.Nontrivial := by
    intro V hV
    refine ((Set.nontrivial_of_mem_mem_ne (x := ((0 : ℂ) : OnePoint ℂ)) (y := OnePoint.infty)
      (by simp) infty_mem_realCircle (OnePoint.coe_ne_infty 0)).image F.injective).mono ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    exact disjoint_left.1 hV (F.injective he ▸ hp') hp
  have hu : Disjoint upperSphere realCircle :=
    hcompl ▸ disjoint_compl_right.mono_left subset_union_left
  have hl : Disjoint lowerSphere realCircle :=
    hcompl ▸ disjoint_compl_right.mono_left subset_union_right
  have hJ : (F '' upperSphere ∪ F '' lowerSphere)ᶜ = F '' realCircle := by
    rw [← image_union, ← hcompl, F.image_compl]
  have hfr : frontier (F '' upperSphere) = F '' realCircle := by
    rw [← F.image_frontier, hf]
  have h := pslLimitSet_eq_frontier hG (F.isOpenMap _ isOpen_upperSphere)
    (F.isOpenMap _ isOpen_lowerSphere) (hnt hu) (hnt hl) hinv₁ hinv₂ (hJ.trans hfr.symm) hK hKW
    hcover
  exact ⟨h.trans hfr, by rw [h, hfr, ← hJ, compl_compl]⟩

end Kleinian.Uniformisation

end
