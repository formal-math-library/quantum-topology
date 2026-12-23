import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists

/-!
# Twists about disjoint curves

A twist about a curve has a representative which is the identity off any given neighbourhood of
the curve, so it fixes a disjoint curve pointwise and commutes with the twist about that curve.

## Main results

* `FurtherProofs.DInvariant.Surface.IsLeftDehnTwist.exists_rep_supported`: a representative
  supported near the curve.
* `FurtherProofs.DInvariant.Surface.IsLeftDehnTwist.commute`: twists about disjoint curves
  commute. -/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- A left-handed Dehn twist has a representative that is the identity outside a given
neighbourhood of its curve. -/
theorem IsLeftDehnTwist.exists_rep_supported {o : Manifold.Orientation (𝓡 2) S} {c U : Set S}
    {φ : HomeoMod o (∅ : Set S)} (h : IsLeftDehnTwist o c φ) (hU : IsOpen U) (hc : c ⊆ U) :
    ∃ F : homeoGroup o (∅ : Set S), (QuotientGroup.mk F : HomeoMod o (∅ : Set S)) = φ ∧
      ∀ x ∉ U, (F : S ≃ₜ S) x = x := by
  obtain ⟨a, F, f, c₀, hF, hf, hca, rfl⟩ := h
  obtain ⟨b, -, -, hbU, -, -, f₁, hf₁, hcl⟩ := exists_band_of_isDehnTwist hf
    (hU.preimage (a : S ≃ₜ S).continuous) (image_subset_iff.1 (hca.subset.trans hc))
  have hcl' : (QuotientGroup.mk f₁⁻¹ : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f := by
    rw [QuotientGroup.mk_inv, hcl, inv_inv]
  set F₁ : homeoGroup o (∅ : Set S) := ⟨_, diffeoGroup_le_homeoGroup ∅ (f₁⁻¹).2⟩
  refine ⟨a * F₁ * a⁻¹, ?_, fun x hx => ?_⟩
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      HomeoMod.mk_eq_mk_of_mod (F := F₁) rfl hF hcl']
  · show (a : S ≃ₜ S) ((f₁ : S ≃ₜ S).symm ((a : S ≃ₜ S).symm x)) = x
    rw [show (f₁ : S ≃ₜ S).symm ((a : S ≃ₜ S).symm x) = (a : S ≃ₜ S).symm x by
      rw [Homeomorph.symm_apply_eq, hf₁, Canon.Band.twist_of_notMem fun h' =>
        hx (by simpa using hbU h')],
      Homeomorph.apply_symm_apply]

/-- Left-handed Dehn twists about disjoint curves commute. -/
theorem IsLeftDehnTwist.commute [CompactSpace S] {Sg : ClosedOriented S g} {c d : Set S}
    {φ ψ : HomeoMod Sg.orientation (∅ : Set S)} (hφ : IsLeftDehnTwist Sg.orientation c φ)
    (hψ : IsLeftDehnTwist Sg.orientation d ψ) (hd : IsSimpleClosedCurve d) (hcd : Disjoint c d) :
    Commute φ ψ := by
  obtain ⟨η, hη, hr⟩ := hd
  obtain ⟨F, rfl, hfix⟩ := hφ.exists_rep_supported
    (hr ▸ (isCompact_range hη.continuous).isClosed).isOpen_compl hcd.subset_compl_right
  have h := (hψ.conj F).eq (φ' := ψ) (by
    rwa [EqOn.image_eq (f₂ := id) fun x hx => hfix x fun h => h hx, image_id])
  exact mul_inv_eq_iff_eq_mul.1 h

end FurtherProofs.DInvariant.Surface
