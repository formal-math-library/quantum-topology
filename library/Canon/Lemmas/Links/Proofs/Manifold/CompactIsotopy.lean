import Canon.Lemmas.SharedLemmasB.CompactIsotopy

/-!
# Compactly supported isotopies of a vector space, as families of maps

`CompactFamily.IsIsotopy` says of a family of maps of a real normed space that it is smooth,
consists of bijections with positive Jacobian, starts at the identity and is the identity outside a
given compact set. `Manifold.IsCompactlySupportedIsotopy` says of a family of diffeomorphisms of a
manifold that it is smooth, starts at the identity and is the identity outside some compact set. On
a real normed space of any dimension the two describe the same families. In infinite dimension both
leave the constant family at the identity alone, since a compact set has no interior points.

## Main results

* `Published.Links.CompactIsotopy.isIsotopy_iff`: the isotopies `CompactFamily.IsIsotopy` supported
  in a compact set are the isotopies `Manifold.IsCompactlySupportedIsotopy` that are the identity
  outside it.
* `Published.Links.CompactIsotopy.isCompactlySupportedIsotopy_iff`: the isotopies
  `Manifold.IsCompactlySupportedIsotopy` are the families that satisfy `CompactFamily.IsIsotopy` for
  some support.
-/

open scoped Manifold ContDiff

namespace Published.Links.CompactIsotopy

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous map of a normed space of infinite dimension that is the identity outside a compact
set is the identity. -/
theorem eq_self_of_not_finiteDimensional (hF : ¬ FiniteDimensional ℝ F) {C : Set F}
    (hC : IsCompact C) {f : F → F} (hf : Continuous f) (hfix : ∀ x ∉ C, f x = x) (x : F) :
    f x = x := by
  have hs : HasCompactSupport fun x => f x - x :=
    HasCompactSupport.intro hC fun x hx => by rw [hfix x hx, sub_self]
  exact sub_eq_zero.1 (congrFun
    ((hs.eq_zero_or_finiteDimensional ℝ (hf.sub continuous_id)).resolve_right hF) x)

/-- The isotopies `CompactFamily.IsIsotopy` of a normed space, supported in the compact set `C`, are
the compactly supported isotopies `Manifold.IsCompactlySupportedIsotopy` whose diffeomorphisms fix
every point outside `C`. -/
theorem isIsotopy_iff {C : Set F} {φ : ℝ → F → F} :
    CompactFamily.IsIsotopy C φ ↔ IsCompact C ∧ ∃ ψ : ℝ → F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F,
      (∀ t, ⇑(ψ t) = φ t) ∧ Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, F) ψ ∧
        ∀ t, ∀ x ∉ C, ψ t x = x := by
  by_cases hF : FiniteDimensional ℝ F
  · exact SharedLemmasB.isIsotopy_iff
  constructor
  · intro h
    have hid (t : ℝ) : φ t = id := funext (eq_self_of_not_finiteDimensional hF h.isCompact
      (h.contDiff_apply t).continuous (h.eq_self t))
    exact ⟨h.isCompact, fun _ => Diffeomorph.refl 𝓘(ℝ, F) F ∞, fun t => (hid t).symm,
      ⟨contMDiff_snd, rfl, C, h.isCompact, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  · rintro ⟨hC, ψ, hψ, -, hfix⟩
    have hid : φ = fun _ p => p := funext fun t => funext fun x => by
      rw [← hψ t]
      exact eq_self_of_not_finiteDimensional hF hC (ψ t).continuous (hfix t) x
    subst hid
    have h := CompactFamily.isIsotopy_id (F := F)
    exact ⟨h.contDiff, h.zero, hC, fun _ _ _ => rfl, h.bijective, h.det_pos⟩

/-- A family of diffeomorphisms of a normed space is a compactly supported isotopy
`Manifold.IsCompactlySupportedIsotopy` exactly when its maps are an isotopy
`CompactFamily.IsIsotopy` supported in some compact set. -/
theorem isCompactlySupportedIsotopy_iff {ψ : ℝ → F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F} :
    Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, F) ψ ↔
      ∃ C, CompactFamily.IsIsotopy C fun t => ψ t := by
  constructor
  · intro h
    obtain ⟨C, hC, hfix⟩ := h.2.2
    exact ⟨C, isIsotopy_iff.2 ⟨hC, ψ, fun _ => rfl, h, hfix⟩⟩
  · rintro ⟨C, h⟩
    obtain ⟨-, ψ', hψ, h', -⟩ := isIsotopy_iff.1 h
    rwa [← funext fun t => DFunLike.coe_injective (hψ t)]

end Published.Links.CompactIsotopy
