/-
The ends of isotopies are the last stages of compactly supported families of diffeomorphisms.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.FamilyProduct
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.Fragmentation
import Canon.Manifold.CompactIsotopy

/-!
# Ends of isotopies and compactly supported isotopies

An isotopy may be given as one diffeomorphism of the product of the line of times with the
manifold, or as a smooth family of diffeomorphisms of the manifold. The first gives the second, and
on a manifold without boundary the second gives the first, because the inverses of the members are
again a smooth family.

## Main results

* `FurtherNotions.KirbyIsotopy.ambientIsotopic_iff_exists_isIsotopyEnd`: two subsets are ambient
  isotopic exactly when the end of an isotopy carries one onto the other.
* `FurtherNotions.KirbyIsotopy.isIsotopyEnd_iff`: the ends of isotopies with support inside `U` are the
  stages at time `1` of the compactly supported isotopies with support inside `U`.
* `FurtherNotions.KirbyIsotopy.ambientIsotopic_iff_exists_isCompactlySupportedIsotopy`: so ambient
  isotopies can be taken with compact support.
-/

open scoped Manifold ContDiff

open Set Manifold

noncomputable section

namespace FurtherNotions.KirbyIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {U : Set M}
  {f : M → M}

/-- Two subsets are ambient isotopic exactly when the end of an isotopy carries the first onto the
second. -/
theorem ambientIsotopic_iff_exists_isIsotopyEnd {S T : Set M} :
    Skein.AmbientIsotopic I S T ↔ ∃ f : M → M, IsIsotopyEnd I univ f ∧ f '' S = T := by
  constructor
  · rintro ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, hST⟩
    exact ⟨fun x => (Φ (1, x)).2, ⟨Φ, h1, h0, ⟨K, subset_univ K, hK, hKΦ⟩,
      fun x => Prod.ext (h1 (1, x)) rfl⟩, hST⟩
  · rintro ⟨f, ⟨Φ, h1, h0, ⟨K, -, hK, hKΦ⟩, hf⟩, rfl⟩
    exact ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, image_congr fun x _ => congrArg Prod.snd (hf x)⟩

/-- The end of an isotopy is the stage at time `1` of a compactly supported isotopy with the same
support. -/
theorem IsIsotopyEnd.exists_isCompactlySupportedIsotopy (h : IsIsotopyEnd I U f) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∃ K ⊆ U, IsCompact K ∧ ∀ t, ∀ x ∉ K, ψ t x = x) ∧ ⇑(ψ 1) = f := by
  obtain ⟨Φ, h1, h0, ⟨K, hKU, hK, hKΦ⟩, hf⟩ := h
  have key : ∀ t x, Φ (t, x) = (t, (Φ (t, x)).2) := fun t x => Prod.ext (h1 (t, x)) rfl
  have h1' : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    simpa using (h1 (Φ.symm p)).symm
  have key' : ∀ t x, Φ.symm (t, x) = (t, (Φ.symm (t, x)).2) := fun t x =>
    Prod.ext (h1' (t, x)) rfl
  have hmk : ∀ t : ℝ, ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun x : M => (t, x) := fun t =>
    contMDiff_const.prodMk contMDiff_id
  let ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun t =>
    { toFun := fun x => (Φ (t, x)).2
      invFun := fun x => (Φ.symm (t, x)).2
      left_inv := fun x => by
        change (Φ.symm (t, (Φ (t, x)).2)).2 = x
        rw [← key t x, Φ.symm_apply_apply]
      right_inv := fun x => by
        change (Φ (t, (Φ.symm (t, x)).2)).2 = x
        rw [← key' t x, Φ.apply_symm_apply]
      contMDiff_toFun := contMDiff_snd.comp (Φ.contMDiff.comp (hmk t))
      contMDiff_invFun := contMDiff_snd.comp (Φ.symm.contMDiff.comp (hmk t)) }
  have hfix : ∀ t, ∀ x ∉ K, ψ t x = x := fun t x hx => congrArg Prod.snd (hKΦ t x hx)
  exact ⟨ψ, ⟨contMDiff_snd.comp Φ.contMDiff, Diffeomorph.ext fun x => congrArg Prod.snd (h0 x),
    K, hK, hfix⟩, ⟨K, hKU, hK, hfix⟩, funext fun x => congrArg Prod.snd (hf x)⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- **The ends of isotopies with support inside `U` are the stages at time `1` of the compactly
supported isotopies with support inside `U`.** -/
theorem isIsotopyEnd_iff : IsIsotopyEnd I U f ↔
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∃ K ⊆ U, IsCompact K ∧ ∀ t, ∀ x ∉ K, ψ t x = x) ∧ ⇑(ψ 1) = f := by
  refine ⟨IsIsotopyEnd.exists_isCompactlySupportedIsotopy, ?_⟩
  rintro ⟨ψ, ⟨hψ, h0, -⟩, ⟨K, hKU, hK, hfix⟩, rfl⟩
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_prod ψ hψ
  exact ⟨Φ, fun p => by rw [hΦ], fun x => by rw [hΦ, h0]; rfl,
    ⟨K, hKU, hK, fun t x hx => by rw [hΦ, hfix t x hx]⟩, fun x => hΦ (1, x)⟩

/-- On a manifold without boundary, two subsets are ambient isotopic exactly when the stage at time
`1` of a compactly supported isotopy carries the first onto the second. -/
theorem ambientIsotopic_iff_exists_isCompactlySupportedIsotopy {S T : Set M} :
    Skein.AmbientIsotopic I S T ↔
      ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧ ψ 1 '' S = T := by
  rw [ambientIsotopic_iff_exists_isIsotopyEnd]
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨ψ, hψ, -, h1⟩ := isIsotopyEnd_iff.1 hf
    exact ⟨ψ, hψ, h1 ▸ h⟩
  · rintro ⟨ψ, hψ, h⟩
    obtain ⟨K, hK, hfix⟩ := hψ.2.2
    exact ⟨ψ 1, isIsotopyEnd_iff.2 ⟨ψ, hψ, ⟨K, subset_univ K, hK, hfix⟩, rfl⟩, h⟩

end FurtherNotions.KirbyIsotopy
