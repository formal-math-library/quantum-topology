import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.WeylImage
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.WeylGroup

/-!
# The Weyl images are an action

Where the monodromies at the punctures are regular, the Weyl image under `w'` of the one under
`w` is the image under `w * w'`, and every image under a product is reached in this way.

## Main statements

* `GarsideBaxter.DonaldsonThomas.IsRegularFamily.isWeylImage_mul_iff`: products.
* `GarsideBaxter.DonaldsonThomas.IsRegularFamily.exists_of_isWeylImage_mul`: factors.
-/

open Filter Topology Surface FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {L L₁ L₂ : FramedLocalSystem K m P} {w w' : P → Equiv.Perm (Fin m)}

variable [CompactSpace M] [T2Space M] {F E : Type*}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {A : F → Fin 3 → PGL(m, K)}
  {G G₁ : F → Fin 3 → Flag K m}

/-- **Weyl images compose.** -/
theorem IsRegularFamily.isWeylImage_mul_iff (hA : IsRegularFamily T L A G)
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) (h₁ : IsWeylImage w L L₁) :
    IsWeylImage w' L₁ L₂ ↔ IsWeylImage (w * w') L L₂ := by
  choose G₁ hG₁ using fun f i => exists_isCornerFlag T L₁ f i triangleCentre
  choose G₂ hG₂ using fun f i => exists_isCornerFlag T L₂ f i triangleCentre
  rw [isWeylImage_iff w' hG₁ hG₂, isWeylImage_iff (w * w') hG hG₂,
    localSystem_eq_of_isWeylImage h₁]
  refine and_congr_right fun hL => forall₂_congr fun f i => ?_
  obtain ⟨hb₁, hw⟩ := ((isWeylImage_iff w hG hG₁).1 h₁).2 f i
  by_cases hb : (cornerPoint T (f, i) : M) ∈ TopManifold.boundary 2 M
  · simp [hb, hb₁ hb]
  · simp [hb, (hA.2 f i hb).relativePosition_mul_iff
      (hA.1.smul_eq _ (isGluedFlags_of_localSystem_eq (localSystem_eq_of_isWeylImage h₁) hG₁) f i)
      (hw hb)
      (hA.1.smul_eq _ (isGluedFlags_of_localSystem_eq hL hG₂) f i)]

/-- **An image under a product factors.** -/
theorem IsRegularFamily.exists_of_isWeylImage_mul (hA : IsRegularFamily T L A G)
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
    (h : IsWeylImage (w * w') L L₂) :
    ∃ L₁, IsWeylImage w L L₁ ∧ IsWeylImage w' L₁ L₂ :=
  let ⟨L₁, h₁⟩ := exists_isWeylImage hA hG w
  ⟨L₁, h₁, (hA.isWeylImage_mul_iff hG h₁).2 h⟩

end GarsideBaxter.DonaldsonThomas
