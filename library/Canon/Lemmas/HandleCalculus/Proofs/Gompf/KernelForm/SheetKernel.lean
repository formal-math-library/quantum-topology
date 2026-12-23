/-
The kernel of a map with sheets is spanned by the tori of the handles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.HandleSheet
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.TorusFamily

/-!
# The kernel of a map with sheets

Let `f` be a map of a closed four-manifold that is one to one off finitely many disjoint sheets with
handles, and an isomorphism on homology with coefficients in a system of rank one on an open set
`Q` that contains the sheets.  Off the sheets the kernel of `f` vanishes in degree one, and in
degree two it is spanned by the tori about the curves of the handles.

## Main results

* `HandleCalculus.Gompf.eq_zero_of_isHandleSheet`: the kernel in degree one.
* `HandleCalculus.Gompf.exists_ker_pushHomology_le_of_isHandleSheet`: the kernel in degree two.
-/

open Canon Canon.EdgeTwist Set Function Topology Finsupp Filter
open HandleCalculus.Wall (ClosedFour)

noncomputable section

namespace HandleCalculus.Gompf

section Restrict

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {W Q : Set Y}
  {φ : ι → NormalPlane × NormalPlane → Y}
  {t : ∀ s, ↥(f ⁻¹' (φ s '' {p | p.2 = 0})) × NormalPlane → X}

/-- Tubes in an open part of the target. -/
theorem isTubeFamily_restrictPreimage (hφ : ∀ s, IsOpenEmbedding (φ s))
    (hd : Pairwise fun s s' => Disjoint (range (φ s)) (range (φ s')))
    (hφW : ∀ s p, φ s p ∈ W ↔ p.2 ≠ 0) (ht : ∀ s, IsOpenEmbedding (t s))
    (ht0 : ∀ s p, t s (p, 0) = p)
    (hft : ∀ s p v, ∃ x, ∃ r : ℝ, 0 < r ∧ f (t s (p, v)) = φ s (x, r • v)) (hQ : IsOpen Q)
    (hφQ : ∀ s p, φ s p ∈ Q)
    (hO : ∀ q ∉ W, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, f x = q') :
    IsTubeFamily (f.restrictPreimage Q) (Subtype.val ⁻¹' W) (fun s p => ⟨φ s p, hφQ s _⟩)
      fun s (p : ↥(f ⁻¹' (φ s '' {p | p.2 = 0})) × NormalPlane) => ⟨t s p, by
        obtain ⟨x, r, -, hx⟩ := hft s p.1 p.2
        exact (congrArg (· ∈ Q) hx).mpr (hφQ s _)⟩ := by
  refine ⟨fun s => ?_, fun s s' hss => ?_, fun s p => ?_, fun s => ?_, fun s p => ?_,
    fun s x y h => ?_, fun q hq => ?_⟩
  · exact .of_comp _ hQ.isOpenEmbedding_subtypeVal (hφ s)
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
    exact disjoint_left.1 (hd hss) ⟨_, rfl⟩ ⟨_, congrArg Subtype.val hp'⟩
  · exact hφW s p
  · exact .of_comp _ (hQ.preimage f.continuous).isOpenEmbedding_subtypeVal (ht s)
  · obtain ⟨x, r, hr, hx⟩ := hft s p.1 p.2
    exact ⟨x, r, hr, Subtype.ext hx.symm⟩
  · have h1 : f y = φ s (x, 0) := congrArg Subtype.val h
    exact ⟨(⟨y, (x, 0), rfl, h1.symm⟩, 0), Subtype.ext (ht0 s _)⟩
  · obtain ⟨s, p, hp⟩ | h := hO q hq
    · exact .inl ⟨s, p, Subtype.ext hp⟩
    · right
      filter_upwards [continuous_subtype_val.continuousAt.eventually h] with q' ⟨x, hx, hx'⟩
      exact ⟨⟨x, (congrArg (· ∈ Q) hx).mpr q'.2⟩, Subtype.ext hx, fun x' h =>
        Subtype.ext (hx' x' (congrArg Subtype.val h))⟩

end Restrict

section Sheets

variable {M : ClosedFour} {Y ι : Type} [TopologicalSpace Y] [T2Space Y] {f : C(M.carrier, Y)}
  {W Q : Set Y} {g : ι → ℕ} {φ : ι → CellModel 2 2 → Y}
  {e : ∀ s, Fin (g s) → HandleModel → M.carrier} (h : ∀ s, IsHandleSheet f W (φ s) (e s))
  (hd : Pairwise fun s s' => Disjoint (range (φ s)) (range (φ s'))) (hφQ : ∀ s p, φ s p ∈ Q)
  (hO : ∀ q ∉ W, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, f x = q') (hW : IsOpen W)
  (hQ : IsOpen Q) (hWQ : W ⊆ Q) {R : Type} [CommRing R] {η : EdgeTwist Q R}
  (hη : ∀ k, Bijective (η.pushHomology (f.restrictPreimage Q) k)) {θ : EdgeTwist W R}
  (hθ : θ = η.comap ⟨inclusion hWQ, continuous_inclusion hWQ⟩)
include h hd hφQ hO hW hQ hη hθ

/-- **The kernel in degree one vanishes.** -/
theorem eq_zero_of_isHandleSheet {x : (θ.comap (f.restrictPreimage W)).Homology univ 1}
    (hx : θ.pushHomology (f.restrictPreimage W) 1 x = 0) : x = 0 := by
  choose t ht ht0 hft using fun s => (h s).exists_tube
  have : ∀ s, PathConnectedSpace ↥(f ⁻¹' (φ s '' {p | p.2 = 0})) := fun s =>
    isPathConnected_iff_pathConnectedSpace.1 (h s).isPathConnected
  have hi : f ⁻¹' W ⊆ f ⁻¹' Q := preimage_mono hWQ
  exact (isTubeFamily_restrictPreimage (fun s => (h s).isOpenEmbedding) hd (fun s => (h s).mem_iff)
    ht ht0 hft hQ hφQ hO).eq_zero_of_pushHomology_eq_zero
      (f.continuous.isClosedMap.restrictPreimage Q) (hW.preimage continuous_subtype_val) hη hθ
      (fun q => q.2) (i' := ⟨inclusion hi, continuous_inclusion hi⟩) (.inclusion hi)
      (range_inclusion hi) (fun _ => rfl) hx

/-- **The kernel in degree two is spanned by tori** over the curves of the handles. -/
theorem exists_ker_pushHomology_le_of_isHandleSheet :
    ∃ τ : ∀ s, Fin (g s) ⊕ Fin (g s) → C(Circle × EuclideanSpace ℝ (Fin 2), M.carrier),
      (∀ s i z, τ s (.inl i) (z, 0) = e s i ((z, 1), 0)) ∧
      (∀ s i z, τ s (.inr i) (z, 0) = e s i ((1, z), 0)) ∧ (∀ s j p, f (τ s j p) ∈ W ↔ p.2 ≠ 0) ∧
      ∀ σ : ∀ s, Fin (g s) ⊕ Fin (g s) →
        C(Circle × {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, f ⁻¹' W),
        (∀ s j p, (σ s j p : M.carrier) = τ s j (p.1, p.2)) →
          LinearMap.ker (θ.pushHomology (f.restrictPreimage W) 2) ≤
            ⨆ s, ⨆ j,
              LinearMap.range ((θ.comap (f.restrictPreimage W)).pushHomology (σ s j) 2) := by
  choose t ht ht0 hft using fun s => (h s).exists_tube
  choose c hc₁ hc₂ hc using fun s => (h s).exists_curves R
  have hi : f ⁻¹' W ⊆ f ⁻¹' Q := preimage_mono hWQ
  refine ⟨fun s j => ⟨fun p => t s (c s j p.1, p.2), (ht s).continuous.comp (by fun_prop)⟩,
    fun s i z => (ht0 s _).trans (hc₁ s i z), fun s i z => (ht0 s _).trans (hc₂ s i z),
    fun s j p => ?_, fun σ hσ => ?_⟩
  · obtain ⟨x, r, hr, hx⟩ := hft s (c s j p.1) p.2
    exact (congrArg (· ∈ W) hx).to_iff.trans
      (((h s).mem_iff _).trans (smul_ne_zero_iff_right hr.ne'))
  · exact (isTubeFamily_restrictPreimage (fun s => (h s).isOpenEmbedding) hd
      (fun s => (h s).mem_iff) ht ht0 hft hQ hφQ hO).ker_pushHomology_le
        (f.continuous.isClosedMap.restrictPreimage Q) (hW.preimage continuous_subtype_val) hη hθ
        (fun q => q.2) (i' := ⟨inclusion hi, continuous_inclusion hi⟩) (.inclusion hi)
        (range_inclusion hi) (fun _ => rfl) hc fun s j p => Subtype.ext (hσ s j p)

end Sheets

end HandleCalculus.Gompf
