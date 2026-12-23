/-
Isotopies to the identity of the proofs and compactly supported isotopies of the library.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Port.Manifold.Surface.Twists.CompactIsotopy
import Canon.Manifold.CompactIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Canon.Topology.Knot.Khovanov.BarNatan.Movie
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Maps isotopic to the identity inside a set

`Port.IsIsotopicToIdIn I U h` says that `h` ends a smooth family of diffeomorphisms that starts at
the identity and moves points of one compact subset of `U` only. The official notion of such a
family is `Manifold.IsCompactlySupportedIsotopy`; that the inverses are smooth in the time as well
need not be asked, by the inverse function theorem.

## Main statements

* `Published2.Links.Manifold.isIsotopicToIdIn_iff`: the two notions agree.
* `Published2.Links.Manifold.isotopicIn_of_isIsotopicToIdIn`: the images of a set under such a map
  are isotopic to it in the sense of `BarNatan.IsotopicIn`.
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Published2.Links.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inverses of a continuous family of diffeomorphisms that moves no point outside a compact set
form a continuous family. -/
theorem continuous_symm_of_isCompact [T2Space M] {Φ : ℝ → (M ≃ₘ⟮I, I⟯ M)}
    (hΦ : Continuous fun p : ℝ × M => Φ p.1 p.2) {K : Set M} (hK : IsCompact K)
    (hfix : ∀ t, ∀ x ∉ K, Φ t x = x) : Continuous fun p : ℝ × M => (Φ p.1).symm p.2 := by
  have hfix' : ∀ t, ∀ x ∈ closure Kᶜ, Φ t x = x := fun t x hx =>
    closure_minimal (fun x hx => hfix t x hx) (isClosed_eq (Φ t).continuous continuous_id) hx
  refine continuous_iff_isClosed.2 fun s hs => ?_
  have := isCompact_iff_compactSpace.1 (hK.inter_right hs)
  have h1 : IsClosed (Prod.fst '' {q : (ℝ × M) × ↥(K ∩ s) | Φ q.1.1 q.2 = q.1.2}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_eq
      (hΦ.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) (continuous_snd.comp continuous_fst))
  have h2 : IsClosed {p : ℝ × M | p.2 ∈ s ∩ closure Kᶜ} :=
    (hs.inter isClosed_closure).preimage continuous_snd
  convert h1.union h2 using 1
  ext p
  constructor
  · intro hp
    by_cases hx : (Φ p.1).symm p.2 ∈ K
    · exact .inl ⟨(p, ⟨_, hx, hp⟩), (Φ p.1).apply_symm_apply p.2, rfl⟩
    · have h := hfix p.1 _ hx
      rw [Diffeomorph.apply_symm_apply] at h
      exact .inr ⟨h ▸ hp, subset_closure (h ▸ hx)⟩
  · rintro (⟨⟨p, x, hxK, hxs⟩, h, rfl⟩ | ⟨hp, hc⟩)
    · show (Φ p.1).symm p.2 ∈ s
      rw [← show Φ p.1 x = p.2 from h, Diffeomorph.symm_apply_apply]
      exact hxs
    · show (Φ p.1).symm p.2 ∈ s
      rwa [← hfix' p.1 p.2 hc, Diffeomorph.symm_apply_apply]

/-- The inverses of a smooth family of diffeomorphisms that moves no point outside a compact set
form a smooth family, also at the boundary. -/
theorem contMDiff_symm_of_isCompact [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    {Φ : ℝ → (M ≃ₘ⟮I, I⟯ M)}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2) {K : Set M}
    (hK : IsCompact K) (hfix : ∀ t, ∀ x ∉ K, Φ t x = x) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => (Φ p.1).symm p.2 := by
  let e : ℝ × M ≃ₜ ℝ × M :=
    { toFun := fun p => (p.1, Φ p.1 p.2)
      invFun := fun p => (p.1, (Φ p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := continuous_fst.prodMk hΦ.continuous
      continuous_invFun :=
        continuous_fst.prodMk (continuous_symm_of_isCompact hΦ.continuous hK hfix) }
  exact contMDiff_snd.comp (Canon.contMDiff_symm_of_bijective_mfderiv
    (I := 𝓘(ℝ).prod I) (J := 𝓘(ℝ).prod I) e (contMDiff_fst.prodMk hΦ)
    (_root_.Manifold.bijective_mfderiv_prodMk_fst hΦ))

/-- On a Hausdorff manifold, with or without boundary, a map is isotopic to the identity inside `U`
in the sense of the proofs exactly when it ends an official compactly supported isotopy whose
support lies in `U`. -/
theorem isIsotopicToIdIn_iff [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] {U : Set M}
    {h : M → M} : Port.IsIsotopicToIdIn I U h ↔
      ∃ ψ : ℝ → (M ≃ₘ⟮I, I⟯ M), _root_.Manifold.IsCompactlySupportedIsotopy I ψ ∧ ⇑(ψ 1) = h ∧
        ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ t, ∀ x ∉ K, ψ t x = x := by
  constructor
  · rintro ⟨ψ, hψ, -, h0, h1, K, hK, hKU, hfix⟩
    exact ⟨ψ, ⟨hψ, Diffeomorph.ext h0, K, hK, hfix⟩, h1, K, hK, hKU, hfix⟩
  · rintro ⟨ψ, ⟨hψ, h0, -⟩, h1, K, hK, hKU, hfix⟩
    exact ⟨ψ, hψ, contMDiff_symm_of_isCompact hψ hK hfix, fun x => by rw [h0]; rfl, h1, K, hK, hKU,
      hfix⟩

/-- A map of `Y × ℝ` isotopic to the identity inside `U` in the sense of the proofs carries every
set to one that is isotopic to it in the sense of `BarNatan.IsotopicIn`, which asks for no compact
support. -/
theorem isotopicIn_of_isIsotopicToIdIn {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set (Y × ℝ)} {h : Y × ℝ → Y × ℝ} (hh : Port.IsIsotopicToIdIn 𝓘(ℝ, Y × ℝ) U h)
    (S : Set (Y × ℝ)) : BarNatan.IsotopicIn U S (h '' S) := by
  obtain ⟨Φ, hΦ, hΦ', h0, rfl, K, -, hKU, hfix⟩ := hh
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hΦ hΦ'
  exact ⟨fun p => Φ p.1 p.2, fun p => (Φ p.1).symm p.2, hΦ, hΦ',
    fun s x => ⟨(Φ s).symm_apply_apply x, (Φ s).apply_symm_apply x⟩, h0,
    fun s x hx => hfix s x fun hK => hx (hKU hK), rfl⟩

end Published2.Links.Manifold
