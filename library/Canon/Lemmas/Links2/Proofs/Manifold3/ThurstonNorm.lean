/-
The Thurston norm of a homology class of a closed 3-manifold: the notion of the proofs and the
official one.
-/
import Canon.Bridge.Proofs.Surgery.CappedNorm
import Canon.Lemmas.Links2.Proofs.Manifold3.SurfaceClass
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Manifold3.ThurstonNorm

/-!
# The Thurston norm

`Canon.HasThurstonNorm a n` says that `a` is a class of the second homology of a closed orientable
3-manifold and that `n` is the least complexity of a surface representing `a`, where the surfaces
are two-sided and their classes are sums of fundamental classes of components.  The official
`Manifold3.thurstonNorm α` is the infimum, for a class of any space, of the complexities of the
locally flat surfaces that carry `α`.

## Main results

* `Published2.Links.ThurstonNorm.isRepresentedBySurface_and_hasThurstonComplexity_iff`: in a closed
  orientable 3-manifold the two definitions range over the same surfaces.
* `Published2.Links.ThurstonNorm.hasThurstonNorm_iff`: the two norms agree.
-/

open Set Topology AlgebraicTopology

noncomputable section

namespace Published2.Links.ThurstonNorm

variable {W : Type} [TopologicalSpace W] {S : Set W} {α : singularHomology ℤ 2 W}

/-- A two-sided surface that carries a class is locally flat. -/
theorem isProperSubmanifold [T2Space W] (h2 : Manifold3.IsTwoSided S) (h : IsSurfaceClass S α) :
    TopManifold.IsProperSubmanifold 3 2 S := by
  have : T2Space S := h.1
  have : CompactSpace S := isCompact_iff_compactSpace.1 h.isCompact
  let _ := (TopManifold.isClosedManifold_of_compactSpace h.2.1).chartedSpace
  obtain ⟨c, hc, h0⟩ := h2.exists_isOpenEmbedding_real h.isCompact
  have hS : range (fun x : S => c (x, 0)) = S :=
    (congrArg range (funext h0)).trans Subtype.range_coe
  have hp := TopManifold.isProperSubmanifold_of_bicollar (k := 2) hc
    (hS.symm ▸ h.isCompact.isClosed)
  rwa [hS] at hp

/-- **The surfaces agree.**  In a closed orientable 3-manifold the surfaces of complexity `n` that
represent a class in the sense of the proofs are the locally flat surfaces that carry the class and
have the official complexity `χ₋` equal to `n`. -/
theorem isRepresentedBySurface_and_hasThurstonComplexity_iff
    (hW : TopManifold.IsClosedManifold 3 W) (ho : Nonempty (TopManifold.Orientation 3 W)) {n : ℤ} :
    Canon.IsRepresentedBySurface S (otherHomologyEquiv 2 W α) ∧ Canon.HasThurstonComplexity S n ↔
      ∃ m : ℕ, n = m ∧ TopManifold.IsProperSubmanifold 3 2 S ∧ IsSurfaceClass S α ∧
        Surface.HasChiMinus S m := by
  have : T2Space W := hW.2.1
  have hM := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hW).1
  have hMo := (Export.isOrientableManifold_iff_orientation (by norm_num)).2 ⟨hM, ho⟩
  rw [SurfaceClass.isRepresentedBySurface_iff, ThurstonComplexity.hasThurstonComplexity_iff]
  constructor
  · rintro ⟨⟨-, h2, h⟩, m, rfl, hm⟩
    exact ⟨m, rfl, isProperSubmanifold h2 h, h, hm⟩
  · rintro ⟨m, rfl, hS, h, hm⟩
    have : T2Space S := h.1
    have : CompactSpace S := isCompact_iff_compactSpace.1 h.isCompact
    have := TopManifold.secondCountableTopology_of_compactSpace_of_forall_exists_chart h.2.1
    exact ⟨⟨hM, (Manifold3.isTwoSided_iff_other hM
      (TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart h.2.1)).2
        (hS.isTwoSided_of_hasChiMinus hW.toOther hMo hm), h⟩, m, rfl, hm⟩

/-- A finite Thurston norm is the least complexity of a locally flat surface that carries the
class. -/
theorem thurstonNorm_eq_iff {m : ℕ} : Manifold3.thurstonNorm α = m ↔
    IsLeast {c : ℕ | ∃ S : Set W, TopManifold.IsProperSubmanifold 3 2 S ∧ IsSurfaceClass S α ∧
      Surface.HasChiMinus S c} m := by
  have hle : ∀ k : ℕ∞, k ≤ Manifold3.thurstonNorm α ↔ ∀ (S : Set W) (c : ℕ),
      TopManifold.IsProperSubmanifold 3 2 S → IsSurfaceClass S α → Surface.HasChiMinus S c →
        k ≤ c := fun k => by
    simp only [Manifold3.thurstonNorm, le_iInf_iff]
  constructor
  · intro h
    have hm : ∀ c : ℕ, (∃ S : Set W, TopManifold.IsProperSubmanifold 3 2 S ∧ IsSurfaceClass S α ∧
        Surface.HasChiMinus S c) → m ≤ c := fun c ⟨S, hS, hα, hc⟩ => by
      exact_mod_cast (hle m).1 h.ge S c hS hα hc
    refine ⟨by_contra fun hn => ?_, fun c hc => hm c hc⟩
    have := (hle (m + 1)).2 fun S c hS hα hc => by
      exact_mod_cast Nat.lt_of_le_of_ne (hm c ⟨S, hS, hα, hc⟩) fun e => hn (e ▸ ⟨S, hS, hα, hc⟩)
    rw [h] at this
    exact absurd this (by exact_mod_cast Nat.not_succ_le_self m)
  · rintro ⟨⟨S, hS, hα, hc⟩, hmin⟩
    refine le_antisymm ((hle _).1 le_rfl S m hS hα hc) ((hle m).2 fun T c hT hβ hc' => ?_)
    exact_mod_cast hmin ⟨T, hT, hβ, hc'⟩

/-- **The Thurston norms agree.**  A class of the second homology of a space has the norm `n` in the
sense of the proofs if and only if the space is a closed orientable 3-manifold and `n` is the
official norm of the class, which is then finite. -/
theorem hasThurstonNorm_iff {n : ℤ} : Canon.HasThurstonNorm (otherHomologyEquiv 2 W α) n ↔
    TopManifold.IsClosedManifold 3 W ∧ Nonempty (TopManifold.Orientation 3 W) ∧
      ∃ m : ℕ, n = m ∧ Manifold3.thurstonNorm α = m := by
  have hmem := fun hW ho c => exists_congr fun S : Set W =>
    isRepresentedBySurface_and_hasThurstonComplexity_iff (S := S) (α := α) hW ho (n := c)
  constructor
  · rintro ⟨hW, hor, hn, hle⟩
    have hW' := TopManifold.isClosedManifold_iff_other.2 hW
    have ho := ((Export.isOrientableManifold_iff_orientation (by norm_num)).1 hor).2
    obtain ⟨S, m, rfl, h⟩ := (hmem hW' ho n).1 hn
    exact ⟨hW', ho, m, rfl, thurstonNorm_eq_iff.2 ⟨⟨S, h⟩, fun c ⟨T, hT⟩ => by
      exact_mod_cast hle ((hmem hW' ho c).2 ⟨T, c, rfl, hT⟩)⟩⟩
  · rintro ⟨hW, ho, m, rfl, hm⟩
    have hM := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hW).1
    obtain ⟨⟨S, hS⟩, hmin⟩ := thurstonNorm_eq_iff.1 hm
    refine ⟨hW.toOther, (Export.isOrientableManifold_iff_orientation (by norm_num)).2 ⟨hM, ho⟩,
      (hmem hW ho m).2 ⟨S, m, rfl, hS⟩, fun c hc => ?_⟩
    obtain ⟨T, k, rfl, hT⟩ := (hmem hW ho c).1 hc
    exact_mod_cast hmin ⟨T, hT⟩

end Published2.Links.ThurstonNorm
