/-
Closed manifolds glued from two collared pieces: the version of the proofs.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.Links2.Collar.BoundaryCollar
import Canon.Lemmas.Links2.Collar.Gluing
import Canon.Lemmas.FieldTheoryResults.RTDefect.SlabOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.GluedManifolds
import Canon.Published2.Collar.GluedManifold

/-!
# Manifolds glued along collars

The proofs about surgery glue two 3-dimensional pieces `A` and `B` along collars over one surface
`F`, by a map `φ : F → F` from the boundary of `B` to that of `A`.  These are the official gluings
of `B` and `A`.

## Main results

* `Published2.Links.Collar.isCollar_iff`: the collars of the proofs are the official end collars.
* `Published2.Links.Collar.isGlueData_iff`: the gluings of the proofs are the official ones.
* `Published2.Links.Collar.exists_diffeomorph_gluedManifold`: the glued manifolds agree.
-/

open Set Function Topology
open Manifold (Orientation)
open scoped Manifold ContDiff

namespace Published2.Links.Collar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  [IsManifold (𝓡 3) ∞ A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]
  [IsManifold (𝓡 3) ∞ B]

/-- A collar of the proofs is an official end collar. -/
theorem isEndCollar {C : F × ℝ → A} (h : Canon.IsCollar C) :
    Published2.Collar.IsEndCollar (𝓡 2) (𝓡 3) C where
  isLocalDiffeomorph := h.isLocalDiffeomorph
  injective := h.injective
  isClosed_image := by
    convert h.isClosed_ends 0 using 2
    ext p
    simp

/-- **Collars.**  Over a compact surface the collars of the proofs, whose parts above every height
are closed, are the official end collars, for which this is asked at the height `0`. -/
theorem isCollar_iff [CompactSpace F] [T2Space A] {C : F × ℝ → A} :
    Canon.IsCollar C ↔ Published2.Collar.IsEndCollar (𝓡 2) (𝓡 3) C := by
  refine ⟨isEndCollar, fun h => ⟨h.isLocalDiffeomorph, h.injective, fun a => ?_⟩⟩
  have hc : Continuous C := h.isLocalDiffeomorph.contMDiff.continuous
  have he : IsClosedEmbedding fun p : {p : F × ℝ | 0 ≤ p.2} => C p := by
    refine ⟨h.isOpenEmbedding.isEmbedding.comp .subtypeVal, ?_⟩
    have : range (fun p : {p : F × ℝ | 0 ≤ p.2} => C p) = C '' {p | 0 ≤ p.2} := by
      rw [image_eq_range]
    exact this ▸ h.isClosed_image
  have hs : C '' (univ ×ˢ Ici a) = C '' (univ ×ˢ Icc a 0) ∪
      (fun p : {p : F × ℝ | 0 ≤ p.2} => C p) '' {p | a ≤ p.1.2} := by
    ext x
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      rcases le_total p.2 0 with h0 | h0
      · exact Or.inl ⟨p, ⟨mem_univ _, hp, h0⟩, rfl⟩
      · exact Or.inr ⟨⟨p, h0⟩, hp, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨p, ⟨mem_univ _, hp.2.1⟩, rfl⟩
      · exact ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
  rw [hs]
  exact ((isCompact_univ.prod isCompact_Icc).image hc).isClosed.union
    (he.isClosedMap _ (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)))

variable {M : Canon.ClosedOrientedManifold 3} {oA : Canon.ManifoldOrientation (𝓡 3) A}
  {oB : Canon.ManifoldOrientation (𝓡 3) B} {CA : F × ℝ → A} {CB : F × ℝ → B}
  {jA : A → M.carrier} {jB : B → M.carrier}

/-- **Gluings.**  The gluings of the proofs, along a diffeomorphism `φ` from the boundary of the
second piece to that of the first, are the official gluings of the second piece and the first. -/
theorem isGlueData_iff {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hA : Canon.IsCollar CA) (hB : Canon.IsCollar CB) :
    Canon.IsGlueData oA oB CA CB φ jA jB ↔
      Published2.Collar.IsOrientedGluing (.ofOther oB) (.ofOther oA) (.ofOther M.orientation)
        CB CA φ jB jA := by
  constructor
  · intro h
    exact ⟨⟨isEndCollar hB, isEndCollar hA, h.isLocalDiffeomorph_right, h.isLocalDiffeomorph_left,
      h.injective_right, h.injective_left, by rw [union_comm, h.cover], fun x y => by
        rw [eq_comm, h.eq_iff]
        exact exists_congr fun p => exists_congr fun t => and_congr eq_comm eq_comm⟩,
      (Orientation.preserves_ofOther_iff _ _ _).2 h.preservesOrientation_right,
      (Orientation.preserves_ofOther_iff _ _ _).2 h.preservesOrientation_left⟩
  · intro h
    exact ⟨h.isLocalDiffeomorph_right, h.isLocalDiffeomorph_left, h.injective_right,
      h.injective_left, (Orientation.preserves_ofOther_iff _ _ _).1 h.preserves_right,
      (Orientation.preserves_ofOther_iff _ _ _).1 h.preserves_left,
      by rw [union_comm, h.range_union_range], fun a b => by
        rw [eq_comm, h.apply_eq_apply_iff]
        exact exists_congr fun p => exists_congr fun t => and_congr eq_comm eq_comm⟩

/-- **Orientations.**  In a gluing of the proofs the surface has orientations for which the two
collars are official collars of boundaries and the gluing map reverses orientation. -/
theorem exists_isBoundaryCollar {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hA : Canon.IsCollar CA)
    (hB : Canon.IsCollar CB) (h : Canon.IsGlueData oA oB CA CB φ jA jB) :
    ∃ oF oG : Orientation (𝓡 2) F,
      Published2.Collar.IsBoundaryCollar oF (.ofOther oB) CB ∧
        Published2.Collar.IsBoundaryCollar oG (.ofOther oA) CA ∧ oF.Reverses oG φ := by
  have hg := (isGlueData_iff hA hB).1 h
  have hc := hg.toIsGluing.compactSpace_iff.1 inferInstance
  obtain ⟨oG, hG⟩ := FieldTheoryResults.RTDefect.exists_orientation_preserves_band (by simp)
    (Orientation.ofOther oA) Manifold3.realLine CA hA.isLocalDiffeomorph
  obtain ⟨oF, hF, -⟩ := (-oG).existsUnique_preserves (φ.contMDiff.of_le (by simp))
    fun x => (φ.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).bijective
  refine ⟨oF, oG, ⟨Published2.Collar.isCollarOfEnd_iff.2 ⟨isEndCollar hB, fun q => ?_⟩, hc.1⟩,
    ⟨Published2.Collar.isCollarOfEnd_iff.2 ⟨isEndCollar hA, hG⟩, hc.2⟩, hF⟩
  have h1 : Manifold3.realLine.Preserves (-Manifold3.realLine) (Neg.neg : ℝ → ℝ) := fun t =>
    Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg t)
      (by norm_num) _
  have h2 := hF.prodMap h1 (φ.contMDiff.mdifferentiable (by simp))
    differentiable_neg.mdifferentiable
  rw [Orientation.neg_prod_neg] at h2
  have hφ : MDifferentiable ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Prod.map φ (Neg.neg : ℝ → ℝ)) :=
    (φ.contMDiff.prodMap contDiff_neg.contMDiff).mdifferentiable (by simp)
  have hA' := hA.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)
  have hj : jB ∘ CB = jA ∘ CA ∘ Prod.map φ (Neg.neg : ℝ → ℝ) :=
    funext fun p => hg.apply_collar p.1 p.2
  refine (hg.preserves_left (CB q)).of_comp_left (f := CB) ?_
    (h.isLocalDiffeomorph_right.contMDiff.mdifferentiable (by simp) _)
    (hB.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)
  rw [hj]
  exact (hg.preserves_right _).comp ((hG _).comp (h2 q) (hA' _) (hφ q))
    (h.isLocalDiffeomorph_left.contMDiff.mdifferentiable (by simp) _) ((hA' _).comp _ (hφ q))

/-- **Uniqueness.**  A closed manifold that is glued in the sense of the proofs is the official
glued manifold, up to an orientation-preserving diffeomorphism that respects the two pieces. -/
theorem exists_diffeomorph [T2Space A] [T2Space B] {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    {oF oG : Orientation (𝓡 2) F}
    (hB : Published2.Collar.IsBoundaryCollar oF (.ofOther oB) CB)
    (hA : Published2.Collar.IsBoundaryCollar oG (.ofOther oA) CA) (hφ : oF.Reverses oG φ)
    (h : Canon.IsGlueData oA oB CA CB φ jA jB) :
    ∃ (i : B → (Published2.Collar.gluedManifold hB hA φ hφ).carrier)
      (j : A → (Published2.Collar.gluedManifold hB hA φ hφ).carrier)
      (Φ : (Published2.Collar.gluedManifold hB hA φ hφ).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier),
      Published2.Collar.IsOrientedGluing (.ofOther oB) (.ofOther oA)
        (Published2.Collar.gluedManifold hB hA φ hφ).orientation CB CA φ i j ∧
      (Published2.Collar.gluedManifold hB hA φ hφ).orientation.Preserves (.ofOther M.orientation)
        Φ ∧
      (∀ y, Φ (i y) = jB y) ∧ ∀ x, Φ (j x) = jA x := by
  have := hB.compactSpace
  obtain ⟨i, j, hij⟩ := (Published2.Collar.exists_isOrientedGluing hB hA hφ).choose_spec
  obtain ⟨Φ, hΦ⟩ := hij.exists_diffeomorph ((isGlueData_iff
    (isCollar_iff.2 (Published2.Collar.isCollarOfEnd_iff.1 hA.1).1)
    (isCollar_iff.2 (Published2.Collar.isCollarOfEnd_iff.1 hB.1).1)).1 h)
  exact ⟨i, j, Φ, hij, hΦ⟩

/-- **The glued manifold.**  When some gluing of two collared pieces is a closed manifold, the
proofs glue the pieces by every diffeomorphism `ψ` of the surface that respects the orientations.
The result is the official glued manifold of the second piece and the first, up to an
orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_gluedManifold [Nonempty F] [T2Space A] [T2Space B]
    {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hA : Canon.IsCollar CA) (hB : Canon.IsCollar CB)
    (h : Canon.IsGluedAlong M oA oB CA CB φ) (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    (hψ : ∀ b ∈ (Canon.collarMap hA hB ψ).source,
      Canon.PreservesOrientationAt oB oA (Canon.collarMap hA hB ψ) b) :
    ∃ (oF oG : Orientation (𝓡 2) F)
      (hB' : Published2.Collar.IsBoundaryCollar oF (.ofOther oB) CB)
      (hA' : Published2.Collar.IsBoundaryCollar oG (.ofOther oA) CA) (hψ' : oF.Reverses oG ψ)
      (Φ : (Published2.Collar.gluedManifold hB' hA' ψ hψ').carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (h.gluedManifold hA hB ψ hψ).carrier),
      (Published2.Collar.gluedManifold hB' hA' ψ hψ').orientation.Preserves
        (.ofOther (h.gluedManifold hA hB ψ hψ).orientation) Φ := by
  obtain ⟨jA, jB, hj⟩ := h.isGluedAlong_gluedManifold hA hB ψ hψ
  obtain ⟨oF, oG, hB', hA', hψ'⟩ := exists_isBoundaryCollar hA hB hj
  obtain ⟨-, -, Φ, -, hΦ, -⟩ := exists_diffeomorph hB' hA' hψ' hj
  exact ⟨oF, oG, hB', hA', hψ', Φ, hΦ⟩

end Published2.Links.Collar
