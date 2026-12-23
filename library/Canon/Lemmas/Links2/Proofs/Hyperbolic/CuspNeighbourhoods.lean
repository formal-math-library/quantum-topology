/-
Embedded cusp neighbourhoods of the proofs and the official systems of horoballs.
-/
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Lemmas.Links2.Proofs.Hyperbolic.CuspCovers
import Canon.Lemmas.Links2.Proofs.Hyperbolic.CuspNeighbourhoods.Translations
import Canon.Lemmas.Links2.Proofs.Hyperbolic.CuspSystems

/-!
# Embedded cusp neighbourhoods and systems of horoballs

The proofs about slope lengths describe neighbourhoods of the cusps of a hyperbolic 3-manifold by
`Canon.IsEmbeddedCuspNeighborhoods`: one horoball for each boundary torus of a manifold with
hyperbolic interior, such that the translates of the horoballs are equal or disjoint and their
images are neighbourhoods of the tori. The official notion is the system of closed horoballs
`Hyperbolic.CompleteStructure.CuspBasis.IsHoroballSystem` for a basis of the cusps. For compact
manifolds the two agree, up to the change from closed horoballs to open ones.

## Main results

* `Published2.Links.CuspNeighbourhoods.isEmbeddedCuspNeighborhoods_iff`: the agreement.
-/

noncomputable section

open Hyperbolic Set Topology
open Hyperbolic.UpperHalfSpace (toOther)
open SpineCalculus.InfinitesimalRigidity (IsCuspSystem cuspTranslation)
open Canon (IsEmbeddedCuspNeighborhoods cuspRegion)
open Canon.UpperHalfSpace3 (exists_image_eq_of_parabolic_of_isCompact frameTranslation height)
open Published2.Links.HoroballSystem
open scoped MatrixGroups

namespace Published2.Links.CuspNeighbourhoods

variable {ι M : Type*} [TopologicalSpace M] {U : Set M} {e : ι → Circle × Circle → M}
  {S : CompleteStructure U}

/-- A translation in a coordinate belongs to a group of isometries exactly when the translation of
the other model does. -/
private theorem frameTranslation_mem_iff {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {g : SL(2, ℂ)} {w : ℂ} : frameTranslation g w ∈ otherGroup Γ ↔ cuspTranslation g w ∈ Γ := by
  rw [← isometryGroupEquiv_eq_frameTranslation_iff.2 (eq_cuspTranslation_iff.1 rfl)]
  exact Subgroup.mem_map_iff_mem isometryGroupEquiv.injective

/-- Embedded neighbourhoods of the cusps of a compact manifold are a cusp system. -/
private theorem isCuspSystem [CompactSpace M] {B : ι → Set Canon.UpperHalfSpace3}
    (h : IsEmbeddedCuspNeighborhoods e S.otherHomeomorph B) {g : ι → SL(2, ℂ)} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hB : ∀ i p, p ∈ B i ↔ r i < ((g i)⁻¹ • p).height) :
    IsCuspSystem S.Γ g r := by
  have hB' : ∀ i p, toOther p ∈ B i ↔ r i < ((moebius (g i))⁻¹ p).t := fun i p => by
    rw [hB, ← UpperHalfSpace.toOther_smul]
    rfl
  refine ⟨hr, fun i j γ hγ p hp hq => ?_, fun i => ?_, ?_⟩
  · have h1 : toOther (moebius (g i) p) ∈ B i :=
      (hB' _ _).2 (by rwa [IsometryEquiv.inv_apply_self])
    obtain ⟨rfl, h2⟩ := h.eq_of_inter_nonempty i j (otherGroupEquiv S.Γ ⟨γ, hγ⟩)
      ⟨_, ⟨_, h1, otherGroupEquiv_smul _ _⟩, (hB' _ _).2 hq⟩
    obtain ⟨w, hw⟩ := exists_eq_frameTranslation h (hr i) (hB i) h2
    exact ⟨rfl, w, eq_cuspTranslation_iff.2 (isometryGroupEquiv_eq_frameTranslation_iff.1 hw)⟩
  · obtain ⟨D, hD, hcov⟩ := exists_isCompact_translation h (hr i) (hB i)
    exact ⟨D, hD, fun z => (hcov z).imp fun w hw => ⟨frameTranslation_mem_iff.1 hw.1, hw.2⟩⟩
  · obtain ⟨L, hL, hcov⟩ := exists_isCompact_cover h
    refine ⟨toOther ⁻¹' L, toOther.toHomeomorph.isCompact_preimage.2 hL, fun p => ?_⟩
    obtain ⟨δ, hδ⟩ := hcov (toOther p)
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    rw [otherGroupEquiv_smul] at hδ
    exact ⟨γ.1, γ.2, hδ.imp id fun ⟨i, hi⟩ => ⟨i, (hB' _ _).1 hi⟩⟩

/-- The neighbourhood of a torus given by a horoball is the torus with the image of the horoball. -/
private theorem cuspRegion_eq (B : ι → Set UpperHalfSpace) (i : ι) :
    cuspRegion e S.otherHomeomorph (fun i => toOther '' B i) i =
      range (e i) ∪ (↑) '' (S.proj '' B i) := by
  refine congrArg (fun s => range (e i) ∪ (fun x : U => (x : M)) '' s) (Subset.antisymm ?_ ?_)
  · rintro x ⟨_, ⟨p, hp, rfl⟩, hx⟩
    exact ⟨p, hp, S.otherHomeomorph.injective ((S.otherHomeomorph_proj p).trans hx)⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, mem_image_of_mem _ hp, (S.otherHomeomorph_proj p).symm⟩

/-- **Embedded cusp neighbourhoods of the proofs are limits of official horoball systems.** Let `S`
be a complete hyperbolic structure on a subset `U` of a compact space `M`, and let `e i` be maps of
the torus to `M`. Horoballs `B i` give embedded neighbourhoods of the cusps in the sense of the
proofs exactly when `M` is a 3-manifold with interior `U` whose boundary consists of the disjoint
embedded tori `e i`, the cusps of `S` have a basis for which all smaller horoballs are an official
horoball system, and the image of each horoball is a neighbourhood of the torus with its index. -/
theorem isEmbeddedCuspNeighborhoods_iff [CompactSpace M] {B : ι → Set UpperHalfSpace} :
    IsEmbeddedCuspNeighborhoods e S.otherHomeomorph (fun i => toOther '' B i) ↔
      (TopManifold.IsTopologicalManifold 3 M ∧ U = (TopManifold.boundary 3 M)ᶜ ∧
        IsEmbedding (fun x : (_ : ι) × (Circle × Circle) => e x.1 x.2) ∧
        ⋃ i, range (e i) = TopManifold.boundary 3 M) ∧
      ∃ (k : ℕ) (σ : Fin k ≃ ι) (c : S.CuspBasis k) (g : Fin k → SL(2, ℂ)),
        (∀ (t : Fin k → ℝ) (ht : ∀ j, 1 < t j),
          c.IsHoroballSystem fun j => g j * dilationMatrix (t j) (one_pos.trans (ht j))) ∧
        ∀ j, B (σ j) = horoball (g j) ∧
          range (e (σ j)) ∪ (↑) '' (S.proj '' horoball (g j)) ∈ 𝓝ˢ (range (e (σ j))) := by
  constructor
  · intro h
    have hb := TopManifold.boundary_eq_other_of_other h.isManifold
    refine ⟨⟨.ofOther h.isManifold, ?_, h.isEmbedding, hb ▸ h.iUnion_range⟩, ?_⟩
    · rw [hb, Canon.manifoldBoundary, compl_compl, h.eq_manifoldInterior]
    choose g r hr hBi using h.isHoroball
    have hs : IsCuspSystem S.Γ g r := isCuspSystem h hr fun i p => by
      rw [hBi]
      exact ⟨by rintro ⟨q, hq, rfl⟩; rwa [inv_smul_smul], fun hp => ⟨_, hp, smul_inv_smul _ p⟩⟩
    have := finite_of_isCuspSystem hs
    obtain ⟨k, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
    obtain ⟨_, c, hc⟩ := (isCuspSystem_iff σ.symm).1 hs
    refine ⟨k, σ.symm, c, fun j => g (σ.symm j) * dilationMatrix (r (σ.symm j)) (hr _),
      fun t ht => ?_, fun j => ?_⟩
    · have := hc (fun j => r (σ.symm j) * t j) fun j => lt_mul_of_one_lt_right (hr _) (ht j)
      simpa only [mul_assoc, dilationMatrix_mul] using this
    · have hj : B (σ.symm j) = horoball (g (σ.symm j) * dilationMatrix (r (σ.symm j)) (hr _)) := by
        rw [horoball_mul_dilationMatrix]
        exact toOther.injective.image_injective ((hBi _).trans (image_toOther_setOf_lt_t _ _))
      exact ⟨hj, hj ▸ cuspRegion_eq (S := S) B _ ▸ h.mem_nhdsSet _⟩
  · rintro ⟨⟨hM, hU, hemb, hunion⟩, k, σ, c, g, hc, hg⟩
    have hs : IsCuspSystem S.Γ (fun i => g (σ.symm i)) fun _ => 1 :=
      (isCuspSystem_iff σ).2 ⟨fun _ => one_pos, c, fun t ht => by
        simpa only [Equiv.symm_apply_apply] using hc t ht⟩
    have hB : ∀ i, B i = horoball (g (σ.symm i)) := fun i => by
      simpa only [Equiv.apply_symm_apply] using (hg (σ.symm i)).1
    have hB' : ∀ i p, p ∈ B i ↔ 1 < ((moebius (g (σ.symm i)))⁻¹ p).t := fun i p => by
      rw [hB, ← mem_horoball_mul_dilationMatrix (hc := one_pos), dilationMatrix_one, mul_one]
    have hBi : ∀ i, Canon.UpperHalfSpace3.IsHoroball (toOther '' B i) := fun i =>
      ⟨g (σ.symm i), 1, one_pos, by rw [hB, image_toOther_setOf_lt_t]; rfl⟩
    have heq : ∀ i j (δ : otherGroup S.Γ),
        (((fun p => δ • p) '' (toOther '' B i)) ∩ toOther '' B j).Nonempty →
          i = j ∧ (fun p => δ • p) '' (toOther '' B i) = toOther '' B j := fun i j δ hne => by
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      rw [image_otherGroupEquiv, ← image_inter toOther.injective, image_nonempty] at hne
      obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := hne
      obtain ⟨rfl, w, hw⟩ := hs.eq_of_mem i j γ.1 γ.2 ((moebius (g (σ.symm i)))⁻¹ p)
        ((hB' i p).1 hp) (by rw [IsometryEquiv.apply_inv_self]; exact (hB' j _).1 hq)
      rw [image_otherGroupEquiv, hB, image_horoball_of_shift (eq_cuspTranslation_iff.1 hw)]
      exact ⟨rfl, rfl⟩
    have hpd := S.isUniformizingGroup.properlyDiscontinuous
    obtain ⟨K, hK, hcov⟩ := hs.exists_isCompact
    refine ⟨hM.toOther, by rw [hU, hM.compl_boundary_eq_other], S.isUniformizingGroup, hemb,
      hunion.trans hM.boundary_eq_other, hBi, heq, fun i => ?_, fun δ hδ hδ' =>
        exists_image_eq_of_parabolic_of_isCompact S.isUniformizingGroup.eq_one_of_smul_eq hBi heq
          ((hK.image toOther.continuous).image continuous_quotient_mk') (fun q => ?_) hδ hδ'⟩
    · obtain ⟨j, rfl⟩ := σ.surjective i
      rw [cuspRegion_eq, (hg j).1]
      exact (hg j).2
    · obtain ⟨p, rfl⟩ := toOther.surjective q
      obtain ⟨γ, hγ, hp | ⟨i, hi⟩⟩ := hcov p
      · refine Or.inl ⟨toOther (γ p), mem_image_of_mem _ hp, Quotient.sound'
          (MulAction.orbitRel_apply.2 ⟨otherGroupEquiv S.Γ ⟨γ, hγ⟩, otherGroupEquiv_smul _ _⟩)⟩
      · refine Or.inr ⟨i, otherGroupEquiv S.Γ ⟨γ, hγ⟩, ?_⟩
        rw [otherGroupEquiv_smul]
        exact mem_image_of_mem _ ((hB' _ _).2 hi)

end Published2.Links.CuspNeighbourhoods

end
