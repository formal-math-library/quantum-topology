import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Handles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.HandleTorus
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Sheets with handles

Let `f` be a map of a closed four-manifold to a space `Y`, and `W` an open set of `Y`.  A sheet of
the complement of `W` is a flat open disc with a tube, over which `f` is regular, with the handles
of the surface over it.

## Main definitions

* `HandleCalculus.Gompf.IsHandleSheet`: the sheets.

## Main results

* `HandleCalculus.Gompf.IsHandleSheet.comp`: a sheet seen in another manifold.
-/

open Set Function Filter Topology Canon
open HandleCalculus.Wall (ClosedFour squash)
open scoped Manifold ContDiff

noncomputable section

namespace Canon.EdgeTwist

/-- Classes that generate the homology are carried by a homeomorphism. -/
theorem iSup_range_pushHomology_homeomorph {X Y C R : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace C] [CommRing R] {k : ℕ} {ι : Type*} (θ : EdgeTwist Y R)
    (E : X ≃ₜ Y) {c : ι → C(C, X)}
    (h : ⨆ i, LinearMap.range ((θ.comap (E : C(X, Y))).pushHomology (c i) k) = ⊤) :
    ⨆ i, LinearMap.range (θ.pushHomology ((E : C(X, Y)).comp (c i)) k) = ⊤ := by
  have h1 := θ.range_pushHomology_comp_le (k := k) (E : C(X, Y)) (E.symm : C(Y, X))
  rw [show (E : C(X, Y)).comp (E.symm : C(Y, X)) = .id Y from
    ContinuousMap.ext E.apply_symm_apply] at h1
  refine top_le_iff.1 fun x _ => ?_
  obtain ⟨y, rfl⟩ := h1 ⟨x, θ.pushHomology_id x⟩
  have h2 : LinearMap.range (θ.pushHomology (E : C(X, Y)) k) ≤
      ⨆ i, LinearMap.range (θ.pushHomology ((E : C(X, Y)).comp (c i)) k) := by
    rw [← Submodule.map_top, ← h, Submodule.map_iSup]
    refine iSup_mono fun i => ?_
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, θ.pushHomology_comp (E : C(X, Y)) (c i) z⟩
  exact h2 ⟨y, rfl⟩

end Canon.EdgeTwist

namespace HandleCalculus.Gompf

variable {M M' : ClosedFour} {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {g : ℕ}

/-- A **sheet with handles** of the complement of `W`: a tube `φ` of an open disc in the target with
a tube of the surface over the disc, and handles `e i` of this surface whose curves generate its
first homology over every ring. -/
structure IsHandleSheet (f : C(M.carrier, Y)) (W : Set Y) (φ : CellModel 2 2 → Y)
    (e : Fin g → HandleModel → M.carrier) : Prop where
  isOpenEmbedding : IsOpenEmbedding φ
  mem_iff : ∀ p, φ p ∈ W ↔ p.2 ≠ 0
  isPathConnected : IsPathConnected (f ⁻¹' (φ '' {p | p.2 = 0}))
  exists_tube : ∃ t : ↥(f ⁻¹' (φ '' {p | p.2 = 0})) × EuclideanSpace ℝ (Fin 2) → M.carrier,
    IsOpenEmbedding t ∧ (∀ p, t (p, 0) = p) ∧
      ∀ p v, ∃ x, ∃ r : ℝ, 0 < r ∧ f (t (p, v)) = φ (x, r • v)
  isLocalDiffeomorphAt : ∀ i, ∀ p ∈ wedge,
    IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ (e i) (p, 0)
  preservesAt : ∀ i, ∀ p ∈ wedge,
    ((Surface.circleOrientation.prod Surface.circleOrientation).prod
      (Manifold.Orientation.euclidean 2)).PreservesAt M.orientation (e i) (p, 0)
  injOn : ∀ i, InjOn (fun p => e i (p, 0)) wedge
  disjoint : Pairwise fun i j =>
    Disjoint ((fun p => e i (p, 0)) '' wedge) ((fun p => e j (p, 0)) '' wedge)
  exists_normal : ∃ δ > 0, ∀ i, ∀ p ∈ wedge,
    ∀ᶠ q in 𝓝 ((p, 0) : HandleModel), ∃ x, f (e i q) = φ (x, squash δ q.2)
  exists_curves : ∀ (R : Type) [CommRing R],
    ∃ c : Fin g ⊕ Fin g → C(Circle, ↥(f ⁻¹' (φ '' {p | p.2 = 0}))),
      (∀ i z, (c (.inl i) z : M.carrier) = e i ((z, 1), 0)) ∧
      (∀ i z, (c (.inr i) z : M.carrier) = e i ((1, z), 0)) ∧
      ⨆ i, LinearMap.range ((EdgeTwist.trivial _ R).pushHomology (c i) 1) = ⊤

variable {f : C(M.carrier, Y)} {W : Set Y} {φ : CellModel 2 2 → Y}
  {e : Fin g → HandleModel → M.carrier} {f' : C(M'.carrier, Y')} {W' : Set Y'}
  {φ' : CellModel 2 2 → Y'} {σ : M.carrier → M'.carrier}

/-- **A sheet seen in another manifold.**  The map `σ` identifies the part over the tube with that
over a tube of another map. -/
theorem IsHandleSheet.comp (h : IsHandleSheet f W φ e) (hφ' : IsOpenEmbedding φ')
    (hW' : ∀ p, φ' p ∈ W' ↔ p.2 ≠ 0)
    (hσ : ∀ x, f x ∈ range φ → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ σ x)
    (hσo : ∀ x, f x ∈ range φ → M.orientation.PreservesAt M'.orientation σ x)
    (hσi : BijOn σ (f ⁻¹' range φ) (f' ⁻¹' range φ'))
    (hσf : ∀ x p, f x = φ p → f' (σ x) = φ' p) : IsHandleSheet f' W' φ' fun i => σ ∘ e i := by
  have hU : IsOpen (f ⁻¹' range φ) := h.isOpenEmbedding.isOpen_range.preimage f.continuous
  have hσe : IsOpenEmbedding fun x : f ⁻¹' range φ => σ x := by
    refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun x =>
      (hσ x x.2).contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt)
      (fun x y hxy => Subtype.ext (hσi.injOn x.2 y.2 hxy)) (IsOpenMap.of_nhds_le fun x => ?_)
    rw [show (fun x : f ⁻¹' range φ => σ x) = σ ∘ Subtype.val from rfl, ← Filter.map_map]
    exact ((congrArg _ (hU.isOpenEmbedding_subtypeVal.map_nhds_eq x)).trans
      (IsLocalDiffeomorphAt.map_nhds_eq' (hσ x x.2))).ge
  -- the surfaces over the discs
  have hA : ∀ x ∈ f ⁻¹' (φ '' {p | p.2 = 0}), f x ∈ range φ := fun x hx => image_subset_range _ _ hx
  have hAe : IsEmbedding fun x : f ⁻¹' (φ '' {p | p.2 = 0}) => σ x :=
    hσe.isEmbedding.comp (IsEmbedding.inclusion hA)
  have hAr : range (fun x : f ⁻¹' (φ '' {p | p.2 = 0}) => σ x) = f' ⁻¹' (φ' '' {p | p.2 = 0}) := by
    ext y
    constructor
    · rintro ⟨⟨x, p, hp, hx⟩, rfl⟩
      exact ⟨p, hp, (hσf x p hx.symm).symm⟩
    · rintro ⟨p, hp, hy⟩
      obtain ⟨x, ⟨p', hx⟩, rfl⟩ := hσi.surjOn (show y ∈ f' ⁻¹' range φ' from ⟨p, hy⟩)
      obtain rfl : p = p' := hφ'.injective (hy.trans (hσf x p' hx.symm))
      exact ⟨⟨x, p, hp, hx⟩, rfl⟩
  let E := hAe.toHomeomorph.trans (.setCongr hAr)
  have hE : ∀ x, (E x : M'.carrier) = σ x := fun _ => rfl
  have hfe : ∀ i, ∀ p ∈ wedge, f (e i (p, 0)) ∈ range φ := fun i p hp => by
    obtain ⟨δ, -, h1⟩ := h.exists_normal
    obtain ⟨x, hx⟩ := (h1 i p hp).self_of_nhds
    exact ⟨_, hx.symm⟩
  refine ⟨hφ', hW', ?_, ?_, fun i p hp => ?_, fun i p hp => ?_, fun i p hp q hq hpq => ?_,
    fun i j hij => ?_, ?_, fun R _ => ?_⟩
  · have := isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected
    exact isPathConnected_iff_pathConnectedSpace.2 (E.surjective.pathConnectedSpace E.continuous)
  · obtain ⟨t, ht, ht0, htf⟩ := h.exists_tube
    have htU : ∀ p, t p ∈ f ⁻¹' range φ := fun p => by
      obtain ⟨x, r, -, hx⟩ := htf p.1 p.2
      exact ⟨_, hx.symm⟩
    have ht' : IsOpenEmbedding (codRestrict t _ htU) :=
      .of_comp (codRestrict t _ htU) hU.isOpenEmbedding_subtypeVal ht
    refine ⟨fun p => σ (t (E.symm p.1, p.2)), ?_, fun p => ?_, fun p v => ?_⟩
    · exact (hσe.comp ht').comp (E.symm.isOpenEmbedding.prodMap .id)
    · refine (congrArg σ (ht0 _)).trans ?_
      rw [← hE, E.apply_symm_apply]
    · obtain ⟨x, r, hr, hx⟩ := htf (E.symm p) v
      exact ⟨x, r, hr, hσf _ _ hx⟩
  · exact IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt i p hp) (hσ _ (hfe i p hp))
  · exact (hσo _ (hfe i p hp)).comp (h.preservesAt i p hp)
      ((hσ _ (hfe i p hp)).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphAt i p hp).mdifferentiableAt (by simp))
  · exact h.injOn i hp hq (hσi.injOn (hfe i p hp) (hfe i q hq) hpq)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    exact Set.disjoint_left.1 (h.disjoint hij) ⟨p, hp, rfl⟩
      ⟨q, hq, hσi.injOn (hfe j q hq) (hfe i p hp) hpq⟩
  · obtain ⟨δ, hδ, h1⟩ := h.exists_normal
    refine ⟨δ, hδ, fun i p hp => (h1 i p hp).mono fun q ⟨x, hx⟩ => ⟨x, hσf _ _ hx⟩⟩
  · obtain ⟨c, h1, h2, h3⟩ := h.exists_curves R
    refine ⟨fun i => (E : C(_, _)).comp (c i), fun i z => ?_, fun i z => ?_, ?_⟩
    · exact (hE _).trans (congrArg σ (h1 i z))
    · exact (hE _).trans (congrArg σ (h2 i z))
    · exact (EdgeTwist.trivial _ R).iSup_range_pushHomology_homeomorph E h3

end HandleCalculus.Gompf
