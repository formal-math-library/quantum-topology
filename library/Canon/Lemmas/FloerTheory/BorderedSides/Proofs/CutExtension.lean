/-
Homeomorphisms of surfaces extended over the balls cut along their curves.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBallHandlebody
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.ProductCutBall

/-!
# Extending over cut balls

The curves of a cut ball are disjoint and do not separate its surface, so over a handlebody it is
a cutting map.  A bijection of two such surfaces which carries the curves to the curves therefore
extends over the two bodies.

## Main results

* `FloerTheory.BorderedSides.isOfType_and_isClosed_of_handlebody`: the surface of a handlebody.
* `FloerTheory.BorderedSides.exists_extend_isBallCut`: **the extension**.
-/

noncomputable section

open Set Metric Function Topology BorderedFloer.Gluing

namespace FloerTheory.BorderedSides

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*} {m : ℕ} {U F : Set X}

/-- A curve of a cut ball is a simple closed curve of the surface. -/
theorem isSimpleClosedCurve_of_isBallCut {c : ι → Set X} {G : E3 → X}
    {d : ι × Bool → E2 → E3} (h : IsBallCut U F c G d) (i : ι) :
    Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' c i : Set F) := by
  set L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ u : Circle, L (u : ℂ) ∈ sphere (0 : E2) 1 := fun u => by
    rw [mem_sphere_zero_iff_norm, L.norm_map]
    exact Circle.norm_coe u
  set γ : Circle → X := fun u => G (d (i, true) (L u))
  have hγ : Continuous γ := h.continuousOn_map.comp_continuous
    ((h.continuousOn_disc _).comp_continuous (L.continuous.comp continuous_subtype_val)
      fun u => sphere_subset_closedBall (hL u))
    fun u => h.disc_mem_closedBall _ (sphere_subset_closedBall (hL u))
  have hγi : Injective γ := fun u v e => Subtype.ext (L.injective (h.rim_eq_or (hL u) (hL v) e))
  refine ⟨fun u => ⟨γ u, (h.apply_rim_mem _ (hL u)).1⟩,
    IsEmbedding.subtypeVal.of_comp_iff.1 (hγ.isClosedEmbedding hγi).isEmbedding, ?_⟩
  ext ⟨x, hx⟩
  simp only [mem_range, mem_preimage, Subtype.mk.injEq]
  constructor
  · rintro ⟨u, rfl⟩
    exact (h.apply_rim_mem (i, true) (hL u)).2
  · intro hxc
    obtain ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ := (h.rim_eq (i, true)).ge hxc
    refine ⟨⟨L.symm θ, mem_sphere_zero_iff_norm.2 ?_⟩, by simp [γ]⟩
    rw [L.symm.norm_map]
    exact mem_sphere_zero_iff_norm.1 hθ

/-- The surface of a handlebody is compact of its genus. -/
theorem isOfType_and_isClosed_of_handlebody (hFU : F ⊆ U) (Φ : U ≃ₜ Manifold3.handlebody m)
    (hΦ : ∀ x : U, (x : X) ∈ F ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody m)) :
    Surface.IsOfType F m 0 0 ∧ IsClosed F := by
  have hsub : frontier (Manifold3.handlebody m) ⊆ Manifold3.handlebody m :=
    (Manifold3.isCompact_handlebody m).isClosed.frontier_subset
  let η : frontier (Manifold3.handlebody m) ≃ₜ F :=
    { toFun := fun y => ⟨Φ.symm ⟨y, hsub y.2⟩, (hΦ _).2 (by rw [Φ.apply_symm_apply]; exact y.2)⟩
      invFun := fun x => ⟨Φ ⟨x, hFU x.2⟩, (hΦ ⟨x, hFU x.2⟩).1 x.2⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp)
      continuous_toFun := (continuous_subtype_val.comp (Φ.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (Φ.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  refine ⟨(Manifold3.isOfType_frontier_handlebody m).of_homeomorph η, ?_⟩
  have : CompactSpace (frontier (Manifold3.handlebody m)) :=
    isCompact_iff_compactSpace.1 ((Manifold3.isCompact_handlebody m).of_isClosed_subset
      isClosed_frontier hsub)
  have : CompactSpace F := η.compactSpace
  exact (isCompact_iff_compactSpace.2 this).isClosed

/-- Over a handlebody a cut ball is a cutting map. -/
theorem nonempty_cuttingMap_of_handlebody {c : Fin m → Set X} {G : E3 → X}
    {d : Fin m × Bool → E2 → E3} (h : IsBallCut U F c G d) (Φ : U ≃ₜ Manifold3.handlebody m)
    (hΦ : ∀ x : U, (x : X) ∈ F ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody m)) :
    Nonempty (Canon.CuttingMap U F c) := by
  obtain ⟨c', ⟨P'⟩, hs', hd', hk'⟩ := exists_standardCut m
  have hk := FarFloer.LensSpace.isConnected_sdiff_curves h
  have : Nonempty X := ⟨hk.nonempty.choose⟩
  obtain ⟨f, hf, hbij, himage⟩ := exists_bijOn_curves (Manifold3.isOfType_frontier_handlebody m)
    (isOfType_and_isClosed_of_handlebody h.subset Φ hΦ).1 P'.curve_subset h.curve_subset hs'
    (isSimpleClosedCurve_of_isBallCut h) hd'
    (fun _ _ hij => FarFloer.LensSpace.disjoint_curves_of_isBallCut h hij) hk' hk
  exact h.nonempty_cuttingMap P' isClosed_frontier hf hbij himage

/-- **A bijection of the surfaces carrying curves to curves extends over cut balls**, if one of
them is a handlebody. -/
theorem exists_extend_isBallCut {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U' F' : Set Y}
    {c₁ : ι → Set X} {c₂ : ι → Set Y} {G₁ : E3 → X} {d₁ : ι × Bool → E2 → E3} {G₂ : E3 → Y}
    {d₂ : ι × Bool → E2 → E3} (h : IsBallCut U F c₁ G₁ d₁) (h' : IsBallCut U' F' c₂ G₂ d₂)
    (σ : Fin m ≃ ι) (hF : IsClosed F) (Φ : U' ≃ₜ Manifold3.handlebody m)
    (hΦ : ∀ y : U', (y : Y) ∈ F' ↔ (Φ y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody m))
    {f : Y → X} (hf : ContinuousOn f F') (hbij : BijOn f F' F) (hc : ∀ i, f '' c₂ i = c₁ i) :
    ∃ Ψ : Y → X, ContinuousOn Ψ U' ∧ BijOn Ψ U' U ∧ EqOn Ψ f F' := by
  have hF' := (isOfType_and_isClosed_of_handlebody h'.subset Φ hΦ).2
  obtain ⟨P'⟩ := nonempty_cuttingMap_of_handlebody (h'.reindex σ) Φ hΦ
  obtain ⟨P⟩ := (h.reindex σ).nonempty_cuttingMap P' hF' hf hbij fun i => hc (σ i)
  exact P.exists_extend P' hF hF' hf hbij fun i => hc (σ i)

end FloerTheory.BorderedSides
