/-
The circles of a cut surface are essential, and the pieces of its covering are simply connected.
-/
import Canon.Lemmas.FurtherTheory.CutSystem.PlanarComplement
import Canon.Lemmas.FurtherTheorems.FibredClass.PieceComponent
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.CutPieces
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.Essential
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer

/-!
# Circles and pieces of a cut surface

A compact surface is cut along essential curves.  No power of a boundary circle of one of the pieces
is null-homotopic in the surface, so the preimages of the pieces in the universal covering have
simply connected components.

## Main results

* `FurtherTheorems.FibredClass.IsPantsSystem.not_nullhomotopic`: the curves and the boundary circles
  are not null-homotopic.
* `FurtherTheorems.FibredClass.IsCut.isOpen_range`: the open pieces are open in the surface.
* `FurtherTheorems.FibredClass.IsCut.simplyConnectedSpace_connectedComponentIn`: the components of
  their preimages are simply connected.
-/

open Set Function Topology Surface
open scoped Manifold ContDiff NNReal Real

namespace FurtherTheorems.FibredClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] {g n m : ℕ}

/-- The curves of a system and the boundary circles are not null-homotopic. -/
theorem IsPantsSystem.not_nullhomotopic {𝒞 : Set (Set S)} (h : IsPantsSystem 𝒞)
    (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    {δ : C(Circle, S)} (hδ : Injective δ)
    (hδ𝒞 : range δ ∈ 𝒞 ∨ range δ ⊆ (𝓡∂ 2).boundary S) : ¬ δ.Nullhomotopic := by
  intro h0
  have := h.finite.to_subtype
  have hexp : range (fun t => δ (Circle.exp (2 * π * t))) = range δ := by
    refine Surjective.range_comp (g := δ) fun z => ?_
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t / (2 * π), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  refine not_homotopic_refl_of_pieces (C := fun c : 𝒞 => (c : Set S)) hS
    (fun c => (h.isInnerCurve c c.2).isSimpleClosedCurve)
    (fun c d hcd => (h.compat c.2 d.2 fun e => hcd (Subtype.ext e)).1)
    (fun c => ((𝓡∂ 2).disjoint_interior_boundary).mono_left (h.isInnerCurve c c.2).1)
    (fun x hx => ?_) (c := fun t => δ (Circle.exp (2 * π * t))) (by fun_prop) (fun t => ?_)
    (fun t t' ht => ?_) (hexp ▸ hδ𝒞.imp_left fun h => ⟨⟨_, h⟩, rfl⟩) one_pos
    ((FundamentalGroup.circleLoop δ).cast (by simp) (by simp)) (fun t => ?_) ?_
  · rw [← sUnion_eq_iUnion] at hx ⊢
    obtain ⟨a, b, hab, h3⟩ := h.exists_isOfType o hS hgn ⟨x, hx, rfl⟩
    exact ⟨a, b, h3, hab⟩
  · simp only [mul_add, mul_one, Circle.periodic_exp _]
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hδ ht)
    exact ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [mul_add, hm]; push_cast; ring)⟩
  · simp only [Nat.cast_one, one_mul]
    rfl
  · exact Path.Homotopic.of_forall_eq (p' := FundamentalGroup.circleLoop δ)
      (q' := Path.refl (δ 1)) (fun _ => rfl) (fun _ => by simp)
      ((FundamentalGroup.circleLoop_homotopic_refl_iff δ).2 h0)

variable {γ : Fin m → ℝ → S} {κ : Fin m → unitInterval × Circle → S} {Q : Piece γ → Set S}
  {j : S → S}

/-- The open pieces of a cut surface are carried onto open sets. -/
theorem IsCut.isOpen_range (hcut : IsCut γ κ Q j) (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    (hγ : IsPantsSystem (range fun i => range (γ i))) (k : Piece γ) :
    IsOpen (range ((↑) ∘ (hcut.mapsTo k).restrict j k.1 (Q k) : k.1 → S)) := by
  obtain ⟨a, b, hab, -⟩ := hγ.exists_isOfType o hS hgn k.2
  obtain ⟨i, c, hc, -⟩ := hcut.exists_completion k
  obtain ⟨_⟩ := FurtherTheory.CurveSurgery.exists_chartedSpace hab.isPlanarAt
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := hS
  exact (StableMappingClass.EarleEells.isOpenEmbedding_of_injective_into
    (StandardModel.exists_chart g) e (continuous_subtype_val.comp hc.interior.continuous)
    (Subtype.val_injective.comp hc.interior.injective)).1.isOpen_range

/-- The boundary circles of the pieces of a cut surface are essential: no power of such a circle is
null-homotopic. -/
theorem IsCut.not_nullhomotopic (hcut : IsCut γ κ Q j) (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    (hγ : IsPantsSystem (range fun i => range (γ i))) {δ : C(Circle, S)} (hδ : Injective δ)
    (h : (∃ i r, (r = 0 ∨ r = 1) ∧ ∀ z, δ z = κ i (r, z)) ∨ ∀ z, δ z ∈ (𝓡∂ 2).boundary S) {m : ℤ}
    (hm : m ≠ 0) : ¬ (δ.comp (Circle.zpowMap m)).Nullhomotopic := by
  intro h0
  have h1 := FundamentalGroup.nullhomotopic_of_comp_zpowMap (fun y a ha =>
    have := isMulTorsionFree_fundamentalGroup hS y
    ha.eq_one') hm h0
  obtain ⟨i, r, hr, hi⟩ | h := h
  swap
  · exact hγ.not_nullhomotopic o hS hgn hδ (.inr (range_subset_iff.2 h)) h1
  -- the middle circle
  have hκ := hcut.isCollarFamily.continuous i
  let s : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
  let w := PathConnectedSpace.somePath r s
  let δ' : C(Circle, S) := ⟨fun z => κ i (s, z), by fun_prop⟩
  have h2 : δ.Homotopic δ' := ⟨{
    toFun := fun p => κ i (w p.1, p.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun z => by simp [hi]
    map_one_left := fun z => by simp [δ'] }⟩
  obtain ⟨y, hy⟩ := h1
  refine hγ.not_nullhomotopic o hS hgn (δ := δ') (fun z z' h => ?_) (.inl ⟨i, ?_⟩)
    ⟨y, h2.symm.trans hy⟩
  · exact (Prod.mk.inj ((hcut.isCollarFamily.isClosedEmbedding i).injective h)).2
  · refine (hcut.image_half i).symm.trans ?_
    ext x
    constructor
    · rintro ⟨⟨t, z⟩, ht, rfl⟩
      obtain rfl : t = s := Subtype.ext ht
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(s, z), rfl, rfl⟩

/-- The components of the preimage of an open piece of a cut surface are simply connected, if those
of the covering are. -/
theorem IsCut.simplyConnectedSpace_connectedComponentIn (hcut : IsCut γ κ Q j)
    (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    (hγ : IsPantsSystem (range fun i => range (γ i))) {E Γ : Type*} [TopologicalSpace E] [Group Γ]
    [MulAction Γ E] {q : E → S} (hq : IsQuotientCoveringMap q Γ)
    (hE : ∀ y : E, SimplyConnectedSpace (connectedComponent y)) {k : Piece γ} {y : E}
    (hy : q y ∈ range ((↑) ∘ (hcut.mapsTo k).restrict j k.1 (Q k) : k.1 → S)) :
    SimplyConnectedSpace (connectedComponentIn
      (q ⁻¹' range ((↑) ∘ (hcut.mapsTo k).restrict j k.1 (Q k) : k.1 → S)) y) := by
  have := hS.connectedSpace
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) S
  have : LocallyPathConnectedSpace E := hq.isCoveringMap.locallyPathConnectedSpace
  have : CompactSpace (Q k) := isCompact_iff_compactSpace.1 (hcut.isClosed k).isCompact
  obtain ⟨a, c, hc, hb⟩ := hcut.exists_completion k
  refine hc.simplyConnectedSpace_connectedComponentIn (e := ⟨Subtype.val, continuous_subtype_val⟩)
    Subtype.val_injective (hcut.isOpen_range o hS hgn hγ k) (fun i m hm => ?_) hq hE hy
  exact hcut.not_nullhomotopic o hS hgn hγ (δ := ⟨fun z => c (i, z, 0),
    continuous_subtype_val.comp (hc.collar.continuous.comp (by fun_prop))⟩)
    (fun z z' h => (Prod.mk.inj (Prod.mk.inj (hc.collar.injective (Subtype.ext h))).2).1) (hb i) hm

end FurtherTheorems.FibredClass
