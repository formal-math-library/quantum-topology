import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.AlgebraicTopology.RelativeCup
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.FundamentalCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.ClopenCover

/-!
# Squares on a piece of a cut

A rational class of a four-dimensional gluing which vanishes on one piece and on the far end of
the other has a lift relative to both, so its square is the square of its restriction to the
piece that is left: the fundamental cycle of the gluing is that of the piece up to chains where
the lift vanishes.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.exists_map_id_eq_of_map_eq_zero`:
  lifts relative to two disjoint closed pieces.
* `FurtherProofs.DInvariant.FloerAnalysis.exists_isCupSquare_of_sub_mem`: the comparison of
  squares.
* `FurtherProofs.DInvariant.FloerAnalysis.exists_isCupSquare_left`,
  `FurtherProofs.DInvariant.FloerAnalysis.exists_isCupSquare_right`: squares on the pieces of a
  gluing. -/

open scoped Manifold ContDiff

open Set AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology

open _root_.AlgebraicTopology.relativeCohomology

/-- A class which vanishes on two disjoint closed embedded pieces comes from a class relative to
their union. -/
theorem exists_map_id_eq_of_map_eq_zero (R : Type) [CommRing R] {X U₁ U₂ : Type}
    [TopologicalSpace X] [TopologicalSpace U₁] [TopologicalSpace U₂] (n : ℕ) (f₁ : C(U₁, X))
    (f₂ : C(U₂, X)) (hf₁ : Topology.IsClosedEmbedding f₁) (hf₂ : Topology.IsClosedEmbedding f₂)
    (hd : Disjoint (range f₁) (range f₂)) (c : relativeCohomology R X R (∅ : Set X) n)
    (h₁ : map R R n f₁ (mapsTo_empty (f₁ : U₁ → X) ∅) c = 0)
    (h₂ : map R R n f₂ (mapsTo_empty (f₂ : U₂ → X) ∅) c = 0) :
    ∃ d : relativeCohomology R X R (range f₁ ∪ range f₂) n,
      map R R n (ContinuousMap.id X) (mapsTo_empty _ _) d = c := by
  set S : Set X := range f₁ ∪ range f₂
  let g₁ : C(U₁, ↥S) := ⟨fun u => ⟨f₁ u, Or.inl ⟨u, rfl⟩⟩, f₁.continuous.subtype_mk _⟩
  let g₂ : C(U₂, ↥S) := ⟨fun u => ⟨f₂ u, Or.inr ⟨u, rfl⟩⟩, f₂.continuous.subtype_mk _⟩
  have e₁ : range g₁ = Subtype.val ⁻¹' range f₁ := by
    ext y; exact ⟨fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
  have e₂ : range g₂ = Subtype.val ⁻¹' range f₂ := by
    ext y; exact ⟨fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
  have hc₁ : IsClosed (range g₁) := e₁ ▸ hf₁.isClosed_range.preimage continuous_subtype_val
  have hc₂ : IsClosed (range g₂) := e₂ ▸ hf₂.isClosed_range.preimage continuous_subtype_val
  have hdisj : Disjoint (range g₁) (range g₂) := by
    rw [e₁, e₂]; exact hd.preimage _
  have hcover : ∀ y : ↥S, y ∈ range g₁ ∨ y ∈ range g₂ := fun y => by
    rw [e₁, e₂]; exact y.2
  have ecompl : (range g₁)ᶜ = range g₂ := subset_antisymm
    (fun y hy => (hcover y).resolve_left hy) fun y hy h => disjoint_left.1 hdisj h hy
  have hcl₁ : IsClopen (range g₁) := ⟨hc₁, by rw [← isClosed_compl_iff, ecompl]; exact hc₂⟩
  have hcl₂ : IsClopen (range g₂) := ecompl ▸ hcl₁.compl
  have hι : MapsTo ((ContinuousMap.id X).restrict S) (Subtype.val ⁻¹' (∅ : Set X)) ∅ :=
    fun _ hy => hy
  refine exists_map_id_eq_of_map_restrict_eq_zero R R n (mapsTo_empty _ _) hι c
    (eq_of_map_eq_of_map_eq n g₁ g₂ (.of_comp g₁.continuous continuous_subtype_val hf₁.isEmbedding)
      hcl₁ (.of_comp g₂.continuous continuous_subtype_val hf₂.isEmbedding) hcl₂ hdisj hcover
      (S₁ := ∅) (S₂ := ∅) (mapsTo_empty _ _) (fun _ hy => hy.elim) (mapsTo_empty _ _)
      (fun _ hy => hy.elim) ?_ ?_)
  · rw [map_zero, ← h₁, ← LinearMap.comp_apply, ← map_comp]
    rfl
  · rw [map_zero, ← h₂, ← LinearMap.comp_apply, ← map_comp]
    rfl

end FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {X U : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace U] [ChartedSpace (EuclideanHalfSpace 4) U]
  [IsManifold (𝓡∂ 4) ∞ U] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {oU : Manifold.Orientation (𝓡∂ 4) U}

/-- **Squares along a map.**  If fundamental cycles of `U` and `X` differ, through `f : U → X`,
by a chain in `S ⊇ ∂X`, and `f` takes `∂U` into `S`, then a class with a lift relative to `S` and
its pull-back have a common square. -/
theorem exists_isCupSquare_of_sub_mem {S : Set X} (hS : (𝓡∂ 4).boundary X ⊆ S) (f : C(U, X))
    (hf : MapsTo f ((𝓡∂ 4).boundary U) S) {z : singularChain X (2 + 2)}
    {w : singularChain U (2 + 2)} (hz : Manifold.IsFundamentalCycle oX z)
    (hw : Manifold.IsFundamentalCycle oU w)
    (hzw : z - singularChainPush (2 + 2) f w ∈ singularChainsIn X S (2 + 2))
    (d : relativeCohomology ℚ X ℚ S 2) :
    ∃ q, IsCupSquare oX (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X)
        (mapsTo_empty _ _) d) q ∧
      IsCupSquare oU (relativeCohomology.map ℚ ℚ 2 f (mapsTo_empty _ _)
        (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (mapsTo_empty _ S) d)) q := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  have hid : MapsTo (ContinuousMap.id X) ((𝓡∂ 4).boundary X) S := fun _ hx => hS hx
  refine ⟨_, ⟨z, relativeCocycleMap ℚ ℚ 2 (ContinuousMap.id X) hid φ, hz, ?_, rfl⟩,
    ⟨w, relativeCocycleMap ℚ ℚ 2 f hf φ, hw, ?_, ?_⟩⟩
  · rw [← relativeCohomology.map_mk, ← LinearMap.comp_apply, ← relativeCohomology.map_comp]
    rfl
  · rw [← relativeCohomology.map_mk, ← LinearMap.comp_apply, ← relativeCohomology.map_comp,
      ← LinearMap.comp_apply, ← relativeCohomology.map_comp]
    · rfl
    · exact mapsTo_empty _ _
  · show Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2
        (singularCochainMap ℚ ℚ 2 (ContinuousMap.id X) φ.1)
        (singularCochainMap ℚ ℚ 2 (ContinuousMap.id X) φ.1)) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2
        (singularCochainMap ℚ ℚ 2 f φ.1) (singularCochainMap ℚ ℚ 2 f φ.1)) w
    rw [singularCochainMap_id, LinearMap.id_apply, ← singularCochainMap_cochainCup,
      linearCombination_singularCochainMap_eq]
    refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans ?_)
    exact linearCombination_eq_zero_of_mem_relativeCochains
      (cochainCup_mem_relativeCocycles (LinearMap.mul ℚ ℚ) φ.2 φ.2).1 hzw

variable {M N P : BordismB.ClosedOrientedManifold 3} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {W : BordismB M P} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}

/-- The two ends make the boundary of a bordism. -/
theorem boundary_eq_range_ends (V : BordismB M N) :
    (𝓡∂ 4).boundary V.carrier = range V.inEnd ∪ range V.outEnd := by
  rw [show range V.inEnd = V.inCollar '' {p | p.1.1 0 = 0} from V.image_inCollar_zero.symm,
    show range V.outEnd = V.outCollar '' {p | p.1.1 0 = 0} from V.image_outCollar_zero.symm,
    ← V.boundary_eq]

/-- Fundamental cycles of the pieces whose images add up to one of the gluing. -/
theorem exists_isFundamentalCycle_pieces (h : BordismB.IsGluing W₁ W₂ W j₁ j₂) :
    ∃ (w₁ : singularChain W₁.carrier (2 + 2)) (w₂ : singularChain W₂.carrier (2 + 2)),
      Manifold.IsFundamentalCycle W₁.orientation w₁ ∧
      Manifold.IsFundamentalCycle W₂.orientation w₂ ∧
      Manifold.IsFundamentalCycle W.orientation
        (singularChainPush (2 + 2) ⟨j₁, h.continuous_left⟩ w₁ +
          singularChainPush (2 + 2) ⟨j₂, h.continuous_right⟩ w₂) := by
  obtain ⟨y, hy⟩ := M.exists_isFundamentalCycle
  obtain ⟨y', hy'⟩ := N.exists_isFundamentalCycle
  obtain ⟨y'', hy''⟩ := P.exists_isFundamentalCycle
  obtain ⟨w₁, hw₁, hb₁⟩ := W₁.exists_isFundamentalCycle_boundary_eq hy hy'
  obtain ⟨w₂, hw₂, hb₂⟩ := W₂.exists_isFundamentalCycle_boundary_eq hy' hy''
  exact ⟨w₁, w₂, hw₁, hw₂, (h.isFundamentalCycle hw₁ hw₂ hb₁ hb₂).1⟩

/-- **The square on the first piece**: a class of a gluing which vanishes on the second piece and
on the incoming end has a square, which is that of its restriction to the first. -/
theorem exists_isCupSquare_left (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    (hM : Disjoint (range W.inEnd) (range j₂)) (c : relativeCohomology ℚ W.carrier ℚ ∅ 2)
    (h₂ : relativeCohomology.map ℚ ℚ 2 ⟨j₂, h.continuous_right⟩ (mapsTo_empty _ _) c =
      (0 : relativeCohomology ℚ W₂.carrier ℚ ∅ 2))
    (hin : relativeCohomology.map ℚ ℚ 2 W.inEnd (mapsTo_empty _ _) c =
      (0 : relativeCohomology ℚ M.carrier ℚ ∅ 2)) :
    ∃ q, IsCupSquare W.orientation c q ∧
      IsCupSquare W₁.orientation
        (relativeCohomology.map ℚ ℚ 2 ⟨j₁, h.continuous_left⟩ (mapsTo_empty _ _) c) q := by
  obtain ⟨w₁, w₂, hw₁, -, hz⟩ := exists_isFundamentalCycle_pieces h
  obtain ⟨d, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_eq_zero ℚ 2
    W.inEnd ⟨j₂, h.continuous_right⟩ W.isClosedEmbedding_inCollar_zero
    (h.continuous_right.isClosedEmbedding h.injective_right) hM c hin h₂
  refine exists_isCupSquare_of_sub_mem ?_ _ ?_ hz hw₁ ?_ d
  · rw [boundary_eq_range_ends]
    refine union_subset_union_right _ ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨_, DFunLike.congr_fun h.comp_outEnd_eq y⟩
  · rw [boundary_eq_range_ends]
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact Or.inl ⟨x, (DFunLike.congr_fun h.comp_inEnd_eq x).symm⟩
    · exact Or.inr ⟨_, (DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd y).symm⟩
  · rw [add_sub_cancel_left]
    exact singularChainPush_mem_singularChainsIn_of_forall (2 + 2) ⟨j₂, h.continuous_right⟩
      (fun q => Or.inr (mem_range_self q)) w₂

/-- **The square on the second piece**: a class of a gluing which vanishes on the first piece and
on the outgoing end has a square, which is that of its restriction to the second. -/
theorem exists_isCupSquare_right (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    (hP : Disjoint (range j₁) (range W.outEnd)) (c : relativeCohomology ℚ W.carrier ℚ ∅ 2)
    (h₁ : relativeCohomology.map ℚ ℚ 2 ⟨j₁, h.continuous_left⟩ (mapsTo_empty _ _) c =
      (0 : relativeCohomology ℚ W₁.carrier ℚ ∅ 2))
    (hout : relativeCohomology.map ℚ ℚ 2 W.outEnd (mapsTo_empty _ _) c =
      (0 : relativeCohomology ℚ P.carrier ℚ ∅ 2)) :
    ∃ q, IsCupSquare W.orientation c q ∧
      IsCupSquare W₂.orientation
        (relativeCohomology.map ℚ ℚ 2 ⟨j₂, h.continuous_right⟩ (mapsTo_empty _ _) c) q := by
  obtain ⟨w₁, w₂, -, hw₂, hz⟩ := exists_isFundamentalCycle_pieces h
  obtain ⟨d, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_eq_zero ℚ 2
    ⟨j₁, h.continuous_left⟩ W.outEnd (h.continuous_left.isClosedEmbedding h.injective_left)
    W.isClosedEmbedding_outCollar_zero hP c h₁ hout
  refine exists_isCupSquare_of_sub_mem ?_ _ ?_ hz hw₂ ?_ d
  · rw [boundary_eq_range_ends]
    refine union_subset_union_left _ ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨_, DFunLike.congr_fun h.comp_inEnd_eq y⟩
  · rw [boundary_eq_range_ends]
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact Or.inl ⟨_, DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd x⟩
    · exact Or.inr ⟨y, (DFunLike.congr_fun h.comp_outEnd_eq y).symm⟩
  · rw [add_sub_cancel_right]
    exact singularChainPush_mem_singularChainsIn_of_forall (2 + 2) ⟨j₁, h.continuous_left⟩
      (fun q => Or.inl (mem_range_self q)) w₁

end FurtherProofs.DInvariant.FloerAnalysis

end
