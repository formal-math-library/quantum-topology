/-
Stabilisations of trisections as replacements inside one chart.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Lemmas.HandleCalculus.AdaptedBall.LocalReplace

/-!
# Stabilisations as local replacements

A stabilisation is, up to an orientation-preserving diffeomorphism, the replacement of the three
sector blocks of any positive chart at the surface by three sets which agree with them outside the
closed unit ball and depend on the stabilisation only.

## Main results

* `HandleCalculus.IsStabilisationBlock`: the blocks of a stabilisation.
* `HandleCalculus.IsStabilisationBlock.isStabilisation`: replacements are stabilisations.
* `HandleCalculus.IsStabilisation.exists_carried`: stabilisations are replacements.
-/

open Set Function Metric Filter Manifold Module Topology
open scoped Topology ContDiff Manifold

noncomputable section

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The blocks which a stabilisation of type `i` puts in the place of the sector blocks: read by
an embedding `K` of `ℝ⁴` onto the sphere without the centre of a negative chart, equal near
infinity to that chart after the inversion. -/
def IsStabilisationBlockOfType (i : Fin 3) (Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∃ (T₀ : Fin 3 → Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
    (ψ K : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
    IsTrisection 1 (Pi.single i 1) T₀ ∧ IsTrisectionChart T₀ ψ ∧
    (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Reverses (Manifold.sphereOrientation 4) ψ ∧
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ K ∧ Injective K ∧ range K = {ψ 0}ᶜ ∧
    (∀ z, 1 < ‖z‖ → K z = ψ (inv₄ z)) ∧ ∀ c, Q c = K ⁻¹' T₀ c

/-- The blocks which some stabilisation puts in the place of the sector blocks. -/
def IsStabilisationBlock (Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∃ i, IsStabilisationBlockOfType i Q

/-- A negative chart of the sphere gives an embedding of `ℝ⁴` onto the complement of its centre
which is the chart after the inversion near infinity. -/
theorem exists_complementEmbedding {ψ : EuclideanSpace ℝ (Fin 4) →
      sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hψ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ψ) (hinj : Injective ψ)
    (ho : (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Reverses
      (Manifold.sphereOrientation 4) ψ) :
    ∃ K : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ K ∧ Injective K ∧ range K = {ψ 0}ᶜ ∧
      ∀ z, 1 < ‖z‖ → K z = ψ (inv₄ z) := by
  obtain ⟨σ, κ, hσ, hσi, hσo, hσ0, -, hκ, hκi, hκr, hσκ⟩ := exists_matched_sphereBalls (ψ 0)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (Module.lt_rank_of_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)) 0 zero_le_one)
  obtain ⟨G, -, -, hG⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (-Manifold.sphereOrientation 4) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint)
    hσ hσi hσo (fun _ => mem_univ _) hψ hinj ho (fun _ => mem_univ _)
  refine ⟨G ∘ κ, fun x => IsLocalDiffeomorphAt.comp _ _ (hκ x) (G.isLocalDiffeomorph _),
    G.injective.comp hκi, ?_, fun z hz => ?_⟩
  · rw [range_comp, hκr, image_compl_eq (f := ⇑G) G.bijective, image_singleton,
      (congrArg G hσ0).symm.trans (hG 0 (mem_closedBall_self zero_le_one))]
  · rw [comp_apply, hσκ z (norm_pos_iff.1 (zero_lt_one.trans hz)), hG]
    rw [mem_closedBall_zero_iff, norm_inv₄, div_le_one (zero_lt_one.trans hz)]
    exact hz.le

variable [T2Space M] {o : Manifold.Orientation (𝓡 4) M} {T T' : Fin 3 → Set M}

/-- The triple `T'` is obtained from `T` by one stabilisation of type `i`. -/
def IsStabilisationOfType (o : Manifold.Orientation (𝓡 4) M) (i : Fin 3)
    (T T' : Fin 3 → Set M) : Prop :=
  ∃ T₀ φ ψ j j₀, IsTrisection 1 (Pi.single i 1) T₀ ∧
    IsSumData o (Manifold.sphereOrientation 4) T T₀ T' φ ψ j j₀

omit [T2Space M] in
/-- A stabilisation has a type. -/
theorem isStabilisation_iff_exists_type :
    IsStabilisation o T T' ↔ ∃ i, IsStabilisationOfType o i T T' :=
  isStabilisation_iff

/-- Replacements by stabilisation blocks of a type are stabilisations of that type. -/
theorem IsStabilisationBlockOfType.isStabilisationOfType {i : Fin 3}
    {Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))} (hQ : IsStabilisationBlockOfType i Q)
    {φ : EuclideanSpace ℝ (Fin 4) → M} (hφ : IsTrisectionChart T φ)
    (hφo : (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves o φ) :
    IsStabilisationOfType o i T (localReplace T φ Q) := by
  obtain ⟨T₀, ψ, K, h0, hψ, hψo, hK, hKi, hKr, hKψ, hQ⟩ := hQ
  rw [show Q = fun c => K ⁻¹' T₀ c from funext hQ]
  obtain ⟨j, j₀, h, -, -⟩ := exists_sumData_localReplace hφ hψ hφo hψo hK hKi hKr hKψ
  exact ⟨T₀, φ, ψ, j, j₀, h0, h⟩

/-- Replacements by stabilisation blocks are stabilisations. -/
theorem IsStabilisationBlock.isStabilisation {Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))}
    (hQ : IsStabilisationBlock Q) {φ : EuclideanSpace ℝ (Fin 4) → M}
    (hφ : IsTrisectionChart T φ)
    (hφo : (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves o φ) :
    IsStabilisation o T (localReplace T φ Q) :=
  isStabilisation_iff_exists_type.2 ⟨_, hQ.choose_spec.isStabilisationOfType hφ hφo⟩

/-- A stabilisation of a locally trisected triple is locally trisected. -/
theorem IsStabilisation.isLocallyTrisected (h : IsStabilisation o T T')
    (hT : IsLocallyTrisected T) : IsLocallyTrisected T' := by
  obtain ⟨i, T₀, φ, ψ, j, j₀, h0, hd⟩ := isStabilisation_iff.1 h
  exact hd.isLocallyTrisected hT h0.isLocallyTrisected

omit [T2Space M] in
/-- Stabilisations are transported by orientation-preserving diffeomorphisms. -/
theorem IsStabilisation.image (h : IsStabilisation o T T') {F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M}
    (hF : o.Preserves o F) : IsStabilisation o (fun c => F '' T c) (fun c => F '' T' c) := by
  obtain ⟨i, T₀, φ, ψ, j, j₀, h0, hd⟩ := isStabilisation_iff.1 h
  exact isStabilisation_iff.2 ⟨i, T₀, _, ψ, _, _, h0, (hd.map hF).mapTarget hF⟩

/-- **Stabilisations of a type are local replacements.**  The blocks depend on the stabilisation
only, and the chart is an arbitrary positive one at the surface. -/
theorem IsStabilisationOfType.exists_carried {i : Fin 3} (h : IsStabilisationOfType o i T T')
    (hT : IsLocallyTrisected T) :
    ∃ Q, IsStabilisationBlockOfType i Q ∧ ∀ φ, IsTrisectionChart T φ →
      (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves o φ →
        ∃ F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, o.Preserves o F ∧ ∀ c, F '' T' c = localReplace T φ Q c := by
  obtain ⟨T₀, φ₁, ψ₁, j, j₀, h0, hd₁⟩ := h
  obtain ⟨φ₀, ψ, hd, hφ₀, hψo⟩ := hd₁.exists_positive stdOrientation
  obtain ⟨K, hK, hKi, hKr, hKψ⟩ := exists_complementEmbedding hd.right.2.1 hd.right.1.injective hψo
  refine ⟨fun c => K ⁻¹' T₀ c,
    ⟨T₀, ψ, K, h0, hd.right, hψo, hK, hKi, hKr, hKψ, fun _ => rfl⟩, fun φ hφ hφo => ?_⟩
  obtain ⟨j', j₀', hd', -, -⟩ :=
    exists_sumData_localReplace hφ hd.right hφo hψo hK hKi hKr hKψ
  obtain ⟨G, hG, hGe⟩ := exists_isPieceMove_eqOn hT.exists_chart hT.isConnected.isPreconnected
    hd.left hφ hφ₀ hφo 2
  have hd'' := hd.map (F := G) (hG.preserves o)
  rw [show (fun c => G '' T c) = T from funext hG.image_eq] at hd''
  exact hd''.exists_diffeomorph hd' (hGe.mono ball_subset_closedBall) fun _ _ => rfl

/-- **Stabilisations are local replacements.**  The blocks depend on the stabilisation only, and
the chart is an arbitrary positive one at the surface. -/
theorem IsStabilisation.exists_carried (h : IsStabilisation o T T') (hT : IsLocallyTrisected T) :
    ∃ Q, IsStabilisationBlock Q ∧ ∀ φ, IsTrisectionChart T φ →
      (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves o φ →
        ∃ F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, o.Preserves o F ∧ ∀ c, F '' T' c = localReplace T φ Q c := by
  obtain ⟨i, hi⟩ := isStabilisation_iff_exists_type.1 h
  obtain ⟨Q, hQ, hQφ⟩ := hi.exists_carried hT
  exact ⟨Q, ⟨i, hQ⟩, hQφ⟩

end HandleCalculus
