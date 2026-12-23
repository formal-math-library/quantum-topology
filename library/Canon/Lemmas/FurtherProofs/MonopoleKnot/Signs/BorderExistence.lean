/-
Borders which are positive where given conditions are.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FlowTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GivenBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SignedBorders

/-!
# Borders given by conditions exist

Conditions on the variations of pairs along a flow line, which make the linearised equations an
isomorphism, give a basis of the solutions along the trajectory of the blow-up above it.  So there
is a border which is positive on this basis.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isGivenAt`: the border exists.
-/

open Set Module Filter Topology UniformSpace MonopoleFloer Manifold MeasureTheory
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Invertible operators on other spaces, with another number of equations. -/
private theorem exists_corner_eq {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {k : ℕ}
    {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)} (hS : S.IsInvertible) (Φ : E ≃L[ℝ] E')
    (Ψ : F ≃L[ℝ] F') {L : E' →L[ℝ] F'} (h : ∀ x, L (Φ x) = Ψ (corner S x)) :
    ∃ R : E' × (Fin 0 → ℝ) →L[ℝ] F' × (Fin (0 + k) → ℝ),
      R.IsInvertible ∧ corner R = L := by
  rw [zero_add]
  refine ⟨(Ψ.prodCongr (.refl ℝ (Fin k → ℝ))).toContinuousLinearMap ∘L S ∘L
    (Φ.symm.prodCongr (.refl ℝ (Fin 0 → ℝ))).toContinuousLinearMap, ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := hS
    exact ⟨(Φ.symm.prodCongr (.refl ℝ _)).trans (e.trans (Ψ.prodCongr (.refl ℝ _))), rfl⟩
  · ext x
    obtain ⟨x, rfl⟩ := Φ.surjective x
    rw [h]
    exact congrArg (fun x => Ψ (S (x, 0)).1) (Φ.symm_apply_apply x)

/-- Combinations of vectors in a subspace. -/
private theorem mem_span_range_iff_coe {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    {U : Submodule ℝ X} {w : ι → U} {u : U} : u ∈ Submodule.span ℝ (range w) ↔
      (u : X) ∈ Submodule.span ℝ (range fun j => (w j : X)) := by
  rw [show (range fun j => (w j : X)) = U.subtype '' range w from range_comp U.subtype w,
    Submodule.span_image, Submodule.mem_map]
  exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨v, hv, h⟩ => Subtype.ext h ▸ hv⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Maps on all slow paths.  If a map is onto and its kernel has the dimension `k` on the paths of
each small rate, then it has these properties on all slow paths. -/
private theorem exists_basis_slowPaths {P : ExtendedPath Y → ExtendedPath Y} {k : ℕ}
    {Q : (Fin k → ExtendedPath Y) → Prop}
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ f ∈ slowPaths Y δ, ∃ u ∈ slowPaths Y δ, P u = f) ∧
      ∃ w : Fin k → slowPaths Y δ, LinearIndependent ℝ w ∧
        (∀ u : slowPaths Y δ, P u = 0 ↔ u ∈ Submodule.span ℝ (range w)) ∧
          Q fun j => (w j : ExtendedPath Y)) :
    (∀ f ∈ slowPaths Y 0, ∃ u ∈ slowPaths Y 0, P u = f) ∧
      ∃ w : Fin k → slowPaths Y 0, LinearIndependent ℝ w ∧
        (∀ u : slowPaths Y 0, P u = 0 ↔ u ∈ Submodule.span ℝ (range w)) ∧
          Q fun j => (w j : ExtendedPath Y) := by
  obtain ⟨δ₀, hδ₀, h0⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ := ((eventually_mem_slowPaths hf).and h |>.and
      self_mem_nhdsWithin).exists
    obtain ⟨u, hu, h3⟩ := h2.1 f h1
    exact ⟨u, slowPaths_le (le_of_lt hδ) hu, h3⟩
  · obtain ⟨-, w, hw, hw0, hQ⟩ := h0 ⟨hδ₀, le_rfl⟩
    have hle : slowPaths Y δ₀ ≤ slowPaths Y 0 := slowPaths_le (le_of_lt hδ₀)
    refine ⟨fun j => ⟨w j, hle (w j).2⟩, ?_, fun u => ?_, hQ⟩
    · exact hw.map' (Submodule.inclusion hle)
        (LinearMap.ker_eq_bot.2 (Submodule.inclusion_injective hle))
    · rw [mem_span_range_iff_coe]
      obtain ⟨δ, ⟨h1, h2⟩⟩ := ((eventually_mem_slowPaths u.2).and (Ioc_mem_nhdsGT hδ₀)).exists
      obtain ⟨-, w', hw', hw0', -⟩ := h0 h2
      have h3 : slowPaths Y δ₀ ≤ slowPaths Y δ := slowPaths_le h2.2
      have h4 : Submodule.span ℝ (range fun j => (w j : ExtendedPath Y)) =
          Submodule.span ℝ (range fun j => (w' j : ExtendedPath Y)) := by
        have h5 := hw.map' (slowPaths Y δ₀).subtype (Submodule.ker_subtype _)
        have h6 := hw'.map' (slowPaths Y δ).subtype (Submodule.ker_subtype _)
        have : FiniteDimensional ℝ (Submodule.span ℝ (range fun j => (w' j : ExtendedPath Y))) :=
          .span_of_finite ℝ (finite_range _)
        refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_)
          ((finrank_span_eq_card h5).trans (finrank_span_eq_card h6).symm)
        rintro _ ⟨j, rfl⟩
        exact mem_span_range_iff_coe.1 ((hw0' ⟨w j, h3 (w j).2⟩).1 ((hw0 (w j)).2
          (Submodule.subset_span (mem_range_self j))))
      exact (hw0' ⟨u, h1⟩).trans (mem_span_range_iff_coe.trans (by rw [h4]))

/-- The values of slow paths are smooth. -/
private theorem isSmoothExtended_of_mem_slowPaths {δ : ℝ} {w : ExtendedPath Y}
    (hw : w ∈ slowPaths Y δ) (t : ℝ) : IsSmoothExtended (w t) :=
  ⟨hw.1.comp (contMDiff_const.prodMk contMDiff_id), isSmoothField_slice hw.2.1 t⟩

/-- The variations of pairs below smooth variations of a point of the blow-up are smooth. -/
private theorem exists_extendedSection_spread_eq [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {c : BlownUp Y}
    (hc : IsConfiguration e c) {w : Extended Y} (hw : IsSmoothExtended w) :
    ∃ v : FrameFields he SpinorPair, extendedSection (spread e c w) = ⇑v := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  exact ⟨_, extendedSection_spread ⟨contMDiff_const, contMDiff_const, hc.1.2⟩ hw⟩

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {k : ℕ}

/-- The conditions `Λ` are positive on the variations of pairs below `w` at the time `t₀`. -/
private def ArePositiveAt (c : BlownUp D.Slice) (t₀ : ℝ)
    (Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ) (w : Fin k → ExtendedPath D.Slice) :
    Prop :=
  ∃ v : Fin k → FrameFields D.isLocalFrameOn SpinorPair,
    (∀ j, extendedSection (spread D.frame c (w j t₀)) = ⇑(v j)) ∧
      0 < (Matrix.of fun i j => Λ (D.sectionEquiv (v j) : Completion (SmoothSection D.pairs)) i).det

/-- A basis of the kernel on which the conditions `Λ` are positive. -/
private theorem exists_basis_of_realises {δ : ℝ} (hδ : 0 < δ) {c : BlownUp D.Slice}
    (hc : IsConfiguration D.frame c) {t₀ : ℝ} {P : ExtendedPath D.Slice → ExtendedPath D.Slice}
    {C : ℝ →ᵇ D.ZeroTerm}
    (h : (D.slowSpaces hδ (hasRates_mul δ)).Realises P (D.pairs.evolution slicePairSymbol C))
    {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ}
    {l : D.pairs.cylinder.jets →L[ℝ] Fin k → ℝ}
    (hl : ∀ J (v w : FrameFields D.isLocalFrameOn SpinorPair), D.pairs.slicePath J t₀ =
      Real.exp (δ * t₀) • (D.sectionEquiv v : Completion (SmoothSection D.pairs)) →
      extendedSection (spread D.frame c (extendedSection.symm ⇑v)) = ⇑w →
        l J = Λ (D.sectionEquiv w : Completion (SmoothSection D.pairs)))
    (hi : (withForms (D.pairs.evolution slicePairSymbol C) l).IsInvertible) :
    (∀ f ∈ slowPaths D.Slice δ, ∃ u ∈ slowPaths D.Slice δ, P u = f) ∧
      ∃ w : Fin k → slowPaths D.Slice δ, LinearIndependent ℝ w ∧
        (∀ u : slowPaths D.Slice δ, P u = 0 ↔ u ∈ Submodule.span ℝ (range w)) ∧
          ArePositiveAt c t₀ Λ fun j => (w j : ExtendedPath D.Slice) := by
  obtain ⟨h1, w, hw, hw0, hx⟩ := exists_basis_of_isInvertible
    (S := withForms (D.pairs.evolution slicePairSymbol C) l) h hi (Pi.basisFun ℝ (Fin k))
  choose x hx hx0 using hx
  choose v hv using fun j => exists_extendedSection_spread_eq D.isLocalFrameOn hc (w := (w j).1 t₀)
    (isSmoothExtended_of_mem_slowPaths (w j).2 t₀)
  have h2 (j) : l (x j) = Λ (D.sectionEquiv (v j) : Completion (SmoothSection D.pairs)) := by
    refine hl _ (slowSections D.isLocalFrameOn δ (w j) t₀) _ ?_ ?_
    · exact (isSquareSpace_slowSections hδ (hasRates_mul δ)).slicePath_eq
        (hasRates_mul δ).contDiff (hx j) t₀
    · rw [coe_slowSections, LinearEquiv.symm_apply_apply, hv]
  refine ⟨h1, w, hw, hw0, v, hv, ?_⟩
  have h3 : (Matrix.of fun i j =>
      Λ (D.sectionEquiv (v j) : Completion (SmoothSection D.pairs)) i) = 1 := by
    ext i j
    have h4 : l (x j) i = Pi.basisFun ℝ (Fin k) j i := congrFun (congrArg Prod.snd (hx0 j)) i
    rw [Matrix.of_apply, ← h2, h4, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
  rw [h3, Matrix.det_one]
  exact one_pos

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)} {γ : ℝ → BlownUp D.Slice}
  {x y : MonopoleFloer.Field D.Slice} {t₀ : ℝ}
  {b b' P : unitInterval → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair)}
  {K : unitInterval → ℝ → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : unitInterval → ℝ →ᵇ Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair)}

/-- The conditions on the solutions along the trajectory. -/
private theorem exists_isInvertible (h : IsTrajectoryPath hT D.perturbation γ x y t₀ b b' P K B)
    (hb : ∀ z, HasGap (freeOperator hn) 0 (b z)) (hb' : ∀ z, HasGap (freeOperator hn) 0 (b' z))
    {g δ : ℝ} (hg : HasGap (freeOperator hn) g (b 1)) (hg' : HasGap (freeOperator hn) g (b' 1))
    (hδ : 0 ≤ δ) (hδg : δ < g) (hγ : ∀ t, IsSmoothField (γ t).blowDown) {B₀ : ℝ →ᵇ D.ZeroTerm}
    (hB₀ : ∀ t (s : SmoothSection D.pairs), B₀ t s =
      (D.hessian (hγ t) s - D.isParallelSymbol_slicePairSymbol.operator s : SmoothSection D.pairs))
    {K₁ : ℝ → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {B₁ : ℝ →ᵇ Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (hK₁ : ∀ t (v : FrameFields D.isLocalFrameOn SpinorPair), extendedSection (deformedHessian
      D.isLocalFrameOn D.field D.perturbation 0 (γ t) (extendedSection.symm ⇑v)) =
        ⇑(K₁ t v - freeOperator hn v))
    (hB₁ : ∀ t (v : FrameFields D.isLocalFrameOn SpinorPair), B₁ t v = K₁ t v)
    {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ}
    (hΛ : SeparatesVariations D.isLocalFrameOn D.field D.perturbation x y (fun t => (γ t).blowDown)
      t₀ fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
    {m : ℕ} {R : D.pairs.cylinder.jets × (Fin m → ℝ) →L[ℝ]
      Lp SlicePair 2 D.metric.cylinder.volume × (Fin (m + k) → ℝ)} (hR : R.IsInvertible)
    (hR' : corner R = D.pairs.evolution slicePairSymbol B₀) :
    ∃ (C : ℝ →ᵇ D.ZeroTerm) (l : D.pairs.cylinder.jets →L[ℝ] Fin k → ℝ),
      C = weightedTerm D.sectionEquiv (hasRates_mul δ) B₁ ∧
      (∀ J (v w : FrameFields D.isLocalFrameOn SpinorPair), D.pairs.slicePath J t₀ =
        Real.exp (δ * t₀) • (D.sectionEquiv v : Completion (SmoothSection D.pairs)) →
        extendedSection (spread D.frame (γ t₀) (extendedSection.symm ⇑v)) = ⇑w →
          l J = Λ (D.sectionEquiv w : Completion (SmoothSection D.pairs))) ∧
      (withForms (D.pairs.evolution slicePairSymbol C) l).IsInvertible :=
  (exists_isOperatorPath h hb hb' hg hg' hδ hδg hγ hB₀ hK₁ hB₁ hΛ hR hR').elim fun C hC =>
    hC.elim fun l hl => ⟨C 1, l 1, hl.2.2.1, hl.2.2.2.2, hl.1.isInvertible 1⟩

/-- Terms with a gap have one after each small weight. -/
private theorem eventually_isGappedTerm
    {β₀ : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    {K₁ : ℝ → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {B₁ : ℝ →ᵇ Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)} (h : IsGappedTerm hT 0 β₀ K₁ B₁) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsGappedTerm hT δ β₀ K₁ B₁ := by
  obtain ⟨β₁, Q, Q', h1, h2, h3, h4⟩ := h.exists_tendsto_atTop
  have h5 : HasGap (freeOperator hn) 0 β₁ := ⟨Q, Q', h2, h3, fun m τ x y hm => by
    rw [abs_nonpos_iff.1 hm]
    exact h4 τ x y⟩
  obtain ⟨η, hη, R, R', h6, h7, h8⟩ := h5.exists_pos hT.toRegularOperator
  filter_upwards [Ioc_mem_nhdsGT hη] with δ hδ
  exact ⟨h.isOrderZero, h.tendsto_atBot, β₁, R, R', h1, h6, h7, fun τ x y =>
    h8 δ τ x y (by rw [abs_of_pos hδ.1]; exact hδ.2)⟩

/-- The equation along a trajectory after each small weight. -/
private theorem eventually_realises_pathOperator
    {β₀ : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    {K₁ : ℝ → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {B₁ : ℝ →ᵇ Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)} (h : IsGappedTerm hT 0 β₀ K₁ B₁)
    (hK₁ : ∀ t (v : FrameFields D.isLocalFrameOn SpinorPair), extendedSection (deformedHessian
      D.isLocalFrameOn D.field D.perturbation 0 (γ t) (extendedSection.symm ⇑v)) =
        ⇑(K₁ t v - freeOperator hn v)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ, (D.slowSpaces hδ (hasRates_mul δ)).Realises
      (pathOperator D.isLocalFrameOn D.field D.perturbation γ fun _ => 0)
        (D.pairs.evolution slicePairSymbol (weightedTerm D.sectionEquiv (hasRates_mul δ) B₁)) := by
  obtain ⟨η, hη, h1⟩ := exists_realises hT β₀
  filter_upwards [eventually_isGappedTerm h, Ioc_mem_nhdsGT hη] with δ h2 h3 hδ
  exact h1 δ K₁ B₁ h2 δ hδ h3.2 (hasRates_mul δ) _
    (isLinearMap_pathOperator D.contMDiff_field D.field_ne_zero hK₁)
    (pathOperator_eq_iff D.contMDiff_field D.field_ne_zero hK₁)

/-- The solutions along a trajectory after each small weight. -/
private theorem eventually_exists_basis
    (h : IsTrajectoryPath hT D.perturbation γ x y t₀ b b' P K B)
    (hb : ∀ z, HasGap (freeOperator hn) 0 (b z)) (hb' : ∀ z, HasGap (freeOperator hn) 0 (b' z))
    (hγ : ∀ t, IsSmoothField (γ t).blowDown) {B₀ : ℝ →ᵇ D.ZeroTerm}
    (hB₀ : ∀ t (s : SmoothSection D.pairs), B₀ t s =
      (D.hessian (hγ t) s - D.isParallelSymbol_slicePairSymbol.operator s : SmoothSection D.pairs))
    {β₀ : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    {K₁ : ℝ → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {B₁ : ℝ →ᵇ Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)} (hG : IsGappedTerm hT 0 β₀ K₁ B₁)
    (hK₁ : ∀ t (v : FrameFields D.isLocalFrameOn SpinorPair), extendedSection (deformedHessian
      D.isLocalFrameOn D.field D.perturbation 0 (γ t) (extendedSection.symm ⇑v)) =
        ⇑(K₁ t v - freeOperator hn v))
    {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ}
    (hΛ : SeparatesVariations D.isLocalFrameOn D.field D.perturbation x y (fun t => (γ t).blowDown)
      t₀ fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
    {m : ℕ} {R : D.pairs.cylinder.jets × (Fin m → ℝ) →L[ℝ]
      Lp SlicePair 2 D.metric.cylinder.volume × (Fin (m + k) → ℝ)} (hR : R.IsInvertible)
    (hR' : corner R = D.pairs.evolution slicePairSymbol B₀) (hc : IsConfiguration D.frame (γ t₀)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ f ∈ slowPaths D.Slice δ, ∃ u ∈ slowPaths D.Slice δ,
        pathOperator D.isLocalFrameOn D.field D.perturbation γ (fun _ => 0) u = f) ∧
      ∃ w : Fin k → slowPaths D.Slice δ, LinearIndependent ℝ w ∧
        (∀ u : slowPaths D.Slice δ, pathOperator D.isLocalFrameOn D.field D.perturbation γ
          (fun _ => 0) u = 0 ↔ u ∈ Submodule.span ℝ (range w)) ∧
          ArePositiveAt (γ t₀) t₀ Λ fun j => (w j : ExtendedPath D.Slice) := by
  obtain ⟨g, hg, h1⟩ := (hb 1).exists_pos hT.toRegularOperator
  obtain ⟨g', hg', h1'⟩ := (hb' 1).exists_pos hT.toRegularOperator
  filter_upwards [eventually_realises_pathOperator hG hK₁, Ioo_mem_nhdsGT (lt_min hg hg')]
    with δ h2 h3
  exact (exists_isInvertible h hb hb' (h1.mono (min_le_left g g')) (h1'.mono (min_le_right g g'))
    h3.1.le h3.2 hγ hB₀ hK₁ hG.isOrderZero.apply_coe hΛ hR hR').elim fun C hC => hC.elim fun l hl =>
      exists_basis_of_realises h3.1 hc (hl.1 ▸ h2 h3.1) hl.2.1 hl.2.2

variable {z : ℝ → MonopoleFloer.Field D.Slice}
  {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ}
  {S : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
    Lp PairSpace 2 D.metric.cylinder.volume × (Fin k → ℝ)}

/-- The linearised equations with conditions as an operator on paths of triples. -/
private theorem exists_corner_eq_evolution {B₀ : ℝ →ᵇ D.ZeroTerm} (hS : S.IsInvertible)
    (hS' : corner S = D.line B₀) : ∃ R : D.pairs.cylinder.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp SlicePair 2 D.metric.cylinder.volume × (Fin (0 + k) → ℝ),
      R.IsInvertible ∧ corner R = D.pairs.evolution slicePairSymbol B₀ :=
  exists_corner_eq hS D.pairJets D.pairLp fun J => (evolution_pairJets B₀ J).trans
    (congrArg (fun L : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume =>
      D.pairLp (L J)) hS'.symm)

/-- The solutions along a flow line. -/
private theorem exists_basis_pathOperator (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (hΛ : SeparatesVariations D.isLocalFrameOn D.field D.perturbation x y z t₀
      fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
    (hS : S.IsInvertible) (hS' : corner S = D.operator (D.pathEquiv (0, z))) :
    (IsLinearMap ℝ fun u : slowPaths D.Slice 0 => pathOperator D.isLocalFrameOn D.field
      D.perturbation (fun t => blowUp D.frame (z t)) (fun _ => 0) u) ∧
    (∀ f ∈ slowPaths D.Slice 0, ∃ u ∈ slowPaths D.Slice 0, pathOperator D.isLocalFrameOn D.field
        D.perturbation (fun t => blowUp D.frame (z t)) (fun _ => 0) u = f) ∧
      ∃ w : Fin k → slowPaths D.Slice 0, LinearIndependent ℝ w ∧
        (∀ u : slowPaths D.Slice 0, pathOperator D.isLocalFrameOn D.field D.perturbation
          (fun t => blowUp D.frame (z t)) (fun _ => 0) u = 0 ↔ u ∈ Submodule.span ℝ (range w)) ∧
          ArePositiveAt (blowUp D.frame (z t₀)) t₀ Λ fun j => (w j : ExtendedPath D.Slice) := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have hT := solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn
  obtain ⟨-, hc, -, -, hb⟩ := hz.blowUp_path D.contMDiff_field D.field_ne_zero D.isTame hx.1 hy.1
  have hzs := isSmoothField_slice hz.smooth
  obtain ⟨b, b', P, K, B, hP, -, -, h0, h1⟩ := exists_isTrajectoryPath_blowUp hx hy hz hT t₀
  obtain ⟨β₀, K₁, B₁, -, hG, hK₁, -, -⟩ := exists_isGappedTerm_trajectory D.contMDiff_field
    D.field_ne_zero D.isTame hx.2 hy.2
    (isConfiguration_blowUp D.isLocalFrameOn hx.1.smooth hx.1.spinor_ne_zero).2.ne'
    (isConfiguration_blowUp D.isLocalFrameOn hy.1.smooth hy.1.spinor_ne_zero).2.ne' hT
    (isTrajectory_blowUp D.contMDiff_field D.field_ne_zero D.isTame hz hx.1 hy.1
      ⟨hx.1.isCriticalPoint, rfl⟩ ⟨hy.1.isCriticalPoint, rfl⟩)
    (tendsToPoint_blowUp D.isLocalFrameOn hzs hx.1.smooth hx.1.spinor_ne_zero hz.tendsto_atBot)
    (tendsToPoint_blowUp D.isLocalFrameOn hzs hy.1.smooth hy.1.spinor_ne_zero hz.tendsto_atTop)
  have hγs (t : ℝ) : IsSmoothField (blowUp D.frame (z t)).blowDown := (hb t).symm ▸ hzs t
  have he : (fun t => (blowUp D.frame (z t)).blowDown) = z := funext hb
  obtain ⟨B₀, hB₀⟩ := exists_hessianTerm hP hγs
  have h3 : D.operator (D.pathEquiv (0, z)) = D.line B₀ := by
    rw [← operator_pathEquiv_eq (z := fun t => (blowUp D.frame (z t)).blowDown) hx hy
      (he.symm ▸ hz) hB₀, he]
  exact ⟨isLinearMap_pathOperator D.contMDiff_field D.field_ne_zero hK₁,
    (exists_corner_eq_evolution hS (hS'.trans h3)).elim fun R hR => exists_basis_slowPaths
      (eventually_exists_basis hP h0 h1 hγs hB₀ hG hK₁ (he.symm ▸ hΛ) hR.1 hR.2 (hc t₀))⟩

/-- **Borders given by conditions exist.** -/
theorem exists_isGivenAt (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (hΛ : SeparatesVariations D.isLocalFrameOn D.field D.perturbation x y z t₀
      fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
    (h1 : corner S = D.operator (D.pathEquiv (0, z)))
    (h2 : ∀ J, (S (J, 0)).2 = Λ (D.pairs.slicePath (D.pairJets J) t₀)) (h3 : S.IsInvertible) :
    ∃ b, D.IsGivenAt z t₀ Λ S b := by
  obtain ⟨hlin, hon, w, hw, hw0, hpos⟩ := exists_basis_pathOperator hx hy hz hΛ h3 h1
  obtain ⟨b, hb, hm, hbw⟩ := exists_isFraming_isPositiveOn hlin hon
    (fun q hq => have h := isLinearMap_of_mem_evalForms hq
      ⟨fun u v => h.map_add u v, fun c u => h.map_smul c u⟩) smul_mem_evalForms
    (fun u _ h => eq_zero_of_evalForms h) hw hw0
  exact ⟨b, h1, h2, h3, hb, hm, fun j => w j, hbw, fun j =>
    ⟨(w j).2, (hw0 (w j)).2 (Submodule.subset_span (mem_range_self j))⟩, hpos⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
