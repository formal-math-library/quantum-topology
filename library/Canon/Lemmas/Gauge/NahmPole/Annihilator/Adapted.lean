/-
Compact bounds on the annihilators of the linearisation in the charts of an adapted atlas.
-/
import Canon.Lemmas.Gauge.NahmPole.Annihilator.Region
import Canon.Lemmas.Gauge.NahmPole.AdaptedAtlas
import Canon.Lemmas.Gauge.NahmPole.LocalModel.BlockSystem
import Canon.Lemmas.Gauge.NahmPole.Frobenius

/-!
# Annihilators in the charts of an adapted atlas

In a chart of an adapted atlas a gauge and an orthonormal coframe turn the linearisation into a
system on blocks.  In an interior chart, and in a chart of the pole cover below a small bound on
the normal coordinate, this gives the compact bound on the functionals that vanish on the range.

## Main results

* `KapustinWitten.AdaptedAtlas.hasCompactBoundOn_of_gaugedCoframe`: the bound from a frame.
* `KapustinWitten.AdaptedAtlas.hasCompactBoundOn_interior`: the bound in an interior chart.
* `KapustinWitten.exists_hasCompactBoundOn_pole`: the bound in a chart at the pole.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff ENNReal Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {t : Fin 3 → 𝔸} {Q : PoleCover g o t F} {δ : Fin Q.size → ℝ}
  {A : AdaptedAtlas Q δ} {lam : ℝ}
  {T : EdgeSobolev A.atlas lam →L[ℝ] EdgeLebesgue A.atlas (lam - 1)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}

/-- **The bound from a gauge and a coframe.**  A bound on the fields orthogonal to the system of
the frame by multiples `ρ y` gives the compact bound over the smaller set of a chart. -/
theorem AdaptedAtlas.hasCompactBoundOn_of_gaugedCoframe (hT : IsLinearisationOn g F T)
    (S : Submodule ℝ (StrongDual ℝ (EdgeLebesgue A.atlas (lam - 1)))) [CompleteSpace S]
    (hS : ∀ ℓ ∈ S, ℓ.comp T = 0) (c : Fin A.atlas.size)
    {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {u v : Coord → 𝔸}
    (he : IsGaugedCoframe g (A.atlas.chart c) G e u v)
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {κ : Type*} [Fintype κ] {ρ : κ → Coord → ℝ} (hρ : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hρs : ∀ j, HasCompactSupport (ρ j))
    (hρU : ∀ j, tsupport (ρ j) ∩ {z | 0 < z 3} ⊆ A.atlas.region c) {C : ℝ} (hC : 0 ≤ C)
    (hest : ∀ k : Coord → Blocks V, MemLp k 2 (volume.restrict (A.atlas.region c)) →
      (∀ ψ : Coord → Blocks V, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ A.atlas.region c →
        ∫ z, ⟪(∑ i, frameSymbol e i z (fderiv ℝ ψ z (Pi.single i 1))) +
            frameZero g F (A.atlas.chart c) (A.atlas.triv c) e u v inc proj z (ψ z),
          z 3 ^ (1 - lam) • k z⟫ = 0) →
      ∫ z in A.atlas.region c, ‖A.cutoff c z • k z‖ ^ 2 ≤
        C * ∑ j, ∫ z in A.atlas.region c, ‖(ρ j z * z 3) • k z‖ ^ 2) :
    EdgeLebesgue.HasCompactBoundOn S (κ → Lp (Blocks V) 2 (volume : Measure Coord))
      (A.smallCore c) := by
  have hφ := A.atlas.isOrientedChart c
  have hRd : A.atlas.region c ⊆ domain (A.atlas.chart c) := fun z hz => hz.1.1
  obtain ⟨hM, -, hN, hI⟩ := he.contDiffOn_frame inc proj
  have hbox : IsCompact (A.box c ∩ {z | 0 ≤ z 3}) :=
    (A.isCompact_box c).inter_right (isClosed_le continuous_const (continuous_apply 3))
  have hRbox : A.atlas.region c ⊆ A.box c ∩ {z | 0 ≤ z 3} := fun z hz =>
    have hw : z ∈ A.window c ∩ {z | 0 < z 3} := A.region_eq c ▸ hz
    ⟨interior_subset (A.window_subset c hw.1), show (0 : ℝ) ≤ z 3 from hw.2.le⟩
  obtain ⟨C₁, hC₁⟩ := hbox.exists_bound_of_continuousOn (hN.continuousOn.mono (A.box_subset c))
  obtain ⟨C₂, hC₂⟩ := hbox.exists_bound_of_continuousOn (hI.continuousOn.mono (A.box_subset c))
  refine hT.hasCompactBoundOn_region S hS c (M := frameField e u v inc) (hM.mono hRd)
    (fun z hz x => he.frameField_mem hinc (hRd hz) x) (N := frameValue e u v inc)
    (N' := frameValueInv e u v proj) (hN.continuousOn.mono hRd) (hI.continuousOn.mono hRd)
    (C₁ := max (max C₁ C₂) 0) (le_max_right _ _)
    (fun z hz => ⟨(hC₁ z (hRbox hz)).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hC₂ z (hRbox hz)).trans ((le_max_right _ _).trans (le_max_left _ _))⟩)
    (fun z hz x => ?_) (fun z hz w hw => he.frameValue_frameValueInv hinc hproj (hRd hz) hw)
    (a := fun i => frameSymbol e i) (γ := fun i j z => (gram g (A.atlas.chart c) z)⁻¹ i j)
    (fun i => (he.contDiffOn_frameSymbol i).mono hRd)
    (fun i j z hz p q => he.inner_frameSymbol_add (hRd hz) i j p q)
    (fun i j => (contDiffOn_gram_inv g hφ i j).mono hRd)
    (fun z hz p hp => he.sum_gram_inv_pos (hRd hz) hp)
    (β := frameZero g F (A.atlas.chart c) (A.atlas.triv c) e u v inc proj)
    ((he.contDiffOn_frameZero F hφ (A.atlas.source_subset c)).mono fun z hz => ⟨hRd hz, hz.2⟩)
    (fun z hz x dx => he.linearizationAt_frameField F hinc hproj hlie (hRd hz) hz.2 x dx)
    (subset_closure.trans (A.closure_smallCore_subset c)) (A.contDiff_cutoff c).continuous
    (A.hasCompactSupport_cutoff c) (fun z hz hzS => ?_) hρ hρs hρU hC hest
  · have h := valueMap_mem (J := (e z)ᵀ) (he.gauge_mem hinc (hRd hz)).1 x
    rw [hinc] at h
    exact h
  · have h := (A.cutoff_eq_one c _ hzS).self_of_nhds
    rwa [coords_param (hRd hz)] at h

/-- **The bound in an interior chart.** -/
theorem AdaptedAtlas.hasCompactBoundOn_interior (hT : IsLinearisationOn g F T)
    (S : Submodule ℝ (StrongDual ℝ (EdgeLebesgue A.atlas (lam - 1)))) [CompleteSpace S]
    (hS : ∀ ℓ ∈ S, ℓ.comp T = 0) (c : Fin A.atlas.size)
    (hc : ∀ z ∈ domain (A.atlas.chart c), 0 < z 3) (hbox : A.box c ⊆ domain (A.atlas.chart c))
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    EdgeLebesgue.HasCompactBoundOn S
      (Option (Fin 3) → Lp (Blocks V) 2 (volume : Measure Coord)) (A.smallCore c) := by
  obtain ⟨e, he⟩ := exists_isGaugedCoframe (G := G) g (A.atlas.isOrientedChart c)
  have hsub : tsupport (A.cutoff c) ⊆ A.atlas.region c := fun z hz => by
    have hw := A.tsupport_cutoff_subset c hz
    rw [A.region_eq]
    exact ⟨hw, hc z (hbox (interior_subset (A.window_subset c hw)))⟩
  obtain ⟨ρ, hρ, hρs, hρU, hb⟩ := exists_interior_annihilator_bound (B := Blocks V)
    (A.atlas.isOpen_region c) (A.contDiff_cutoff c) (A.hasCompactSupport_cutoff c) hsub
    (fun z hz => hz.2)
  exact AdaptedAtlas.hasCompactBoundOn_of_gaugedCoframe hT S hS c he hinc hproj hlie
    (ρ := fun _ => ρ) (fun _ => hρ) (fun _ => hρs) (fun _ => hρU) zero_le_one
    fun k _ _ => hb k

omit [T2Space W] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [FiniteDimensional ℝ V] in
variable (A) in
/-- The derivatives of a cut-off are test functions over the region of its chart. -/
theorem AdaptedAtlas.fderiv_cutoff (c : Fin A.atlas.size) (i : Option (Fin 3)) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ (A.cutoff c) z (collarBasis i)) ∧
      HasCompactSupport (fun z => fderiv ℝ (A.cutoff c) z (collarBasis i)) ∧
      tsupport (fun z => fderiv ℝ (A.cutoff c) z (collarBasis i)) ∩ {z | 0 < z 3} ⊆
        A.atlas.region c := by
  refine ⟨((A.contDiff_cutoff c).fderiv_right le_rfl).clm_apply contDiff_const,
    (A.hasCompactSupport_cutoff c).fderiv_apply ℝ _, fun z hz => ?_⟩
  rw [A.region_eq]
  exact ⟨A.tsupport_cutoff_subset c (tsupport_fderiv_apply_subset ℝ _ hz.1), hz.2⟩

/-- **The bound in a chart at the pole.**  For data of a system with a simple pole that is
positive on a compact set `K` of coordinates, and `|λ - 1/2| < m`, the bound holds in the charts
with box in `K` and window close enough to `y = 0` in which a gauge and a coframe give a system
with this symbol and this pole up to a perturbation small against `y⁻¹`. -/
theorem exists_hasCompactBoundOn_pole {A₀ : Blocks V →L[ℝ] Blocks V}
    {a : Fin 3 → Coord → Blocks V →L[ℝ] Blocks V} {G' : Fin 3 → Fin 3 → Coord → ℝ} {m : ℝ}
    (hd : PoleData (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
      (Pi.single 3 1) (fun i => Pi.single i.castSucc 1) A₀ a G' m)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hG' : ∀ i j, ContDiff ℝ ∞ (G' i j)) {K : Set Coord}
    (hK : IsCompact K) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hpos : ∀ x ∈ K, ∀ p : Fin 3 → Blocks V,
      c₀ * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G' i j x * ⟪p i, p j⟫)
    (hlam : |lam - 1 / 2| < m)
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    ∃ δ₁ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {δ : Fin Q.size → ℝ} (A : AdaptedAtlas Q δ)
      (T : EdgeSobolev A.atlas lam →L[ℝ] EdgeLebesgue A.atlas (lam - 1)),
      IsLinearisationOn g F T →
      ∀ (S : Submodule ℝ (StrongDual ℝ (EdgeLebesgue A.atlas (lam - 1)))) [CompleteSpace S],
      (∀ ℓ ∈ S, ℓ.comp T = 0) → ∀ (c : Fin A.atlas.size),
      A.box c ⊆ K → A.window c ⊆ {z | z 3 < δ₁} →
      ∀ {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {u v : Coord → 𝔸},
      IsGaugedCoframe g (A.atlas.chart c) G e u v →
      (∀ z ∈ A.window c ∩ {z | 0 < z 3},
        frameSymbol e 3 z = ContinuousLinearMap.id ℝ (Blocks V) ∧
        (∀ i : Fin 3, frameSymbol e i.castSucc z = a i z) ∧
        ‖frameZero g F (A.atlas.chart c) (A.atlas.triv c) e u v inc proj z - (z 3)⁻¹ • A₀‖ ≤
          η * (z 3)⁻¹) →
      EdgeLebesgue.HasCompactBoundOn S
        (Option (Fin 3) → Lp (Blocks V) 2 (volume : Measure Coord)) (A.smallCore c) := by
  obtain ⟨δ₁, hδ₁, η, hη, C, hC, hest⟩ :=
    exists_collar_annihilator_bound hd ha hG' hK hc₀ hpos hlam
  refine ⟨δ₁, hδ₁, η, hη, fun A T hT S hScs hS c hbox hwin e u v he hat => ?_⟩
  refine AdaptedAtlas.hasCompactBoundOn_of_gaugedCoframe hT S hS c he hinc hproj hlie
    (ρ := fun i z => fderiv ℝ (A.cutoff c) z (collarBasis i))
    (fun i => (A.fderiv_cutoff c i).1) (fun i => (A.fderiv_cutoff c i).2.1)
    (fun i => (A.fderiv_cutoff c i).2.2) hC fun k hk hweak => ?_
  have hb := he.contDiffOn_frameZero F (inc := inc) (proj := proj) (A.atlas.isOrientedChart c)
    (A.atlas.source_subset c)
  have hsub : A.window c ∩ {z | 0 < z 3} ⊆
      domain (A.atlas.chart c) ∩ {z | 0 < z 3} := fun z hz =>
    ⟨A.mem_domain_of_mem_window hz.1 (show (0 : ℝ) < z 3 from hz.2).le, hz.2⟩
  simp only [A.region_eq] at hk hweak ⊢
  exact hest (A.window c) (A.cutoff c)
    (fun z => frameZero g F (A.atlas.chart c) (A.atlas.triv c) e u v inc proj z - (z 3)⁻¹ • A₀)
    (frameSymbol e) (frameZero g F (A.atlas.chart c) (A.atlas.triv c) e u v inc proj)
    (A.isOpen_window c) (fun z hz => hbox (interior_subset (A.window_subset c hz)))
    (A.contDiff_cutoff c) (A.tsupport_cutoff_subset c)
    (fun z hz => (show z 3 < δ₁ from hwin (A.tsupport_cutoff_subset c hz)).le)
    ((hb.mono hsub).sub ((((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv
      fun z hz => (show (0 : ℝ) < z 3 from hz.2).ne')).smul contDiffOn_const))
    (fun z hz => ⟨(hat z hz).2.2, (hat z hz).1, (hat z hz).2.1, (add_sub_cancel _ _).symm⟩)
    k hk hweak

end KapustinWitten

end
