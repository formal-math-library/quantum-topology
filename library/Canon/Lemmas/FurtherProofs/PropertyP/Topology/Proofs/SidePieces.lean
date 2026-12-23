/-
The components of a copy of a sutured manifold as pieces.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ComponentPieces
import Canon.Lemmas.Manifold.BoundaryExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.EmbeddedExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.TautPieces

/-!
# Pieces of a copy of a sutured manifold

Let a sutured manifold be a copy of the side `0 ≤ h` of a closed three-manifold.  Its components are
pieces of that manifold.  If it is taut and balanced, so are they, and a fibre is visible if the map
turns outside such a side.

## Main results

* `FurtherProofs.PropertyP.exists_isPieceModel_restrictPart`
* `FurtherProofs.PropertyP.IsVisibility.apply_of_isTaut`
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace Canon.Sutured FarFloer.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {oN : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N}

/-- A smooth function on the closed manifold that is the coordinate across the annuli, at least one
on `R₊` and at most minus one on `R₋`. -/
private theorem exists_sutureSign (he : γ.IsSideCopy oN h s e) :
    ∃ S : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S ∧
      (∀ i p, S (e (γ.collar i p)) = Sutured.Profile.saturate p.2) ∧
      (∀ x ∈ γ.rPlus, 1 ≤ S (e x)) ∧ (∀ x ∈ γ.rMinus, S (e x) ≤ -1) ∧
      ∀ x ∈ (𝓡∂ 3).boundary M, |S (e x)| ≤ 1 → ∃ i z t, |t| ≤ 1 ∧ x = γ.collar i (z, t) := by
  obtain ⟨T, -, hTs, -, hTc, -, -, hTp, hTm, hT1, -, -⟩ := γ.exists_boundaryCoordinate he.tori_eq
  obtain ⟨σ, hσ, hσT⟩ := Manifold.exists_contMDiff_boundary_extension (m := 2) hTs
  obtain ⟨S, hS, hSe⟩ := exists_contMDiff_apply_eq (E := EuclideanSpace ℝ (Fin 3)) (by simp)
    he.contMDiff he.isEmbedding.injective he.injective_mfderiv hσ
  have hb : ∀ x (hx : x ∈ (𝓡∂ 3).boundary M), S (e x) = T ⟨x, hx⟩ := fun x hx =>
    (hSe x).trans (hσT ⟨x, hx⟩)
  have hR {x : M} (hx : x ∈ γ.rPlus ∪ γ.rMinus) : x ∈ (𝓡∂ 3).boundary M :=
    γ.boundary_eq.superset (.inl (.inl hx))
  refine ⟨S, hS, fun i p => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx h1 => ?_⟩
  · exact (hb _ (γ.collarToBoundary i p).2).trans (hTc i p)
  · exact (hTp ⟨x, hR (.inl hx)⟩ hx).trans_eq (hb x _).symm
  · exact (hb x _).trans_le (hTm ⟨x, hR (.inr hx)⟩ hx)
  · obtain ⟨i, z, t, ht, hx'⟩ := γ.exists_eq_collarToBoundary_of_abs_le he.tori_eq hTc hTp hTm hT1
      (y := ⟨x, hx⟩) (hb x hx ▸ h1)
    exact ⟨i, z, t, ht, congrArg Subtype.val hx'⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- Two functions are transverse at a zero of the first that is regular if the second has speed one
along a curve where the first is zero. -/
theorem surjective_mfderiv_prodMk {f S : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S) {y : N} (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y ≠ 0)
    {c : ℝ → N} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0) (hcy : c 0 = y)
    (h0 : ∀ᶠ u in 𝓝 0, f (c u) = 0) {t : ℝ} (h1 : ∀ᶠ u in 𝓝 0, S (c u) = t + u) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (f x, S x)) y) := by
  have hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (f x, S x)) y :=
    (hf.prodMk_space hS y).mdifferentiableAt (by simp)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (f x, S x)) y
  have hL : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt.comp y hG.hasMFDerivAt).mfderiv
  obtain ⟨v, hv⟩ : ∃ v, (L v).1 ≠ 0 := ContinuousLinearMap.exists_ne_zero fun h0 =>
    hreg (hL.trans h0)
  obtain ⟨w, hw⟩ : ∃ w, L w = (0, 1) := Sutured.mem_range_mfderiv_of_curve hG hc hcy (by
    refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      ((hasDerivAt_id (0 : ℝ)).const_add t)).congr_of_eventuallyEq ?_
    filter_upwards [h0, h1] with u h2 h3
    exact Prod.ext h2 h3)
  refine Sutured.surjective_of_unit_values L.toLinearMap ⟨(L v).1⁻¹ • (v - (L v).2 • w), ?_⟩ ⟨w, hw⟩
  show L _ = _
  rw [map_smul, map_sub, map_smul, hw]
  ext <;> simp [hv]

/-- **Components are pieces.**  Each component of a sutured manifold that is a copy of a side is a
piece with the same sign, up to positive factors, and the side is the piece near it. -/
theorem exists_isPieceModel_restrictPart (hh : Canon.Chartwise.IsCompactSide h)
    (he : γ.IsSideCopy oN h s e) (U : Opens M) [CompactSpace U] [ConnectedSpace U]
    (hU : IsClosed (U : Set M)) :
    ∃ (P : Piece N) (V : Opens N), (restrictPart γ U hU).IsPieceModel P (e ∘ Subtype.val) ∧
      P.side ⊆ V ∧ (∀ y ∈ V, 0 ≤ h y ↔ y ∈ P.side) ∧
      ∀ y ∈ P.edge, h y = 0 ∧ (0 < P.sign y ↔ 0 < s y) ∧ (P.sign y = 0 ↔ s y = 0) := by
  obtain ⟨S, hS, hSc, hSp, hSm, hS1⟩ := exists_sutureSign he
  have := hh.locallyPathConnectedSpace
  obtain ⟨⟨x₀, hx₀⟩⟩ := ‹ConnectedSpace U›.toNonempty
  have hmem : ∀ x, e x ∈ {y | 0 ≤ h y} := fun x => he.range_eq.le (mem_range_self x)
  obtain ⟨h', hh', ⟨V, hV, hCV, hVh⟩, hside, -, hzero⟩ := hh.exists_component_eqOn (hmem x₀)
  -- the component is the image
  have hC : connectedComponentIn {y | 0 ≤ h y} (e x₀) = e '' U := by
    refine Subset.antisymm (fun y hy => ?_)
      (((isConnected_iff_connectedSpace.2 ‹ConnectedSpace U›).isPreconnected.image e
        he.contMDiff.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem e hx₀)
          (image_subset_iff.2 fun x _ => hmem x))
    obtain ⟨x, rfl⟩ := he.range_eq.ge (connectedComponentIn_subset _ _ hy)
    have hpre : IsPreconnected (e ⁻¹' connectedComponentIn {y | 0 ≤ h y} (e x₀)) := by
      rw [← he.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_of_subset
        ((connectedComponentIn_subset _ _).trans he.range_eq.ge)]
      exact isPreconnected_connectedComponentIn
    exact mem_image_of_mem e (hpre.subset_isClopen ⟨hU, U.2⟩
      ⟨x₀, mem_connectedComponentIn (hmem x₀), hx₀⟩ hy)
  rw [hC] at hCV hside hzero
  have hedge : ∀ y, h' y = 0 → ∃ x ∈ U, x ∈ (𝓡∂ 3).boundary M ∧ e x = y ∧ h y = 0 := fun y hy => by
    obtain ⟨⟨x, hx, rfl⟩, hy⟩ := hzero.le hy
    obtain ⟨x', hx', hxx⟩ := he.image_boundary.ge hy
    exact ⟨x, hx, he.isEmbedding.injective hxx ▸ hx', rfl, hy⟩
  let P : Piece N :=
    { height := h'
      sign := S
      filled := ∅
      isCompactSide := hh'
      contMDiff_sign := hS
      transverse := fun y hy hy1 => by
        obtain ⟨x, hx, hxb, rfl, -⟩ := hedge y hy
        obtain ⟨i, z, t, ht, rfl⟩ := hS1 x hxb hy1
        obtain ⟨k, rfl⟩ := exists_partIndex_eq γ hU hx
        refine surjective_mfderiv_prodMk hh'.contMDiff hS (hh'.regular _ hy) (t := t)
          (c := fun u => e (γ.collar (partIndex γ U k) (z, t + u))) ?_ (by rw [add_zero])
          (.of_forall fun u => ?_) ?_
        · exact ((he.contMDiff.comp (γ.collar (partIndex γ U k)).contMDiff).comp
            (contMDiff_const.prodMk (contDiff_const.add contDiff_id).contMDiff)).mdifferentiableAt
              (by simp)
        · exact hzero.ge ⟨mem_image_of_mem e (range_collar_partIndex_subset γ U k
            (mem_range_self _)), he.image_boundary.le (mem_image_of_mem e
              (γ.collar_subset _ (mem_range_self _)))⟩
        · filter_upwards [Ioo_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num) one_half_pos] with u hu
          exact (hSc _ _).trans (Sutured.Profile.saturate_of_abs_le (abs_le.2
            ⟨by linarith [(abs_le.1 ht).1, hu.1], by linarith [(abs_le.1 ht).2, hu.2]⟩))
      isConnected := by
        rw [hside]
        exact (isConnected_iff_connectedSpace.2 ‹ConnectedSpace U›).image e
          he.contMDiff.continuous.continuousOn
      filled_subset := empty_subset _
      filled_components := fun x hx => hx.elim }
  have hPs : P.side = e '' U := hside
  refine ⟨P, ⟨V, hV⟩, ⟨he.contMDiff.comp contMDiff_subtype_val, fun x => ?_,
    he.isEmbedding.comp .subtypeVal, ?_, ?_, fun k p => hSc _ p, fun x hx => hSp x hx,
    fun x hx => hSm x hx, rfl⟩, hPs.le.trans hCV, fun y hy => ?_, fun y hy => ?_⟩
  · rw [mfderiv_comp x (he.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val]
    exact he.injective_mfderiv x
  · rw [range_comp, Subtype.range_coe, hPs]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hzero.ge ⟨mem_image_of_mem e x.2, he.image_boundary.le (mem_image_of_mem e hx)⟩
    · intro hy
      obtain ⟨x, hx, hxb, rfl, -⟩ := hedge y hy
      exact ⟨⟨x, hx⟩, hxb, rfl⟩
  · rw [← hVh hy]
    rfl
  · obtain ⟨x, hx, hxb, rfl, hy0⟩ := hedge y hy
    refine ⟨hy0, ?_⟩
    show (0 < S (e x) ↔ _) ∧ (S (e x) = 0 ↔ _)
    obtain ⟨δ, hδ, hA, hp, hm⟩ := he.exists_width
    have hx' := γ.boundary_eq.le hxb
    rw [he.tori_eq, union_empty] at hx'
    have h0 := hδ.1
    rcases hx' with (hx' | hx') | hx'
    · have h1 := hSp x hx'
      have h2 := hp x hx'
      exact ⟨iff_of_true (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
    · have h1 := hSm x hx'
      have h2 := hm x hx'
      exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hx'
      have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      rw [hSc, hA i z t ht',
        Sutured.Profile.saturate_of_abs_le ((abs_le.2 ht').trans (by norm_num))]
      exact ⟨(mul_pos_iff_of_pos_left h0).symm, by simp [h0.ne']⟩

/-- **Visible fibres outside taut sutured manifolds.**  If a map turns outside a copy of a taut
balanced sutured manifold, with the signs of the copy, then its fibre is visible. -/
theorem IsVisibility.apply_of_isTaut {V : ∀ (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N], (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop}
    (hV : IsVisibility V) [ConnectedSpace N] (ht : γ.IsTaut) (hb : γ.IsBalanced) {a b E : N → ℂ}
    (H : IsContext h a b E) (he : γ.IsSideCopy oN h s e)
    (hs : ∀ y, h y = 0 → (0 < s y ↔ (E y).im < 0) ∧ (s y = 0 ↔ (E y).im = 0)) : V N a b E := by
  refine hV.holdsOver_of_isTaut (fun _ => id) N oN h a b E H fun y hy => ?_
  obtain ⟨x, rfl⟩ := he.range_eq.ge hy
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  let U : Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set M) := isClosed_connectedComponent
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨P, W, hm, hPW, hWP, hsign⟩ := exists_isPieceModel_restrictPart H.isCompactSide he U hU
  have hbU := TautFlow.isBalanced_restrictPart hU ht hb
  obtain ⟨z, -, hz⟩ := hbU.1 ⟨x, mem_connectedComponent⟩
  refine ⟨⟨N, P⟩, ⟨⟨oN⟩, TautFlow.isTaut_of_isPieceModel_restrictPart hU ht hb oN hm,
    hm.hasEdgeSutures hbU, ⟨_, hm.image_boundary.le (mem_image_of_mem _ hz)⟩⟩, W, Subtype.val, 1,
    ⟨hPW, Manifold.isLocalDiffeomorph_subtype_val W, Subtype.val_injective, one_pow 2,
      fun y => hWP y y.2, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hsign y hy
    rw [one_mul, h1, h2]
    exact hs y h0
  · rw [Subtype.range_coe]
    exact hPW (hm.range_eq.le ⟨⟨x, mem_connectedComponent⟩, rfl⟩)

end FurtherProofs.PropertyP

end
