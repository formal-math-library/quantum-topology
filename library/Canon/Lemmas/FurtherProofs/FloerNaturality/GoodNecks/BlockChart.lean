/-
The split path of a stabilised surface near a tuple with a simple point on the torus side.
-/
import Canon.Lemmas.FloerAnalysis.TR.NearlySymmetricFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.ProductChart
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.TorusSide

/-!
# The split path near a simple point on the torus side

The split path of a stabilised surface is `i` off the tuples with one point in the torus core and
the others in the old core.  The torus side of the neck misses the old core.  So near every tuple
with a simple point on the torus side the path is a product in coordinates of the other points and
of this one.

## Main results

* `FurtherProofs.FloerNaturality.exists_blockChart`: the coordinates, and the family of structures
  on the other points.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer SymmetricProductSpace
open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.GLUB

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A tuple and a point that it does not contain have neighbourhoods whose tuples do not contain the
points. -/
theorem exists_isOpen_notMem_points {S : Type*} [TopologicalSpace S] [T2Space S] {d : ℕ}
    {N : Set (SymmetricProductSpace S (d + 1))} (hN : IsOpen N) {x : SymmetricProductSpace S d}
    {e : S} (hex : e ∉ points x) (hxe : appendPoint (x, e) ∈ N) :
    ∃ (U : Set (SymmetricProductSpace S d)) (V : Set S), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ e ∈ V ∧
      ∀ y ∈ U, ∀ e' ∈ V, e' ∉ points y ∧ appendPoint (y, e') ∈ N := by
  obtain ⟨A, B, hA, hB, hxA, heB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact
    (Multiset.finite_toSet (points x)).isCompact (isCompact_singleton (x := e))
    (disjoint_singleton_right.2 hex)
  obtain ⟨U, V, hU, hV, hxU, heV, hUV⟩ := isOpen_prod_iff.1
    (hN.preimage (continuous_appendPoint (S := S) (d := d))) x e hxe
  refine ⟨{y | ∀ p ∈ points y, p ∈ A} ∩ U, B ∩ V, (isOpen_setOf_forall_mem hA).inter hU,
    hB.inter hV, ⟨fun p hp => hxA hp, hxU⟩, ⟨heB rfl, heV⟩,
    fun y hy e' he' => ⟨fun h => ?_, hUV ⟨hy.2, he'.2⟩⟩⟩
  exact disjoint_left.1 hAB (hy.1 e' h) he'.1

/-- The torus side misses the old core. -/
theorem disjoint_torusSide_image_oldCore {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4) :
    Disjoint (torusSide c) (oldPiece c '' oldCore c) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨p, hp, he⟩
  have hys : y ∈ (newMap c).source := by
    rw [newMap_source c hc]
    exact fun h => hy (image_mono (closedBall_subset_closedBall (by norm_num)) h)
  obtain ⟨hps, hp0, hyc, hval⟩ := coord_of_oldMap_eq_newMap c
    (oldPiece_source_subset c (oldCore_subset_source c hp)) hys he
  refine hy ⟨torusCoordinates.coord 0 y, mem_closedBall_zero_iff.2 ?_,
    (torusCoordinates.coord 0).left_inv hyc⟩
  have h1 : 1 ≤ ‖c.coord 0 p‖ := not_lt.1 fun h => (notMem_oldCore_iff c hc).2 ⟨hps, h⟩ hp
  rw [hval, norm_inv]
  exact inv_le_one_of_one_le₀ h1

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}

/-- **The split path near a tuple with a simple point on the torus side.**  In the coordinates of
the other points and of this one it is the product of a smooth family of structures with `i`. -/
theorem exists_blockChart (hc : (c.coord 0).target = ball 0 4) {A : AnalyticData D}
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal) {χ : ModelSurface c → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ torusCore c, χ e = 0) (J : A.PathsOf)
    {x : SymmetricProductSpace (ModelSurface c) D.d} {e : ModelSurface c} (he : e ∈ torusSide c)
    (hex : e ∉ points x) :
    ∃ (φ : OpenPartialHomeomorph (SymmetricProductSpace (ModelSurface c) D.d) (Fin D.d → ℂ))
      (ψ : OpenPartialHomeomorph (ModelSurface c) ℂ)
      (K : ℝ × (Fin D.d → ℂ) × ℂ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin D.d → ℂ) ∞ (SymmetricProductSpace (ModelSurface c) D.d) ∧
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c) ∧ x ∈ φ.source ∧ e ∈ ψ.source ∧
      (∀ y ∈ φ.source, ∀ e' ∈ ψ.source, e' ∉ points y) ∧
      ContDiffOn ℝ ∞ K (Icc (0 : ℝ) 1 ×ˢ φ.target ×ˢ ψ.target) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ φ.target ×ˢ ψ.target, ∀ (v : Fin D.d → ℂ) (τ : ℂ),
        flatPath (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J.1)
            s (appendPoint (φ.symm q.1, ψ.symm q.2))
            (flatDeriv (fun q => appendPoint (φ.symm q.1, ψ.symm q.2)) q (v, τ)) =
          flatDeriv (fun q => appendPoint (φ.symm q.1, ψ.symm q.2)) q
            (K (s, q) v, Complex.I * τ)) ∧
      ((∀ᶠ e' in 𝓝 e, χ e' = χ e) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ φ.target, ∀ τ ∈ ψ.target,
        K (s, a, τ) = K (s, a, ψ e)) := by
  obtain ⟨J₀, ⟨-, -, -, hVd, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  have hK₀f := oldCore_subset_source c
  have hK₁W := torusCore_subset_band c hc
  by_cases hw : appendPoint (x, e) ∈ splitChart (d := D.d) (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) '' ({x | ∀ a ∈ points x, a ∈ oldCore c} ×ˢ torusCore c)
  · -- The other points come from a tuple `x'` of the old core, and `e` lies in the torus core.
    obtain ⟨⟨x', e'⟩, ⟨hx', he'⟩, h⟩ := hw
    have hp := congrArg points h
    rw [splitChart_apply, points_appendPoint, points_appendPoint, points_map] at hp
    have hne : e ∉ (points x').map (oldPiece c) := fun hm => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hm
      exact disjoint_left.1 (disjoint_torusSide_image_oldCore hc) he (mem_image_of_mem _ (hx' a ha))
    obtain rfl : e = e' := (Multiset.mem_cons.1
      (hp.symm ▸ Multiset.mem_cons_self e (points x))).resolve_right hne
    obtain rfl : x = mapPoints D.d (oldPiece c) x' :=
      SymmetricProductSpace.ext ((Multiset.cons_inj_right e).1 hp).symm
    obtain ⟨O, hO, heO, hOχ⟩ : ∃ O : Set (ModelSurface c), IsOpen O ∧ e ∈ O ∧
        ((∀ᶠ e' in 𝓝 e, χ e' = χ e) → ∀ e' ∈ O, χ e' = χ e) := by
      by_cases hev : ∀ᶠ e' in 𝓝 e, χ e' = χ e
      · obtain ⟨O, hO, hO', heO⟩ := eventually_nhds_iff.1 hev
        exact ⟨O, hO', heO, fun _ => hO⟩
      · exact ⟨univ, isOpen_univ, mem_univ e, fun h => absurd h hev⟩
    have hV : IsOpen (torusBand c ∩ O) := (isOpen_torusBand c).inter hO
    set ψ := (chartAt ℂ e).restr (torusBand c ∩ O)
    have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c) :=
      restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas e) hV
    have hψV : ∀ e' ∈ ψ.source, e' ∈ torusBand c ∩ O := fun e' he' => interior_subset he'.2
    have heψ : e ∈ ψ.source := ⟨mem_chart_source _ e, by
      rw [hV.interior_eq]
      exact ⟨hK₁W he', heO⟩⟩
    have hxs : x' ∈ (mapPoints D.d (oldPiece c)).source := fun a ha => hK₀f (hx' a ha)
    have hu := fun s hs t ht x => isUnit_scaling hVd hg J.2 (s := s) hs (t := t) ht x
    refine ⟨(mapPoints D.d (oldPiece c)).symm ≫ₕ chartAt (Fin D.d → ℂ) x', ψ, fun p =>
      Scaling.scaleToI (χ (ψ.symm p.2.2)) (PathCoefficients.coefficients J.1 x' (p.1, p.2.1)),
      ?_, hψ, ⟨(mapPoints D.d (oldPiece c)).map_source hxs, ?_⟩, heψ, fun y hy e' he' hm => ?_,
      ?_, fun s hs q hq v τ => ?_, fun hev s hs a ha τ hτ => ?_⟩
    · have hch := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin D.d → ℂ)) (n := ∞) x'
      refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
      · exact (contMDiffOn_of_mem_maximalAtlas hch).comp
          ((contMDiffOn_mapPoints_symm_real hf hf').mono inter_subset_left) fun y hy => hy.2
      · exact (contMDiffOn_mapPoints_real hf hf').comp
          ((contMDiffOn_symm_of_mem_maximalAtlas hch).mono inter_subset_left) fun y hy => hy.2
    · rw [OpenPartialHomeomorph.symm_symm, mem_preimage, OpenPartialHomeomorph.left_inv _ hxs]
      exact mem_chart_source _ x'
    · exact disjoint_left.1 (disjoint_oldPiece_torusBand c) (hy.1 e' hm) (hψV e' he').1
    · exact (contDiffOn_scaleToI_coefficients hχ hχI J.2.1 hu x' hψ).mono
        (prod_mono Subset.rfl (prod_mono inter_subset_left Subset.rfl))
    · exact splitPath_flatDeriv_appendPoint (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)
        hf hf' x' hψ (fun e' he' => (hψV e' he').1) hq.1 hq.2 (hu s hs _ (hχI _) _) v τ
    · simp only [ψ.left_inv heψ, hOχ hev _ (hψV _ (ψ.map_target hτ)).2]
  · -- Near the tuple the path is `i`.
    obtain ⟨U, V, hU, hV, hxU, heV, hUV⟩ := exists_isOpen_notMem_points
      (isClosed_splitCore (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)
        (isCompact_oldCore c hc) hK₀f (isCompact_torusCore c hc) hK₁W).isOpen_compl hex hw
    have hφ : (chartAt (Fin D.d → ℂ) x).restr U ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin D.d → ℂ) ω
        (SymmetricProductSpace (ModelSurface c) D.d) :=
      restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hU
    have hφ' : (chartAt (Fin D.d → ℂ) x).restr U ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin D.d → ℂ) ∞
        (SymmetricProductSpace (ModelSurface c) D.d) :=
      restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hU
    have hψ : (chartAt ℂ e).restr V ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c) :=
      restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas e) hV
    have hφU : ∀ y ∈ ((chartAt (Fin D.d → ℂ) x).restr U).source, y ∈ U := fun y hy =>
      interior_subset hy.2
    have hψV : ∀ e' ∈ ((chartAt ℂ e).restr V).source, e' ∈ V := fun e' he' => interior_subset he'.2
    refine ⟨_, _, fun _ => Scaling.mulI (Fin D.d → ℂ), hφ', hψ,
      ⟨mem_chart_source _ x, by rwa [hU.interior_eq]⟩,
      ⟨mem_chart_source _ e, by rwa [hV.interior_eq]⟩,
      fun y hy e' he' => (hUV y (hφU y hy) e' (hψV e' he')).1, contDiffOn_const,
      fun s hs q hq v τ => ?_, fun _ _ _ _ _ _ _ => rfl⟩
    have hn := (hUV _ (hφU _ (OpenPartialHomeomorph.map_target _ hq.1)) _
      (hψV _ (OpenPartialHomeomorph.map_target _ hq.2))).2
    exact (splitPath_apply_of_mem (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)
      hf hf' hAV J.2 hχ0 hs (Or.inl hn) _).trans
      (flatDeriv_appendPoint_I_smul hφ hφ' hψ hq.1 hq.2 v τ).symm

end FurtherProofs.FloerNaturality
