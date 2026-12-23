import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Count

/-!
# The framing and the orders of the homology

Let the surgery with coefficient `0 / 1` along a tube in a rational homology sphere `M` be a
rational homology sphere `N`.  A homomorphism of the first homology of the exterior onto the
integers with finite kernel counts both orders, so the rational framing `a` of the parallel has
`|a| |H₁(M)| = |H₁(N)|`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.abs_framing_mul_order`: the ratio.
-/

open scoped Manifold ContDiff

open Set AlgebraicTopology AddSubgroup FurtherProofs.DInvariant.AddSubgroup Manifold3
  FurtherProofs.DInvariant.Manifold3 SingularCochain SingularSimplex

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}

omit [CompactSpace M] in
/-- **The framing and the orders.** -/
theorem abs_framing_mul_order (hM : IsRationalHomologySphere (𝓡 3) M)
    (hN : IsRationalHomologySphere (𝓡 3) N)
    (h₀ : IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN)
    (hT : T.PreservesOrientation oM) {a : ℚ}
    (ha : ∀ g ∈ oneCocycles ↥T.exterior ℚ, ∀ (y : ↥T.exterior) (l m : Path y y),
      (∀ t : unitInterval, (l t : M) = T 0 (2 * Real.pi * t, 1)) →
      (∀ t : unitInterval,
        (m t : M) = T 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
      g (ofPath l) = a * g (ofPath m)) :
    |a| * firstHomologyOrder M = firstHomologyOrder N := by
  have := hM.2.2.2.2.1
  have := hM.2.2.1
  have := hN.2.1
  have := hN.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) N
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T)
  have : Infinite
      (Additive (Abelianization (FundamentalGroup K.complement (T.basePoint 0)))) := by
    let h : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ :=
      Homeomorph.setCongr (Knot.Tube.coe_complement_knot K)
    have := T.infinite_abelianization_compl_range hM oM 0 (h (T.basePoint 0))
    exact Additive.toMul.infinite_iff.2 ((MulEquiv.abelianizationCongr (MulEquiv.ofBijective
      (FundamentalGroup.map (h : C(K.complement, ↥(Set.range (K 0))ᶜ)) (T.basePoint 0))
      (FundamentalGroup.map_homeomorph_bijective h _))).toEquiv.infinite_iff.2 this)
  have eM : firstHomologyOrder M = (zmultiples (torusClass T 1 0)).index :=
    T.firstHomologyOrder_eq_index hT (T.torusLoop 0 1 0) fun t => by
      rw [T.coe_torusLoop]
      simp
  have eN : firstHomologyOrder N = (zmultiples (torusClass T 0 1)).index :=
    h₀.firstHomologyOrder_eq_index (T.torusLoop 0 0 1) fun t => T.coe_torusLoop 0 0 1 t
  have hM0 : (zmultiples (torusClass T 1 0)).index ≠ 0 := by
    rw [← eM, firstHomologyOrder]
    exact Nat.card_ne_zero.2 ⟨⟨0⟩, hM.2.2.2.2.2⟩
  have hN0 : (zmultiples (torusClass T 0 1)).index ≠ 0 := by
    rw [← eN, firstHomologyOrder]
    exact Nat.card_ne_zero.2 ⟨⟨0⟩, hN.2.2.2.2.2⟩
  obtain ⟨π, hπ, hfin, hπm⟩ := exists_addMonoidHom_int hM0
  -- the map as a cochain of the exterior
  let f : Additive (FundamentalGroup K.complement (T.basePoint 0)) →+ ℚ :=
    ((Int.castAddHom ℚ).comp π).comp (MonoidHom.toAdditive Abelianization.of)
  have hc : homCochain (T.basePoint 0) f ∈ singularCocyclesB ℚ ↥K.complement ℚ 1 := by
    rw [singularCocycles_one_eq]
    exact homCochain_mem_oneCocycles _ _
  have hmem : ∀ (p q : ℤ) (t : unitInterval), T 0 (q * (2 * Real.pi * t),
      Complex.exp (p * (2 * Real.pi * t) * Complex.I)) ∈ T.exterior := fun p q t =>
    T.apply_mem_exterior_iff.2 (by rw [Complex.norm_exp]; simp)
  have hy : (T.basePoint 0 : M) ∈ T.exterior := by
    have h := hmem 0 0 0
    simpa [Knot.Tube.basePoint] using h
  have hloop : ∀ p q : ℤ, ∃ c : Path (⟨(T.basePoint 0 : M), hy⟩ : ↥T.exterior)
      ⟨(T.basePoint 0 : M), hy⟩, (∀ t, (c t : M) = T.torusLoop 0 p q t) ∧
        singularCochainMap ℚ ℚ 1 T.exteriorInclusion (homCochain (T.basePoint 0) f) (ofPath c) =
          π (torusClass T p q) := fun p q => by
    let c : Path (⟨(T.basePoint 0 : M), hy⟩ : ↥T.exterior) ⟨(T.basePoint 0 : M), hy⟩ :=
      { toFun := fun t => ⟨(T.torusLoop 0 p q t : M), by rw [T.coe_torusLoop]; exact hmem p q t⟩
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtype_val.comp (T.torusLoop 0 p q).continuous)
          fun t => by rw [Function.comp_apply, T.coe_torusLoop]; exact hmem p q t
        source' := Subtype.ext (congrArg (fun q : K.complement => (q : M))
          (T.torusLoop 0 p q).source)
        target' := Subtype.ext (congrArg (fun q : K.complement => (q : M))
          (T.torusLoop 0 p q).target) }
    refine ⟨c, fun _ => rfl, ?_⟩
    rw [singularCochainMap_apply, toSSet_map_ofPath]
    rw [show c.map T.exteriorInclusion.continuous = T.torusLoop 0 p q from
      Path.ext (funext fun t => Subtype.ext rfl)]
    exact (homCochain_ofPath (T.basePoint 0) f (T.torusLoop 0 p q)).trans
      (conjValue_loop (T.basePoint 0) f _)
  obtain ⟨l, hl, el⟩ := hloop 0 1
  obtain ⟨m, hm, em⟩ := hloop (-1) 0
  have hg : singularCochainMap ℚ ℚ 1 T.exteriorInclusion (homCochain (T.basePoint 0) f) ∈
      oneCocycles ↥T.exterior ℚ := by
    have h : singularCochainMap ℚ ℚ 1 T.exteriorInclusion (homCochain (T.basePoint 0) f) ∈
        singularCocyclesB ℚ ↥T.exterior ℚ 1 := by
      rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary ℚ ℚ 1,
        mem_singularCocycles_iff.1 hc, map_zero]
    rwa [singularCocycles_one_eq] at h
  have e := ha _ hg _ l m
    (fun t => by rw [hl, T.coe_torusLoop]; simp)
    (fun t => by rw [hm, T.coe_torusLoop]; simp [neg_mul])
  have hneg : torusClass T (-1) 0 = -torusClass T 1 0 := by
    rw [torusClass, T.fromPath_torusLoop 0 (-1) 0, zpow_zero, mul_one, zpow_neg_one, map_inv,
      ofMul_inv]
  rw [el, em, hneg, map_neg, Int.cast_neg] at e
  have hπl : π (torusClass T 0 1) ≠ 0 := fun h => hN0 <| by
    have hle : zmultiples (torusClass T 0 1) ≤ π.ker := zmultiples_le_of_mem h
    have h1 : π.ker.index = 0 := by
      rw [index_ker, AddMonoidHom.range_eq_top.2 hπ, card_top, Nat.card_eq_zero_of_infinite]
    have h2 := index_dvd_of_le hle
    rw [h1] at h2
    exact Nat.eq_zero_of_zero_dvd h2
  rw [eM, eN, index_zmultiples_of_finite_ker hπ hπm, index_zmultiples_of_finite_ker hπ hπl]
  push_cast
  rw [show ((π (torusClass T 0 1)).natAbs : ℚ) = |(π (torusClass T 0 1) : ℚ)| by
      rw [Nat.cast_natAbs, Int.cast_abs], e, abs_mul, abs_neg, Nat.cast_natAbs, Int.cast_abs]
  ring

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
