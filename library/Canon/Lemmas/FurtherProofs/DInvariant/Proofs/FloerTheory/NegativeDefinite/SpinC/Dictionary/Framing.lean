import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Square.TubeFraming
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Count
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.TraceClass

/-!
# The framing is positive

Let the surgery with coefficient `0 / 1` along a tube in a rational homology sphere be one too.
Then the parallel is not zero in the rational first homology of the exterior, so the rational
framing is not zero.  On a negative definite trace it is positive.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_apply_parallel_ne_zero`: a
  closed cochain that is not zero on the parallel.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.framing_ne_zero`: the framing is not
  zero.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.framing_pos`: the framing is
  positive. -/

open scoped Manifold ContDiff

open Set Metric AlgebraicTopology AddSubgroup FurtherProofs.DInvariant.AddSubgroup Manifold3
  FurtherProofs.DInvariant.Manifold3 SingularCochain SingularSimplex

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

open TraceSquare _root_.FloerTheory.NegativeDefinite.TraceSquare

section

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}

omit [CompactSpace M] in
/-- **The parallel is not rationally zero** in the exterior when the surgery along it is a
rational homology sphere. -/
theorem exists_apply_parallel_ne_zero (hM : IsRationalHomologySphere (𝓡 3) M)
    (hN : IsRationalHomologySphere (𝓡 3) N)
    (h₀ : IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN) :
    ∃ (g : singularCochain ↥T.exterior ℚ 1) (y : ↥T.exterior) (l m : Path y y),
      g ∈ oneCocycles ↥T.exterior ℚ ∧
      (∀ t : unitInterval, (l t : M) = T 0 (2 * Real.pi * t, 1)) ∧
      (∀ t : unitInterval,
        (m t : M) = T 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) ∧
      g (ofPath l) ≠ 0 := by
  have := hM.2.2.2.2.1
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
  have eN : firstHomologyOrder N = (zmultiples (torusClass T 0 1)).index :=
    h₀.firstHomologyOrder_eq_index (T.torusLoop 0 0 1) fun t => T.coe_torusLoop 0 0 1 t
  have hne : (zmultiples (torusClass T 0 1)).index ≠ 0 := by
    rw [← eN, firstHomologyOrder]
    exact Nat.card_ne_zero.2 ⟨⟨0⟩, hN.2.2.2.2.2⟩
  obtain ⟨π, -, -, hπ⟩ := exists_addMonoidHom_int hne
  let f : Additive (FundamentalGroup K.complement (T.basePoint 0)) →+ ℚ :=
    ((Int.castAddHom ℚ).comp π).comp (MonoidHom.toAdditive Abelianization.of)
  have hmem : ∀ (a b : ℤ) (t : unitInterval), T 0 (b * (2 * Real.pi * t),
      Complex.exp (a * (2 * Real.pi * t) * Complex.I)) ∈ T.exterior := fun a b t =>
    T.apply_mem_exterior_iff.2 (by rw [Complex.norm_exp]; simp)
  have hy : (T.basePoint 0 : M) ∈ T.exterior := by
    have h := hmem 0 0 0
    simpa [Knot.Tube.basePoint] using h
  have hloop : ∀ a b : ℤ, ∃ p : Path (⟨(T.basePoint 0 : M), hy⟩ : ↥T.exterior)
      ⟨(T.basePoint 0 : M), hy⟩, ∀ t, (p t : M) = T.torusLoop 0 a b t := fun a b =>
    ⟨{ toFun := fun t => ⟨(T.torusLoop 0 a b t : M), by rw [T.coe_torusLoop]; exact hmem a b t⟩
       continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.comp (T.torusLoop 0 a b).continuous)
        fun t => by rw [Function.comp_apply, T.coe_torusLoop]; exact hmem a b t
       source' := Subtype.ext (congrArg (fun q : K.complement => (q : M))
        (T.torusLoop 0 a b).source)
       target' := Subtype.ext (congrArg (fun q : K.complement => (q : M))
        (T.torusLoop 0 a b).target) }, fun _ => rfl⟩
  obtain ⟨l, hl⟩ := hloop 0 1
  obtain ⟨m, hm⟩ := hloop (-1) 0
  have hc : homCochain (T.basePoint 0) f ∈ singularCocyclesB ℚ ↥K.complement ℚ 1 := by
    rw [singularCocycles_one_eq]
    exact homCochain_mem_oneCocycles _ _
  refine ⟨singularCochainMap ℚ ℚ 1 T.exteriorInclusion (homCochain (T.basePoint 0) f),
    ⟨(T.basePoint 0 : M), hy⟩, l, m, ?_, fun t => ?_, fun t => ?_, ?_⟩
  · exact mem_oneCocycles_comap (R := ℚ) (Z := univ) T.exteriorInclusion (fun _ => mem_univ _)
      fun σ _ => congrFun (mem_singularCocycles_iff.1 hc) σ
  · rw [hl, T.coe_torusLoop]
    simp
  · rw [hm, T.coe_torusLoop]
    simp [neg_mul]
  · rw [singularCochainMap_apply, toSSet_map_ofPath]
    refine ne_of_eq_of_ne ?_ (Int.cast_ne_zero.2 hπ : ((π (torusClass T 0 1) : ℤ) : ℚ) ≠ 0)
    rw [show l.map T.exteriorInclusion.continuous = T.torusLoop 0 0 1 from
      Path.ext (funext fun t => Subtype.ext (hl t))]
    exact (homCochain_ofPath (T.basePoint 0) f (T.torusLoop 0 0 1)).trans
      (conjValue_loop (T.basePoint 0) f _)

omit [CompactSpace M] in
/-- **The framing is not zero.** -/
theorem framing_ne_zero (hM : IsRationalHomologySphere (𝓡 3) M)
    (hN : IsRationalHomologySphere (𝓡 3) N)
    (h₀ : IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN) {a : ℚ}
    (ha : ∀ g ∈ oneCocycles ↥T.exterior ℚ, ∀ (y : ↥T.exterior) (l m : Path y y),
      (∀ t : unitInterval, (l t : M) = T 0 (2 * Real.pi * t, 1)) →
      (∀ t : unitInterval,
        (m t : M) = T 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
      g (ofPath l) = a * g (ofPath m)) : a ≠ 0 := by
  obtain ⟨g, y, l, m, hg, hl, hm, hne⟩ := exists_apply_parallel_ne_zero hM hN h₀
  rintro rfl
  exact hne ((ha g hg y l m hl hm).trans (zero_mul _))

end

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K}
  {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

/-- **The framing of a negative definite trace is positive.** -/
theorem framing_pos
    (hS : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier)
    (h₀ : IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) N.orientation)
    (hTS : ∀ (u : sphere (0 : Plane) 1) (v : closedBall (0 : Plane) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t →
        Fs.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩))
    (hneg : FloerAnalysis.IsNegativeDefinite W.orientation) {a : ℚ}
    (ha : ∀ g ∈ oneCocycles ↥T.exterior ℚ, ∀ (y : ↥T.exterior) (l m : Path y y),
      (∀ t : unitInterval, (l t : M.carrier) = T 0 (2 * Real.pi * t, 1)) →
      (∀ t : unitInterval,
        (m t : M.carrier) = T 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
      g (ofPath l) = a * g (ofPath m)) : 0 < a :=
  (nonneg_of_forall_mul_square_nonpos hS hM hN hneg fun x _ hq =>
    mul_cupSquare_nonpos_of_tube hS hM hN hTS ha x hq).lt_of_ne'
      (framing_ne_zero hM hN h₀ ha)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
