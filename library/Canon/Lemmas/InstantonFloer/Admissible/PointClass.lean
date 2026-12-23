/-
The four-form of a point on the space of irreducible connections represents `-(1/4) p₁ / [y]`.
-/
import Canon.Lemmas.InstantonFloer.Admissible.FamilyOfBundle
import Canon.Lemmas.InstantonFloer.Admissible.UniversalForm
import Canon.Lemmas.Manifold.ChernWeil.RealForm
import Canon.Lemmas.Manifold.DifferentialForm.SliceClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.UniversalClass

/-!
# The class of a point on the space of irreducible connections

The values of `InstantonFloer.Admissible.IsPointClassValue` are a closed four-form on the space of
irreducible connections modulo gauge transformations.  Its de Rham class is `-(1/4) p₁ / [y]`, for
every point `y` and the adjoint of the universal bundle.

## Main results

* `InstantonFloer.Admissible.exists_pointClassForm`: for a smooth map from a manifold to this space.
* `InstantonFloer.Admissible.exists_pointClassForm_of_cover`: the same for connections on the sets
  of an open cover, with the universal bundle and its first Pontryagin form written out.
-/

open scoped Manifold ContDiff
open Bundle Set InstantonWeb MeasureTheory GaugeAnalysis.Marking FurtherProofs.InstantonKnot
  FurtherProofs.InstantonKnot.Official

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Admissible

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A)
  {P : BifoldBundle A} {o : Manifold.Orientation I M}

/-- `exists_pointClassForm` for every bundle with the frames of the universal bundle. -/
theorem ConnectionFamily.exists_pointClassForm_of_frames [ConnectedSpace M] (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (hpos : IsPositiveAtlas o A) (F : ConnectionFamily J N P)
    (Z : VectorBundleCore ℝ (N × M) (EuclideanSpace ℝ (Fin 3)) (F.Index × A.Index))
    [Z.IsContMDiff (J.prod I) ∞] (hZ : ∀ k, Z.baseSet k = (F.universalBundle hA).baseSet k)
    (hZ' : ∀ k l, ∀ q ∈ (F.universalBundle hA).baseSet k ∩ (F.universalBundle hA).baseSet l,
      Z.coordChange k l q = (F.universalBundle hA).coordChange k l q) :
    ∃ α : (t : N) → TangentSpace J t [⋀^Fin 4]→L[ℝ] ℝ,
      (∀ a, ∀ t ∈ F.baseSet a, ∀ v r, IsPointClassValue g P o (F.connection a t)
        (fun l => F.velocity a t (v l)) r ↔ r = α t v) ∧
      Manifold.IsSmoothForm J α ∧ Manifold.extDeriv J α = 0 ∧
      ∀ (D : CovariantDerivative (J.prod I) (EuclideanSpace ℝ (Fin 3)) Z.Fiber) p,
        D.IsRealChernWeilForm (MvPolynomial.C (-(1 / (8 * Real.pi ^ 2))) *
          ∑ i : Fin 3, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i)) p →
        ∀ y : M, α + (1 / 4 : ℝ) • Manifold.pullback J (J.prod I) (fun t => (t, y)) (p 4) ∈
          Manifold.exactForms J N 4 := by
  obtain ⟨_, η, hη, hval, -⟩ := F.exists_universalConnection (g := g) ho hA hZ hZ'
  borelize M
  let μ := (frameCover (I := I) g ho hA).toMetricFrame.volume
  have : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  have hμ : μ.real univ ≠ 0 :=
    (ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μ univ_nonempty) (measure_ne_top μ _)).ne'
  have hs := hη.isSmoothForm 4
  have hd := hη.extDeriv_eq_zero 4
  have hp (t : N) (v : Fin 4 → TangentSpace J t) (y : M) :
      Manifold.pullback J (J.prod I) (fun t : N => (t, y)) (η 4) t v =
        η 4 (t, y) (fun l => (v l, 0)) := by
    refine congrArg (η 4 (t, y)) (funext fun l => ?_)
    rw [mfderiv_prod_left]
    rfl
  set σ := Manifold.sliceIntegral J I μ (fun _ => 1) (η 4)
  have hσ (t : N) (v : Fin 4 → TangentSpace J t) :
      σ t v = ∫ y, η 4 (t, y) (fun l => (v l, 0)) ∂μ :=
    (Manifold.sliceIntegral_apply hs continuous_const t v).trans
      (integral_congr_ae (ae_of_all _ fun y => (one_smul _ _).trans (hp t v y)))
  have key (a) (t : N) (ht : t ∈ F.baseSet a) (v : Fin 4 → TangentSpace J t) (r : ℝ)
      (h : IsPointClassValue g P o (F.connection a t) (fun l => F.velocity a t (v l)) r) :
      r = (-(1 / 4 : ℝ) * (μ.real univ)⁻¹) * σ t v := by
    obtain ⟨-, -, -, bh, γ, V, Ω, hbh, hγ, hV, hΩ, rfl⟩ := h
    have hvol {i x} (hx : x ∈ A.domain i) : volumeCoefficient g o i x = √(g.gram i x).det :=
      (congrArg (· * _) ((hpos i).2 x hx)).trans (one_mul _)
    have hc : Continuous fun y : M => η 4 (t, y) (fun l => (v l, 0)) :=
      ((ContinuousAlternatingMap.apply ℝ E' ℝ (show Fin 4 → E' from v)).continuous.comp
        (Manifold.continuous_slice hs t)).congr (hp t v)
    rw [integral_of_hasCoefficient (I := I) g ho hA hpos hΩ
        (φ := fun y => -(1 / 4 : ℝ) * η 4 (t, y) (fun l => (v l, 0)))
        (fun i x hx => by rw [hvol hx, hval a t ht v bh γ hbh hγ i x hx]) (continuous_const.mul hc),
      integral_of_hasCoefficient (I := I) g ho hA hpos hV (φ := fun _ => 1)
        (fun i x hx => (hvol hx).trans (mul_one _).symm) continuous_const,
      integral_const_mul, integral_const, smul_eq_mul, mul_one, hσ]
    ring
  obtain ⟨Θ, hΘ, -⟩ := F.exists_verticalForm g ho hA
  refine ⟨(-(1 / 4 : ℝ) * (μ.real univ)⁻¹) • σ, fun a t ht v r => ⟨key a t ht v r, ?_⟩, ?_, ?_, ?_⟩
  · rintro rfl
    have hirr := F.isIrreducible a t ht
    have h := isPointClassValue (I := I) g ho hA hpos hirr.1 hirr.1
      ((isIrreducible_toForm_iff (I := I) g ho hA hirr.1 hirr.1).2 hirr)
      fun l => (hΘ a t ht (v l)).1
    have h1 := key a t ht v _ h
    rw [h1] at h
    exact h
  · exact (Manifold.isSmoothForm_sliceIntegral hs continuous_const).const_smul _
  · have h0 : Manifold.sliceIntegral J I μ (fun _ => 1)
        (0 : (p : N × M) → TangentSpace (J.prod I) p [⋀^Fin 5]→L[ℝ] ℝ) = 0 := by
      funext t
      ext v
      refine (Manifold.sliceIntegral_apply Manifold.isSmoothForm_zero continuous_const t v).trans ?_
      simp [Manifold.pullback_zero]
    rw [Manifold.extDeriv_smul, Manifold.extDeriv_sliceIntegral hs hs.extDeriv continuous_const, hd,
      h0, smul_zero]
  · intro D p hD y
    have h1 := Manifold.sliceIntegral_sub_mem_exactForms (μ := μ) (w := fun _ => 1) hs hd
      continuous_const y
    have h2 := Manifold.pullback_mem_exactForms (⟨fun t : N => (t, y), contMDiff_id.prodMk
      contMDiff_const⟩ : C^∞⟮J, N; J.prod I, N × M⟯) (hη.sub_mem_exactForms hD 4)
    rw [integral_const, smul_eq_mul, mul_one] at h1
    have h3 := Submodule.add_mem _ (Submodule.smul_mem _ (-(1 / 4 : ℝ) * (μ.real univ)⁻¹) h1)
      (Submodule.smul_mem _ (1 / 4 : ℝ) h2)
    have h4 : Manifold.pullback J (J.prod I) (fun t : N => (t, y)) (p 4 - η 4) =
      Manifold.pullback J (J.prod I) (fun t : N => (t, y)) (p 4) -
        Manifold.pullback J (J.prod I) (fun t : N => (t, y)) (η 4) := rfl
    rw [smul_sub, smul_smul, mul_assoc, inv_mul_cancel₀ hμ, mul_one] at h3
    convert h3 using 1
    refine Eq.trans ?_ (congrArg (_ + _ • ·) h4).symm
    module

/-- **The form of `IsPointClassValue` represents `μ(y) = -(1/4) p₁ / [y]`.**  Let `F` be a smooth
map from any manifold `N` to the space of irreducible connections on `P` modulo gauge
transformations.  The values are those of a closed four-form `α` on `N`.  Up to exact forms it is
`-1/4` times the restriction to `N × {y}` of `p = -tr K² / 8π²` for the curvature `K` of any
connection `D` on the universal bundle.  The form `p` represents `p₁`:
`ComparisonTheorems.FramingNumber.representsClass_of_isRealChernWeilForm`. -/
theorem exists_pointClassForm [ConnectedSpace M] (ho : A.IsOriented) (hpos : IsPositiveAtlas o A)
    (F : ConnectionFamily J N P) :
    ∃ α : (t : N) → TangentSpace J t [⋀^Fin 4]→L[ℝ] ℝ,
      (∀ a, ∀ t ∈ F.baseSet a, ∀ v r, IsPointClassValue g P o (F.connection a t)
        (fun l => F.velocity a t (v l)) r ↔ r = α t v) ∧
      Manifold.IsSmoothForm J α ∧ Manifold.extDeriv J α = 0 ∧
      ∀ (D : CovariantDerivative (J.prod I) (EuclideanSpace ℝ (Fin 3))
          (F.universalBundle fun i => (hpos i).1).Fiber) p,
        D.IsRealChernWeilForm (MvPolynomial.C (-(1 / (8 * Real.pi ^ 2))) *
          ∑ i : Fin 3, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i)) p →
        ∀ y : M, α + (1 / 4 : ℝ) • Manifold.pullback J (J.prod I) (fun t => (t, y)) (p 4) ∈
          Manifold.exactForms J N 4 :=
  F.exists_pointClassForm_of_frames g ho _ hpos _ (fun _ => rfl) fun _ _ _ _ => rfl

/-- **The four-form of `IsPointClassValue` represents `μ(y) = -(1/4) p₁ / [y]`.**

Connections `B a t` for the points `t` of the sets `s a` of an open cover of `N`, and gauge
transformations `u a b t` between them, are a smooth map from `N` to the space of irreducible
connections modulo gauge transformations.  The universal bundle, pulled back to `N × M`, is the
bundle `Z` glued from copies of `P` by these gauge transformations.  The values of
`IsPointClassValue` on the derivatives of the connections form a smooth closed four-form `α` on `N`.
Up to an exact form it is, for every connection `D` on `Z` and every point `y` of `M`, `-1/4` times
the restriction to `N × {y}` of the first Pontryagin form `p = -tr K² / 8π²` of the curvature `K` of
`D`. -/
theorem exists_pointClassForm_of_cover [ConnectedSpace M] (ho : A.IsOriented)
    (hpos : IsPositiveAtlas o A) {ι : Type} {s : ι → Set N} (hs : ∀ a, IsOpen (s a))
    (hN : ⋃ a, s a = univ) {B : ι → N → FrameOneForm A}
    (hB : ∀ a, ∀ t ∈ s a, P.IsIrreducible (B a t))
    (hB' : ∀ a i μ, ContMDiffOn (J.prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, End3) ∞
      (fun q : N × Coord 3 => B a q.1 i q.2 μ) (s a ×ˢ A.domain i))
    {u : ι → ι → N → FrameZeroForm A} (hu : ∀ a b, ∀ t ∈ s a ∩ s b,
      P.IsBundleIso P (u a b t) ∧ Carries (u a b t) (B a t) (B b t))
    -- the universal bundle
    (Z : VectorBundleCore ℝ (N × M) (EuclideanSpace ℝ (Fin 3)) (ι × A.Index))
    [hc : Z.IsContMDiff (J.prod I) ∞]
    (hZ : ∀ a i, Z.baseSet (a, i) = s a ×ˢ (A.chart i '' A.domain i))
    (hZ' : ∀ a b, ∀ t ∈ s a ∩ s b, ∀ i j, ∀ x ∈ A.domain i, ∀ y ∈ A.domain j,
      A.chart i x = A.chart j y →
        Z.coordChange (a, i) (b, j) (t, A.chart i x) = P.transition i j x y * u a b t i x) :
    ∃ α : (t : N) → TangentSpace J t [⋀^Fin 4]→L[ℝ] ℝ,
      (∀ a, ∀ t ∈ s a, ∀ (v : Fin 4 → TangentSpace J t) (r : ℝ),
        IsPointClassValue g P o (B a t) (fun l i x μ =>
          mvfderiv J (fun t => B a t i x μ) t (v l)) r ↔ r = α t v) ∧
      Manifold.IsSmoothForm J α ∧ Manifold.extDeriv J α = 0 ∧
      -- the first Pontryagin form `p` of a connection `D` with the curvature `K`
      ∀ D : CovariantDerivative (J.prod I) (EuclideanSpace ℝ (Fin 3)) Z.Fiber,
        CovariantDerivative.ContMDiffCovariantDerivative D ∞ →
      ∀ K : (q : N × M) → TangentSpace (J.prod I) q [⋀^Fin 2]→L[ℝ] (Z.Fiber q →L[ℝ] Z.Fiber q),
        (∀ (X Y : (q : N × M) → TangentSpace (J.prod I) q) (σ : (q : N × M) → Z.Fiber q),
          CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
          ContMDiff (J.prod I) ((J.prod I).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun q => (⟨q, σ q⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) Z.Fiber)) →
          ∀ q, K q ![X q, Y q] (σ q) = D (fun z => D σ z (Y z)) q (X q) -
            D (fun z => D σ z (X z)) q (Y q) - D σ q (VectorField.mlieBracket (J.prod I) X Y q)) →
      ∀ p : (q : N × M) → TangentSpace (J.prod I) q [⋀^Fin 4]→L[ℝ] ℝ,
        (∀ q v, p q v = -(1 / (4 * Real.pi ^ 2)) *
          (LinearMap.trace ℝ (Z.Fiber q) (K q ![v 0, v 1] ∘L K q ![v 2, v 3]) -
            LinearMap.trace ℝ (Z.Fiber q) (K q ![v 0, v 2] ∘L K q ![v 1, v 3]) +
              LinearMap.trace ℝ (Z.Fiber q) (K q ![v 0, v 3] ∘L K q ![v 1, v 2]))) →
        ∀ y : M, α + (1 / 4 : ℝ) • Manifold.pullback J (J.prod I) (fun t => (t, y)) p ∈
          Manifold.exactForms J N 4 := by
  have hA i := (hpos i).1
  let F := ConnectionFamily.ofBundle hs hN hB hB' hu Z hZ hZ'
  let Z' : VectorBundleCore ℝ (N × M) (EuclideanSpace ℝ (Fin 3)) (F.Index × A.Index) := Z
  have : Z'.IsContMDiff (J.prod I) ∞ := hc
  have h k := ConnectionFamily.baseSet_universalBundle_ofBundle hs hN hB hB' hu Z hZ hZ' hA k
  obtain ⟨α, h1, h2, h3, h4⟩ := F.exists_pointClassForm_of_frames g ho hA hpos Z'
    (fun k => (h k).symm) fun k l q hq =>
      (ConnectionFamily.coordChange_universalBundle_ofBundle hs hN hB hB' hu Z hZ hZ' hA k l
        ⟨(h k).subset hq.1, (h l).subset hq.2⟩).symm
  refine ⟨α, h1, h2, h3, fun D hD K hK p hp y => ?_⟩
  obtain ⟨η, hη, rfl⟩ := CovariantDerivative.exists_isRealChernWeilForm_trace hD hK
    (fun _ => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) hp
  exact h4 D η hη y

end InstantonFloer.Admissible
