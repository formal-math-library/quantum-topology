/-
The two-form of a surface on the irreducible connections represents `-(1/4) p₁ / [R]`.
-/
import Canon.Lemmas.InstantonFloer.Admissible.FamilyOfBundle
import Canon.Lemmas.InstantonFloer.Admissible.SurfaceForm
import Canon.Lemmas.InstantonFloer.Admissible.UniversalForm
import Canon.Lemmas.Manifold.ChernWeil.RealForm

/-!
# The class of a surface

The two-form with the values of `IsSurfaceClassValue` is closed on every smooth family of
irreducible connections modulo gauge.  Its class is `-1/4` times the slant product of the first
Pontryagin class of the universal bundle with the surface.

## Main results

* `InstantonFloer.Admissible.exists_surfaceClassForm`.
* `InstantonFloer.Admissible.exists_surfaceClassForm_of_cover`: the same with the family of
  connections, the universal bundle and the first Pontryagin form written out.
-/

open scoped Manifold ContDiff
open Set Module MvPolynomial InstantonWeb Manifold GaugeAnalysis.Marking

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Admissible

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A)
  {P : BifoldBundle A} {o : Manifold.Orientation I M} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  {oS : Manifold.Orientation (𝓡 2) S} {f : S → M}

/-- The two-form for a family of connections and every bundle with the frames of the universal
bundle. -/
private theorem exists_surfaceClassForm_of_bundle (ho : A.IsOriented) (hpos : IsPositiveAtlas o A)
    (F : ConnectionFamily J N P) {R : FibreSurface I M} (hf : R.IsParametrisation o oS f)
    {Z : VectorBundleCore ℝ (N × M) (EuclideanSpace ℝ (Fin 3)) (F.Index × A.Index)}
    [Z.IsContMDiff (J.prod I) ∞]
    (hZ : ∀ k, Z.baseSet k = (F.universalBundle fun i => (hpos i).1).baseSet k)
    (hZ' : ∀ k l, ∀ q ∈ (F.universalBundle fun i => (hpos i).1).baseSet k ∩
      (F.universalBundle fun i => (hpos i).1).baseSet l,
        Z.coordChange k l q = (F.universalBundle fun i => (hpos i).1).coordChange k l q) :
    ∃ α : (t : N) → TangentSpace J t [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ a, ∀ t ∈ F.baseSet a, ∀ (v : Fin 2 → TangentSpace J t) (r : ℝ),
        IsSurfaceClassValue g P o R (F.connection a t) (fun l => F.velocity a t (v l)) r ↔
          r = α t v) ∧
      IsSmoothForm J α ∧ Manifold.extDeriv J α = 0 ∧
      ∀ (D : CovariantDerivative (J.prod I) (EuclideanSpace ℝ (Fin 3)) Z.Fiber)
        (p : (q : ℕ) → (x : N × M) → TangentSpace (J.prod I) x [⋀^Fin q]→L[ℝ] ℝ),
        D.IsRealChernWeilForm (C (-(1 / (8 * Real.pi ^ 2))) * ∑ i, ∑ j, X (i, j) * X (j, i) :
          MvPolynomial (Fin 3 × Fin 3) ℝ) p →
          ∃ β ∈ exactForms J N 2, ∀ t v, α t v = -(1 / 4) * integral (𝓡 2) oS
            (pullback (𝓡 2) I f (sliceRight (p 4) (rfl : 2 + 2 = 4) t v)) + β t v := by
  obtain ⟨cov, η, hη, -, hval⟩ := F.exists_universalConnection (g := g) ho _ hZ hZ'
  obtain ⟨Θ, hΘ, -⟩ := F.exists_completion g ho fun i => (hpos i).1
  obtain ⟨α, h1, h2, h3, h4⟩ := F.exists_surfaceForm g ho hpos R (fun a t ht v => (hΘ a t ht v).1)
    (K := -(1 / 4 : ℝ) • η 4) ((hη.isSmoothForm 4).const_smul _)
    (by rw [Manifold.extDeriv_smul, hη.extDeriv_eq_zero 4, smul_zero]) hval
  refine ⟨α, h1, h2, h3, fun D p hp => ?_⟩
  obtain ⟨β, hβ, h5⟩ := hf.exists_slant (K := -(1 / 4 : ℝ) • η 4) (K' := -(1 / 4 : ℝ) • p 4)
    ((hp.isSmoothForm 4).const_smul _)
    (by rw [Manifold.extDeriv_smul, hp.extDeriv_eq_zero 4, smul_zero])
    (by
      rw [← smul_sub]
      exact (exactForms (J.prod I) (N × M) 4).smul_mem _ (hp.sub_mem_exactForms hη 4))
  refine ⟨β, hβ, fun t v => ?_⟩
  rw [h4, h5, show sliceRight (-(1 / 4 : ℝ) • p 4) (show 2 + 2 = 4 from rfl) t v =
    -(1 / 4 : ℝ) • sliceRight (p 4) (show 2 + 2 = 4 from rfl) t v from rfl, pullback_smul,
    integral_smul_top oS (by simp), smul_eq_mul]

/-- **The two-form of `IsSurfaceClassValue` represents `μ(R) = -(1/4) p₁ / [R]`.**

For a smooth map `F` from a manifold `N` to the irreducible connections modulo gauge
transformations, its values on the derivatives of `F` are a closed two-form on `N`.  Up to an exact
form this is `-1/4` times the integral over `R` of the first Pontryagin form `p = -tr K² / 8π²` of
every connection, with curvature `K`, on the universal bundle over `N × M`.  The form `p` represents
`p₁`: `ComparisonTheorems.FramingNumber.representsClass_of_isRealChernWeilForm`. -/
theorem exists_surfaceClassForm (ho : A.IsOriented) (hpos : IsPositiveAtlas o A)
    (F : ConnectionFamily J N P) {R : FibreSurface I M} (hf : R.IsParametrisation o oS f) :
    ∃ α : (t : N) → TangentSpace J t [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ a, ∀ t ∈ F.baseSet a, ∀ (v : Fin 2 → TangentSpace J t) (r : ℝ),
        IsSurfaceClassValue g P o R (F.connection a t) (fun l => F.velocity a t (v l)) r ↔
          r = α t v) ∧
      IsSmoothForm J α ∧ Manifold.extDeriv J α = 0 ∧
      ∀ (D : CovariantDerivative (J.prod I) (EuclideanSpace ℝ (Fin 3))
          (F.universalBundle fun i => (hpos i).1).Fiber)
        (p : (q : ℕ) → (x : N × M) → TangentSpace (J.prod I) x [⋀^Fin q]→L[ℝ] ℝ),
        D.IsRealChernWeilForm (C (-(1 / (8 * Real.pi ^ 2))) * ∑ i, ∑ j, X (i, j) * X (j, i) :
          MvPolynomial (Fin 3 × Fin 3) ℝ) p →
          ∃ β ∈ exactForms J N 2, ∀ t v, α t v = -(1 / 4) * integral (𝓡 2) oS
            (pullback (𝓡 2) I f (sliceRight (p 4) (rfl : 2 + 2 = 4) t v)) + β t v :=
  exists_surfaceClassForm_of_bundle g ho hpos F hf (fun _ => rfl) fun _ _ _ _ => rfl

/-- **The two-form of `IsSurfaceClassValue` represents `μ(R) = -(1/4) p₁ / [R]`**, written out.

Connections `B a t` for the points `t` of the sets `s a` of an open cover of `N`, and gauge
transformations `u a b t` between them, are a smooth map from `N` to the space of irreducible
connections modulo gauge transformations.  The universal bundle, pulled back to `N × M`, is the
bundle `Z` glued from copies of `P` by these gauge transformations.  The surface `R` is the image of
`S` under the embedding `f`, which keeps the orientation.  The values of `IsSurfaceClassValue` on
the derivatives of the connections form a smooth closed two-form `α` on `N`.  Up to an exact form it
is, for every connection `D` on `Z`, `-1/4` times the integral over the surface of the first
Pontryagin form `p = -tr K² / 8π²` of the curvature `K` of `D`. -/
theorem exists_surfaceClassForm_of_cover (ho : A.IsOriented) (hpos : IsPositiveAtlas o A)
    {ι : Type} {s : ι → Set N} (hs : ∀ a, IsOpen (s a)) (hN : ⋃ a, s a = univ)
    {B : ι → N → FrameOneForm A} (hB : ∀ a, ∀ t ∈ s a, P.IsIrreducible (B a t))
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
        Z.coordChange (a, i) (b, j) (t, A.chart i x) = P.transition i j x y * u a b t i x)
    -- the surface
    (R : FibreSurface I M) (hf : IsSmoothEmbedding (𝓡 2) I ∞ f) (hR : range f = R.carrier)
    (hoS : ∀ (q : S) (u : TangentSpace I (f q)) (w : Fin 2 → TangentSpace (𝓡 2) q),
      0 < R.dualForm (f q) (fun _ => u) →
        frameSign (o.toFun (f q)) (fun i => (Fin.cons u fun l => mfderiv (𝓡 2) I f q (w l) :
          Fin 3 → TangentSpace I (f q)) (Fin.cast finrank_euclideanSpace_fin i)) =
            frameSign (oS.toFun q) fun i => w (Fin.cast finrank_euclideanSpace_fin i)) :
    ∃ α : (t : N) → TangentSpace J t [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ a, ∀ t ∈ s a, ∀ (v : Fin 2 → TangentSpace J t) (r : ℝ),
        IsSurfaceClassValue g P o R (B a t) (fun l i x μ =>
          mvfderiv J (fun t => B a t i x μ) t (v l)) r ↔ r = α t v) ∧
      IsSmoothForm J α ∧ Manifold.extDeriv J α = 0 ∧
      -- the first Pontryagin form `p` of a connection `D` with the curvature `K`
      ∀ D : CovariantDerivative (J.prod I) (EuclideanSpace ℝ (Fin 3)) Z.Fiber,
        CovariantDerivative.ContMDiffCovariantDerivative D ∞ →
      ∀ K : (q : N × M) → TangentSpace (J.prod I) q [⋀^Fin 2]→L[ℝ] (Z.Fiber q →L[ℝ] Z.Fiber q),
        (∀ (X Y : (q : N × M) → TangentSpace (J.prod I) q) (σ : (q : N × M) → Z.Fiber q),
          CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
          ContMDiff (J.prod I) ((J.prod I).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun q => (⟨q, σ q⟩ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) Z.Fiber)) →
          ∀ q, K q ![X q, Y q] (σ q) = D (fun z => D σ z (Y z)) q (X q) -
            D (fun z => D σ z (X z)) q (Y q) - D σ q (VectorField.mlieBracket (J.prod I) X Y q)) →
      ∀ p : (q : N × M) → TangentSpace (J.prod I) q [⋀^Fin 4]→L[ℝ] ℝ,
        (∀ q v, p q v = -(1 / (4 * Real.pi ^ 2)) *
          (LinearMap.trace ℝ (Z.Fiber q) (K q ![v 0, v 1] ∘L K q ![v 2, v 3]) -
            LinearMap.trace ℝ (Z.Fiber q) (K q ![v 0, v 2] ∘L K q ![v 1, v 3]) +
              LinearMap.trace ℝ (Z.Fiber q) (K q ![v 0, v 3] ∘L K q ![v 1, v 2]))) →
        ∃ β ∈ exactForms J N 2, ∀ t v, ∃ σ : (q : S) → TangentSpace (𝓡 2) q [⋀^Fin 2]→L[ℝ] ℝ,
          (∀ q w, σ q w = p (t, f q) ![(v 0, 0), (v 1, 0), (0, mfderiv (𝓡 2) I f q (w 0)),
            (0, mfderiv (𝓡 2) I f q (w 1))]) ∧
          α t v = -(1 / 4) * integral (𝓡 2) oS σ + β t v := by
  have hA i := (hpos i).1
  let F := ConnectionFamily.ofBundle hs hN hB hB' hu Z hZ hZ'
  let Z' : VectorBundleCore ℝ (N × M) (EuclideanSpace ℝ (Fin 3)) (F.Index × A.Index) := Z
  have : Z'.IsContMDiff (J.prod I) ∞ := hc
  have hb := ConnectionFamily.baseSet_universalBundle_ofBundle hs hN hB hB' hu Z hZ hZ' hA
  obtain ⟨α, h1, h2, h3, h4⟩ := exists_surfaceClassForm_of_bundle g ho hpos F (Z := Z')
    ⟨hf, hR, hoS⟩ (fun k => (hb k).symm) fun k l q hq =>
      (ConnectionFamily.coordChange_universalBundle_ofBundle hs hN hB hB' hu Z hZ hZ' hA k l
        ⟨(hb k).subset hq.1, (hb l).subset hq.2⟩).symm
  refine ⟨α, h1, h2, h3, fun D hD K hK p hp => ?_⟩
  obtain ⟨η, hη, rfl⟩ := CovariantDerivative.exists_isRealChernWeilForm_trace hD hK
    (fun _ => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) hp
  obtain ⟨β, hβ, h5⟩ := h4 D η hη
  refine ⟨β, hβ, fun t v => ⟨_, fun q w => ?_, h5 t v⟩⟩
  rw [pullback_apply, sliceRight_apply]
  refine congrArg (η 4 (t, f q)) (funext fun l => ?_)
  fin_cases l <;> rfl

end InstantonFloer.Admissible
