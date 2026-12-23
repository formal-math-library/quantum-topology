/-
The linear equations on a union of finitely many surfaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.SumCurve
import Canon.Lemmas.FloerApplications.Taubes.Systems.UnionOperators

/-!
# The operators on a union of finitely many surfaces

The functions of class `L²_1` on a disjoint union of punctured surfaces are the families of such
functions on the parts, and the same holds for the square integrable functions. A linear equation on
the union is a family of equations on the parts.

## Main result

* `FarFloer.Taubes.exists_sumEquiv`
-/

universe u

open EmbeddedContact Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FarFloer.Taubes

/-- Maps with right inverses, and complementary projections. -/
private theorem exists_piEquiv {ι V : Type*} [Fintype ι] {W : ι → Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [∀ k, NormedAddCommGroup (W k)] [∀ k, NormedSpace ℝ (W k)]
    {r : (k : ι) → V →L[ℝ] W k} {e : (k : ι) → W k →L[ℝ] V} (h : ∀ k x, r k (e k x) = x)
    (h0 : ∀ k l, k ≠ l → ∀ x, r k (e l x) = 0) (hs : ∀ x, ∑ k, e k (r k x) = x) :
    ∃ a : V ≃L[ℝ] ((k : ι) → W k), ∀ x, a x = fun k => r k x := by
  refine ⟨.equivOfInverse (.pi r) (∑ k, (e k).comp (.proj k)) (fun x => ?_) fun x => ?_,
    fun x => rfl⟩
  · simpa using hs x
  · refine funext fun k => ?_
    simp only [ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, map_sum]
    rw [Finset.sum_eq_single k (fun l _ hl => h0 k l hl.symm _) (by simp), h]

variable {M : Type u} {n : ℕ} {u : Fin n → Parametrisation M} [∀ k, CompactSpace (u k).Domain]
  [∀ k, T2Space (u k).Domain] [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain]

/-- **The operators on a surface with finitely many parts** are those on the parts. -/
theorem exists_partsEquiv {v : Parametrisation M} [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
    {j : (k : Fin n) → (u k).Domain → v.Domain} (hS : ∀ k, IsSubsurface (u k) v (j k))
    (hj : ∀ z, ∃! k, z ∈ range (j k)) (hY : IsSurfaceField v σ l Y)
    (hY' : ∀ k, IsSurfaceField (u k) (fun z => σ (j k z)) (fun z => l (j k z)) fun z => Y (j k z)) :
    ∃ (a : SobolevField hY ≃L[ℝ] ((k : Fin n) → SobolevField (hY' k)))
      (b : SquareField hY ≃L[ℝ] ((k : Fin n) → SquareField (hY' k))),
      (∀ f, MemLp (fun z : surface v => f z) 2 (surfaceMetric hY).volume →
        b (squareVector hY f) = (fun k => squareVector (hY' k) fun z => f (j k z)) ∧
        ∀ K, squareForm hY f K = ∑ k, squareForm (hY' k) (fun z => f (j k z)) (a K k)) ∧
      ∀ {B} (hB : IsBoundedTerm v B) (hB' : ∀ k, IsBoundedTerm (u k) fun z => B (j k z)) (K),
        b (termOperator hY hB K) = fun k => termOperator (hY' k) (hB' k) (a K k) := by
  choose r e s t h3 h4 h5 h6 h7 h8 h9 using fun k => (hS k).exists_restriction hY (hY' k)
    (isCompact_range (hS k).isOpenEmbedding.continuous).isClosed
  choose i hi hi' using hj
  have hm (k : Fin n) (z : surface v) : z ∈ range (hS k).map ↔ i z = k := by
    rw [(hS k).mem_range_map]
    exact ⟨fun hz => (hi' _ k hz).symm, fun hz => hz ▸ hi z⟩
  have h10 (f : SquareField hY) : ∑ k, t k (s k f) = f := Lp.ext <| by
    filter_upwards [ae_all_iff.2 fun k => h8 k f,
      Lp.coeFn_finsetSum Finset.univ fun k => t k (s k f)] with z h11 h12
    rw [h12, Finset.sum_apply, Finset.sum_eq_single (i z) (fun k _ hk => ?_) (by simp), h11,
      indicator_of_mem ((hm _ z).2 rfl)]
    rw [h11, indicator_of_notMem (mt (hm k z).1 hk.symm)]
  have h11 (k m : Fin n) (hkm : k ≠ m) (f) : s k (t m f) = 0 := Lp.ext <| by
    have h12 := h8 m (t m f)
    rw [h7] at h12
    filter_upwards [h6 k (t m f), (hS k).ae_map hY (hY' k) h12, Lp.coeFn_zero ℂ 2 _]
      with z h13 h14 h15
    have h16 : i ((hS k).map z) = k := (hm k _).1 (mem_range_self z)
    rw [h13, h14, h15, indicator_of_notMem (mt (hm m _).1 (h16.trans_ne hkm))]
    rfl
  obtain ⟨a, ha⟩ := exists_piEquiv (r := r) (e := e)
    (fun k K => MetricBundle.injective_jetValue _ (by rw [h3, h4, h7]))
    (fun k m hkm K => MetricBundle.injective_jetValue _ (by rw [h3, h4, h11 k m hkm, map_zero]))
    fun K => MetricBundle.injective_jetValue _ (by simp only [map_sum, h4, h3, h10])
  obtain ⟨b, hb⟩ := exists_piEquiv h7 h11 h10
  refine ⟨a, b, fun f hf => ?_, fun hB hB' K =>
    (hb _).trans (funext fun k => ((hS k).apply_termOperator (h6 k) (h5 k) hB (hB' k) K).trans
      (congrArg (termOperator (hY' k) (hB' k)) (congrFun (ha K) k).symm))⟩
  have h12 (k : Fin n) := (hS k).apply_squareVector (h6 k) hf
  refine ⟨(hb _).trans (funext h12), fun K => ?_⟩
  have h13 (k : Fin n) : squareForm (hY' k) (fun z => f (j k z)) (a K k) =
      ⟪squareVector hY f, t k (s k (MetricBundle.jetValue _ K))⟫_ℝ := by
    rw [← h9, h12, ← h3, ha]
    rfl
  refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ => h13 k).symm
  rw [← inner_sum, h10]
  rfl

variable [CompactSpace (sumCurve (.refl _) u).Domain] [T2Space (sumCurve (.refl _) u).Domain]
  [IsManifold 𝓘(ℂ) ω (sumCurve (.refl _) u).Domain]
  {σ : (k : Fin n) → (u k).Domain → ℤˣ} {l : (k : Fin n) → (u k).Domain → ℤ}
  {X : (k : Fin n) → (u k).Domain → ℂ}

/-- **The operators on a union of finitely many surfaces** are those on the parts. -/
theorem exists_sumEquiv (hX : ∀ k, IsSurfaceField (u k) (σ k) (l k) (X k))
    (hX' : IsSurfaceField (sumCurve (.refl _) u) (onSum (.refl _) σ) (onSum (.refl _) l)
      (onSum (.refl _) X)) :
    ∃ (a : SobolevField hX' ≃L[ℝ] ((k : Fin n) → SobolevField (hX k)))
      (b : SquareField hX' ≃L[ℝ] ((k : Fin n) → SquareField (hX k))),
      (∀ f : (k : Fin n) → (u k).Domain → ℂ,
        MemLp (fun z : surface (sumCurve (.refl _) u) => onSum (.refl _) f z.1) 2
          (surfaceMetric hX').volume →
        b (squareVector hX' (onSum (.refl _) f)) = (fun k => squareVector (hX k) (f k)) ∧
        ∀ K, squareForm hX' (onSum (.refl _) f) K = ∑ k, squareForm (hX k) (f k) (a K k)) ∧
      ∀ {B : (k : Fin n) → (u k).Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}
        (hB : IsBoundedTerm (sumCurve (.refl _) u) (onSum (.refl _) B))
        (hB' : ∀ k, IsBoundedTerm (u k) (B k)) (K),
          b (termOperator hX' hB K) = fun k => termOperator (hX k) (hB' k) (a K k) := by
  have hS k : IsSubsurface (u k) (sumCurve (.refl _) u) (toSum (.refl _) u k) :=
    ⟨isOpenEmbedding_toSum, fun _ => toSum_mem_punctures, chartAt_toSum (e := .refl _)⟩
  obtain ⟨a, b, h1, h2⟩ := exists_partsEquiv hS
    (fun z => ⟨z.1, ⟨z.2, rfl⟩, fun k ⟨y, hy⟩ => hy ▸ rfl⟩) hX' hX
  exact ⟨a, b, fun f => h1 (onSum (.refl _) f), h2⟩

end FarFloer.Taubes
