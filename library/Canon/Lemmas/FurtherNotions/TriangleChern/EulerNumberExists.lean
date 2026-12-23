/-
The relative Euler number of a map of surfaces exists.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.BandRects
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerNumber

/-!
# Existence of the relative Euler number

The image of the outward normal of a compact piece of a surface does not turn along the boundary
against a tangent field that crosses the image of the boundary.  So it extends to a section over
the piece that vanishes where the field does.

## Main results

* `FurtherNotions.TriangleChern.IsPiece.exists_extension`: functions that do not turn extend.
* `FurtherNotions.TriangleChern.exists_isEulerNumber`: existence of the Euler number.
-/

noncomputable section

namespace FurtherNotions.TriangleChern

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.TransverseField FloerAnalysis.SpinClass PoleDegree
open scoped Manifold ContDiff Real ComplexConjugate

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  {m : ℕ} {F : Set T} {e : Fin m → Circle → T} {Φ : T → S}

/-- Functions on the boundary of a piece that do not turn extend to it without zeros. -/
theorem IsPiece.exists_extension (hF : IsPiece F e) {q : Fin m → Circle → ℂ}
    (hq : ∀ k, Winds (fun θ => q k (Circle.exp θ)) 0) :
    ∃ G : T → ℂ, ContinuousOn G F ∧ (∀ x, G x ≠ 0) ∧ ∀ k t, G (e k t) = q k t := by
  classical
  choose l hl hle hlp using fun k => exists_log_loop
    (fun θ => congrArg (q k) (Circle.periodic_exp θ)) (hq k)
  have hper : ∀ k a b, Circle.exp a = Circle.exp b → l k a = l k b := fun k a b hab => by
    obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.1 hab
    exact (hlp k).int_mul n b
  set L : Fin m → C(Circle, ℂ) := fun k => isQuotientMap_exp.lift ⟨l k, hl k⟩ (hper k)
  have hL : ∀ k θ, L k (Circle.exp θ) = l k θ := fun k =>
    DFunLike.congr_fun (isQuotientMap_exp.lift_comp ⟨l k, hl k⟩ (hper k))
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  have heF : ∀ k t, e k t ∈ F := fun k t => (hF.mem_and_notMem_interior k t).1
  have hE : IsClosedEmbedding fun p : Fin m × Circle => (⟨e p.1 p.2, heF p.1 p.2⟩ : F) := by
    refine Continuous.isClosedEmbedding ((continuous_prod_of_discrete_left.2
      hF.isCurveFamily.continuous).subtype_mk _) ?_
    rintro ⟨k, t⟩ ⟨k', t'⟩ h
    have h' : e k t = e k' t' := congrArg Subtype.val h
    obtain rfl : k = k' := by
      by_contra hne
      exact Set.disjoint_left.1 (hF.isCurveFamily.disjoint hne) ⟨t, h'⟩ ⟨t', rfl⟩
    rw [hF.isCurveFamily.injective k h']
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' hE
    ⟨fun p : Fin m × Circle => L p.1 p.2, continuous_prod_of_discrete_left.2 fun k =>
      (L k).continuous⟩
  refine ⟨fun x => Complex.exp (if h : x ∈ F then g ⟨x, h⟩ else 0), ?_,
    fun x => Complex.exp_ne_zero _, fun k t => ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2
      ((Complex.continuous_exp.comp g.continuous).congr fun x => by simp [domRestrict])
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
    have := congrFun hg (k, Circle.exp θ)
    simp only [comp_apply, ContinuousMap.coe_mk, hL] at this
    simp only [dif_pos (heF k _), this, hle]

/-- **The Euler number exists.**  A map that is an immersion along the boundary has a relative
Euler number if a field with regular zeros crosses the image of the boundary. -/
theorem exists_isEulerNumber (hF : IsPiece F e)
    (hΦ : ∀ x ∈ F, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ x)
    (hdet : ∀ k t, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (e k t) : ℂ →L[ℝ] ℂ).det ≠ 0) {W : S → ℂ}
    (hW : IsContinuousField W) (hfin : {p | W p = 0}.Finite)
    (htr : ∀ k t, (conj (velocity (Φ ∘ e k) t) * W (Φ (e k t))).im ≠ 0) {X : Finset T}
    (hX : ∀ x, x ∈ X ↔ x ∈ F ∧ W (Φ x) = 0)
    (hreg : ∀ x ∈ X, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det ≠ 0) :
    ∃ n, IsEulerNumber F e Φ n := by
  choose j hj using exists_index hW hfin
  have hΦc : ContinuousOn Φ F := fun x hx => (hΦ x hx).continuousAt.continuousWithinAt
  have hW0 : ∀ k t, W (Φ (e k t)) ≠ 0 := fun k t h => htr k t (by simp [h])
  obtain ⟨G, hG, hG0, hGe⟩ := hF.exists_extension
    (q := fun k t => normalImage Φ (e k) t / W (Φ (e k t))) (winds_normalImage hF hΦ hdet hW htr)
  have hcomp : ∀ ψ x, component (fun _ => G x * W (Φ x)) ψ (Φ x) = G x * component W ψ (Φ x) :=
    fun ψ x => mul_left_comm _ _ _
  refine ⟨_, fun x => G x * W (Φ x), X, fun x =>
    SignType.sign (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det * j (Φ x), fun ψ hψ => ?_,
    fun k t => ?_, fun x => ?_, fun x hx => ?_, rfl⟩
  · simp only [hcomp]
    exact (hG.mono inter_subset_left).mul
      ((hW ψ hψ).comp (hΦc.mono inter_subset_left) fun y hy => hy.2)
  · simp only [hGe]
    exact div_mul_cancel₀ _ (hW0 k t)
  · rw [hX, mul_eq_zero, or_iff_right (hG0 x)]
  · obtain ⟨hxF, hx0⟩ := (hX x).1 hx
    have hint : x ∈ interior F := by
      by_contra hi
      obtain ⟨k, t, rfl⟩ := mem_iUnion.1 (hF.frontier_subset
        (by rw [hF.isCompact.isClosed.frontier_eq]; exact ⟨hxF, hi⟩))
      exact hW0 k t hx0
    set φ := chartAt ℂ x
    have hxφ := mem_chart_source ℂ x
    have hG' : ∀ᶠ z in 𝓝 (φ x), ContinuousAt (fun z => G (φ.symm z)) z := by
      have h1 := φ.continuousAt_symm (φ.map_source hxφ)
      rw [ContinuousAt, φ.left_inv hxφ] at h1
      filter_upwards [φ.open_target.eventually_mem (φ.map_source hxφ),
        h1.eventually (isOpen_interior.mem_nhds hint)] with z h1 h2
      exact ContinuousAt.comp (hG.continuousAt (mem_interior_iff_mem_nhds.1 h2))
        (φ.continuousAt_symm h1)
    have hc : ∀ᶠ y in 𝓝 x, ContinuousAt Φ y := by
      filter_upwards [isOpen_interior.mem_nhds hint] with y hy
      exact (hΦ y (interior_subset hy)).continuousAt
    filter_upwards [eventually_winds_zero hG' (hG0 _), eventually_winds_comp hc (hasFDerivAt_mfderiv
      ((hΦ x hxF).mdifferentiableAt one_ne_zero)) (hreg x hx) hW hfin (hj _)] with r h1 h2
    simp only [hcomp]
    exact (congrArg (Winds _) (zero_add _)).mp (h1.mul h2)

end FurtherNotions.TriangleChern
