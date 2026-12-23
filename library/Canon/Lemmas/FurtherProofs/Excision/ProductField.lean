/-
The almost complex structure of a standard excision cobordism is unique.
-/
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.PositiveStructure
import Canon.Lemmas.FurtherProofs.Excision.DenseBody

/-!
# Uniqueness of the almost complex structure of an excision cobordism

One value at a point determines an orthogonal complex structure which induces the orientation, and
its direction is enough, as lengths are kept.  On the first piece of a standard cobordism the value
on the direction of time has a given direction, and this piece is dense.

## Main results

* `FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField.toFun_eq`: over one metric a
  standard cobordism has at most one almost complex structure which continues that of its end.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb

namespace FarTopology.Excision

/-- Two almost complex structures over one metric agree at a point if their values on one vector
have the same direction there. -/
theorem ComplexField.toFun_eq_of_mulVec_eq_smul {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S : Set W} {A : BifoldAtlas 4 (𝓡 4) W S}
    {g : BifoldMetric A} (J J' : ComplexField g) {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i)
    {v : Fin 4 → ℝ} (hv : v ≠ 0) {c : ℝ} (hc : 0 < c)
    (h : J.toFun i z *ᵥ v = c • J'.toFun i z *ᵥ v) : J.toFun i z = J'.toFun i z := by
  have hG := g.posDef_gram i z hz
  have h0 : 0 < v ⬝ᵥ g.gram i z *ᵥ v := by simpa using hG.dotProduct_mulVec_pos hv
  have h1 (J : ComplexField g) : (J.toFun i z *ᵥ v) ⬝ᵥ g.gram i z *ᵥ (J.toFun i z *ᵥ v) =
      v ⬝ᵥ g.gram i z *ᵥ v := by
    nth_rw 2 [← J.orthogonal i z hz]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v,
      Matrix.vecMul_transpose]
  have h2 := h1 J
  rw [h, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, h1 J', smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_eq_right₀ h0.ne'] at h2
  obtain rfl : c = 1 := by nlinarith
  refine GaugeAnalysis.FourComplex.eq_of_mulVec_eq hG (J.square i z hz) (J.orthogonal i z hz)
    (J.positive i z hz) (J'.square i z hz) (J'.orthogonal i z hz) (J'.positive i z hz)
    (v := (√(v ⬝ᵥ g.gram i z *ᵥ v))⁻¹ • v) ?_ (by simp only [Matrix.mulVec_smul, h, one_smul])
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']

variable {X X' : TwistedLink} {D : TorusExcision X X'} {S : D.StandardCobordism}
  {A : BifoldAtlas 4 (𝓡 4) S.W S.surface} {g : BifoldMetric A} {J J' : ComplexField g}
  {a : TwistedFloerData X (dualClasses D.tori)}

/-- **Uniqueness**: over one metric a standard cobordism has at most one almost complex structure
which continues that of its end. -/
theorem TorusExcision.StandardCobordism.IsProductField.toFun_eq (h : S.IsProductField J a)
    (h' : S.IsProductField J' a) {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) :
    J.toFun i z = J'.toFun i z := by
  have h1 {z : Coord 4} (hz : z ∈ A.domain i)
      (h1 : A.chart i z ∈ S.body '' (univ ×ˢ (X.link ∪ D.tori)ᶜ)) :
      J.toFun i z = J'.toFun i z := by
    obtain ⟨⟨t, y⟩, ⟨-, hy⟩, e⟩ := h1
    obtain ⟨j, x, hx, rfl⟩ := a.atlas.exists_chart y
    have hT : a.atlas.chart j x ∉ D.tori := fun h => hy (Or.inr h)
    have hL : a.atlas.chart j x ∉ X.link := fun h => hy (Or.inl h)
    have hm : (t, a.atlas.chart j x) ∈ (univ : Set ℝ) ×ˢ D.toriᶜ := ⟨trivial, hT⟩
    have hb : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ S.body (t, a.atlas.chart j x) :=
      S.isLocalDiffeomorphOn_body ⟨_, hm⟩
    have hf : IsFree (A.axes i) z := by
      refine not_not.1 fun h2 => ?_
      obtain ⟨p, ⟨-, hp⟩, h3⟩ := (A.chart_mem_iff i z hz).2 h2
      have h4 := S.injOn_body ⟨trivial, D.isCollarPair.notMem_coreTori_of_mem_link hp⟩ hm
        (h3.trans e.symm)
      exact hL (by rwa [h4] at hp)
    have hi := A.bijective_mfderiv i z hz hf
    obtain ⟨v, hv⟩ : ∃ v : Coord 4, mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z v =
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) S.body (t, a.atlas.chart j x) ((1 : ℝ), 0) := hi.2 _
    obtain ⟨c, hc, h2⟩ := h.1 i z hz j x hx t hT hL e.symm v hv
    obtain ⟨c', hc', h3⟩ := h'.1 i z hz j x hx t hT hL e.symm v hv
    have h4 := (map_smul (mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z) (c / c')
      (WithLp.toLp 2 (J'.toFun i z *ᵥ ⇑v) : Coord 4)).trans ((congrArg _ h3).trans
        ((smul_smul _ _ _).trans (congrArg (· • _) (div_mul_cancel₀ c hc'.ne'))))
    refine ComplexField.toFun_eq_of_mulVec_eq_smul J J' hz (v := v) (fun h0 => ?_)
      (div_pos hc hc') (congrArg WithLp.ofLp (hi.1 (h2.trans h4.symm)))
    obtain rfl : v = 0 := WithLp.ofLp_injective 2 h0
    have h4 := (hb.bijective_mfderiv (by simp)).1 (hv.symm.trans ((map_zero _).trans
      (map_zero (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) S.body (t, a.atlas.chart j x))).symm))
    exact one_ne_zero (congrArg Prod.fst h4)
  have h2 (μ ν : Fin 4) : J.toFun i z μ ν = J'.toFun i z μ ν := by
    refine tendsto_nhds_unique_of_frequently_eq
      ((J.contDiffOn_toFun i μ ν).continuousOn.continuousAt ((A.isOpen_domain i).mem_nhds hz))
      ((J'.contDiffOn_toFun i μ ν).continuousOn.continuousAt ((A.isOpen_domain i).mem_nhds hz))
      (frequently_iff.2 fun {U} hU => ?_)
    obtain ⟨V, hVU, hV, hzV⟩ := mem_nhds_iff.1 (inter_mem hU ((A.isOpen_domain i).mem_nhds hz))
    obtain ⟨-, h3, y, hy, rfl⟩ := S.dense_body.exists_mem_open
      (A.isOpen_image i V hV fun y hy => (hVU hy).2) ⟨_, mem_image_of_mem _ hzV⟩
    exact ⟨y, (hVU hy).1, congrFun (congrFun (h1 (hVU hy).2 h3) μ) ν⟩
  exact Matrix.ext h2

end FarTopology.Excision
