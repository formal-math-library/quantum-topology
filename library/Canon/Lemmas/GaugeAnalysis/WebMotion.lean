/-
The cobordism traced out by a moving bifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebDegenerate
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Instanton
import Canon.Lemmas.StatementNotions.ConicalBifold.Move

/-!
# The trace of a moving web

A diffeomorphism of the line times a manifold that is the identity before the time `0` and a
diffeomorphism `θ` of the manifold after the time `1` carries the product cylinder of a bifold to a
cobordism from the bifold to its image under `θ`.  So the trace of a tripod in space that is lifted
out of its plane is a cobordism between two different webs.

## Main definitions

* `GaugeAnalysis.WebMotion.cobordism`: the cobordism traced out by a bifold.
* `GaugeAnalysis.WebMotion.shift`: the motion of space along a vector.

## Main results

* `GaugeAnalysis.WebMotion.isOriented_vertexAtlas`: the vertex model is oriented.
* `GaugeAnalysis.WebMotion.exists_cobordism_tripod`: the trace of a tripod that is lifted.
* `GaugeAnalysis.WebMotion.isEmpty_cobordism_tripod`: it is no cobordism in the other direction.
-/

open scoped Manifold ContDiff Matrix
open Set InstantonWeb StatementNotions.ConicalBifold
open InstantonWeb.CylinderModel InstantonWeb.FlatModel InstantonWeb.VertexModel

noncomputable section

namespace GaugeAnalysis.WebMotion

open WebProductCylinder

section Trace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S S' U w U' w' : Set M} {S₄ U₄ w₄ : Set (ℝ × M)} {A : BifoldAtlas 3 I M S}
  {Θ : (ℝ × M) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)} {θ : M ≃ₘ^∞⟮I, I⟯ M}

/-- The trace of a bifold that moves between the times `0` and `1`, with any marking data that are
constant before and after, as a cobordism from the bifold to its image. -/
def cobordism (hA : A.IsOriented) (hD : ∀ i, Convex ℝ (A.domain i)) (g : BifoldMetric A)
    (hS : ∀ p, θ p ∈ S' ↔ p ∈ S)
    (hS₄ : ∀ q, Θ q ∈ S₄ ↔ q ∈ univ ×ˢ S) (h0 : ∀ t < 0, ∀ p, Θ (t, p) = (t, p))
    (h1 : ∀ t, 1 < t → ∀ p, Θ (t, p) = (t, θ p))
    (hl : ∀ t : ℝ, t < 0 → {p | (t, p) ∈ U₄} = U ∧ {p | (t, p) ∈ w₄} = w)
    (hr : ∀ t : ℝ, 1 < t → {p | (t, p) ∈ U₄} = U' ∧ {p | (t, p) ∈ w₄} = w')
    (π : Perturbation A U w)
    (π' : Perturbation (move A θ.toHomeomorph hS (bijective_mfderiv_comp A θ)) U' w') :
    CylinderCobordism g π (moveMetric g) π' S₄ U₄ w₄ where
  atlas := move (atlas A) Θ.toHomeomorph hS₄ (bijective_mfderiv_comp _ Θ)
  isOriented i j V ψ h := isOriented hA i j V ψ (isLift_of_move h)
  convex_domain := convex_domain A hD
  metric := moveMetric (metric g)
  left :=
    { productEnd g (some false) with
      chart_index := fun i t ht x hx =>
        (congrArg Θ ((productEnd g (some false)).chart_index i t ht x hx)).trans (h0 t ht _) }
  right :=
    { productEnd g (some true) with
      chart_index := fun i t ht x hx =>
        (congrArg Θ ((productEnd g (some true)).chart_index i t ht x hx)).trans (h1 t ht _) }
  marking_left := hl
  marking_right := hr
  leftCollar := 1
  rightCollar := 1
  collar_pos := ⟨one_pos, one_pos⟩
  leftPerturbation := endPerturbation _ _ _
  rightPerturbation := endPerturbation _ _ _

end Trace

/-- Space moves along the vector `v`, by the amount `f t` at the time `t`. -/
def shift {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (v : Coord 3) :
    (ℝ × Coord 3) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)⟯
      (ℝ × Coord 3) where
  toFun q := (q.1, q.2 + f q.1 • v)
  invFun q := (q.1, q.2 - f q.1 • v)
  left_inv q := by simp
  right_inv q := by simp
  contMDiff_toFun := contMDiff_fst.prodMk
    (contMDiff_snd.add ((hf.contMDiff.comp contMDiff_fst).smul contMDiff_const))
  contMDiff_invFun := contMDiff_fst.prodMk
    (contMDiff_snd.sub ((hf.contMDiff.comp contMDiff_fst).smul contMDiff_const))

/-- The vertex model is oriented: its changes of charts have the determinant one. -/
theorem isOriented_vertexAtlas : vertexAtlas.IsOriented := fun i j U ψ hl r hr => by
  obtain ⟨hU, -, -, hψ, -⟩ := id hl
  have hj : ∀ a b, ContinuousOn (fun q => jacobian ψ q a b) U := fun a b =>
    (PiLp.continuous_apply 2 _ a).comp_continuousOn
      ((hψ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
  have hc : ContinuousOn (fun q => (jacobian ψ q).det) U := by
    simp only [Matrix.det_fin_three]
    fun_prop
  have h : ∀ q ∈ U ∩ {r : Coord 3 | IsFree (Finset.univ : Finset (Fin 3)) r},
      (jacobian ψ q).det = 1 := by
    rintro q ⟨hq, hqf⟩
    obtain ⟨s, hs, -, e⟩ := exists_jacobian_vertex_lift hl hq hqf
    rw [e, Matrix.det_diagonal, ← Int.cast_prod, ← Units.coe_prod, hs.2]
    simp
  have h1 : (jacobian ψ r).det = 1 := Set.EqOn.of_subset_closure (t := U) h hc continuousOn_const
    inter_subset_left (hU.inter_closure.trans' (by rw [dense_isFree_vertex.closure_eq]; simp)) hr
  exact h1 ▸ one_pos

/-- **A web that moves.**  The trace of the tripod that is lifted out of its plane between the times
`0` and `1` is the singular set of a cobordism to the lifted tripod. -/
theorem exists_cobordism_tripod :
    ∃ (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) {p | p - pt 0 0 1 ∈ tripod}) (g : BifoldMetric A),
      Nonempty (CylinderCobordism vertexMetric ([] : Perturbation vertexAtlas univ ∅) g
        ([] : Perturbation A univ ∅)
        {q : ℝ × Coord 3 | q.2 - Real.smoothTransition q.1 • pt 0 0 1 ∈ tripod} univ ∅) := by
  let θ : Coord 3 ≃ₘ^∞⟮𝓘(ℝ, Coord 3), 𝓘(ℝ, Coord 3)⟯ Coord 3 :=
    { Equiv.addRight (pt 0 0 1) with
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
  have hθ : ∀ p, θ p = p + pt 0 0 1 := fun _ => rfl
  have hΘ : ∀ q, shift Real.smoothTransition.contDiff (pt 0 0 1) q =
    (q.1, q.2 + Real.smoothTransition q.1 • pt 0 0 1) := fun _ => rfl
  exact ⟨_, _, ⟨cobordism (θ := θ) (Θ := shift Real.smoothTransition.contDiff (pt 0 0 1))
    isOriented_vertexAtlas (fun _ => convex_univ) vertexMetric (fun p => by simp [hθ])
    (fun q => by simp [hΘ])
    (fun t ht p => by simp [hΘ, Real.smoothTransition.zero_of_nonpos ht.le])
    (fun t ht p => by simp [hΘ, hθ, Real.smoothTransition.one_of_one_le ht.le])
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) [] []⟩⟩

/-- The trace of the lifted tripod is no cobordism in the other direction, from the lifted tripod to
the tripod. -/
theorem isEmpty_cobordism_tripod
    {A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) {p | p - pt 0 0 1 ∈ tripod}} {g : BifoldMetric A} :
    IsEmpty (CylinderCobordism g ([] : Perturbation A univ ∅) vertexMetric
      ([] : Perturbation vertexAtlas univ ∅)
      {q : ℝ × Coord 3 | q.2 - Real.smoothTransition q.1 • pt 0 0 1 ∈ tripod} univ ∅) := by
  refine ⟨fun X => ?_⟩
  obtain ⟨i, x, hx, e⟩ := A.exists_chart 0
  have ht : (-1 : ℝ) ∈ Iio (0 : ℝ) := by norm_num
  have hz : joinTime (-1) x ∈ X.atlas.domain (X.left.index i) := by
    rw [X.left.domain_index i]
    exact ⟨ht, hx⟩
  have hc : X.atlas.chart (X.left.index i) (joinTime (-1) x) = (-1, 0) :=
    (X.left.chart_index i _ ht x hx).trans (congrArg _ e)
  have h1 := X.atlas.chart_mem_iff _ _ hz
  have h2 := A.chart_mem_iff i x hx
  rw [hc, X.left.axes_index i, isFree_map, spaceProj_joinTime, ← h2, e] at h1
  simp [Real.smoothTransition.zero_of_nonpos, tripod] at h1

end GaugeAnalysis.WebMotion

end
