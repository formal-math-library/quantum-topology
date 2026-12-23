/-
Two bundles over orbifolds which belong to model connections of one link are isomorphic.
-/
import Canon.Lemmas.InstantonFloer.TangentField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Global
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap
import Canon.Lemmas.FurtherProofs.SingularForms.Flat
import Canon.Lemmas.FurtherProofs.SingularForms.LocalIsomorphism
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# Isomorphisms of bundles over orbifolds above the three-sphere

Let two orbifolds with bundles be the three-sphere with model connections of one link with an arc.
A homeomorphism of the orbifolds which lies over the sphere keeps the orientation, and a gauge
transformation between the model connections gives an isomorphism of the bundles over it.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isPositive`: orientations.
* `FurtherProofs.Orbifold.IsSphere.exists_isCovered`: isomorphisms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Metric SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot OrbifoldSpace

/-- The determinants of the derivatives over the open part of the sphere. -/
private theorem det_derivMatrix_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {G R G' R' : Gram} {A A' : Form}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    {T : InstantonKnot.MetricFrame I N 3} {T' : InstantonKnot.MetricFrame I' M 3}
    {F : InstantonKnot.QuaternionBundle T} {F' : InstantonKnot.QuaternionBundle T'} {V : Set ℍ[ℝ]}
    {p : N → ℍ[ℝ]} {p' : M → ℍ[ℝ]} {e : OpenPartialHomeomorph N M} {y : N}
    (h : IsReading V G A R F p) (h' : IsReading V G' A' R' F' p')
    (he : ContMDiffOn I I' ∞ e e.source) (hpe : ∀ z ∈ e.source, p' (e z) = p z)
    (hy : y ∈ e.source) (hV : p y ∈ V) : 0 < (T.derivMatrix T' e y).det := by
  have h1 : R (p y) = T.derivMatrix T' e y * R' (p y) := by
    ext i a
    have h2 : mfderiv I' 𝓘(ℝ, ℍ[ℝ]) p' (e y) (mfderiv I I' e y (T.frame i y)) =
        mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y (T.frame i y) := by
      have h3 : p' ∘ e =ᶠ[𝓝 y] p := by
        filter_upwards [e.open_source.mem_nhds hy] with z hz using hpe z hz
      rw [← h3.mfderiv_eq]
      exact (mfderiv_comp_apply y (h'.contMDiff.mdifferentiable (by simp) _)
        ((he.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)) _).symm
    have h3 (l : Fin 3) : mfderiv I' 𝓘(ℝ, ℍ[ℝ]) p' (e y) (T'.frame l (e y)) =
        ∑ a, R' (p y) l a • (p y * imUnit a) := by
      rw [h'.mfderiv_frame l (by rwa [hpe y hy]), hpe y hy]
    have h4 : ∑ l, T.derivMatrix T' e y i l • ∑ a, R' (p y) l a • (p y * imUnit a) =
        ∑ a, (T.derivMatrix T' e y * R' (p y)) i a • (p y * imUnit a) := by
      simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_comm
    rw [h.mfderiv_frame i hV, T.mfderiv_frame_eq_sum T' e y i, map_sum] at h2
    simp only [map_smul, h3] at h2
    rw [← inner_sum_smul_mul_imUnit (h.norm_eq_one y) (R (p y) i), ← h4.symm.trans h2,
      inner_sum_smul_mul_imUnit (h.norm_eq_one y)]
  have h2 := h.det_pos hV
  rw [h1, Matrix.det_mul] at h2
  exact pos_of_mul_pos_left h2 (h'.det_pos hV).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*} [TopologicalSpace X']
  [OrbifoldSpace I' X'] {T : MetricFrame I X 3} {T' : MetricFrame I' X' 3} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {G R G' R' : Gram} {A A' : Form} {r : X → ℍ[ℝ]} {r' : X' → ℍ[ℝ]}
  {j : OpenPartialHomeomorph X X'} {n : ℕ}
  {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Conjugation by a unit quaternion. -/
private theorem exists_isometry (g : ℍ[ℝ]) (hg : ‖g‖ = 1) :
    ∃ U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], ∀ q, U q = star g * q * g :=
  ⟨LinearIsometry.toLinearIsometryEquiv
    ⟨(LinearMap.mulRight ℝ g).comp (LinearMap.mulLeft ℝ (star g)), fun q => by simp [hg]⟩ rfl,
    fun _ => rfl⟩

/-- The bundle is flat over a neighbourhood of the link and the arc. -/
theorem IsSphere.exists_thickening_curvatureMap_eq_zero (hF : IsSphere Γ.complement G A R F r)
    (hA : IsSingularModel Γ A) : ∃ ε > 0, ∀ y : Cover I X, r (proj y) ∈ thickening ε Γ.singularSet →
      ∀ᶠ z in 𝓝 y, ∀ i k, F.cover.curvatureMap i k z = 0 := by
  obtain ⟨hs, -, ε, hε, hflat, -⟩ := hA
  refine ⟨ε, hε, fun y hy => hF.isReading.eventually_curvatureMap_eq_zero hs hF.dense ?_⟩
  filter_upwards [hF.isReading.contMDiff.continuous.continuousAt.preimage_mem_nhds
    (isOpen_thickening.mem_nhds hy)] with z hz hzV a using hflat a _ ⟨hzV, hz⟩

/-- The bundle is flat near the link and the arc. -/
theorem IsSphere.eventually_curvatureMap_eq_zero (hF : IsSphere Γ.complement G A R F r)
    (hA : IsSingularModel Γ A) {y : Cover I X} (hy : r (proj y) ∉ Γ.complement) :
    ∀ᶠ z in 𝓝 y, ∀ i k, F.cover.curvatureMap i k z = 0 := by
  obtain ⟨ε, hε, h⟩ := hF.exists_thickening_curvatureMap_eq_zero hA
  exact h y (self_subset_thickening hε _ (not_not.1 fun h => hy ⟨hF.isReading.norm_eq_one y, h⟩))

omit [I'.Boundaryless] in
/-- **The orientation is kept** by maps of orbifolds over the three-sphere. -/
theorem IsSphere.isPositive {V : Set ℍ[ℝ]} (hF : IsSphere V G A R F r)
    (hF' : IsSphere V G' A' R' F' r')
    (hj : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e)
    (hr : ∀ x ∈ j.source, r' (j x) = r x) : T.IsPositive T' j :=
  MetricFrame.isPositive_of_dense (D := {x | r x ∈ V}) hF.dense fun x hx => by
    obtain ⟨e, he⟩ := hj x hx
    exact ⟨e, he, fun y hy hyV => det_derivMatrix_pos hF.isReading hF'.isReading he.contMDiffOn
      (fun z hz => (congrArg r' (he.proj_apply hz)).trans (hr _ (he.proj_mem_source hz))) hy hyV⟩

/-- **Model connections of one link have isomorphic bundles.** -/
theorem IsSphere.exists_isCovered (hF : IsSphere Γ.complement G A R F r)
    (hF' : IsSphere Γ.complement G' A' R' F' r') (hA : IsSingularModel Γ A)
    (hA' : IsSingularModel Γ A')
    (hj : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e)
    (hr : ∀ x ∈ j.source, r' (j x) = r x)
    (hc : ∀ x, ∀ U ∈ 𝓝 (lift x : Cover I X), ∃ O, IsOpen O ∧ lift x ∈ O ∧ O ⊆ U ∧
      IsPreconnected (O ∩ {z | r (proj z) ∈ Γ.complement})) :
    ∃ U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x ∈ j.source, ∀ p q, U x (p * q) = U x p * U x q) ∧
      F.toMetricBundle.IsCovered F'.toMetricBundle j U := by
  obtain ⟨g, hg, hgs⟩ := Model.exists_mem_gaugeGroup_eq_sum hA hA'
  choose! u hu using exists_isometry
  have hU (x : X) (hx : r x ∈ Γ.complement) (q : ℍ[ℝ]) :
      u (g (r x)) q = star (g (r x)) * q * g (r x) := hu _ (hg.2 _ hx) q
  obtain ⟨U, hUu, hU'⟩ := MetricBundle.exists_isCovered_of_dense (F := F'.toMetricBundle)
    (F' := F.toMetricBundle) (j := j) (D := {x | r x ∈ Γ.complement}) (U := fun x => u (g (r x)))
    hF.dense fun x hx => by
      obtain ⟨e, he⟩ := hj x hx
      have hpe (z : Cover I X) (hz : z ∈ e.source) : (r' ∘ proj) (e z) = (r ∘ proj) z :=
        (congrArg r' (he.proj_apply hz)).trans (hr _ (he.proj_mem_source hz))
      have hx1 : r (proj (lift (I := I) x)) = r x := congrArg r (proj_lift x)
      have hx2 : ‖r x‖ = 1 := hx1 ▸ hF.isReading.norm_eq_one (lift x)
      by_cases hxV : r x ∈ Γ.complement
      · have hO : IsOpen ((r ∘ proj : Cover I X → ℍ[ℝ]) ⁻¹' Γ.complement) :=
          isClosed_compl_iff.1 hF.isThin.isClosed
        exact ⟨_, fun z => u (g (r (proj z))), he.restr hO (hx1.symm ▸ hxV :),
          hF.isReading.isCovered hF'.isReading (e := e.restrOpen _ hO)
            (he.contMDiffOn.mono inter_subset_left) (fun z hz => hpe z hz.1)
              (fun z hz => ⟨hz.2, hz.2⟩) hg.1 fun z hz q => hU _ hz.2 q, fun _ _ _ => rfl⟩
      · obtain ⟨ρ, hρ, ι, _, c, v, hc', hv, hgv⟩ := hgs (r x) (not_not.1 fun h => hxV ⟨hx2, h⟩)
        obtain ⟨O, hO, W, hyO, hW, hWU⟩ := hF.isReading.exists_isCovered hF'.isReading hA.2.1
          hA'.2.1 he.contMDiffOn hpe he.lift_mem_source (hF.eventually_curvatureMap_eq_zero hA
            (by rwa [hx1])) (hF'.eventually_curvatureMap_eq_zero hA' (by
              rwa [he.apply_lift, proj_lift, hr x hx])) hF.dense (hc x) isOpen_ball
                (hx1.symm ▸ mem_ball_self hρ : r (proj (lift x)) ∈ ball (r x) ρ) hc'
                  Model.isOpen_conePart (fun y hy => ⟨hy.1, Model.mem_conePart hy.1 hy.2⟩) hv
                    (U := fun z => u (g (r (proj z)))) fun z hz q => by
                rw [hU _ hz.1, ← hgv _ hz]
                rfl
        exact ⟨_, W, he.restr hO hyO, hW, fun z hz hzV => hWU z hz.2 hzV⟩
  refine ⟨U, fun x hx => QuaternionBundle.map_mul_of_dense (D := {x | r x ∈ Γ.complement}) hF.dense
    hU' (fun x hx hxV p q => ?_) hx, hU'⟩
  rw [hUu x hx hxV, hU x hxV, hU x hxV, hU x hxV]
  calc
    star (g (r x)) * (p * q) * g (r x) = star (g (r x)) * p * 1 * q * g (r x) := by
      simp only [mul_assoc, one_mul]
    _ = _ := by
      rw [← mul_star_of_norm_eq_one (hg.2 _ hxV)]
      simp only [mul_assoc]

end FurtherProofs.Orbifold
