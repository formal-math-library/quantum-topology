/-
The links, metrics and surfaces of a cube of resolutions, compared at two vertices.
-/
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.FurtherProofs.SingularCobordism.Frame
import Canon.Lemmas.FurtherProofs.SingularCobordism.Shear
import Canon.Lemmas.FurtherProofs.SingularCube.CrossingBalls

/-!
# The vertices of a cube of resolutions

Off the balls of the crossings at which two vertices of a cube of resolutions differ, their links,
arcs and metrics are the same, and the metric of a pair of vertices does not depend on the time
there.

## Main results

* `mem_complement_iff`: the complements of the links and arcs of two vertices.
* `metric_eq`: the metrics of two vertices.
* `metric_static`: the metric of a pair of vertices off the balls.
-/

open Set Metric Filter Topology SingularInstanton FurtherProofs.SingularCobordism
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u w : Fin P.numCrossings → Fin 2} {x : ℍ[ℝ]}

/-- The arcs of all the vertices are the same. -/
theorem exists_arc_iff : (∃ s ∈ Icc (0 : ℝ) 1, x = toQuaternion ((X.ball v).arcLink.arcCoe s)) ↔
    ∃ s ∈ Icc (0 : ℝ) 1, x = toQuaternion ((X.ball w).arcLink.arcCoe s) := by
  have h0 (v : Fin P.numCrossings → Fin 2) :
      (∃ s ∈ Icc (0 : ℝ) 1, x = toQuaternion ((X.ball v).arcLink.arcCoe s)) ↔
        ∃ s ∈ Icc (0 : ℝ) 1, x = toQuaternion ((X.ball 0).arcLink.arcCoe s) := by
    have h : 0 ≤ v := fun i => Fin.zero_le _
    have e := Set.ext_iff.1 ((X.cobordism v 0 h).sheet_ends.1 0 le_rfl) x
    rw [X.sheet_eq v 0 h] at e
    exact e.symm
  rw [h0 v, h0 w]

/-- Off the balls where two vertices differ their links, with the Hopf link, are the same. -/
theorem exists_link_iff (hx : x ∉ crossingBalls X.chart {i | v i ≠ w i}) :
    (∃ i θ, x = toQuaternion ((X.ball v).arcLink.link i θ)) ↔
      ∃ i θ, x = toQuaternion ((X.ball w).arcLink.link i θ) := by
  rw [← (X.cobordism v v le_rfl).mem_iff_of_nonpos 0 le_rfl x,
    ← (X.cobordism w w le_rfl).mem_iff_of_nonpos 0 le_rfl x]
  simp only [hopfSurface, mem_ofPred_eq, X.ball_eq v w]
  refine or_congr_left (exists_congr fun y => and_congr_left ?_)
  rintro rfl
  rw [stereo_mem_crossingBalls] at hx
  push Not at hx
  rw [mem_carrier_iff X le_rfl fun i hi => absurd rfl hi,
    mem_carrier_iff X le_rfl fun i hi => absurd rfl hi, mem_link_iff X hx]

/-- **The complements of two vertices** are the same off the balls where the vertices differ. -/
theorem mem_complement_iff (hx : x ∉ crossingBalls X.chart {i | v i ≠ w i}) :
    x ∈ (X.ball v).arcLink.complement ↔ x ∈ (X.ball w).arcLink.complement := by
  simp only [ArcLink.complement, ArcLink.singularSet, mem_ofPred_eq, exists_link_iff X hx,
    exists_arc_iff X (w := w)]

/-- The arcs lie off the balls of the crossings. -/
theorem arcCoe_notMem_crossingBalls {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    toQuaternion ((X.ball v).arcLink.arcCoe s) ∉ crossingBalls X.chart univ := fun h => by
  obtain ⟨i, -, p, hp, e⟩ := mem_iUnion₂.1 h
  have h1 : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  refine disjoint_left.1 (X.ball_disjoint v i)
    ⟨ballDisk s, mem_closedBall_zero_iff.2 (norm_ballDisk h1), rfl⟩ ⟨X.chart i p, ⟨p, hp, rfl⟩, ?_⟩
  exact Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective e)

/-- **The metrics of two vertices** are the same off the balls where the vertices differ. -/
theorem metric_eq (hv : x ∈ (X.ball v).arcLink.complement) (hw : x ∈ (X.ball w).arcLink.complement)
    (hx : x ∉ crossingBalls X.chart {i | v i ≠ w i}) : (X.aux v).metric x = (X.aux w).metric x := by
  by_cases h : x ∈ crossingBalls X.chart univ
  · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h
    have e : v i = w i := by_contra fun hne => hx (mem_iUnion₂.2 ⟨i, hne, hi⟩)
    have e1 := X.metric_local v v le_rfl w w le_rfl i e e 0 x (mem_iUnion₂.2 ⟨i, rfl, hi⟩)
      (by rwa [(X.cobordism v v le_rfl).complement_of_nonpos le_rfl])
      (by rwa [(X.cobordism w w le_rfl).complement_of_nonpos le_rfl])
    rw [(X.cobordism v v le_rfl).metric_of_nonpos le_rfl hv,
      (X.cobordism w w le_rfl).metric_of_nonpos le_rfl hw] at e1
    ext a b
    exact congrFun (congrFun e1 a.succ) b.succ
  · exact X.metric_eq_outside v w x hv hw h

/-- Near every quaternion there are some that do not point to an arc in the 3-sphere. -/
theorem frequently_normalize_ne_arcCoe {n : ℕ}
    (Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (x : ℍ[ℝ]) :
    ∃ᶠ y in 𝓝 x, y ≠ 0 → ∀ s, ‖y‖⁻¹ • y ≠ toQuaternion (Γ.arcCoe s) := by
  have hd : Dense (range fun q : ℝ × ℝ => q.2 • toQuaternion (Γ.arcCoe q.1))ᶜ := by
    refine ContDiff.dense_compl_range_of_finrank_lt_finrank (contDiff_snd.smul
      ((contDiff_toQuaternion.comp Γ.contDiff_arcCoe).comp contDiff_fst) |>.of_le ?_) ?_
    · exact_mod_cast le_top
    · rw [Quaternion.finrank_eq_four, Module.finrank_prod, Module.finrank_self]
      norm_num
  refine (mem_closure_iff_frequently.1 (hd x)).mono fun y hy h0 s e => hy ⟨(s, ‖y‖), ?_⟩
  simp only [← e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]

/-- Off the balls where the vertices differ the metric on the cobordism of a pair of vertices does
not depend on the time. -/
theorem metric_static (h : u ≤ v) (hx : ‖x‖ = 1) (hb : x ∉ crossingBalls X.chart {i | v i ≠ u i})
    {t t' : ℝ} (ht : (t, x) ∉ hopfSurface (X.surface v u h).carrier (X.ball u)) :
    (X.cobordism v u h).metric t x = (X.cobordism v u h).metric t' x := by
  have hS := (X.cobordism v u h).isSurface.isClosed
  have ht' : (t', x) ∉ hopfSurface (X.surface v u h).carrier (X.ball u) := by
    rwa [mem_hopfSurface_iff X h hb] at ht ⊢
  have hnear {s : ℝ} (hs : (s, x) ∉ hopfSurface (X.surface v u h).carrier (X.ball u)) :=
    eventually_mem_sliceComplement (R := ∅) hS isClosed_empty ⟨hx, hs, id⟩
  have hcont {s : ℝ} (hs : (s, x) ∉ hopfSurface (X.surface v u h).carrier (X.ball u))
      (μ ν : Fin 4) :
      ContinuousAt (fun y => (X.cobordism v u h).metric s (‖y‖⁻¹ • y) μ ν) x :=
    (((X.cobordism v u h).isOrbifoldMetricAlong.isSmoothOver (P := ∅) μ ν).contDiffAt
      (hnear hs)).continuousAt.comp (f := fun y => (s, y)) (by fun_prop)
  ext μ ν
  have hx1 : ‖x‖⁻¹ • x = x := by rw [hx, inv_one, one_smul]
  have key := tendsto_nhds_unique_of_frequently_eq (hcont ht μ ν) (hcont ht' μ ν) ?_
  · simpa only [hx1] using key
  · have hn : ∀ᶠ y in 𝓝 x, ‖y‖⁻¹ • y ∈ (crossingBalls X.chart {i | v i ≠ u i})ᶜ :=
      (continuous_snd.continuousAt.tendsto.comp (tendsto_prodMk_normalize hx t)).comp
        (by fun_prop : Continuous fun y : ℍ[ℝ] => (t, y)).continuousAt.tendsto
        ((isClosed_crossingBalls X _).isOpen_compl.mem_nhds hb)
    have hS' (s : ℝ) (hs : (s, x) ∉ hopfSurface (X.surface v u h).carrier (X.ball u)) :=
      (by fun_prop : Continuous fun y : ℍ[ℝ] => (s, y)).continuousAt.tendsto.eventually (hnear hs)
    refine ((frequently_normalize_ne_arcCoe (X.ball u).arcLink x).and_eventually
      (hn.and ((hS' t ht).and (hS' t' ht')))).mono ?_
    rintro y ⟨h1, h2, h3, h4⟩
    have hy0 : y ≠ 0 := fun h0 => by simpa [h0] using h3.1
    have hR (s : ℝ) : (s, ‖y‖⁻¹ • y) ∉ (X.cobordism v u h).sheet := by
      rw [X.sheet_eq]
      exact fun ⟨s, _, e⟩ => h1 hy0 s e
    rw [X.metric_product v u h t _ ⟨h3.1, h3.2.1, hR t⟩ h2,
      X.metric_product v u h t' _ ⟨h4.1, h4.2.1, hR t'⟩ h2]

end FurtherProofs.SingularCube
