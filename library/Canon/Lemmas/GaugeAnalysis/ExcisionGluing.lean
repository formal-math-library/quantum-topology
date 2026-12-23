/-
The standard excision cobordism against the gluing of the excision.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism
import Canon.Lemmas.TopologicalTheories.Excision.StandardEnds
import Canon.Lemmas.TopologicalTheories.Excision.TorusExample

/-!
# The standard cobordism and the cut

At a negative time the line times the two sides of a torus closes up along that torus, and at a
positive time along the new tori, the positive sides changed over: this is the cut and regluing of
the excision, and it determines both ends on the tori, as limits in a Hausdorff space.  So the
cobordism of two three-tori and one is connected, though its early end is not.

## Main results

* `GaugeAnalysis.Excision.tendsto_body_early`: the sides of a torus at a negative time.
* `GaugeAnalysis.Excision.tendsto_body_late_neg`, `tendsto_body_late_pos`: at a positive time.
* `GaugeAnalysis.Excision.not_tendsto_body_late_pos`: the positive side has left its own torus.
* `GaugeAnalysis.Excision.preconnectedSpace_torus_cobordism`: the example is connected.
-/

noncomputable section

namespace GaugeAnalysis.Excision

open scoped Manifold ContDiff Topology
open Set Filter
open FarTopology.Excision

variable {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)

/-- A collar tends to its torus as the height goes to zero. -/
theorem tendsto_collar {Y : TwistedLink} {F : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → Y.Y} (h : IsCollarPair Y F c) (k : Fin 2) (θ : Circle × Circle) :
    Tendsto (fun s : ℝ => c k (θ, s)) (𝓝 0) (𝓝 (c k (θ, 0))) :=
  ((h.1 k).1.continuous.comp (Continuous.prodMk_right θ)).tendsto 0

/-- **At a negative time both sides of a torus close up along it.** -/
theorem tendsto_body_early {t : ℝ} (ht : t < 0) (k : Fin 2) (θ : Circle × Circle) :
    Tendsto (fun s => S.body (t, D.collar k (θ, s))) (𝓝[≠] 0)
      (𝓝 (S.left (t, D.collar k (θ, 0)))) := by
  have hc := (isLocalDiffeomorphAt_left S ht (D.collar k (θ, 0))).contMDiffAt.continuousAt
  refine ((hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    (tendsto_collar D.isCollarPair k θ))).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact left_of_off S t (D.isCollarPair.notMem_coreTori k θ hs)

/-- **At a positive time the negative side of a torus closes up along the new torus of the same
number.** -/
theorem tendsto_body_late_neg {t : ℝ} (ht : 0 < t) (k : Fin 2) (θ : Circle × Circle) :
    Tendsto (fun s => S.body (t, D.collar k (θ, s))) (𝓝[<] 0)
      (𝓝 (S.right (t, D.collar' k (θ, 0)))) := by
  have hc := (isLocalDiffeomorphAt_right S ht (D.collar' k (θ, 0))).contMDiffAt.continuousAt
  refine ((hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    (tendsto_collar D.isCollarPair' k θ))).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
  show S.right (t, D.collar' k (θ, s)) = _
  have hu : D.uncut (D.collar' k (θ, s)) = D.collar k (θ, s) := D.symm.cut_neg k θ s hs
  rw [right_of_off S t (D.isCollarPair'.notMem_coreTori k θ hs.ne), hu]

/-- **At a positive time the positive side of a torus closes up along the other new torus.** -/
theorem tendsto_body_late_pos {t : ℝ} (ht : 0 < t) (k : Fin 2) (θ : Circle × Circle) :
    Tendsto (fun s => S.body (t, D.collar k (θ, s))) (𝓝[>] 0)
      (𝓝 (S.right (t, D.collar' k.rev (θ, 0)))) := by
  have hc := (isLocalDiffeomorphAt_right S ht (D.collar' k.rev (θ, 0))).contMDiffAt.continuousAt
  refine ((hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    (tendsto_collar D.isCollarPair' k.rev θ))).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  show S.right (t, D.collar' k.rev (θ, s)) = _
  have hu : D.uncut (D.collar' k.rev (θ, s)) = D.collar k (θ, s) := by
    simpa [TorusExcision.symm] using D.symm.cut_pos k.rev θ s hs
  rw [right_of_off S t (D.isCollarPair'.notMem_coreTori k.rev θ hs.ne'), hu]

/-- A point which the two sides of a torus approach at a negative time is the one of the early
end. -/
theorem left_eq_of_tendsto {t : ℝ} (ht : t < 0) (k : Fin 2) (θ : Circle × Circle) {w : S.W}
    (h : Tendsto (fun s => S.body (t, D.collar k (θ, s))) (𝓝[≠] 0) (𝓝 w)) :
    w = S.left (t, D.collar k (θ, 0)) :=
  tendsto_nhds_unique h (tendsto_body_early S ht k θ)

/-- The positive side of a torus does not come back to the new torus of its own number. -/
theorem not_tendsto_body_late_pos {t : ℝ} (ht : 0 < t) (k : Fin 2) (θ : Circle × Circle) :
    ¬ Tendsto (fun s => S.body (t, D.collar k (θ, s))) (𝓝[>] 0)
      (𝓝 (S.right (t, D.collar' k (θ, 0)))) := fun h => by
  have e := tendsto_nhds_unique (tendsto_body_late_pos S ht k θ) h
  rw [right_of_core, right_of_core] at e
  have hz := (Prod.ext_iff.1 (S.injective_neck e)).2
  have hne : (Real.sqrt |t| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (abs_pos.2 ht.ne')).ne'
  have h' := mul_right_cancel₀ hne hz
  fin_cases k <;> norm_num [show (Fin.rev (0 : Fin 2)) = 1 from rfl,
    show (Fin.rev (1 : Fin 2)) = 0 from rfl] at h'

section Example

open TorusModel

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair

/-- **The cobordism from two three-tori to one is connected.** -/
theorem preconnectedSpace_torus_cobordism (S : torusExample.StandardCobordism) :
    PreconnectedSpace S.W := by
  let K : Fin 2 → Set S.W := fun k => S.body '' (univ ×ˢ
    ((fun q : (Circle × Circle) × ℝ => copy k (mk q.1.1 q.1.2 (Circle.exp q.2))) ''
      (univ ×ˢ Ioo 0 (2 * Real.pi))))
  have hN : IsPreconnected (range S.neck) :=
    isPreconnected_range S.isLocalDiffeomorph_neck.contMDiff.continuous
  have hmem : ∀ k (q : (Circle × Circle) × ℝ), q.2 ∈ Ioo 0 (2 * Real.pi) →
      copy k (mk q.1.1 q.1.2 (Circle.exp q.2)) ∉ torusExample.tori := fun k q hq hT => by
    have h := (mem_coreTori_collar_iff k _).1 hT
    rw [angles_mk] at h
    exact exp_ne_one (t := q.2) (abs_pos.2 hq.1.ne') (by rw [abs_of_pos hq.1]; exact hq.2) h
  have hK : ∀ k, IsPreconnected (K k) := fun k => by
    refine IsPreconnected.image (isPreconnected_univ.prod
      ((isPreconnected_univ.prod isPreconnected_Ioo).image _ ?_)) _ ?_
    · exact ((contMDiff_copy k).continuous.comp (continuous_mk.comp (f := fun q :
        (Circle × Circle) × ℝ => (q.1.1, q.1.2, Circle.exp q.2)) (by fun_prop))).continuousOn
    · refine S.isLocalDiffeomorphOn_body.contMDiffOn.continuousOn.mono ?_
      rintro ⟨a, _⟩ ⟨-, q, hq, rfl⟩
      exact ⟨trivial, hmem k q hq.2⟩
  have hmeet : ∀ k, (K k ∩ range S.neck).Nonempty := fun k => by
    obtain ⟨z, hz, hk⟩ := exists_root_side (w := ⟨0, 1⟩) one_ne_zero k
    refine ⟨S.neck (((1 : Circle), (1 : Circle)), z), ⟨(0, torusExample.collar k ((1, 1), 1)),
      ⟨trivial, ((1, 1), heightAngle 2 0 1), ⟨trivial, ?_⟩, ?_⟩, ?_⟩, ⟨_, rfl⟩⟩
    · constructor <;> simp [heightAngle, Real.arctan_one] <;> linarith [Real.pi_pos]
    · show copy k (mk 1 1 (Circle.exp (heightAngle 2 0 1))) = TorusModel.collar k _
      rw [collar_eq]
    · rw [S.neck_eq _ z (by rw [hz]; exact one_ne_zero), hz, hk]
  have hall : (univ : Set S.W) = (range S.neck ∪ K 0) ∪ (range S.neck ∪ K 1) := by
    refine (eq_univ_of_forall fun w => ?_).symm
    rcases S.cover.symm ▸ mem_univ w with ⟨⟨a, y⟩, ⟨-, hy⟩, rfl⟩ | h
    · obtain ⟨k, p, rfl⟩ := exists_copy y
      have hu : (angles p).2.2 ≠ 1 := fun h => hy ((mem_coreTori_collar_iff k p).2 h)
      have hin : S.body (a, copy k p) ∈ K k := ⟨(a, copy k p), ⟨trivial,
        (((angles p).1, (angles p).2.1), turn (angles p).2.2), ⟨trivial, turn_mem hu⟩, by
          simp [exp_turn, mk_angles]⟩, rfl⟩
      fin_cases k
      exacts [Or.inl (Or.inr hin), Or.inr (Or.inr hin)]
    · exact Or.inl (Or.inl h)
  refine ⟨?_⟩
  rw [hall]
  obtain ⟨w₀, hw₀, hw₀'⟩ := hmeet 0
  obtain ⟨w₁, hw₁, hw₁'⟩ := hmeet 1
  exact IsPreconnected.union w₀ (Or.inl hw₀') (Or.inl hw₀')
    (hN.union w₀ hw₀' hw₀ (hK 0)) (hN.union w₁ hw₁' hw₁ (hK 1))

end Example

end GaugeAnalysis.Excision

end
