/-
The surgery triangle from exactness for twisted slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Orientations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Degrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Exact
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Parallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Proofs.Slice
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# The slices of a surgery triangle

The surgery triangle may be proved for one choice of the metrics and perturbations on the three
manifolds.  They are chosen such that the perturbations vanish near the cores of the solid tori and
the critical connections are twisted there.

## Main definitions

* `FurtherProofs.InstantonKnot.IsTriangle.IsTwisted`: such slices.

## Main results

* `FurtherProofs.InstantonKnot.triangleLaw_of_exact`: the surgery triangle, if the maps of the
  three bordisms are exact for such slices.
-/

open scoped Manifold ContDiff
open Set Manifold Clasper InstantonWeb InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit GaugeAnalysis Join

namespace IsTriangle

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} (h : IsTriangle N κ f ν f' ν' hτ ψ τ')

/-- Near the cores of the solid tori the perturbations vanish and the critical connections are
twisted. -/
structure IsTwisted (_ : IsTriangle N κ f ν f' ν' hτ ψ τ') (b : Fin 3 → ℝ) : Prop where
  pos (k : Fin 3) : 0 < b k
  hasTwist (k : Fin 3) {B} : (N k).datum.term.IsCritical B →
    (N k).datum.bundle.HasTwist (τ' k '' {p | ‖p.2‖ < b k}) B
  toFun_eq_zero (k : Fin 3) {B p} : (N k).datum.bundle.IsConnection B → ‖p.2‖ ≤ b k →
    (N k).datum.term.toFun B (τ' k p) = 0
  dependsOn (k : Fin 3) :
    DependsOn (N k).datum.term.majorant.toFun (τ' k '' {p | ‖p.2‖ ≤ b k})ᶜ

include h in
/-- The curves avoid the cores of the solid tori. -/
theorem notMem_curve (k : Fin 3) {p : Circle × ℂ} (hp : ‖p.2‖ ≤ 1 / 2) :
    τ' k p ∉ (N k).marked.curve := by
  have hw {y} (hy : y ∈ (N 0).marked.curve) (q : Circle × ℂ) : unroll κ q ≠ y := fun hq =>
    disjoint_left.1 h.fst.disjoint hy (hq ▸ ⟨_, ⟨trivial, Metric.ball_subset_closedBall
      (disc_mem q.2)⟩, rfl⟩)
  have hw' {y} (hy : y ∈ (N 0).marked.curve) : y ∈ hτ.exterior := fun ⟨a, ha⟩ => hw hy (a, 0) ha
  have h1 : τ' k p ∉ ψ k '' (N 0).marked.curve := by
    rintro ⟨y, hy, hyp⟩
    have hys : y ∈ (ψ k).source := (h.isFilling k).source_eq ▸ fun ⟨a, ha⟩ => hw hy (a, 0) ha
    have hp0 : p.2 ≠ 0 := fun hp0 => by
      have h2 := (h.isFilling k).target_eq ▸ (ψ k).map_source hys
      exact h2 ⟨p.1, (congrArg (τ' k) (show ((p.1, 0) : Circle × ℂ) = p from
        Prod.ext rfl hp0.symm)).trans hyp.symm⟩
    have h2 (n : ℕ) : turn^[n * 3] p = p := by
      rw [mul_comm, Function.iterate_mul]
      exact Function.iterate_fixed (turn_turn_turn hp0) n
    have h3 := (h.isFilling k).apply_tube (turn^[k * 2] p) (iterate_turn_snd_ne_zero _ hp0)
    rw [← Function.iterate_add_apply, show (k : ℕ) + k * 2 = k * 3 by ring, h2, ← hyp] at h3
    have h4 : unroll κ (turn^[k * 2] p) ∈ (ψ k).source := by
      rw [(h.isFilling k).source_eq]
      exact hτ.tube_mem_exterior_iff.2 (iterate_turn_snd_ne_zero _ hp0)
    exact hw hy _ ((ψ k).injOn h4 hys h3)
  fin_cases k
  · exact fun h2 => h1 ⟨_, h2, h.eq_zero _ (hw' h2)⟩
  · intro h2
    replace h2 : τ' 1 p ∈ (N 1).marked.curve := h2
    rw [h.curve_fst, h.range_parallel_eq] at h2
    rcases h2 with ⟨y, hy, hyp⟩ | ⟨q, hq, hqp⟩
    · exact h1 ⟨y, hy, (h.eq_one y (hw' hy)).trans hyp⟩
    · obtain rfl := (h.isFilling 1).right.injective hqp
      have hq : q.2 = ((√3)⁻¹ : ℝ) * q.1 := hq
      rw [hq, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), inv_le_comm₀ (by positivity) (by norm_num)] at hp
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · exact fun h2 => by
      obtain ⟨y, hy, hyp⟩ := h.curve_snd ▸ h2
      exact h1 ⟨y, hy, (h.eq_two y (hw' hy)).trans hyp⟩

end IsTriangle

/-- **The surgery triangle from exactness** for twisted slices. -/
theorem triangleLaw_of_exact (V : Values) (L : BasicLaws) (G : GradingLaws)
    (H : ∀ {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
      {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
      {hτ : IsTube (unroll κ)} {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
      {τ' : ∀ k, Circle × ℂ → (N k).Space} (h : IsTriangle N κ f ν f' ν' hτ ψ τ') {b : Fin 3 → ℝ}
      {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T}
      {W : ∀ i, Bordism (fun _ : Unit => N i) fun _ : Unit => N (i + 1)}, h.IsTwisted b →
      h.IsBundle F → h.IsTrace F W →
      (∀ i, Nonempty (N i).data.CriticalClass → ∀ k : Fin 3 → ℤ,
        (∀ j, (W j).HasFormIndex (k j)) → Odd (∑ j, k j)) ∧
      ∀ {m : ∀ i, (N i).homology →ₗ[ℂ] (N (i + 1)).homology},
        (∀ i x ξ, V.value (W i) x ξ = ξ () (m i (x ()))) →
          ∀ i, LinearMap.range (m i) = LinearMap.ker (m (i + 1))) : TriangleLaw := by
  refine triangleLaw_of_parallel L G fun {A B C κ f ν f' ν'} h h' hB hC => ?_
  let P : Fin 3 → Marked := fun k => match k with | 0 => A | 1 => B | 2 => C
  obtain ⟨ψ, τ', hψ, h0, h1, h2⟩ := exists_isFilling (P := P) h h'
  have hτ : IsTube (unroll κ) := h.isTube
  -- the curves avoid the cores
  have hc (k) (p : Circle × ℂ) (hp : ‖p.2‖ ≤ 1 / 2) : τ' k p ∉ (P k).curve := by
    choose a ha using fun k => L.exists_data (P k)
    let d k : OrientationData (a k) := (ha k).some
    choose ε hε using fun k => L.exists_isParity (d k)
    let c k : MarkedConnection (a k).atlas univ (P k).curve :=
      (Official.nonempty_markedConnection (P k).orientation (P k).isTransverseCurve
        fun i => ((a k).isPositive i).1).some
    let N k : FloerSlice := ⟨P k, a k, d k, ε k, hε k, c k, SurgeryFrame.nonempty_orientedFrame _⟩
    have h3 : IsTriangle N κ f ν f' ν' hτ ψ τ' := ⟨h, h', hB, hC, hψ, h0, h1, h2⟩
    exact h3.notMem_curve k hp
  choose a c b hb hN using fun k => exists_floerData_hasTwist (P k) (hψ k).right one_half_pos (hc k)
  let d k : OrientationData (a k) := 
    (nonempty_orientationData (SurgeryFrame.nonempty_orientedFrame _).some (a k)).some
  choose ε hε using fun k => G.exists_isCanonicalParity (d k)
  let N k : FloerSlice := ⟨P k, a k, d k, ε k, G.isParity (d k) (hε k), c k,
    SurgeryFrame.nonempty_orientedFrame _⟩
  have hT : IsTriangle N κ f ν f' ν' hτ ψ τ' := ⟨h, h', hB, hC, hψ, h0, h1, h2⟩
  obtain ⟨T, F, hF⟩ := hT.exists_isBundle
  obtain ⟨W, hW⟩ := hT.exists_isTrace hF.agreesAlong
  have hT' : hT.IsTwisted b := ⟨hb, fun k _ hB => (hN k (d k) _).1 _ hB, fun k _ _ hB hp =>
    (hN k (d k) _).2.1 _ _ hB hp, fun k => (hN k (d k) _).2.2⟩
  obtain ⟨hodd, hexact⟩ := H hT hT' hF hW
  choose m hm using fun i => V.exists_map (W i) (k := ()) fun _ => rfl
  let m' i : (N i).homology →ₗ[ℂ] (N (i + 1)).homology :=
    (MultilinearMap.ofSubsingleton ℂ _ _ ()).symm (m i)
  have hm' i x ξ : V.value (W i) x ξ = ξ () (m' i (x ())) := (hm i x ξ).symm
  obtain ⟨degree, hdeg, hdeg'⟩ := hW.exists_degree V hF hε (G := m')
    (fun i => ⟨1, one_ne_zero, fun x ξ => by rw [one_mul, hm']⟩) hodd
  choose j hj using hW.exists_isEmbedded
  have hs i (x) : x ∈ (j i).source := (hj i).source_eq ▸ mem_univ x
  have h3 (r : ℝ) (hr : 2 < r) : r⁻¹ ∈ Ioo (-1 : ℝ) 1 ∧ -r⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
    have h3 : 0 < r⁻¹ := by positivity
    have h4 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ⟨⟨by linarith, h4⟩, neg_lt_neg h4, by linarith⟩
  refine ⟨_, _, _, _, _, _, exists_exactTriangle V L h h' hτ hψ h0 h1 h2 (N := N)
    hW.preconnectedSpace (j := fun i => j i) (fun i x => ?_) (fun i p hp => ?_) (fun i p hp => ?_)
    (fun i => ⟨1, one_ne_zero, fun x ξ => by rw [one_mul, hm']⟩) (hexact hm') hdeg (fun hb => ?_)
    (fun hb => ?_) fun hb => ?_⟩
  · exact (hj i).agreesAlong.isPositive.contMDiffOn.contMDiffAt
      ((j i).open_source.mem_nhds (hs i x))
  · rw [(hj i).incoming _ _ (by linarith), earlyEnd_apply, levelMap_neck]
    rw [source_neck]
    exact ⟨(h3 _ (by linarith)).1, trivial⟩
  · rw [(hj i).outgoing _ _ (by linarith), lateEnd_apply, levelMap_neck]
    rw [source_neck]
    exact ⟨(h3 _ (by linarith)).2, trivial⟩
  · rw [hdeg' 2 1 hb]
    decide
  · rw [hdeg' 0 0 hb]
    decide
  · rw [hdeg' 1 0 hb]
    decide

end FurtherProofs.InstantonKnot
