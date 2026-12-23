/-
The two-form on the join of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.AreaForm
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GluedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartForms

/-!
# The two-form on the join

A two-form on the cylinder which is the area form along the tubes continues to the join.  It is the
area form along the ring.

## Main result

* `FurtherProofs.Orbifold.Join.IsJoin.exists_isOrientingForm`
-/

open scoped Manifold Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

/-- Pull-backs along the inverse map, up to positive factors. -/
private theorem IsPulledBackAt.of_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {M' : Type*} [TopologicalSpace M']
    [OrbifoldSpace I' M'] {T : MetricFrame I M 4} {T' : MetricFrame I' M' 4}
    {j : OpenPartialHomeomorph M' M} {a : M' → Matrix (Fin 4) (Fin 4) ℝ}
    {b b₀ : M → Matrix (Fin 4) (Fin 4) ℝ} {x : M'} (hj : T'.IsPositive T j) (hx : x ∈ j.source)
    (ha : T'.IsOrientingForm a) (h : IsPulledBackAt T T' j.symm a (j x) (b (j x)))
    (hb : ∃ c > (0 : ℝ), b₀ (j x) = c • b (j x)) : IsPulledBackAt T' T j b₀ x (a x) := by
  obtain ⟨c, hc, hb⟩ := hb
  obtain ⟨e, he, d, hd, h1⟩ := h
  have h2 : IsPulledBackAt T T' j.symm a (j x) (b₀ (j x)) :=
    ⟨e, he, d * c⁻¹, mul_pos hd (inv_pos.2 hc), by rw [hb, mul_smul, inv_smul_smul₀ hc.ne', h1]⟩
  have h3 := h2.symm (j.map_source hx) hj.symm ha
  rwa [j.left_inv hx, j.symm_symm] at h3

namespace Join

open OrbifoldSpace
open InstantonKnot.Join (fold)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [I.Boundaryless] {S Y Z : Type*}
  [TopologicalSpace S] [OrbifoldSpace J S] [TopologicalSpace Y] [OrbifoldSpace I Y]
  [TopologicalSpace Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod I) Z] {T : MetricFrame I Y 3}
  {TS : MetricFrame J S 2} {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod I) Z 4}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ} {α : ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ}

/-- **The two-form on the join**: it is that of the cylinder, and the area form along the ring. -/
theorem IsJoin.exists_isOrientingForm (h : IsJoin u i r t) (hu : IsPair u)
    (hi : T.cylinder.IsPositive T₀ i) (hr : TS.cylinder.cylinder.IsPositive T₀ r)
    (huT : ∀ o, TS.cylinder.cylinder.IsPositive T.cylinder (tube (u o)))
    (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S))) (hα : T.cylinder.IsOrientingForm α)
    (hαu : ∀ o p, IsPulledBackAt TS.cylinder.cylinder T.cylinder (tube (u o)) α p areaForm) :
    ∃ α₀, T₀.IsOrientingForm α₀ ∧ (∀ p ∈ i.source, IsPulledBackAt T.cylinder T₀ i α₀ p (α p)) ∧
      ∀ p ∈ r.source, IsPulledBackAt TS.cylinder.cylinder T₀ r α₀ p areaForm := by
  have hts (o) {p} : p ∈ (tube (u o)).source := ⟨mem_univ _, hu.source_eq o ▸ mem_univ p.2⟩
  have hA := isOrientingForm_areaForm (TS := TS)
  -- the two-form of the cylinder along the ring
  have h1 {p : ℝ × ℝ × S} (hp : toPlane p ≠ 0) (hp' : ‖toPlane p‖ ≠ 1) :
      p ∈ (r.trans i.symm).source ∧
        IsPulledBackAt TS.cylinder.cylinder T.cylinder (r.trans i.symm) α p areaForm := by
    have h2 {q : ℝ × ℝ × S} (hq : toPlane q ≠ 0) (hq' : ‖toPlane q‖ ≠ 1) :
        q ∈ (r.trans i.symm).source ∧ (r.trans i.symm) q = cross u q := by
      have h3 : cross u q ∈ i.source := h.source_left.ge (hu.cross_notMem hq hq')
      have h4 := h.apply_right q hq hq'
      refine ⟨⟨h.source_right.ge hq, ?_⟩, ?_⟩
      · exact (congrArg (· ∈ i.target) h4).mpr (i.map_source h3)
      · exact (congrArg i.symm h4).trans (i.left_inv h3)
    set o := decide (1 < ‖toPlane p‖) with ho
    have h3 : Continuous fun q : ℝ × ℝ × S => ‖toPlane q‖ := continuous_toPlane.norm
    have h4 : ∀ᶠ q in 𝓝 p, (r.trans i.symm) q = tube (u o) (planeMap fold q) := by
      have h5 : ∀ᶠ q in 𝓝 p, decide (1 < ‖toPlane q‖) = o := by
        rcases hp'.lt_or_gt with h5 | h5
        · filter_upwards [h3.continuousAt.eventually_lt_const h5] with q hq
          simp [ho, hq.not_gt, h5.not_gt]
        · filter_upwards [h3.continuousAt.eventually_const_lt h5] with q hq
          simp [ho, hq, h5]
      filter_upwards [h5, continuous_toPlane.continuousAt.eventually_ne hp,
        h3.continuousAt.eventually_ne hp'] with q hq hq0 hq1
      rw [(h2 hq0 hq1).2, cross, hq]
    set g := (r.trans i.symm).trans (tube (u o)).symm
    have h5 : ∀ᶠ q in 𝓝 p, g q = planeMap fold q := by
      filter_upwards [h4] with q hq
      exact (congrArg (tube (u o)).symm hq).trans ((tube (u o)).left_inv (hts o))
    have h6 := isPulledBackAt_areaForm (h := g) hS ((hr.trans hi.symm).trans (huT o).symm)
      ⟨(h2 hp hp').1, (congrArg (· ∈ (tube (u o)).target) h4.self_of_nhds).mpr
        ((tube (u o)).map_source (hts o))⟩ (h5.mono fun q hq => congrArg (fun q => q.2.2) hq)
    refine ⟨(h2 hp hp').1, (h6.trans (b := fun _ => areaForm) (hαu o (g p))).congr (h2 hp hp').1 ?_⟩
    filter_upwards [h4, h5] with q hq hq'
    exact hq.trans (congrArg (tube (u o)) hq').symm
  obtain ⟨b, hb⟩ := hi.symm.exists_isOrientingFormAt isOpen_univ fun q _ =>
    MetricFrame.isOrientingForm_iff.1 hα q
  obtain ⟨b', hb'⟩ := hr.symm.exists_isOrientingFormAt isOpen_univ fun p _ =>
    MetricFrame.isOrientingForm_iff.1 hA p
  have h2 {z : Z} (hz : z ∈ i.target) (hz' : z ∈ r.target) : ∃ c > (0 : ℝ), b' z = c • b z := by
    have h3 : toPlane (r.symm z) ≠ 0 := h.source_right.le (r.map_target hz')
    obtain ⟨h4, h5⟩ := h1 h3 fun h4 => h.compl_target.ge ⟨_, h4, r.right_inv hz'⟩ hz
    refine (hb z hz trivial).2.exists_eq_smul
      (((hb' z hz' trivial).2.trans (b := fun _ => areaForm) h5).congr hz ?_) hi.symm hα
    filter_upwards [r.open_target.mem_nhds hz'] with z hz
    exact congrArg i.symm (r.right_inv hz).symm
  obtain ⟨α₀, hα₀, h3⟩ := MetricFrame.exists_isOrientingForm (T := T₀)
    (U := fun k : Bool => bif k then i.target else r.target) (b := fun k => bif k then b else b')
    (by rintro ⟨⟩ <;> [exact r.open_target; exact i.open_target]) (by
      refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
      by_cases hz : z ∈ i.target
      · exact ⟨true, hz⟩
      · obtain ⟨p, hp, rfl⟩ := h.compl_target.le hz
        exact ⟨false, r.map_source (h.source_right.ge fun h0 => by simp [h0] at hp)⟩)
    (by rintro ⟨⟩ z hz <;> [exact (hb' z hz trivial).1; exact (hb z hz trivial).1]) (by
      rintro ⟨⟩ ⟨⟩ z ⟨hz, hz'⟩
      · exact ⟨1, one_pos, (one_smul _ _).symm⟩
      · obtain ⟨c, hc, h3⟩ := h2 hz' hz
        exact ⟨c⁻¹, inv_pos.2 hc, (inv_smul_smul₀ hc.ne' (b z)).symm.trans (congrArg _ h3.symm)⟩
      · exact h2 hz hz'
      · exact ⟨1, one_pos, (one_smul _ _).symm⟩)
  exact ⟨α₀, hα₀, fun p hp => (hb _ (i.map_source hp) trivial).2.of_symm hi hp hα
    (h3 true _ (i.map_source hp)), fun p hp => (hb' _ (r.map_source hp) trivial).2.of_symm hr hp hA
      (h3 false _ (r.map_source hp))⟩

end Join

end FurtherProofs.Orbifold
