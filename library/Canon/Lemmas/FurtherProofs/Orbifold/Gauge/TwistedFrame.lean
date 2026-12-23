/-
Frames of bundles over orbifolds near points with a twisted fibre.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FixedFibre
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.LinearFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.DoublePoint

/-!
# Frames near points with a twisted fibre

Near a point of an orbifold where the isotropy acts on the fibre of a bundle of quaternion algebras,
the bundle has a smooth frame in which one of the moves is constant and not the identity.  If the
local group has order two, this move is an involution, and it gives the other points over the same
points.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsTwistedFrame`: such frames.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isTwistedFrame`: they exist.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTwistedFrame.move_move`: the move is an involution.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTwistedFrame.lift_move`: lifts of homeomorphisms
  carry these moves to each other.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter Metric

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- Of three points near a point with a small local group which are over one point of the orbifold,
two are equal. -/
private theorem IsDoubleAt.exists_eq {c : Cover I X} (h : IsDoubleAt I c) :
    ∃ W ∈ 𝓝 c, ∀ u ∈ W, ∀ v ∈ W, ∀ w ∈ W, proj v = proj u → proj w = proj u →
      v = u ∨ w = u ∨ v = w := by
  obtain ⟨W, hW, h1⟩ := h
  refine ⟨W, hW, fun u hu v hv w hw hvu hwu => ?_⟩
  by_contra! h2
  have h3 : ({u, v, w} : Set (Cover I X)).encard = 3 :=
    encard_eq_three.2 ⟨u, v, w, h2.1.symm, h2.2.1.symm, h2.2.2, rfl⟩
  have h4 := (encard_le_encard (s := {u, v, w}) (t := W ∩ proj ⁻¹' {proj u}) (by
    rintro _ (rfl | rfl | rfl)
    exacts [⟨hu, rfl⟩, ⟨hv, hvu⟩, ⟨hw, hwu⟩])).trans (h1 u hu)
  rw [h3] at h4
  exact absurd h4 (by decide)

namespace QuaternionBundle

/-- The isomorphisms `P` of the fibres with the quaternions are smooth near the chosen point over
`x`.  In them the move `m`, which keeps the point, is the constant map `C`, not the identity. -/
structure IsTwistedFrame (F : QuaternionBundle T) (x : X) (m : Move I X)
    (P : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (C : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  map_mul (y : Cover I X) (p q : ℍ[ℝ]) : P y (p * q) = P y p * P y q
  lift_mem_source : lift x ∈ (move m).source
  move_lift : move m (lift x) = lift x
  isSmoothAt_iff : ∀ᶠ y in 𝓝 (lift x), ∀ f, F.cover.IsSmoothAt f y ↔
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => P w (f w)) y
  apply_move : ∀ᶠ y in 𝓝 (lift x), y ∈ regular → ∀ q, P (move m y) q = C (P y q)
  exists_ne : ∃ q, C q ≠ q

variable {F : QuaternionBundle T} {x : X}

/-- **Frames near a point with a twisted fibre.** -/
theorem exists_isTwistedFrame [I.Boundaryless] (hF : F.IsTwistedAt x) :
    ∃ m P C, F.IsTwistedFrame x m P C := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, lift x ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
  obtain ⟨p, r, R, s, L, h, hp0, -⟩ := T.exists_isLinearChart hk univ_mem one_pos
  obtain ⟨G, C, hG⟩ := h.exists_isLinearFrame F
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 R := mem_ball_self h.pos
  have hx : proj (p 0 : Cover I X) = x := by rw [hp0, proj_lift]
  obtain ⟨m, hm, hC⟩ : ∃ m ∈ s, ∃ q, C m q ≠ q := by
    by_contra! h1
    obtain ⟨v, hv⟩ := hF
    obtain ⟨f, hf, -⟩ := hG.exists_section (fun _ => G 0 v) 0
    have h2 {z} (hz : z ∈ ball 0 R) := hf z hz fun m hm => (h1 m hm _).symm
    refine hv f (hx ▸ (hG.isSmoothAt_iff h0).2 ((contDiffAt_const
      (c := G 0 v)).congr_of_eventuallyEq ?_)) ((G 0).injective (by rw [← h2 h0, hx]))
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz using h2 hz
  let r' (w : Cover I X) : EuclideanSpace ℝ (Fin n) :=
    if hw : w ∈ T.cover.source k then r ⟨w, hw⟩ else 0
  have hrp {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ ball 0 R) : r' (p v) = v :=
    (dif_pos (p v).2).trans (h.left_inv v hv)
  have hW : (fun z => (p z : Cover I X)) '' ball 0 R ∈ 𝓝 (lift x) :=
    h.isUniformized.isOpen.mem_nhds ⟨0, h0, hp0⟩
  refine ⟨m, fun w => G (r' w), C m, fun y => hG.map_mul _, ?_, ?_, ?_, ?_, hC⟩
  · exact h.isUniformized.subset_source hm ⟨0, h0, hp0⟩
  · rw [← hp0, ← h.apply_isometry hm h0, map_zero]
  · filter_upwards [hW]
    rintro _ ⟨z, hz, rfl⟩ f
    have h1 : (fun y => G (r' (p y)) (f (p y))) =ᶠ[𝓝 z] fun y => G y (f (p y)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      rw [hrp hy]
    rw [InstantonKnot.MetricBundle.isSmoothAt_iff (p z).2, hG.contMDiffAt_iff le_rfl hz,
      h.contMDiffAt_iff le_rfl hz]
    exact ⟨fun h => h.congr_of_eventuallyEq h1, fun h => h.congr_of_eventuallyEq h1.symm⟩
  · filter_upwards [hW]
    rintro _ ⟨z, hz, rfl⟩ hzr q
    simp only
    rw [← h.apply_isometry hm hz, hrp hz, hrp (by simpa using hz)]
    exact hG.apply_isometry hm hz hzr q

namespace IsTwistedFrame

variable {m : Move I X} {P : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (h : F.IsTwistedFrame x m P C)
include h

/-- The move does not keep regular points. -/
theorem move_ne : ∀ᶠ y in 𝓝 (lift x), y ∈ regular → move m y ≠ y := by
  obtain ⟨q, hq⟩ := h.exists_ne
  filter_upwards [h.apply_move] with y hy hyr hmy
  obtain ⟨p, rfl⟩ := (P y).surjective q
  exact hq (by rw [← hy hyr, hmy])

/-- The constant map respects products. -/
theorem map_mul_const [I.Boundaryless] (p q : ℍ[ℝ]) : C (p * q) = C p * C q := by
  obtain ⟨y, hyr, hy⟩ := dense_regular.inter_nhds_nonempty h.apply_move
  obtain ⟨p, rfl⟩ := (P y).surjective p
  obtain ⟨q, rfl⟩ := (P y).surjective q
  rw [← h.map_mul, ← hy hyr, ← hy hyr, ← hy hyr, h.map_mul]

variable (hd : IsDoubleAt I (lift x : Cover I X))
include hd

/-- **The move is an involution.** -/
theorem move_move : ∀ᶠ y in 𝓝 (lift x), move m (move m y) = y := by
  obtain ⟨W, hW, h1⟩ := hd.exists_eq
  have h2 := tendsto_move h.lift_mem_source h.move_lift
  have h3 := (move m).open_source.eventually_mem h.lift_mem_source
  filter_upwards [hW, h2 hW, (h2.comp h2) hW, h3, h2.eventually h3] with y hy hy' hy'' hm hm'
  rcases h1 y hy _ hy' _ hy'' (proj_move m hm) ((proj_move m hm').trans (proj_move m hm))
    with h4 | h4 | h4
  · rw [h4, h4]
  · exact h4
  · have h5 := (move m).injOn hm hm' h4
    rw [← h5, ← h5]

/-- The constant map is an involution. -/
theorem apply_apply [I.Boundaryless] (q : ℍ[ℝ]) : C (C q) = q := by
  have h2 := tendsto_move h.lift_mem_source h.move_lift
  obtain ⟨y, hyr, hy, hy', hym, hyy⟩ := dense_regular.inter_nhds_nonempty (h.apply_move.and
    ((h2.eventually h.apply_move).and (((move m).open_source.eventually_mem h.lift_mem_source).and
      (h.move_move hd))))
  obtain ⟨q, rfl⟩ := (P y).surjective q
  rw [← hy hyr, ← hy' ((move_mem_regular_iff m hym).2 hyr), hyy]

/-- The points which the move does not keep are regular. -/
theorem mem_regular_of_ne (hX : IsSharp I X) :
    ∀ᶠ y in 𝓝 (lift x), move m y ≠ y → y ∈ regular := by
  obtain ⟨W, hW, h1⟩ := hd.exists_eq
  have h2 : ∀ᶠ y in 𝓝 (lift x), y ∈ (move m).source ∧ y ∈ W ∧ move m y ∈ W :=
    ((move m).open_source.eventually_mem h.lift_mem_source).and
      (inter_mem hW ((tendsto_move h.lift_mem_source h.move_lift) hW))
  filter_upwards [h2.eventually_nhds] with y hy hne
  have h3 : ∀ᶠ q : Cover I X × Cover I X in 𝓝 y ×ˢ 𝓝 y, move m q.1 ≠ q.2 :=
    ((((move m).continuousAt hy.self_of_nhds.1).tendsto.comp tendsto_fst).prodMk_nhds
      tendsto_snd).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)
  obtain ⟨t, ht, ht'⟩ := eventually_prod_self_iff'.1 h3
  refine hX y ⟨t ∩ {u | _}, inter_mem ht hy, fun u hu v hv huv => ?_⟩
  rcases h1 u hu.2.2.1 v hv.2.2.1 _ hu.2.2.2 huv.symm (proj_move m hu.2.1) with h4 | h4 | h4
  exacts [h4.symm, (ht' u hu.1 u hu.1 h4).elim, (ht' u hu.1 v hv.1 h4.symm).elim]

/-- The move gives the other points over the same points. -/
theorem exists_fibre : ∃ W ∈ 𝓝 (lift x), ∀ y ∈ W, y ∈ regular → ∀ z ∈ W, proj z = proj y →
    z = y ∨ z = move m y := by
  obtain ⟨W, hW, h1⟩ := hd.exists_eq
  refine ⟨W ∩ {y | move m y ∈ W ∧ y ∈ (move m).source ∧ (y ∈ regular → move m y ≠ y)},
    inter_mem hW (((tendsto_move h.lift_mem_source h.move_lift).eventually_mem hW).and
      (((move m).open_source.eventually_mem h.lift_mem_source).and h.move_ne)),
    fun y hy hyr z hz hzy => ?_⟩
  rcases h1 y hy.1 _ hy.2.1 z hz.1 (proj_move m hy.2.2.1) hzy with h2 | h2 | h2
  exacts [(hy.2.2.2 hyr h2).elim, .inl h2, .inr h2.symm]

/-- **Lifts** of partial homeomorphisms carry the moves to each other. -/
theorem lift_move {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n}
    {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X X'} {m' : Move I' X'}
    {P' : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C' : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h' : F'.IsTwistedFrame (j x) m' P' C') {e : OpenPartialHomeomorph (Cover I X) (Cover I' X')}
    (he : OrbifoldSpace.IsLift j x e) :
    ∀ᶠ y in 𝓝 (lift x), y ∈ regular → e (move m y) = move m' (e y) := by
  obtain ⟨W, hW, h1⟩ := hd.exists_eq
  have h2 := tendsto_move h.lift_mem_source h.move_lift
  have h2' := (tendsto_move h'.lift_mem_source h'.move_lift).comp he.tendsto_lift
  have h3 : Tendsto e.symm (𝓝 (lift (j x))) (𝓝 (lift x)) := by
    simpa only [j.left_inv he.mem_source] using he.symm.tendsto_lift
  filter_upwards [hW, h2 hW, h2' (h3 hW), (move m).open_source.eventually_mem h.lift_mem_source,
    e.open_source.eventually_mem he.lift_mem_source,
    he.tendsto_lift.eventually ((move m').open_source.eventually_mem h'.lift_mem_source),
    h2'.eventually (e.open_target.eventually_mem he.symm.lift_mem_source), h.move_ne,
    he.tendsto_lift.eventually h'.move_ne] with y hy hmy hw hm hye hm' hye' hne hne' hyr
  have hye1 : move m' (e y) ∈ e.target := hye'
  have h4 : proj (e.symm (move m' (e y))) = proj y := by
    rw [he.symm.proj_apply hye1, proj_move m' hm', he.proj_apply hye,
      j.left_inv (he.proj_mem_source hye)]
  rcases h1 y hy _ hmy _ hw (proj_move m hm) h4 with h5 | h5 | h5
  · exact (hne hyr h5).elim
  · refine (hne' ((he.mem_regular_iff hye).2 hyr) ?_).elim
    rw [← e.right_inv hye1]
    exact congrArg e h5
  · rw [h5]
    exact e.right_inv hye1

end IsTwistedFrame

end QuaternionBundle

end FurtherProofs.Orbifold
