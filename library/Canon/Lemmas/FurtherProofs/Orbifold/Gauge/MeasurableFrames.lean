/-
Isomorphisms of bundles over identified frames, chosen measurably.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MeasurableMap
import Canon.Lemmas.FurtherProofs.Orbifold.LocalMove

/-!
# Measurable isomorphisms over identified frames

An isomorphism of bundles over identified frames is given near each point by a lift which keeps the
frames.  At a singular point this determines the isomorphism of the fibres.  It depends measurably
on the point, since it arises from any measurable choice by one of countably many moves.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.exists_measurable`
-/

open scoped Manifold ContDiff MeasureTheory RealInnerProductSpace Topology
open Set Manifold Filter

namespace FurtherProofs.Orbifold.MetricFrame.IsIdentification

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

omit [I.Boundaryless] in
/-- The derivative of a lift which is followed by a move. -/
private theorem derivMatrix_move_comp (T' : MetricFrame I' X' n) (T : MetricFrame I X n) {x : X'}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (he : OrbifoldSpace.IsLift j x e)
    {m : Move I X} (hm : lift (j x) ∈ (move m).source) :
    T'.cover.derivMatrix T.cover (move m ∘ e) (lift x) =
      T'.cover.derivMatrix T.cover e (lift x) *
        T.cover.derivMatrix T.cover (move m) (lift (j x)) := by
  rw [InstantonKnot.MetricFrame.derivMatrix_comp (T' := T.cover), he.apply_lift]
  · rw [he.apply_lift]
    exact ((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm)).mdifferentiableAt
      (by simp)
  · exact (he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp)

/-- Each lift becomes one which keeps the frames by a move. -/
private theorem exists_move (hT : T'.IsIdentification T j) {x : X'} (hx : x ∈ j.source)
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (he : OrbifoldSpace.IsLift j x e) :
    ∃ m : Move I X, lift (j x) ∈ (move m).source ∧ move m (lift (j x)) = lift (j x) ∧
      T'.cover.derivMatrix T.cover e (lift x) *
        T.cover.derivMatrix T.cover (move m) (lift (j x)) = 1 := by
  obtain ⟨e₁, h₁⟩ := hT x hx
  have hs : e.symm (lift (j x)) = lift x := by rw [← he.apply_lift, e.left_inv he.lift_mem_source]
  have h2 : lift (j x) ∈ (e.symm.trans e₁).source := by
    refine ⟨he.apply_lift ▸ e.map_source he.lift_mem_source, ?_⟩
    show e.symm (lift (j x)) ∈ e₁.source
    exact hs ▸ h₁.lift_mem_source
  have h3 : (e.symm.trans e₁) (lift (j x)) = lift (j x) := by
    rw [OpenPartialHomeomorph.trans_apply, hs, h₁.apply_lift]
  obtain ⟨m, hm, h4⟩ := T.exists_eventuallyEq_move (φ := e.symm.trans e₁)
    ⟨h₁.contMDiffOn.comp' he.contMDiffOn_symm, he.contMDiffOn.comp' h₁.contMDiffOn_symm,
      fun {w} hw => by
        have h4 := he.proj_apply (e.map_target hw.1)
        rw [e.right_inv hw.1] at h4
        exact (h₁.proj_apply hw.2).trans h4.symm⟩ h2 h3
  refine ⟨m, hm, h4.self_of_nhds.symm.trans h3, ?_⟩
  rw [← derivMatrix_move_comp T' T he hm,
    InstantonKnot.MetricFrame.derivMatrix_congr (g := e₁) ?_, h₁.derivMatrix_eq_one]
  filter_upwards [he.tendsto_lift.eventually h4, e.open_source.mem_nhds he.lift_mem_source]
    with z hz hz'
  rw [Function.comp_apply, ← hz, OpenPartialHomeomorph.trans_apply, e.left_inv hz']

variable [I'.Boundaryless] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V} {U : X' → V ≃ₗᵢ[ℝ] V}

/-- **Measurable isomorphisms over identified frames.**  An isomorphism of bundles over identified
frames is given by lifts which keep the frames, and the isomorphisms of the fibres are
measurable. -/
theorem exists_measurable (hT : T'.IsIdentification T j) (hU : F'.IsCovered F j U) :
    ∃ R : X → V ≃ₗᵢ[ℝ] V, (∀ p, @Measurable X V (borel X) (borel V) fun y => R y p) ∧
      (∀ x ∈ j.source, ∃ e W, F'.IsCoveredLift F j (R ∘ j) x e W ∧
        T'.cover.derivMatrix T.cover e (lift x) = 1) ∧
      ∀ z : Cover I' X', z ∈ regular → proj z ∈ j.source → R (j (proj z)) = U (proj z) := by
  classical
  obtain ⟨S, R, ⟨-, hSm⟩, hRm, hlift, hRU, -⟩ := hU.exists_measurable hT.isIsometry
  choose W hW hreg using fun m : Move I X => (F.isIdentificationOn_move m).exists_isCovered
  choose D hD hDm hDT _ using fun m : Move I X =>
    ((F.isIdentificationOn_move m).isIsometry dense_regular).exists_regauge
  choose w hw hwW using fun m => InstantonKnot.MetricBundle.measurable_of_isCovered (hW m)
  have hDmove {m : Move I X} {z : Cover I X} (hz : z ∈ (move m).source) :
      T.cover.derivMatrix T.cover (move m) z = D m (move m z) :=
    T.cover.eq_of_sum_smul_frame_eq (x := move m z) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover T.cover _ z i).symm.trans
        ((hDT m).mfderiv_frame i z hz)
  borelize X V
  replace hw (m : Move I X) (p : V) : Measurable (w m p) := by
    have h1 := hw m p
    rwa [← BorelSpace.measurable_eq] at h1
  replace hDm (m : Move I X) (i l : Fin n) : Measurable fun y => D m y i l := by
    have h1 := hDm m i l
    rwa [← BorelSpace.measurable_eq] at h1
  -- the points at which a move leads to a lift which keeps the frames
  let A (m : Move I X) : Set X :=
    {y | lift y ∈ (move m).source ∧ move m (lift y) = lift y ∧ S y * D m (lift y) = 1}
  have hA (m : Move I X) : MeasurableSet (A m) := by
    have h1 : Measurable ((move m).source.piecewise (move m) id) :=
      (move m).continuousOn.measurable_piecewise continuousOn_id (move m).open_source.measurableSet
    have h2 : A m = lift ⁻¹' (move m).source ∩
        {y | (move m).source.piecewise (move m) id (lift y) = lift y} ∩
          {y | S y * D m (lift y) = 1} := by
      have h2 {y : Cover I X} (hy : y ∈ (move m).source) :
          (move m).source.piecewise (move m) id y = move m y := piecewise_eq_of_mem _ _ _ hy
      ext y
      exact ⟨fun hy => ⟨⟨hy.1, (h2 hy.1).trans hy.2.1⟩, hy.2.2⟩,
        fun hy => ⟨hy.1.1, (h2 hy.1.1).symm.trans hy.1.2, hy.2⟩⟩
    rw [h2]
    refine ((measurable_lift (move m).open_source.measurableSet).inter
      (measurableSet_eq_fun (h1.comp measurable_lift) measurable_lift)).inter ?_
    have h3 : {y | S y * D m (lift y) = 1} = ⋂ i, ⋂ l, {y | ∑ k, S y i k * D m (lift y) k l =
        (1 : Matrix (Fin n) (Fin n) ℝ) i l} := by
      ext y
      simp only [mem_ofPred_eq, mem_iInter, ← Matrix.ext_iff, Matrix.mul_apply]
    rw [h3]
    exact .iInter fun i => .iInter fun l => measurableSet_eq_fun (Finset.measurable_fun_sum _
      fun k _ => (hSm i k).mul ((hDm m k l).comp measurable_lift)) measurable_const
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option (Move I X))
  let P (o : Option (Move I X)) : Set X := o.elim (⋃ m, A m)ᶜ A
  have hP (o : Option (Move I X)) : MeasurableSet (P o) := by
    obtain _ | m := o
    exacts [(MeasurableSet.iUnion hA).compl, hA m]
  have hex (y : X) : ∃ N, y ∈ P (f N) := by
    by_cases hy : y ∈ ⋃ m, A m
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hy
      obtain ⟨N, hN⟩ := hf (some m)
      exact ⟨N, hN ▸ hm⟩
    · obtain ⟨N, hN⟩ := hf none
      exact ⟨N, hN ▸ hy⟩
  let R₁ (y : X) : V ≃ₗᵢ[ℝ] V :=
    (f (Nat.find (hex y))).elim (R y) fun m => (R y).trans (W m (lift y))
  have hc {x : X'} (hx : x ∈ j.source) : ∃ m, j x ∈ A m ∧
      R₁ (j x) = (R (j x)).trans (W m (lift (j x))) := by
    obtain ⟨e, W', he, h1⟩ := hlift x hx
    obtain ⟨m, hm, h2, h3⟩ := exists_move hT hx he.toIsLift
    have h4 := Nat.find_spec (hex (j x))
    obtain h5 | ⟨m', h5⟩ := (f (Nat.find (hex (j x)))).eq_none_or_eq_some
    · rw [h1, hDmove hm, h2] at h3
      rw [h5] at h4
      exact absurd (mem_iUnion (s := A).2 ⟨m, hm, h2, h3⟩) h4
    · rw [h5] at h4
      exact ⟨m', h4, by simp only [R₁, h5, Option.elim_some]⟩
  have hR₁ {z : Cover I' X'} (hz : z ∈ regular) (hx : proj z ∈ j.source) :
      R₁ (j (proj z)) = R (j (proj z)) := by
    obtain ⟨m, hm, h1⟩ := hc hx
    obtain ⟨e, W', he, -⟩ := hlift _ hx
    have h2 : lift (j (proj z)) ∈ (regular : Set (Cover I X)) := by
      rw [← he.apply_lift]
      exact (he.mem_regular_iff he.lift_mem_source).2 (lift_mem_regular_iff.2 hz)
    rw [h1, hreg m _ ⟨hm.1, h2⟩]
    rfl
  refine ⟨R₁, fun p => ?_, fun x hx => ?_, fun z hz hx => (hR₁ hz hx).trans (hRU z hz hx)⟩
  · let b := stdOrthonormalBasis ℝ V
    let G (N : ℕ) (y : X) : V :=
      (f N).elim (R y p) fun m => ∑ i, ⟪b i, R y p⟫ • w m (b i) (lift y)
    have h1 : (fun y => R₁ y p) = fun y => G (Nat.find (hex y)) y := funext fun y => by
      have h2 := Nat.find_spec (hex y)
      obtain h3 | ⟨m, h3⟩ := (f (Nat.find (hex y))).eq_none_or_eq_some
      · simp only [R₁, G, h3, Option.elim_none]
      · rw [h3] at h2
        have h4 (i : Fin (Module.finrank ℝ V)) : w m (b i) (lift y) = W m (lift y) (b i) := by
          have h4 := hwW m (b i) _ ((move m).map_source h2.1)
          rwa [(move m).left_inv h2.1, h2.2.1] at h4
        simp only [R₁, G, h3, Option.elim_some, h4]
        rw [LinearIsometryEquiv.trans_apply]
        conv_lhs => rw [← b.sum_repr (R y p), map_sum]
        simp only [map_smul, b.repr_apply_apply]
    rw [h1]
    refine Measurable.find (p := fun N y => y ∈ P (f N)) (fun N => ?_) (fun N => hP (f N)) hex
    obtain h2 | ⟨m, h2⟩ := (f N).eq_none_or_eq_some
    · simp only [G, h2, Option.elim_none]
      exact hRm p
    · simp only [G, h2, Option.elim_some]
      exact Finset.measurable_fun_sum _ fun i _ => (measurable_const.inner (hRm p)).smul
        ((hw m (b i)).comp measurable_lift)
  · obtain ⟨e, W', he, h1⟩ := hlift x hx
    obtain ⟨m, hm, h2⟩ := hc hx
    have h3 : OrbifoldSpace.IsLift (.refl X) (j x) (move m) :=
      ⟨contMDiffOn_move m, contMDiffOn_move_symm m, hm.1, hm.2.1, fun _ => mem_univ _,
        fun hy => proj_move m hy, fun hy => move_mem_regular_iff m hy⟩
    refine ⟨e.trans (move m), fun z => (W' z).trans (W m (e z)), ⟨(he.toIsLift.trans h3).congr
      fun y hy => ⟨he.proj_mem_source hy.1, rfl⟩, he.isCovered.trans (hW m) he.contMDiffOn,
        fun {z} hz hz' => ?_⟩, ?_⟩
    · obtain rfl | hr := hz'
      · rw [he.apply_eq hz.1 (mem_insert _ _), proj_lift, Function.comp_apply, Function.comp_apply,
          h2, he.apply_lift]
      · rw [he.apply_eq hz.1 (.inr hr), hreg m (e z) ⟨hz.2, (he.mem_regular_iff hz.1).2 hr⟩]
        exact (hR₁ hr (he.proj_mem_source hz.1)).symm
    · refine (derivMatrix_move_comp T' T he.toIsLift hm.1).trans ?_
      rw [h1, hDmove hm.1, hm.2.1]
      exact hm.2.2

end FurtherProofs.Orbifold.MetricFrame.IsIdentification
