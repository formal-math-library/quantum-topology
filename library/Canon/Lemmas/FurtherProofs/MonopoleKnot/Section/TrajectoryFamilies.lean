/-
The moduli spaces of monopole trajectories have countably many charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Separable
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.BasePaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.FlowCharts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SeparatingFamily

/-!
# The charts of the moduli spaces of trajectories

For regular data without reducible critical points, countably many smooth families contain the pairs
at time zero of all trajectories, up to gauge.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_equationMap`: the equations near a path.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_flowFamilies`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Manifold MonopoleFloer Set
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- **Countably many charts**: if every element of a set has a chart which contains the elements
near it, then countably many charts contain all elements. -/
private theorem exists_countable_charts {X B : Type*} [NormedAddCommGroup X]
    [SecondCountableTopology X] {S : Set X} {G : B → Prop} {R : X → B → Prop}
    (h : ∀ x ∈ S, ∃ b, G b ∧ ∃ ε > 0, ∀ y ∈ S, ‖y - x‖ ≤ ε → R y b) :
    ∃ T : Set B, T.Countable ∧ (∀ b ∈ T, G b) ∧ ∀ x ∈ S, ∃ b ∈ T, R x b := by
  choose b hb ε hε hR using fun x : S => h x x.2
  obtain ⟨T, hT, hTS⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun y : S => {x : S | ‖(x : X) - y‖ ≤ ε y}) fun y => by
      filter_upwards [Metric.ball_mem_nhds y (hε y)] with x hx
      exact (mem_ball_iff_norm.1 hx).le
  refine ⟨b '' T, hT.image b, forall_mem_image.2 fun x _ => hb x, fun x hx => ?_⟩
  have h1 : (⟨x, hx⟩ : S) ∈ ⋃ y ∈ T, {x : S | ‖(x : X) - y‖ ≤ ε y} := hTS ▸ mem_univ _
  obtain ⟨y, hy, h2⟩ := mem_iUnion₂.1 h1
  exact ⟨b y, mem_image_of_mem b hy, hR y x hx h2⟩

variable {D : SliceDatum} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {C : Set (MonopoleFloer.Field D.Slice)} {b : ℝ → MonopoleFloer.Field D.Slice}
  {F : D.spinc.pairs.secondJets → D.spinc.targets.jets}

/-- Countably many charts near one path contain all trajectories near it. -/
private theorem exists_countable_isFlowFamilyAt (hq : IsTame D.isLocalFrameOn D.field q)
    (hC : ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field q x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field q (blowUp D.frame x))
    (hCg : ∀ x ∈ C, ∀ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x ∈ C)
    (hb : IsBasePath C b) (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b q F)
    (h0 : ∀ x ∈ C, ∀ y ∈ C, ∀ z, IsFlowLine D.isLocalFrameOn D.field q x y z →
      ∀ k, IsObstruction D.isLocalFrameOn D.field q z k → k = 0) :
    ∃ T : Set (Σ k, (Fin k → ℝ) → MonopoleFloer.Field D.Slice), T.Countable ∧
      (∀ Z ∈ T, IsSmoothFamily Z.2 ∧ ∀ s, (Z.2 s).2 ≠ 0) ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ z J v,
        IsFlowLine D.isLocalFrameOn D.field q x y z → D.IsGaugedPath b z J v →
          D.IsBoundedSection v → ∃ Z ∈ T, ∃ g ∈ gaugeGroup D.Slice, ∃ s,
            IsFlowFamilyAt D.isLocalFrameOn D.field q (gaugeField D.isLocalFrameOn D.field g x)
              (gaugeField D.isLocalFrameOn D.field g y) Z.2 s
                fun t => gaugeField D.isLocalFrameOn D.field g (z t) := by
  have := D.spinc.pairs.secondCountableTopology_secondJets
  have h1 := exists_countable_charts (S := {J : D.spinc.pairs.secondJets | ∃ x ∈ C, ∃ y ∈ C, ∃ z v,
    IsFlowLine D.isLocalFrameOn D.field q x y z ∧ D.IsGaugedPath b z J v ∧ D.IsBoundedSection v})
    (G := fun Z : Σ k, (Fin k → ℝ) → MonopoleFloer.Field D.Slice =>
      IsSmoothFamily Z.2 ∧ ∀ s, (Z.2 s).2 ≠ 0)
    (R := fun J Z => ∀ x ∈ C, ∀ y ∈ C, ∀ z v, IsFlowLine D.isLocalFrameOn D.field q x y z →
      D.IsGaugedPath b z J v → ∃ g ∈ gaugeGroup D.Slice, ∃ s,
        IsFlowFamilyAt D.isLocalFrameOn D.field q (gaugeField D.isLocalFrameOn D.field g x)
          (gaugeField D.isLocalFrameOn D.field g y) Z.2 s
            fun t => gaugeField D.isLocalFrameOn D.field g (z t))
    fun J hJ => by
      obtain ⟨x, hx, y, hy, z, v, hz, h, hv⟩ := hJ
      have h2 := exists_isFlowFamilyAt hq hC hCg hb hF hF' hx hy hz h hv (h0 x hx y hy z hz)
      obtain ⟨k, Z, hZ, hZ0, ε, hε, h2⟩ := h2
      exact ⟨⟨k, Z⟩, ⟨hZ, hZ0⟩, ε, hε, fun J' _ hJ' x hx y hy z v hz h =>
        h2 x hx y hy z J' v hz h hJ'⟩
  obtain ⟨T, hT, hTG, hTS⟩ := h1
  refine ⟨T, hT, hTG, fun x hx y hy z J v hz h hv => ?_⟩
  obtain ⟨Z, hZ, h2⟩ := hTS J ⟨x, hx, y, hy, z, v, hz, h, hv⟩
  exact ⟨Z, hZ, h2 x hx y hy z v hz h⟩

/-- Perturbations which vanish to second order at two given monopoles. -/
private theorem exists_vanishesOn (hq : IsTame D.isLocalFrameOn D.field q)
    {x y : MonopoleFloer.Field D.Slice} (hx : IsMonopole D.isLocalFrameOn D.field q x)
    (hy : IsMonopole D.isLocalFrameOn D.field q y) :
    ∃ (C : Set (MonopoleFloer.Field D.Slice))
      (Q : TameFamily D.isLocalFrameOn D.field (lp (fun _ : ℕ => ℝ) 1)),
        (∀ c ∈ C, IsMonopole D.isLocalFrameOn D.field q c) ∧ x ∈ C ∧ y ∈ C ∧ Q.VanishesOn C := by
  classical
  have hu := And.intro D.contMDiff_field D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu.1 hu.2
  set R : Finset (MonopoleFloer.Field D.Slice) := {x, y}
  have hR (r) (hr : r ∈ R) (g) (hg : g ∈ gaugeGroup D.Slice) :
      IsMonopole D.isLocalFrameOn D.field q (gaugeField D.isLocalFrameOn D.field g r) :=
    IsMonopole.gaugeField hq hu.2 hn hg ((Finset.mem_insert.1 hr).elim (· ▸ hx)
      fun h => Finset.mem_singleton.1 h ▸ hy)
  have h1 : (fun _ => 1) ∈ gaugeGroup D.Slice := ⟨contMDiff_const, fun _ => norm_one⟩
  have hR1 (r) (hr : r ∈ R) : r ∈ {c | ∃ r ∈ R, ∃ g ∈ gaugeGroup D.Slice,
      c = gaugeField D.isLocalFrameOn D.field g r} := ⟨r, hr, _, h1, (gaugeField_one r).symm⟩
  obtain ⟨Q, hQ, -⟩ := exists_separating_tameFamily D.isLocalFrameOn hu (R := R)
    (C := {c | ∃ r ∈ R, ∃ g ∈ gaugeGroup D.Slice, c = gaugeField D.isLocalFrameOn D.field g r})
    (by rintro _ ⟨r, hr, g, hg, rfl⟩; exact ⟨(hR r hr g hg).smooth, r, hr, g, hg, rfl⟩)
    fun r hr => ⟨gaugeField_one (he := D.isLocalFrameOn) (u := D.field) r ▸ (hR r hr _ h1).smooth,
      fun g hg => ⟨r, hr, g, hg, rfl⟩⟩
  refine ⟨_, Q, ?_, hR1 x (by simp [R]), hR1 y (by simp [R]), hQ⟩
  rintro _ ⟨r, hr, g, hg, rfl⟩
  exact hR r hr g hg

/-- **The equations near a path** are a smooth map on sections of class `L²_2`. -/
theorem exists_equationMap (hq : IsTame D.isLocalFrameOn D.field q)
    (hC : ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field q x) (hb : IsBasePath C b) :
    ∃ F : D.spinc.pairs.secondJets → D.spinc.targets.jets,
      ContDiff ℝ ∞ F ∧ D.IsEquationMap b q F := by
  have hx := hb.exists_eq_left
  have hy := hb.exists_eq_right
  obtain ⟨x, hx, hbx⟩ := hx
  obtain ⟨y, hy, hby⟩ := hy
  have h := exists_vanishesOn hq (hC x hx) (hC y hy)
  obtain ⟨C', Q, hC', hx', hy', hQ⟩ := h
  have h1 := exists_isEquationMap Q hq hC' hQ (b := b) ⟨hb.smooth, ⟨x, hx', hbx⟩, y, hy', hby⟩
  obtain ⟨Ψ, hΨ, hΨ'⟩ := h1
  have h2 : q + Q.map 0 = q := by rw [map_zero, add_zero]
  exact ⟨fun J => Ψ (0, J), hΨ.comp (contDiff_const.prodMk contDiff_id),
    fun J v hJ => (hΨ' 0 J v hJ).trans (by rw [h2])⟩

/-- **The moduli spaces of trajectories have countably many charts**, for regular data. -/
theorem IsRegular.exists_flowFamilies (hD : D.IsRegular) :
    ∃ T : Set (Σ k, (Fin k → ℝ) → MonopoleFloer.Field D.Slice), T.Countable ∧
      (∀ Z ∈ T, IsSmoothFamily Z.2 ∧ ∀ s, (Z.2 s).2 ≠ 0) ∧ ∀ x y z,
        D.IsGenerator x → D.IsGenerator y →
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z →
          ∃ Z ∈ T, ∃ g ∈ gaugeGroup D.Slice, ∃ s,
            IsFlowFamilyAt D.isLocalFrameOn D.field D.perturbation
              (gaugeField D.isLocalFrameOn D.field g x) (gaugeField D.isLocalFrameOn D.field g y)
                Z.2 s fun t => gaugeField D.isLocalFrameOn D.field g (z t) := by
  have hu := And.intro D.contMDiff_field D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu.1 hu.2
  set C := {x | D.IsGenerator x}
  have hC (x) (hx : x ∈ C) : IsMonopole D.isLocalFrameOn D.field D.perturbation x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation (blowUp D.frame x) :=
    hD.isNondegenerate (IsGenerator.toIsMonopole hx)
  have hCg (x) (hx : x ∈ C) (g) (hg : g ∈ gaugeGroup D.Slice) :
      gaugeField D.isLocalFrameOn D.field g x ∈ C := IsGenerator.gaugeField hx hg
  -- representatives of the monopoles
  obtain ⟨S, hS⟩ := hD.isMorse.exists_isStationarySystem hu.1 hu.2 D.isTame
  obtain ⟨R, rfl⟩ := hS.finite.exists_finset_coe
  have hRC (x) (hx : x ∈ C) : ∃ r ∈ R, ∃ g ∈ gaugeGroup D.Slice,
      x = gaugeField D.isLocalFrameOn D.field g r := by
    obtain ⟨r, ⟨hr, g, hg, rfl⟩, -⟩ :=
      hS.existsUnique x (mem_univ x) (hC x hx).1.toIsStationary
    exact ⟨_, hr, _, inv_mem_gaugeGroup hg, (gaugeField_inv_gaugeField hu.2 hg x).symm⟩
  -- the equations near countably many paths
  obtain ⟨P, hP, hPb, hPz⟩ := D.exists_isBasePath hCg hRC
  have := hP.to_subtype
  choose F hF hF' using fun b : P => exists_equationMap D.isTame (fun x hx => (hC x hx).1)
    (hPb b b.2)
  choose T hT hTZ hTS using fun b : P => exists_countable_isFlowFamilyAt D.isTame hC hCg (hPb b b.2)
    (hF b) (hF' b) fun x hx y hy z hz k hk => hD.eq_zero_of_isObstruction hx hy hz hk
  refine ⟨⋃ b, T b, countable_iUnion hT, fun Z hZ => ?_, fun x y z hx hy hz => ?_⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.1 hZ
    exact hTZ b _ hb
  · obtain ⟨b, hb, J, v, h2, hv⟩ := hPz _ D.isTame hC x hx y hy z hz
    obtain ⟨Z, hZ, h3⟩ := hTS ⟨b, hb⟩ x hx y hy z J v hz h2 hv
    exact ⟨Z, mem_iUnion.2 ⟨_, hZ⟩, h3⟩

end FurtherProofs.MonopoleKnot.SliceDatum
