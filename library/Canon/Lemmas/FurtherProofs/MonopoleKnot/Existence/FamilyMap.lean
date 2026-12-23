/-
The equations of monopole trajectories for a family of perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.TestJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GaugedEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LinearFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineSlice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SecondOrder.FixingMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CylinderMap

/-!
# The equations of a family of perturbations

Near a path which is constant far out, the perturbed equations of trajectories are a smooth map of
the parameter of the perturbation and of the section of class `L²_2`.  The gauge fixing is a bounded
operator.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isFixingMap`: the gauge fixing.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isEquationMap`: the equations of a family.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

universe u v

/-- Smooth maps are smooth together with a parameter if they are linear and continuous in the
parameter at the points of a dense set. -/
theorem contDiff_prod_of_dense {E : Type v} {X : Type u} {Z : Type (max u v)}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {N : E → X → Z}
    (hN : ∀ ε, ContDiff ℝ ∞ (N ε)) {s : Set X} (hs : Dense s)
    (h : ∀ x ∈ s, ∃ A : E →L[ℝ] Z, ∀ ε, A ε = N ε x) :
    ContDiff ℝ ∞ fun p : E × X => N p.1 p.2 := by
  choose! A hA using h
  have h1 (x : X) : ∃ B : E →L[ℝ] Z, ∀ ε, B ε = N ε x := by
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 (hs x)
    exact ⟨continuousLinearMapOfTendsto (fun n => A (y n)) (f := fun ε => N ε x)
      (tendsto_pi_nhds.2 fun ε => (((hN ε).continuous.tendsto x).comp hlim).congr fun n =>
        (hA _ (hy n) ε).symm), fun ε => rfl⟩
  choose B hB using h1
  have h2 := contDiffOn_apply_prod (F := B) isOpen_univ fun ε => by
    simp only [hB]
    exact (hN ε).contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at h2
  simpa only [hB] using h2

/-- A map to functions whose values are linear and continuous in the parameter is so, too. -/
theorem exists_continuousLinearMap_of_ae {E Z α V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup V] [NormedSpace ℝ V] {j : Z →L[ℝ] Lp V 2 μ}
    (hj : Injective j) {f : E → Z} (A : α → E →L[ℝ] V)
    (h : ∀ ε, j (f ε) =ᵐ[μ] fun x => A x ε) : ∃ B : E →L[ℝ] Z, ∀ ε, B ε = f ε := by
  let g : E →ₗ[ℝ] Z :=
    { toFun := f
      map_add' := fun ε δ => hj <| Lp.ext <| by
        rw [map_add]
        filter_upwards [h (ε + δ), h ε, h δ, Lp.coeFn_add (j (f ε)) (j (f δ))] with x h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3, map_add]
      map_smul' := fun r ε => hj <| Lp.ext <| by
        rw [map_smul]
        filter_upwards [h (r • ε), h ε, Lp.coeFn_smul r (j (f ε))] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, map_smul] }
  refine ⟨⟨g, g.continuous_of_seq_closed_graph fun u x y hu hy => hj (Lp.ext ?_)⟩, fun ε => rfl⟩
  obtain ⟨k, hk, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((j.continuous.tendsto y).comp hy)).exists_seq_tendsto_ae
  filter_upwards [hlim, h x, ae_all_iff.2 fun n => h (u n)] with p h1 h2 h3
  exact (tendsto_nhds_unique h1 ((((A p).continuous.tendsto x).comp
    (hu.comp hk.tendsto_atTop)).congr fun n => (h3 (k n)).symm)).trans h2.symm

/-- Base paths are constant for large and for small times. -/
theorem IsBasePath.eventuallyConst {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {C : Set (MonopoleFloer.Field Y)} {b : ℝ → MonopoleFloer.Field Y} (hb : IsBasePath C b) :
    EventuallyConst b atTop ∧ EventuallyConst b atBot := by
  obtain ⟨x, -, hx⟩ := hb.exists_eq_left
  obtain ⟨y, -, hy⟩ := hb.exists_eq_right
  exact ⟨eventuallyConst_iff_exists_eventuallyEq.2 ⟨y, (eventually_ge_atTop 1).mono hy⟩,
    eventuallyConst_iff_exists_eventuallyEq.2 ⟨x, (eventually_le_atBot (-1)).mono hx⟩⟩

namespace SliceDatum

variable {D : SliceDatum} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {C : Set (MonopoleFloer.Field D.Slice)} {b z : ℝ → MonopoleFloer.Field D.Slice}
  {v : ℝ × D.Slice → PairSpace}

/-- **The gauge fixing** is a bounded operator. -/
theorem exists_isFixingMap (hb : IsBasePath C b) (hv : D.IsBoundedSection v) :
    ∃ B, D.IsFixingMap (D.pathEquiv (0, b) + v) B :=
  SpincBundle.exists_fixingMap ((isBoundedSection_pathEquiv hb).add hv).isBounded

/-- Smooth paths of pairs which vanish far out are sections of class `L²_1`. -/
theorem exists_jetValue_pathEquiv (hz : IsSmoothFamily z) (h : ∀ t, 1 < |t| → z t = 0) :
    ∃ K : D.spinc.targets.jets,
      D.spinc.targets.jetValue K =ᵐ[D.metric.cylinder.volume] D.pathEquiv (0, z) :=
  ⟨D.pathJet ⟨z, hz, 2, fun t ht => h t (one_lt_two.trans_le ht)⟩, (D.isJet_pathJet _).fst_ae_eq⟩

/-- **The equations of a path between monopoles** vanish far out. -/
theorem exists_jetValue_equation (hq : IsTame D.isLocalFrameOn D.field q)
    (hqC : ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field q x) (hb : IsBasePath C b) :
    ∃ K : D.spinc.targets.jets, D.spinc.targets.jetValue K =ᵐ[D.metric.cylinder.volume]
      D.equation q (D.pathEquiv (0, b)) := by
  rw [equation_path (isSmooth_path.2 ⟨contMDiff_const, hb.smooth⟩)]
  have h0 (t : ℝ) : orbitDirection D.isLocalFrameOn D.field (b t) ((0 : ℝ → D.Slice → ℝ) t) = 0 :=
    orbitDirection_zero
  simp only [h0, add_zero]
  have h1 {t : ℝ} {x : MonopoleFloer.Field D.Slice} (hx : x ∈ C) (h : b =ᶠ[𝓝 t] fun _ => x) :
      timeDeriv 1 b t + gradient D.isLocalFrameOn D.field q (b t) = 0 := by
    rw [h.self_of_nhds, (hqC x hx).gradient_eq_zero, add_zero, timeDeriv_one]
    exact Prod.ext
      (funext fun y => (h.fun_comp fun x => x.1 y).deriv_eq.trans (deriv_const t (x.1 y)))
      (funext fun y => (h.fun_comp fun x => x.2 y).deriv_eq.trans (deriv_const t (x.2 y)))
  have h2 := MonopoleFloer.isSmoothFamily_timeDeriv hb.smooth 1
  have h3 := (isSmoothMap_gradient (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field
    D.contMDiff_field D.field_ne_zero) hq.smooth).isSmoothFamily hb.smooth
  refine exists_jetValue_pathEquiv ⟨h2.1.add h3.1, h2.2.add h3.2⟩ fun t ht => ?_
  rcases lt_abs.1 ht with h | h
  · obtain ⟨y, hy, hby⟩ := hb.exists_eq_right
    exact h1 hy ((lt_mem_nhds h).mono fun s hs => hby s (le_of_lt hs))
  · obtain ⟨x, hx, hbx⟩ := hb.exists_eq_left
    exact h1 hx ((gt_mem_nhds (lt_neg.2 h)).mono fun s hs => hbx s (le_of_lt hs))

/-- The perturbed equations near a path as a sum. -/
theorem equation_add_eq {r : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (p : ℝ × D.Slice) :
    D.spinc.equation (D.pathEquiv (0, b) + v) p - D.spinc.equation (D.pathEquiv (0, b)) p +
      D.equation q (D.pathEquiv (0, b)) p +
      D.pathEquiv (0, fun t => q (b t + (D.pathEquiv.symm v).2 t) - q (b t)) p +
      D.pathEquiv (0, fun t => r (b t + (D.pathEquiv.symm v).2 t)) p =
        D.equation (q + r) (D.pathEquiv (0, b) + v) p := by
  have hs : (D.pathEquiv.symm (D.pathEquiv (0, b) + v)).2 = b + (D.pathEquiv.symm v).2 :=
    (congrArg Prod.snd (map_add D.pathLinear.symm (D.pathEquiv (0, b)) v)).trans
      (congrArg (fun w => Prod.snd w + _) (D.pathEquiv.symm_apply_apply (0, b)))
  obtain ⟨L, hL⟩ := exists_pathEquiv_eq (D := D) p
  have h1 (x y : MonopoleFloer.Field D.Slice) : L ((x + y).1 p.2, (x + y).2 p.2) =
      L (x.1 p.2, x.2 p.2) + L (y.1 p.2, y.2 p.2) := L.map_add (x.1 p.2, x.2 p.2) (y.1 p.2, y.2 p.2)
  have h2 (x y : MonopoleFloer.Field D.Slice) : L ((x - y).1 p.2, (x - y).2 p.2) =
      L (x.1 p.2, x.2 p.2) - L (y.1 p.2, y.2 p.2) := L.map_sub (x.1 p.2, x.2 p.2) (y.1 p.2, y.2 p.2)
  rw [equation, equation, hs, D.pathEquiv.symm_apply_apply, hL, hL, hL, hL]
  simp only [Pi.add_apply, h1, h2]
  abel

section Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Q : TameFamily D.isLocalFrameOn D.field E)

/-- The values of the perturbations of a family at a point are continuous in the parameter. -/
theorem exists_continuousLinearMap_apply {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (y : D.Slice) : ∃ B : E →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ],
      ∀ ε, B ε = ((Q.map ε x).1 y, (Q.map ε x).2 y) := by
  obtain ⟨A, hA, h1⟩ := exists_norm_le_fieldNorm D.isLocalFrameOn
  obtain ⟨B, hB⟩ := Q.exists_pathNormNat_le 2 (fun _ => x) (isSmoothFamily_const hx)
  let g : E →ₗ[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] :=
    { toFun := fun ε => ((Q.map ε x).1 y, (Q.map ε x).2 y)
      map_add' := fun ε δ => by rw [map_add]; rfl
      map_smul' := fun r ε => by rw [map_smul]; rfl }
  refine ⟨g.mkContinuous (A * B) fun ε => ?_, fun ε => rfl⟩
  have h2 := hB ε
  rw [pathNormNat_const] at h2
  have h3 := h1 _ (Q.isSmoothField ε hx) y
  rw [mul_assoc]
  exact (norm_prod_le_iff.2 h3).trans (mul_le_mul_of_nonneg_left h2 hA)

variable [CompleteSpace E]

/-- Sections with the values of the perturbations along a path are continuous in the parameter. -/
theorem exists_continuousLinearMap_jets (hz : IsSmoothFamily z) {f : E → D.spinc.targets.jets}
    (h : ∀ ε, D.spinc.targets.jetValue (f ε) =ᵐ[D.metric.cylinder.volume]
      D.pathEquiv (0, fun t => Q.map ε (z t))) :
    ∃ B : E →L[ℝ] D.spinc.targets.jets, ∀ ε, B ε = f ε := by
  choose L hL using exists_pathEquiv_eq (D := D)
  choose B hB using fun p : ℝ × D.Slice =>
    exists_continuousLinearMap_apply Q (isSmoothField_slice hz p.1) p.2
  refine exists_continuousLinearMap_of_ae D.spinc.targets.injective_jetValue
    (fun p => L p ∘L B p) fun ε => (h ε).trans (.of_forall fun p => ?_)
  exact (hL p _).trans (congrArg (L p) (hB p ε).symm)

/-- **The perturbations of a family** are a smooth map. -/
theorem exists_contDiff_family (hC : Q.VanishesOn C) (hb : IsBasePath C b) :
    ∃ N : E × D.spinc.pairs.secondJets → D.spinc.targets.jets, ContDiff ℝ ∞ N ∧
      ∀ ε (J : D.spinc.pairs.secondJets) v, D.spinc.pairs.IsSecondJet J.1 v →
        D.spinc.targets.jetValue (N (ε, J)) =ᵐ[D.metric.cylinder.volume]
          D.pathEquiv (0, fun t => Q.map ε (b t + (D.pathEquiv.symm v).2 t)) := by
  have hl := hb.exists_eq_left
  have hr := hb.exists_eq_right
  obtain ⟨x, hx, hbx⟩ := hl
  obtain ⟨y, hy, hby⟩ := hr
  choose N hN hNv using fun ε => D.exists_contDiff_cylinder (Q.isTame ε) hb.smooth
    hb.eventuallyConst.1 hb.eventuallyConst.2
  choose K hK using fun ε => exists_jetValue_pathEquiv (D := D) (z := fun t => Q.map ε (b t))
    (IsSmoothMap.isSmoothFamily (Q.isTame ε).smooth hb.smooth) fun t ht => by
      rcases lt_abs.1 ht with h | h
      · rw [hby t h.le, (hC y hy ε).1]
      · rw [hbx t (by linarith), (hC x hx ε).1]
  choose L hL using exists_pathEquiv_eq (D := D)
  have h1 (ε : E) (J : D.spinc.pairs.secondJets) (v) (hJ : D.spinc.pairs.IsSecondJet J.1 v) :
      D.spinc.targets.jetValue (N ε J + K ε) =ᵐ[D.metric.cylinder.volume]
        D.pathEquiv (0, fun t => Q.map ε (b t + (D.pathEquiv.symm v).2 t)) := by
    rw [map_add]
    filter_upwards [hNv ε J v hJ, hK ε, Lp.coeFn_add (D.spinc.targets.jetValue (N ε J))
      (D.spinc.targets.jetValue (K ε))] with p h2 h3 h4
    rw [h4, Pi.add_apply, h2, h3, hL, hL, hL, ← map_add]
    exact congrArg (L p) (Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _))
  refine ⟨fun p => N p.1 p.2 + K p.1, contDiff_prod_of_dense (N := fun ε J => N ε J + K ε)
    (fun ε => (hN ε).add contDiff_const) D.spinc.pairs.denseRange_testJet fun J hJ => ?_, h1⟩
  obtain ⟨v, rfl⟩ := hJ
  exact exists_continuousLinearMap_jets Q
    (isSmoothFamily_add hb.smooth (isSmoothFamily_slices v.2.1)) fun ε =>
      h1 ε _ v.1 (MetricBundle.isSecondJet_testJet v)

/-- **The equations of a family** are a smooth map. -/
theorem exists_isEquationMap (hq : IsTame D.isLocalFrameOn D.field q)
    (hqC : ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field q x) (hC : Q.VanishesOn C)
    (hb : IsBasePath C b) : ∃ Ψ : E × D.spinc.pairs.secondJets → D.spinc.targets.jets,
      ContDiff ℝ ∞ Ψ ∧ ∀ ε, D.IsEquationMap b (q + Q.map ε) fun J => Ψ (ε, J) := by
  have hK := exists_jetValue_equation hq hqC hb
  have hN' := exists_contDiff_family Q hC hb
  have hc := D.metric.exists_isSobolevPiece_cylinder
  have hN := D.exists_contDiff_cylinder hq hb.smooth hb.eventuallyConst.1 hb.eventuallyConst.2
  obtain ⟨K, hK⟩ := hK
  obtain ⟨N', hN', hNv'⟩ := hN'
  obtain ⟨N, hN, hNv⟩ := hN
  obtain ⟨c, hc⟩ := hc
  have hΨ := SpincBundle.exists_contDiff_equation hc (isBoundedSection_pathEquiv hb).isBounded hK hN
    hN' hNv hNv'
  obtain ⟨Ψ, hΨ, h⟩ := hΨ
  exact ⟨Ψ, hΨ, fun ε J v hJ => (h ε J v hJ).trans (.of_forall equation_add_eq)⟩

end Family

end SliceDatum

end FurtherProofs.MonopoleKnot
