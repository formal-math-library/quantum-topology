/-
The product connection on the line times the flat torus: an obstructed instanton of index `-12`.
-/
import Canon.Lemmas.GaugeAnalysis.WebObstructed.Mean
import Canon.Lemmas.GaugeAnalysis.WebObstructed.Sections

/-!
# The trivial connection has index minus twelve

At the product connection of the trivial bundle on the flat torus, without perturbation, the
linearised operator on decaying sections is injective, and its cokernel is given by the twelve
constant modes: the integral over the line of the mean of each component.  So the constant
trajectory has index `-12` and is not regular.

## Main results

* `GaugeAnalysis.WebObstructed.hasIndex_product`, `GaugeAnalysis.WebObstructed.hasIndex_product_iff`: the
  index.
* `GaugeAnalysis.WebObstructed.not_isRegular_product`: it is not regular.
-/

open Set Filter MeasureTheory InstantonWeb
open scoped ContDiff Topology
open InstantonFloer.Admissible.TorusModel (atlas bundle self_mem_domain metric Torus)
open GaugeAnalysis.WebIndexValue

noncomputable section

namespace GaugeAnalysis.WebObstructed

open Classical in
/-- The quadruple that is the path `ρ` in the place `j` and zero in the others. -/
def singleMode (ρ : ℝ → ℝ) (j : Fin 4 × Fin 3) : Quadruples :=
  fun k l p => if (k, l) = j then ρ p.1 else 0

variable {ρ : ℝ → ℝ} (hρ : ∀ δ, IsPath δ ρ)

include hρ in
/-- These quadruples are decaying and periodic. -/
theorem singleMode_spec (δ : ℝ) (j : Fin 4 × Fin 3) (k : Fin 4) (l : Fin 3) :
    IsDecaying δ (singleMode ρ j k l) ∧ IsSlicePeriodic (singleMode ρ j k l) := by
  refine ⟨?_, fun t x n => rfl⟩
  by_cases h : (k, l) = j
  · have e : singleMode ρ j k l = fun p => ρ p.1 := funext fun p => if_pos h
    rw [e]
    exact (hρ δ).isDecaying
  · have e : singleMode ρ j k l = fun _ => (0 : ℝ) := funext fun p => if_neg h
    rw [e]
    exact ⟨contDiff_const, fun m => ⟨0, fun p => by simp⟩⟩

/-- Components of a path minus a combination of paths. -/
theorem pairOf_sub_sum {ι : Type*} [Fintype ι] (Y : Quadruples) (c : ι → ℝ)
    (G : ι → Quadruples) :
    pairOf (fun k l p => Y k l p - ∑ j, c j * G j k l p) =
      pairOf Y - ∑ j, c j • pairOf (G j) := by
  have e : ∀ k t i x, fieldOf (fun l p => Y k l p - ∑ j, c j * G j k l p) t i x =
      fieldOf (Y k) t i x - ∑ j, c j • fieldOf (G j k) t i x := by
    intro k t i x
    by_cases hx : x ∈ atlas.domain i
    · simp only [fieldOf, if_pos hx, valueAt]
      rw [show (fun l => Y k l (toPlain (t, x)) - ∑ j, c j * G j k l (toPlain (t, x))) =
        (fun l => Y k l (toPlain (t, x))) - ∑ j, c j • fun l => G j k l (toPlain (t, x)) from
        funext fun l => by simp, map_sub, map_sum]
      simp only [map_smul]
    · simp [fieldOf, hx, FlatModel.smul_zero_end]
  funext t
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simpa [pairOf, Finset.sum_apply, Prod.fst_sum] using e 0 t i x
  · simpa [pairOf, Finset.sum_apply, Prod.snd_sum] using e μ.succ t i x

/-- The mean of a quadruple minus a combination of single modes. -/
theorem integral_cubeMean_residual {δ : ℝ} (hδ : 0 < δ) {Y : Quadruples}
    (hY : ∀ k l, IsDecaying δ (Y k l)) (hρ : ∀ δ, IsPath δ ρ) (h1 : ∫ t, ρ t = 1)
    (c : Fin 4 × Fin 3 → ℝ) (k : Fin 4) (l : Fin 3) :
    ∫ t, cubeMean (fun p => Y k l p - ∑ j, c j * singleMode ρ j k l p) t =
      (∫ t, cubeMean (Y k l) t) - c (k, l) := by
  obtain ⟨a, ha⟩ := (isPath_cubeMean hδ.le (hY k l)).decay 0
  obtain ⟨b, hb⟩ := (hρ δ).decay 0
  simp only [iteratedDeriv_zero] at ha hb
  have hs : IsDecaying δ fun p : WebIndexValue.SpaceTime => c (k, l) * ρ p.1 :=
    (hρ δ).isDecaying.clm_comp (c (k, l) • ContinuousLinearMap.id ℝ ℝ)
  have e : ∀ t, cubeMean (fun p => Y k l p - ∑ j, c j * singleMode ρ j k l p) t =
      cubeMean (Y k l) t - c (k, l) * ρ t := fun t => by
    have e1 : (fun p => Y k l p - ∑ j, c j * singleMode ρ j k l p) =
        fun p => Y k l p - c (k, l) * ρ p.1 := funext fun p => by simp [singleMode]
    rw [e1]
    refine (integral_sub (integrableOn_slice (hY k l) t) (integrableOn_slice hs t)).trans ?_
    exact congrArg _ (cubeMean_fst (fun s => c (k, l) * ρ s) t)
  rw [funext e, integral_sub
    (integrable_of_le_exp hδ (isPath_cubeMean hδ.le (hY k l)).smooth.continuous ha)
    ((integrable_of_le_exp hδ (hρ δ).smooth.continuous hb).const_mul _), integral_const_mul, h1,
    mul_one]

variable {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w)))

/-- The component quadruple of a solution: the operator sends it to that of the right side. -/
theorem exists_components_image {u y : ℝ → FramePair atlas}
    (hu : u ∈ cylinderSections bundle) (Y : Quadruples) (hy : y = pairOf Y)
    (h : AgreeOnCharts
      (linearizedOperator metric ([] : Perturbation atlas U w) L (fun _ => 0) u) y) :
    ∃ δ > 0, ∃ F : Quadruples, pairOf F = u ∧
      (∀ k l, IsDecaying δ (F k l) ∧ IsSlicePeriodic (F k l)) ∧ opOf F = Y := by
  obtain ⟨he, δ, hδ, -, hF⟩ := components_spec hu
  refine ⟨δ, hδ, _, he, hF, eq_of_agreeOnCharts fun t i x hx => ?_⟩
  have hop := agree_pairOf L (fun k l => (hF k l).1.contDiff) t i x hx
  rw [he] at hop
  have hr := h t i x hx
  rw [hy] at hr
  exact ⟨hop.1.symm.trans hr.1, hop.2.symm.trans hr.2⟩

/-- The constant trajectory at the product connection has index `-12`. -/
theorem hasIndex_product :
    HasIndex metric ([] : Perturbation atlas U w) L (fun _ => (0 : FrameOneForm atlas)) (-12) := by
  obtain ⟨ρ, hρ, h1⟩ := exists_bump
  let e : Fin 12 ≃ Fin 4 × Fin 3 := (finProdFinEquiv (m := 4) (n := 3)).symm
  have hz : pairOf (0 : Quadruples) = 0 := by
    funext t
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
      · simp [pairOf, fieldOf, valueAt]
        exact fun _ => map_zero ofEntries
  refine ⟨0, 12, Fin.elim0, fun j => pairOf (singleMode ρ (e j)), by norm_num,
    linearIndependent_empty_type, fun j => j.elim0, fun u hu h => ?_,
    fun j => pairOf_mem one_pos (singleMode_spec hρ 1 (e j)), fun y hy => ?_⟩
  · obtain ⟨δ, hδ, F, rfl, hF, hop⟩ := exists_components_image L hu 0 hz.symm h
    have : F = 0 := funext fun k => funext fun l => congrFun (eq_zero_of_cylinderOp_periodic hδ
      (fun j => hF j l) fun j p => congrFun (congrFun (congrFun hop j) l) p) k
    rw [this, hz]
    exact zero_mem _
  · obtain ⟨heq, δ, hδ, hδ', hY⟩ := components_spec hy
    set Y : Quadruples := fun k => component (slot y k) with hYdef
    have hsum : ∀ c : Fin 12 → ℝ, y - ∑ j, c j • pairOf (singleMode ρ (e j)) =
        pairOf fun k l p => Y k l p - ∑ j, c (e.symm j) * singleMode ρ j k l p := fun c => by
      rw [pairOf_sub_sum Y (fun j => c (e.symm j)) (singleMode ρ), heq]
      exact congrArg _ (Fintype.sum_equiv e _ _ fun j => by simp)
    have hiff : ∀ (r : ℝ → FramePair atlas) (s : ℝ → FramePair atlas),
        AgreeOnCharts (r + s) y ↔ AgreeOnCharts r (y - s) := fun r s =>
      forall_congr' fun t => forall_congr' fun i => forall₂_congr fun x _ =>
        and_congr eq_sub_iff_add_eq.symm eq_sub_iff_add_eq.symm
    refine ⟨fun j => ∫ t, cubeMean (Y (e j).1 (e j).2) t, ?_, fun c hc => ?_⟩
    · set R : Quadruples := fun k l p => Y k l p -
        ∑ j, (∫ t, cubeMean (Y j.1 j.2) t) * singleMode ρ j k l p with hR
      have hRs : ∀ k l, IsDecaying δ (R k l) ∧ IsSlicePeriodic (R k l) := fun k l => by
        refine ⟨?_, fun t x n => ?_⟩
        · have e1 : R k l = fun p => Y k l p - (∫ t, cubeMean (Y k l) t) * ρ p.1 :=
            funext fun p => by simp [hR, singleMode]
          rw [e1]
          exact (hY k l).1.sub ((hρ δ).isDecaying.clm_comp
            ((∫ t, cubeMean (Y k l) t) • ContinuousLinearMap.id ℝ ℝ))
        · have e2 : Y k l (t, x + fun i => (n i : ℝ)) = Y k l (t, x) := (hY k l).2 t x n
          simp only [hR, e2]
          rfl
      choose F hF hFe using fun l => exists_cylinderOp_eq_periodic hδ hδ'
        (fun k => hRs k l) fun k => by
          rw [hR, integral_cubeMean_residual hδ (fun a b => (hY a b).1) hρ h1
            (fun j => ∫ t, cubeMean (Y j.1 j.2) t) k l, sub_self]
      refine ⟨pairOf fun k l => F l k, pairOf_mem hδ fun k l => hF l k, (hiff _ _).2 ?_⟩
      rw [hsum]
      have hop : opOf (fun k l => F l k) = R :=
        funext fun k => funext fun l => funext (hFe l k)
      intro t i x hx
      have := agree_pairOf L (F := fun k l => F l k) (fun k l => (hF l k).1.contDiff) t i x hx
      rw [hop] at this
      simpa [hR] using this
    · obtain ⟨u, hu, ha⟩ := hc
      rw [hiff] at ha
      obtain ⟨δ', hδ'', F, -, hF, hop⟩ := exists_components_image L hu _ (hsum c) ha
      funext j
      have h0 := integral_cubeMean_cylinderOp hδ'' (fun k => hF k (e j).2) (e j).1
      rw [show cylinderOp (fun k => F k (e j).2) (e j).1 = _ from
        congrFun (congrFun hop (e j).1) (e j).2,
        integral_cubeMean_residual hδ (fun a b => (hY a b).1) hρ h1, sub_eq_zero] at h0
      simpa using h0.symm

/-- The index `-12` is the only one. -/
theorem hasIndex_product_iff {d : ℤ} :
    HasIndex metric ([] : Perturbation atlas U w) L (fun _ => (0 : FrameOneForm atlas)) d ↔
      d = -12 :=
  ⟨fun h => hasIndex_nil_unique metric L h (hasIndex_product L), fun h => h ▸ hasIndex_product L⟩

/-- The constant trajectory at the product connection is not regular. -/
theorem not_isRegular_product :
    ¬ IsRegular metric ([] : Perturbation atlas U w) L fun _ => (0 : FrameOneForm atlas) := by
  intro h
  obtain ⟨ρ, hρ, h1⟩ := exists_bump
  obtain ⟨u, hu, ha⟩ := h _ (pairOf_mem one_pos (singleMode_spec hρ 1 (0, 0)))
  obtain ⟨δ, hδ, F, -, hF, hop⟩ := exists_components_image L hu _ rfl ha
  have h0 := integral_cubeMean_cylinderOp hδ (fun k => hF k 0) 0
  rw [show cylinderOp (fun k => F k 0) 0 = singleMode ρ (0, 0) 0 0 from
    congrFun (congrFun hop 0) 0] at h0
  have e : singleMode ρ (0, 0) 0 0 = fun p => ρ p.1 := funext fun p => if_pos rfl
  rw [e, funext fun t => cubeMean_fst ρ t, h1] at h0
  exact one_ne_zero h0

end GaugeAnalysis.WebObstructed

end
