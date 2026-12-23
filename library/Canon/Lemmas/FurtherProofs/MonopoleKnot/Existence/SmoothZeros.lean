/-
Zeros of the equations of monopole trajectories with gauge fixing are smooth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothJet
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.EquationMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.SliceSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.Equation

/-!
# Smooth zeros

Near a path which is constant far out the equations of trajectories with gauge fixing are a map on
sections of class `L²_2`.  The zeros of this map are smooth solutions of the equations.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.equation_add_fixing_eq_zero`: the equations.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_equation_eq_zero`: smoothness.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter
open FurtherProofs.PropertyP (ConvergesLocally)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- Convergent sequences of functions. -/
private theorem convergesInMean_of_tendsto {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {f : ℕ → Lp V 2 μ} {g : Lp V 2 μ} (h : Tendsto f atTop (𝓝 g))
    {w : ℕ → X → V} (hw : ∀ n, f n =ᵐ[μ] w n) : ConvergesInMean 2 μ w g :=
  ConvergesInMean.congr ⟨fun n => Lp.memLp (f n), Lp.memLp g,
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h⟩ hw (ae_eq_refl _)

variable {D : SliceDatum} {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {C : Set (MonopoleFloer.Field D.Slice)} {b : ℝ → MonopoleFloer.Field D.Slice}
  {u v w : ℝ × D.Slice → PairSpace} {J K : D.spinc.pairs.secondJets}
  {F : D.spinc.pairs.secondJets → D.spinc.targets.jets}
  {B : D.spinc.pairs.secondJets →L[ℝ] D.spinc.targets.jets}

/-- **A tame perturbation** is a term of the equations on the whole cylinder. -/
theorem exists_neckTerm (hp : IsTame D.isLocalFrameOn D.field p) : ∃ N : D.spinc.NeckTerm,
    ∀ u x, D.equation p u x = D.spinc.equation u x + N.term N.weight u x := by
  let D' : SliceDatum := { D with perturbation := p, isTame := hp }
  exact ⟨(D'.family ℝ).neckTerm (), fun u x => congrArg (D.spinc.equation u x + ·)
    ((if_pos (mem_univ x)).trans (one_smul ℝ _)).symm⟩

/-- The left side of the equations is smooth. -/
theorem isSmooth_equation (hp : IsTame D.isLocalFrameOn D.field p)
    (hu : D.spinc.pairs.IsSmooth u) : D.spinc.targets.IsSmooth (D.equation p u) := by
  obtain ⟨N, hN⟩ := exists_neckTerm hp
  rw [funext (hN u)]
  exact (D.spinc.isSmooth_equation hu).add (N.isSmooth_term hu)

/-- Zeros of a map which is given by the equations with gauge fixing at `u`. -/
private theorem exists_isSecondJet_of_eq_zero (hp : IsTame D.isLocalFrameOn D.field p)
    (hu : D.spinc.pairs.IsSmooth u) (hF : Continuous F)
    (h : ∀ (K : D.spinc.pairs.secondJets) w, D.spinc.pairs.IsSecondJet K.1 w →
      D.spinc.targets.jetValue (F K) =ᵐ[D.metric.cylinder.volume]
        fun x => D.equation p (u + w) x + SpincBundle.fixing D.metric.cylinder u w x)
    (h0 : F K = 0) : ∃ w, D.spinc.pairs.IsSecondJet K.1 w := by
  obtain ⟨N, hN⟩ := exists_neckTerm hp
  have h0' : D.spinc.targets.jetValue (F K) =ᵐ[D.metric.cylinder.volume] 0 := by
    rw [h0, map_zero]
    exact Lp.coeFn_zero _ _ _
  obtain ⟨K', hK', hlim⟩ := mem_closure_iff_seq_limit.1 K.2
  choose w hw hKw using hK'
  let k (n : ℕ) : D.spinc.pairs.secondJets :=
    ⟨K' n, MetricBundle.mem_secondJets (hw n) (hKw n)⟩
  have hk : Tendsto k atTop (𝓝 K) := tendsto_subtype_rng.2 hlim
  have h1 : ConvergesInMean 2 D.metric.cylinder.volume w
      (D.spinc.pairs.jetValue (D.spinc.pairs.toJet K)) :=
    convergesInMean_of_tendsto (((D.spinc.pairs.jetValue ∘L D.spinc.pairs.toJet).continuous.tendsto
      K).comp hk) fun n => (hKw n).fst.fst_ae_eq
  have h2 : ConvergesInMean 2 D.metric.cylinder.volume (fun n => D.spinc.pairs.gradient (w n))
      (D.spinc.pairs.jetGradient (D.spinc.pairs.toJet K)) :=
    convergesInMean_of_tendsto (((D.spinc.pairs.jetGradient ∘L
      D.spinc.pairs.toJet).continuous.tendsto K).comp hk) fun n => (hKw n).fst.snd_ae_eq
  have h3 : ConvergesInMean 2 D.metric.cylinder.volume (fun n x => D.equation p (u + w n) x +
      SpincBundle.fixing D.metric.cylinder u (w n) x) 0 :=
    (convergesInMean_of_tendsto (((D.spinc.targets.jetValue.continuous.comp hF).tendsto K).comp hk)
      fun n => h (k n) (w n) (hKw n)).congr (fun n => ae_eq_refl _) h0'
  simp only [hN] at h3
  obtain ⟨w, hw, hKw⟩ := D.spinc.exists_isSmooth_of_tendsto (fun _ : Unit => N) (fun _ => 1) hu
    (η := 0) MetricBundle.isSmooth_zero (fun L hL => ⟨fun n => (hKw n).fst.isSmooth,
      h1.convergesLocally L hL, h2.convergesLocally L hL⟩)
        (by simpa [Pi.add_def] using h3.convergesLocally)
  exact ⟨w, hw.isSecondJet hKw⟩

/-- A path near which the equations are a map on sections is smooth. -/
theorem isSmooth_pathEquiv_add (hb : IsBasePath C b) (hJ : D.spinc.pairs.IsSecondJet J.1 v) :
    D.spinc.pairs.IsSmooth (D.pathEquiv (0, b) + v) :=
  (SliceDatum.isSmooth_pathEquiv.2 ((contMDiff_const (c := (0 : ℝ))).prodMk_space
    (hb.smooth.1.prodMk_space hb.smooth.2))).add hJ.fst.isSmooth

/-- The values of the map at smooth sections. -/
private theorem jetValue_add_ae_eq (hJ : D.spinc.pairs.IsSecondJet J.1 v)
    (hF : D.IsEquationMap b p F) (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B)
    (hK : D.spinc.pairs.IsSecondJet K.1 w) :
    D.spinc.targets.jetValue (F (J + K) + B K) =ᵐ[D.metric.cylinder.volume] fun x =>
      D.equation p (D.pathEquiv (0, b) + v + w) x +
        SpincBundle.fixing D.metric.cylinder (D.pathEquiv (0, b) + v) w x := by
  rw [map_add]
  refine (Lp.coeFn_add _ _).trans ((hF _ _ (hJ.add hK)).add (hB K w hK) |>.trans ?_)
  rw [add_assoc]
  rfl

/-- **The equations with gauge fixing** at smooth zeros. -/
theorem equation_add_fixing_eq_zero (hp : IsTame D.isLocalFrameOn D.field p) (hb : IsBasePath C b)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hF : D.IsEquationMap b p F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B) (h0 : F (J + K) + B K = 0)
    (hK : D.spinc.pairs.IsSecondJet K.1 w) (x : ℝ × D.Slice) :
    D.equation p (D.pathEquiv (0, b) + v + w) x +
      SpincBundle.fixing D.metric.cylinder (D.pathEquiv (0, b) + v) w x = 0 := by
  have hu := isSmooth_pathEquiv_add hb hJ
  refine MetricBundle.eqOn_of_ae_eq (F := D.spinc.targets) (g := fun _ => 0) isOpen_univ
    (fun x _ => ((isSmooth_equation hp (hu.add hK.fst.isSmooth)).add
      (SpincBundle.isSmooth_fixing hu hK.fst.isSmooth)).isSmoothAt x)
    (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x)
    (((jetValue_add_ae_eq hJ hF hB hK).symm.trans ?_).mono fun x hx _ => hx) (mem_univ x)
  rw [h0, map_zero]
  exact Lp.coeFn_zero _ _ _

/-- **Zeros are smooth.** -/
theorem exists_equation_eq_zero (hp : IsTame D.isLocalFrameOn D.field p) (hb : IsBasePath C b)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B) (h0 : F (J + K) + B K = 0) :
    ∃ w, D.spinc.pairs.IsSecondJet K.1 w ∧ D.equation p (D.pathEquiv (0, b) + v + w) = 0 := by
  obtain ⟨w, hK⟩ := exists_isSecondJet_of_eq_zero (F := fun K => F (J + K) + B K) hp
    (isSmooth_pathEquiv_add hb hJ)
    ((hF.continuous.comp (continuous_const.add continuous_id)).add B.continuous)
    (fun K w hK => jetValue_add_ae_eq hJ hF' hB hK) h0
  refine ⟨w, hK, funext fun x => ?_⟩
  -- the two parts have different components
  have h1 := equation_add_fixing_eq_zero hp hb hJ hF' hB h0 hK x
  have h2 : SpincBundle.fixing D.metric.cylinder (D.pathEquiv (0, b) + v) w x = 0 := by
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => Fin.cases ?_ (fun i => rfl) i) rfl)
    have h3 : (D.equation p (D.pathEquiv (0, b) + v + w) x).fst 0 = 0 := zero_add _
    exact (zero_add _).symm.trans ((congrArg (· + _) h3.symm).trans
      (congrArg (fun p => p.fst 0) h1))
  rwa [h2, add_zero] at h1

end FurtherProofs.MonopoleKnot.SliceDatum
