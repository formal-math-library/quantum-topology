/-
The parallel transport of a locally constant cocycle as an invariant of paths.
-/
import Canon.Lemmas.FloerAnalysis.CLS.PathPotential
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Transport along a locally constant cocycle

A cocycle of locally constant functions on an open cover, with values in an abelian group, is a
covering space with that group as fibre.  The shift of the fibre along the lift of a path is an
additive homotopy invariant of paths, and on a path inside one set of the cover it is the
difference of a potential of that set at the ends.

## Main results

* `GaugeAnalysis.exists_pathInvariant_of_cocycle`: the invariant and the potentials.
-/

noncomputable section

namespace GaugeAnalysis

open Set Filter Topology FloerAnalysis
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {G : Type*} [AddCommGroup G] {ι : Type*}
  {V : ι → Set X} {g : ι → ι → X → G}

/-- A locally constant cocycle is the core of a fibre bundle with discrete fibres. -/
def cocycleCore [TopologicalSpace G] [DiscreteTopology G] (hV : ∀ i, IsOpen (V i)) (ρ : X → ι)
    (hρ : ∀ x, x ∈ V (ρ x))
    (hloc : ∀ i j, IsLocallyConstant ((V i ∩ V j).domRestrict (g i j)))
    (hcomp : ∀ i j k, ∀ x ∈ V i ∩ V j ∩ V k, g j k x + g i j x = g i k x) :
    FiberBundleCore ι X G where
  baseSet := V
  isOpen_baseSet := hV
  indexAt := ρ
  mem_baseSet_at := hρ
  coordChange i j x a := a + g i j x
  coordChange_self i x hx a := by
    have h := hcomp i i i x ⟨⟨hx, hx⟩, hx⟩
    rw [add_eq_left.1 h, add_zero]
  continuousOn_coordChange i j := by
    refine continuous_snd.continuousOn.add
      ((continuousOn_iff_continuous_domRestrict.2 (hloc i j).continuous).comp
        continuous_fst.continuousOn fun p hp => hp.1)
  coordChange_comp i j k x hx a := by
    rw [add_assoc, add_comm (g i j x), hcomp i j k x hx]

/-- **Transport along a locally constant cocycle.**  A cocycle on an open cover, locally constant
on the overlaps, gives an additive homotopy invariant of paths together with a potential on each
set of the cover, the potentials differing on the overlaps by the cocycle. -/
theorem exists_pathInvariant_of_cocycle (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ V i)
    (hloc : ∀ i j, IsLocallyConstant ((V i ∩ V j).domRestrict (g i j)))
    (hcomp : ∀ i j k, ∀ x ∈ V i ∩ V j ∩ V k, g j k x + g i j x = g i k x) :
    ∃ (Θ : ∀ ⦃x y : X⦄, Path x y → G) (χ : ι → X → G), IsPathInvariant Θ ∧
      (∀ i j, ∀ x ∈ V i ∩ V j, χ j x = χ i x + g j i x) ∧
      ∀ i x y (p : Path x y), (∀ t, p t ∈ V i) → Θ p = χ i y - χ i x := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  choose ρ hρ using hcov
  set Z := cocycleCore hV ρ hρ hloc hcomp with hZ
  have cov : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap fun x => ⟨Z.localTrivAt x, Z.mem_localTrivAt_baseSet x⟩
  have hself : ∀ i, ∀ x ∈ V i, g i i x = 0 := fun i x hx =>
    add_eq_left.1 (hcomp i i i x ⟨⟨hx, hx⟩, hx⟩)
  have hswap : ∀ i j, ∀ x ∈ V i ∩ V j, g j i x = -g i j x := fun i j x hx => by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [hcomp i j i x ⟨hx, hx.1⟩, hself i x hx.1]
  -- the translations of the fibres
  set τ : G → Z.TotalSpace → Z.TotalSpace := fun a z => ⟨z.1, (show G from z.2) + a⟩ with hτ
  have hτc : ∀ a, Continuous (τ a) := fun a => continuous_iff_continuousAt.2 fun z => by
    refine (Z.localTriv (ρ z.1)).continuousAt_of_comp_left
      (show ContinuousAt (Z.proj ∘ τ a) z from Z.continuous_proj.continuousAt) (hρ z.1) ?_
    have h1 : ContinuousAt (fun w : Z.TotalSpace =>
        ((Z.localTriv (ρ z.1) w).1, (Z.localTriv (ρ z.1) w).2 + a)) z := by
      have h := (Z.localTriv (ρ z.1)).continuousAt
        ((Z.mem_localTriv_source (ρ z.1) z).2 (hρ z.1))
      exact (continuous_fst.continuousAt.comp h).prodMk
        ((continuous_snd.continuousAt.comp h).add continuousAt_const)
    refine h1.congr (Eventually.of_forall fun w => ?_)
    exact Prod.ext rfl (add_right_comm (G := G) w.2 (g (ρ w.1) (ρ z.1) w.1) a)
  set Θ : ∀ ⦃x y : X⦄, Path x y → G := fun x y p =>
    (cov.liftPath p.toContinuousMap ⟨x, (0 : G)⟩ p.source 1).2 with hΘ
  -- the value on a path is read on any lift
  have key : ∀ {x y : X} (p : Path x y) {Γ : I → Z.TotalSpace}, Continuous Γ →
      (∀ t, Z.proj (Γ t) = p t) → Θ p = (show G from (Γ 1).2) - (show G from (Γ 0).2) := by
    intro x y p Γ hΓ hp
    have e : (fun t => τ (-(show G from (Γ 0).2)) (Γ t)) =
        ⇑(cov.liftPath p.toContinuousMap ⟨x, (0 : G)⟩ p.source) := by
      refine (cov.eq_liftPath_iff _).2 ⟨(hτc _).comp hΓ, funext fun t => hp t, ?_⟩
      have h0 : (Γ 0).1 = x := (hp 0).trans p.source
      subst h0
      exact congrArg (Bundle.TotalSpace.mk (Γ 0).1) (add_neg_cancel (show G from (Γ 0).2))
    show (cov.liftPath p.toContinuousMap ⟨x, (0 : G)⟩ p.source 1).2 = _
    rw [← congrFun e 1, sub_eq_add_neg]
  refine ⟨Θ, fun i x => g i (ρ x) x, ⟨fun {x y z} p q => ?_, fun {x y p q} h => ?_⟩,
    fun i j x hx => ?_, fun i x y p hp => ?_⟩
  · obtain ⟨L, hL, hL0⟩ :=
      cov.exists_path_lifts p.toContinuousMap ⟨x, (0 : G)⟩ p.source
    obtain ⟨M, hM, hM0⟩ := cov.exists_path_lifts q.toContinuousMap (L 1)
      ((q.source.trans p.target.symm).trans (congrFun hL 1).symm)
    set P : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
    set Q : Path (L 1) (M 1) := ⟨M, hM0, rfl⟩
    rw [key (p.trans q) (P.trans Q).continuous fun t => ?_, key p L.continuous (congrFun hL),
      key q M.continuous (congrFun hM), Path.target, Path.source, hM0]
    · abel
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact congrFun hL _
      · exact congrFun hM _
  · exact congrArg (fun z : Z.TotalSpace => (show G from z.2))
      (cov.liftPath_apply_one_eq_of_homotopicRel
        (γ₀ := p.toContinuousMap) (γ₁ := q.toContinuousMap) h ⟨x, (0 : G)⟩ p.source q.source)
  · exact (hcomp j i (ρ x) x ⟨⟨hx.2, hx.1⟩, hρ x⟩).symm
  · refine key p (Γ := fun t => ⟨p t, g i (ρ (p t)) (p t)⟩) ?_ (fun t => rfl) |>.trans ?_
    · refine continuous_iff_continuousAt.2 fun t => (Z.localTriv i).continuousAt_of_comp_left
        (show ContinuousAt (fun t => p t) t from p.continuous.continuousAt) (hp t) ?_
      refine ContinuousAt.congr (f := fun s => (p s, (0 : G)))
        (p.continuous.continuousAt.prodMk continuousAt_const) (Eventually.of_forall fun s => ?_)
      refine Prod.ext rfl ?_
      show (0 : G) = g i (ρ (p s)) (p s) + g (ρ (p s)) i (p s)
      rw [hswap i _ _ ⟨hp s, hρ _⟩, add_neg_cancel]
    · show g i (ρ (p 1)) (p 1) - g i (ρ (p 0)) (p 0) = _
      rw [p.target, p.source]

end GaugeAnalysis
