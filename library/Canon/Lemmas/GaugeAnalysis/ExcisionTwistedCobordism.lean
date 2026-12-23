/-
The twisted four-torus as a cobordism with a regular instanton of index zero and sign one.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FourTorusIndex
import Canon.Lemmas.GaugeAnalysis.ExcisionTwistedTorus
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.Supplements.Excision.ProductChart

/-!
# A counted instanton on a cobordism with points

The four-torus, with the two-torus of the twisted bundle as surface dual to `w₂`, is a cobordism
from the manifold with no points to itself.  The product connection of the twisted bundle is an
instanton; between the Sobolev spaces its linearised operator is bijective, as no constant changes
sign, and it is complex linear once the 2-form is doubled.  So it has index zero and no other, is
regular, and is counted with the sign one.

## Main results

* `GaugeAnalysis.Excision.TwistedTorus.isInstantonSign_twisted`,
  `GaugeAnalysis.Excision.TwistedTorus.exists_isCounted_twisted`: the sign one.
-/

noncomputable section

namespace GaugeAnalysis.Excision.TwistedTorus

open scoped Manifold ContDiff Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.EmptyModel
open FarTopology.Excision FarTopology.Excision.FourTorus
open InstantonFloer.Admissible.TorusModel (so3)
open Supplements.Excision
open _root_.Manifold.FlatTorus (proj)
open EllipticTorus (divCurl partialAlong IsSobolevLimit existsUnique_divCurl_eq_sobolev)
open SingularInstanton (Border IsLinearOn relSign TransportSign)

attribute [local instance] isEmpty_emptyLink isEmpty_index

/-- The data of the manifold with no points. -/
abbrev baseTwisted :
    TwistedFloerData EmptyLink.emptyLink (⊥ : AddSubgroup (signClasses NoPoints)) :=
  emptyData ⊥

/-- The two-torus is a closed surface without boundary. -/
theorem _root_.Supplements.Excision.isSurface_dualTorus :
    Supplements.IsSurfaceLocus ∅ dualTorus := by
  refine ⟨_root_.Manifold.FlatTorus.isQuotientMap_proj.isClosed_preimage.1 ?_, ?_,
    fun _ h => h.2.elim⟩
  · rw [show proj ⁻¹' dualTorus = offFirstᶜ ∩ offSecondᶜ from
      ext fun x => ⟨notMem_off_of_proj_mem, fun h => ⟨x, h, rfl⟩⟩]
    exact (isOpen_off 0).isClosed_compl.inter (isOpen_off 1).isClosed_compl
  · rintro m ⟨hm, -⟩
    obtain ⟨z, -, rfl⟩ := id hm
    let σ : Coord 4 ≃ₗᵢ[ℝ] Coord 4 :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight (2 : Fin 4))
    have hz : σ (σ.symm z) = z := σ.apply_symm_apply z
    obtain ⟨φ, hφ, hmem, h⟩ := exists_mem_maximalAtlas_of_isLocalDiffeomorphAt
      (g := proj ∘ σ) (x := σ.symm z) (O := σ ⁻¹' Metric.ball z 1)
      (IsLocalDiffeomorphAt.comp (J := 𝓡 4) _ _
        (σ.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph (σ.symm z))
        (_root_.Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ _))
      (σ.continuous.continuousAt.preimage_mem_nhds
        (hz.symm ▸ Metric.ball_mem_nhds z one_pos)) (σ.symm z)
    rw [Function.comp_apply, hz] at hmem
    refine ⟨φ, hφ, hmem, fun y hy => ?_⟩
    obtain ⟨hy, he⟩ := h y hy
    have h1 : σ (φ y + σ.symm z) = σ (φ y) + z := by rw [map_add, hz]
    rw [mem_preimage, h1] at hy
    rw [Function.comp_apply, h1] at he
    exact (congrArg (· ∈ dualTorus) he.symm).to_iff.trans ((proj_mem_dualTorus_iff hm hy).trans
      (and_congr (add_eq_right (b := z 0)) (add_eq_right (b := z 1))))

/-- The four-torus with the two-torus as a cobordism without ends. -/
abbrev twistedCobordism : CobordismData baseTwisted baseTwisted noEnd noEnd (∅ : Set Torus)
    dualTorus (⊥ : AddSubgroup (signClasses Torus)) where
  atlas := torusAtlas
  isConical := torusCobordism.isConical
  isOriented := torusCobordism.isOriented
  isConvex := torusCobordism.isConvex
  metric := torusMetric
  leftEnd := emptyEnd _ ⟨_, .inl rfl⟩
  rightEnd := emptyEnd _ ⟨_, .inr rfl⟩
  isEndPair := torusCobordism.isEndPair
  isSurface := isSurface_dualTorus
  meetsInCurves := ⟨fun _ _ y => (no_point y).elim, fun _ _ y => (no_point y).elim⟩
  classes_left := torusCobordism.classes_left
  surjective_left := torusCobordism.surjective_left
  classes_right := torusCobordism.classes_right
  surjective_right := torusCobordism.surjective_right
  leftTerm := emptyTerm
  rightTerm := emptyTerm
  isInvariant_left := torusCobordism.isInvariant_left
  isInvariant_right := torusCobordism.isInvariant_right
  complexField := torusField
  hasField_left i := i.elim
  hasField_right i := i.elim

/-! ### Twisted components -/

/-- The three sign characters of the periods: the diagonal of the turns. -/
def axisSign (l : Fin 3) (n : Fin 4 → ℤ) : ℝ :=
  ![(-1 : ℝ) ^ n 1, (-1) ^ n 0, (-1) ^ (n 0 + n 1)] l

/-- An integral power of minus one is a sign. -/
theorem neg_one_zpow_cases (m : ℤ) : (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 := by
  rcases Int.even_or_odd m with h | h
  exacts [Or.inl h.neg_one_zpow, Or.inr h.neg_one_zpow]

/-- Each is a sign character and takes the value minus one. -/
theorem isSignCharacter_axisSign (l : Fin 3) : IsSignCharacter (axisSign l) := by
  have h : (-1 : ℝ) ≠ 0 := by norm_num
  refine ⟨fun m n => ?_, fun n => ?_, ⟨![1, 1, 0, 0] - if l = 2 then ![1, 0, 0, 0] else 0, ?_⟩⟩
  · fin_cases l <;> simp [axisSign, zpow_add₀ h]
    ring
  · fin_cases l <;> exact neg_one_zpow_cases _
  · fin_cases l <;> simp [axisSign]

/-- Quadruples of triples that change by the turns under the periods. -/
def IsTwistedTriple (F : Components) : Prop :=
  ∀ l, IsTwisted (axisSign l) fun k x => F k x l

/-- Their components are smooth. -/
theorem IsTwistedTriple.contDiff {F : Components} (hF : IsTwistedTriple F) (k : Fin 4) :
    ContDiff ℝ ∞ (F k) :=
  contDiff_pi.2 fun l => (hF l k).1

/-- A turn acts on triples by its signs. -/
theorem turn_mul_ofTriple_mul (n : Fin 4 → ℤ) (a : Fin 3 → ℝ) :
    turn (n 0) (n 1) * ofTriple a * turn (n 0) (n 1) = ofTriple fun l => axisSign l n * a l := by
  have e : ∀ (p : ℤ) (x : ℝ), (-1 : ℝ) ^ p * ((-1) ^ p * x) = x := fun p x => by
    rw [← mul_assoc, ← mul_zpow]
    norm_num
  rw [ofTriple_apply, ofTriple_apply, so3, so3, turn, ofMatrix, ofMatrix, ofMatrix, ← map_mul,
    ← map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisSign, Matrix.mul_apply, Fin.sum_univ_three, zpow_add₀ (show (-1 : ℝ) ≠ 0 by norm_num)]
  all_goals
    rcases neg_one_zpow_cases (n 0) with h0 | h0 <;>
      rcases neg_one_zpow_cases (n 1) with h1 | h1 <;> simp [h0, h1]

/-- Twisted quadruples of triples. -/
abbrev twisted : Set Components := {F | IsTwistedTriple F}

/-- Their sums. -/
theorem add_mem_twisted {F G : Components} (hF : F ∈ twisted) (hG : G ∈ twisted) :
    F + G ∈ twisted :=
  fun l k => ⟨(hF l k).1.add (hG l k).1, fun x n => by
    simp only [Pi.add_apply, (hF l k).2 x n, (hG l k).2 x n]
    ring⟩

/-- The operator acts on each coordinate of a triple. -/
theorem divCurl_apply {F : Components} (hF : ∀ k, Differentiable ℝ (F k)) (k : Fin 4)
    (x : Fin 4 → ℝ) (l : Fin 3) : divCurl F k x l = divCurl (fun j y => F j y l) k x := by
  have e : ∀ i j, partialAlong i (fun y => F j y l) x = partialAlong i (F j) x l := fun i j => by
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l).hasFDerivAt.comp x
      (hF j x).hasFDerivAt).fderiv
    show fderiv ℝ (fun y => F j y l) x _ = _
    erw [h]
    rfl
  fin_cases k <;> simp [divCurl, e]

/-- The operator keeps twisted quadruples. -/
theorem divCurl_mem_twisted {F : Components} (hF : F ∈ twisted) : divCurl F ∈ twisted := by
  have hd : ∀ k, Differentiable ℝ (F k) := fun k =>
    (IsTwistedTriple.contDiff hF k).differentiable (by simp)
  intro l k
  have hp := fun i j => EllipticTorus.contDiff_partialAlong (hF l j).1 i
  simp only [divCurl_apply hd]
  refine ⟨by fin_cases k <;> simp [divCurl] <;> fun_prop, fun x n => ?_⟩
  have h1 := divCurl_affine (fun k => (hF l k).1) 1 1 (fun i => (n i : ℝ)) k x
  have h2 := divCurl_affine (fun k => (hF l k).1) (axisSign l n) 1 0 k x
  simp only [one_smul, one_mul, mul_one, add_zero, (hF l _).2] at h1 h2
  rw [← h1, h2]

/-! ### Forms of the twisted bundle -/

/-- Components in the orbifold frames of a section of the adjoint of the twisted bundle. -/
def IsField (f : torusAtlas.Index → Coord 4 → End3) : Prop :=
  twistedBundle.IsZeroForm f

open Classical in
/-- Every section has twisted components. -/
theorem exists_components {f : torusAtlas.Index → Coord 4 → End3} (hf : IsField f) :
    ∃ F : (Fin 4 → ℝ) → Fin 3 → ℝ,
      (∀ l, ContDiff ℝ ∞ (fun x => F x l) ∧
        ∀ (x : Fin 4 → ℝ) (n : Fin 4 → ℤ), F (x + fun i => (n i : ℝ)) l = axisSign l n * F x l) ∧
      f = fun i z => if z ∈ torusAtlas.domain i then ofTriple (F z.ofLp) else 0 := by
  let e := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  have move : ∀ (c c' z : Coord 4) (n : Fin 4 → ℤ), z ∈ Metric.ball c (1 / 4) →
      z + e (fun k => (n k : ℝ)) ∈ Metric.ball c' (1 / 4) →
        f c' (z + e fun k => (n k : ℝ)) = turn (n 0) (n 1) * f c z * turn (n 0) (n 1) := by
    intro c c' z n hz hz'
    set p : Coord 4 := e fun k => (n k : ℝ)
    have hl : torusAtlas.IsLift c c'
        (Metric.ball c (1 / 4) ∩ (fun z => z + p) ⁻¹' Metric.ball c' (1 / 4)) (fun z => z + p) :=
      ⟨Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (by fun_prop)), inter_subset_left,
        fun _ hz => hz.2, by fun_prop, fun r _ => Manifold.FlatTorus.proj_eq_proj_iff.2 fun k =>
          ⟨-n k, by simp [p, e]⟩⟩
    have h := hf.2.2.2 c c' _ _ hl z ⟨hz, hz'⟩ (isFree_empty _)
    have ht : twistedBundle.transition c c' z (z + p) = turn (n 0) (n 1) := by
      show frameTurn (z + p) * frameTurn z = _
      have hp : ∀ k, (z + p) k = z k + n k := fun k => by simp [p, e]
      rw [frameTurn, frameTurn, hp, hp, Int.floor_add_intCast, Int.floor_add_intCast, turn_mul,
        show ⌊z 0⌋ + n 0 + ⌊z 0⌋ = n 0 + (⌊z 0⌋ + ⌊z 0⌋) by ring,
        show ⌊z 1⌋ + n 1 + ⌊z 1⌋ = n 1 + (⌊z 1⌋ + ⌊z 1⌋) by ring, ← turn_mul, ← turn_mul,
        turn_mul_self, mul_one]
    rw [ht] at h
    calc f c' (z + p) = f c' (z + p) * (turn (n 0) (n 1) * turn (n 0) (n 1)) := by
          rw [turn_mul_self, mul_one]
      _ = _ := by rw [← mul_assoc, h]
  have hG : ∀ (c z : Coord 4), z ∈ Metric.ball c (1 / 4) → f z z = f c z := fun c z hz => by
    have he : e (fun k => ((0 : Fin 4 → ℤ) k : ℝ)) = 0 := by
      simp only [Pi.zero_apply, Int.cast_zero]
      exact map_zero e
    have h := move c z z 0 hz (by rw [he]; simp)
    rw [he] at h
    simpa [turn_zero] using h
  refine ⟨fun x => toTriple (f (e x) (e x)), fun l => ⟨?_, fun x n => ?_⟩, ?_⟩
  · refine ContDiff.comp ?_ e.contDiff (g := fun z : Coord 4 => toTriple (f z z) l)
    refine contDiff_iff_contDiffAt.2 fun c => ?_
    refine ContDiffAt.congr_of_eventuallyEq (f := fun z => toTriple (f c z) l)
      (((ContinuousLinearMap.proj l).comp toTriple).contDiff.contDiffAt.comp c
        ((hf.1 c).contDiffAt (Metric.ball_mem_nhds c (by norm_num)))) ?_
    filter_upwards [Metric.ball_mem_nhds c (show (0 : ℝ) < 1 / 4 by norm_num)] with z hz
    rw [hG c z hz]
  · have h := move (e x) (e (x + fun k => (n k : ℝ))) (e x) n (Metric.mem_ball_self (by norm_num))
      (by rw [← map_add]; exact Metric.mem_ball_self (by norm_num))
    rw [← map_add, ← ofTriple_toTriple (hf.2.2.1 (e x) (e x)), turn_mul_ofTriple_mul] at h
    show toTriple (f _ _) l = _
    rw [h, toTriple_ofTriple]
  · funext c z
    by_cases hz : z ∈ torusAtlas.domain c
    · rw [if_pos hz]
      show f c z = ofTriple (toTriple (f z z))
      rw [hG c z hz, ofTriple_toTriple (hf.2.2.1 c z)]
    · rw [if_neg hz, hf.2.1 c z hz]

/-- Twisted components transform with the changes of charts. -/
theorem apply_lift_twisted {F : (Fin 4 → ℝ) → Fin 3 → ℝ}
    (hF : ∀ l (x : Fin 4 → ℝ) (n : Fin 4 → ℤ), F (x + fun i => (n i : ℝ)) l = axisSign l n * F x l)
    {i j : torusAtlas.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : torusAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    ofTriple (F (ψ r).ofLp) * twistedBundle.transition i j r (ψ r) =
      twistedBundle.transition i j r (ψ r) * ofTriple (F r.ofLp) := by
  obtain ⟨n, hk, hn⟩ := eventually_transition hl hr
  have ht : twistedBundle.transition i j r (ψ r) = turn (n 0) (n 1) := hn.self_of_nhds
  rw [ht,
    show (ψ r).ofLp = r.ofLp + fun k => (n k : ℝ) from funext hk,
    show F (r.ofLp + fun k => (n k : ℝ)) = _ from funext fun l => hF l _ n,
    ← turn_mul_ofTriple_mul, mul_assoc, turn_mul_self, mul_one]

/-- Twisted components give a 1-form. -/
theorem isOneForm_twisted {F : Components} (hF : IsTwistedTriple F) :
    twistedBundle.IsOneForm (formOf F) := by
  refine ⟨fun i μ => (contDiff_ofLp (hF.contDiff μ)).contDiffOn.congr fun z hz => if_pos hz,
    fun i z hz => funext fun μ => if_neg hz, fun i z μ => ?_, fun i j U ψ hl r hr _ μ => ?_⟩
  · dsimp [formOf]
    split_ifs
    exacts [star_ofTriple _, by rw [star_zero_end, neg_zero]]
  · have h1 : r ∈ torusAtlas.domain i := hl.2.1 hr
    have h2 : ψ r ∈ torusAtlas.domain j := hl.2.2.1 hr
    simpa [formOf, jacobian_lift hl hr, Matrix.one_apply, h1, h2, zero_smul_end]
      using apply_lift_twisted (fun l => (hF l μ).2) hl hr

/-- Every 1-form has twisted components. -/
theorem exists_formOf_twisted {u : FrameOneForm torusAtlas} (hu : twistedBundle.IsOneForm u) :
    ∃ F, IsTwistedTriple F ∧ u = formOf F := by
  obtain ⟨hs, hz, ha, ht⟩ := hu
  have h : ∀ μ, IsField fun i z => u i z μ := fun μ =>
    ⟨fun i => hs i μ, fun i z h => congrFun (hz i z h) μ, fun i z => ha i z μ,
      fun i j U ψ hl r hr hf => by
        simpa [jacobian_lift hl hr, Matrix.one_apply, zero_smul_end]
          using ht i j U ψ hl r hr hf μ⟩
  choose F hF e using fun μ => exists_components (h μ)
  exact ⟨F, fun l μ => hF μ l, funext fun i => funext fun z => funext fun μ =>
    congrFun (congrFun (e μ) i) z⟩

/-- Twisted components give a section and a self-dual 2-form. -/
theorem valueOf_spec_twisted {g : Components} (hg : IsTwistedTriple g) :
    twistedBundle.IsZeroForm (valueOf g).1 ∧ twistedBundle.IsTwoForm (valueOf g).2 ∧
      ∀ i, ∀ z ∈ torusAtlas.domain i, ∀ μ ν,
        selfDual torusMetric (valueOf g).2 i z μ ν = (valueOf g).2 i z μ ν := by
  refine ⟨⟨fun i => (contDiff_ofLp (hg.contDiff 0)).contDiffOn.congr fun z hz => if_pos hz,
      fun i z hz => if_neg hz, fun i z => ?_, fun i j U ψ hl r hr _ => ?_⟩,
    ⟨fun i μ ν => ?_, fun i z hz => funext fun μ => funext fun ν => if_neg hz,
      fun i z μ ν => ?_, fun i z μ ν => ?_, fun i j U ψ hl r hr _ μ ν => ?_⟩,
    fun i z hz μ ν => ?_⟩
  · dsimp [valueOf]
    split_ifs
    exacts [star_ofTriple _, by rw [star_zero_end, neg_zero]]
  · have h1 : r ∈ torusAtlas.domain i := hl.2.1 hr
    have h2 : ψ r ∈ torusAtlas.domain j := hl.2.2.1 hr
    simpa [valueOf, h1, h2] using apply_lift_twisted (fun l => (hg l 0).2) hl hr
  · refine ((contDiff_ofLp (f := fun x => sdMatrix (g 1 x) (g 2 x) (g 3 x) μ ν)
      ?_).contDiffOn).congr fun z hz => if_pos hz
    fin_cases μ <;> fin_cases ν <;> simp [sdMatrix] <;>
      first
        | exact contDiff_const
        | exact hg.contDiff _
        | exact (hg.contDiff _).neg
  · dsimp [valueOf]
    split_ifs
    exacts [star_ofTriple _, by rw [star_zero_end, neg_zero]]
  · dsimp [valueOf]
    split_ifs
    exacts [by rw [sdMatrix_swap, map_neg], neg_zero.symm]
  · have h1 : r ∈ torusAtlas.domain i := hl.2.1 hr
    have h2 : ψ r ∈ torusAtlas.domain j := hl.2.2.1 hr
    have h := apply_lift_twisted (F := fun x => sdMatrix (g 1 x) (g 2 x) (g 3 x) μ ν)
      (fun l x n => by fin_cases μ <;> fin_cases ν <;> simp [sdMatrix, (hg l _).2 x n]) hl hr
    simpa [valueOf, jacobian_lift hl hr, Matrix.one_apply, h1, h2, zero_smul_end] using h
  · rw [selfDual_matrix _ _ _ fun a b => by
      simp only [valueOf, LinearMap.coe_mk, AddHom.coe_mk, if_pos hz]
      rw [sdMatrix_swap, map_neg]]
    simp only [valueOf, LinearMap.coe_mk, AddHom.coe_mk, if_pos hz, ofTriple_sdMatrix]
    fin_cases μ <;> fin_cases ν <;> simp [sdMatrix] <;> module

/-- Every such pair has twisted components. -/
theorem exists_valueOf_twisted {v : FrameZeroForm torusAtlas × FrameTwoForm torusAtlas}
    (h0 : twistedBundle.IsZeroForm v.1) (h2 : twistedBundle.IsTwoForm v.2)
    (hsd : ∀ i, ∀ z ∈ torusAtlas.domain i, ∀ μ ν,
      selfDual torusMetric v.2 i z μ ν = v.2 i z μ ν) :
    ∃ g, IsTwistedTriple g ∧ v = valueOf g := by
  obtain ⟨h2s, h2z, h2a, h2n, h2t⟩ := h2
  have h : ∀ k : Fin 4, IsField fun i z => ![v.1 i z, v.2 i z 0 1, v.2 i z 0 2, v.2 i z 0 3] k := by
    have two : ∀ a, IsField fun i z => v.2 i z 0 a := fun a =>
      ⟨fun i => h2s i 0 a, fun i z hz => congrFun (congrFun (h2z i z hz) 0) a,
        fun i z => h2a i z 0 a, fun i j U ψ hl r hr hf => by
          simpa [jacobian_lift hl hr, Matrix.one_apply, zero_smul_end]
            using h2t i j U ψ hl r hr hf 0 a⟩
    intro k
    fin_cases k
    exacts [h0, two 1, two 2, two 3]
  choose g hg e using fun k => exists_components (h k)
  refine ⟨g, fun l k => hg k l, Prod.ext (funext fun i => funext fun z => ?_)
    (funext fun i => funext fun z => funext fun μ => funext fun ν => ?_)⟩
  · simpa [valueOf] using congrFun (congrFun (e 0) i) z
  · by_cases hz : z ∈ torusAtlas.domain i
    · have e' := fun k => congrFun (congrFun (e k) i) z
      simp only [if_pos hz] at e'
      have t := fun a b => (hsd i z hz a b).symm.trans (selfDual_matrix v.2 i z (h2n i z) a b)
      simp only [valueOf, LinearMap.coe_mk, AddHom.coe_mk, if_pos hz, ofTriple_sdMatrix, ← e']
      exact (t μ ν).trans (congr (congr (congr (congr (congrArg sdMatrix (t 0 1).symm)
        (t 0 2).symm) (t 0 3).symm) rfl) rfl)
    · simp [valueOf, hz, h2z i z hz]

/-! ### Sobolev spaces -/

section Spaces

variable (ε : ℝ)

/-- The variations are the 1-forms with twisted components in `L²₅`. -/
theorem variations_twisted :
    twistedCobordism.variations twistedConnection ε =
      formOf '' {F | IsSobolevLimit 5 twisted F} :=
  weightedForms_eq _ _ ε (fun _ hF => hF.contDiff) (fun _ => isOneForm_twisted)
    fun _ => exists_formOf_twisted

/-- The values are the pairs with twisted components in `L²₄`. -/
theorem values_twisted :
    twistedCobordism.values twistedConnection ε = valueOf '' {g | IsSobolevLimit 4 twisted g} :=
  weightedValues_eq _ _ ε (fun _ hg => hg.contDiff) (fun _ => valueOf_spec_twisted)
    fun _ => exists_valueOf_twisted

end Spaces

/-- Twisted components in `L²₅` give 1-forms of class `C¹`. -/
theorem isC1_twisted {F : Components} (hF : IsSobolevLimit 5 twisted F) :
    IsC1 twistedBundle (formOf F) :=
  isC1_of_mem_weightedForms ((variations_twisted 0).superset ⟨F, hF, rfl⟩)

/-- Every twisted quadruple in `L²₄` is the image of exactly one in `L²₅`. -/
theorem existsUnique_divCurl_triple {g : Components} (hg : IsSobolevLimit 4 twisted g) :
    ∃! F, IsSobolevLimit 5 twisted F ∧ divCurl F = g := by
  let π (l : Fin 3) : (Fin 4 → Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.pi fun k =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l).comp
        (ContinuousLinearMap.proj k)
  let ι (l : Fin 3) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun k =>
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) l).comp (ContinuousLinearMap.proj k)
  have hπ {k : ℕ} {F : Components} (hF : IsSobolevLimit k twisted F) (l : Fin 3) :
      IsSobolevLimit k {F | IsTwisted (axisSign l) F} fun k x => F k x l :=
    IsSobolevLimit.map (S := twisted) (fun _ h => h.contDiff) (π l) (fun _ h => h l) hF
  have hι {k : ℕ} {l : Fin 3} {F : Fin 4 → (Fin 4 → ℝ) → ℝ}
      (hF : IsSobolevLimit k {F | IsTwisted (axisSign l) F} F) :
      IsSobolevLimit k twisted fun k x => ι l (fun j => F j x) k :=
    IsSobolevLimit.map (fun _ h k => (h k).1) (ι l) (fun F h m => by
      have e : (fun k x => ι l (fun j => F j x) k m) = fun k x => if m = l then F k x else 0 :=
        funext fun k => funext fun x => by simp [ι, Pi.single_apply]
      rw [e]
      split_ifs with hm
      · exact hm ▸ h
      · exact fun k => ⟨contDiff_const, fun x n => (mul_zero _).symm⟩) hF
  choose F hF hu using fun l =>
    existsUnique_divCurl_eq_sobolev (isSignCharacter_axisSign l) (hπ hg l)
  have hG : IsSobolevLimit 5 twisted fun k x l => F l k x := by
    have h := IsSobolevLimit.add (fun _ h => h.contDiff) (fun _ hF _ hG => add_mem_twisted hF hG)
      (IsSobolevLimit.add (fun _ h => h.contDiff) (fun _ hF _ hG => add_mem_twisted hF hG)
        (hι (hF 0).1) (hι (hF 1).1)) (hι (hF 2).1)
    refine (congrArg (IsSobolevLimit 5 twisted)
      (funext fun k => funext fun x => funext fun l => ?_)).mp h
    fin_cases l <;> simp [ι]
  refine ⟨fun k x l => F l k x, ⟨hG, funext fun k => funext fun x => funext fun l => ?_⟩,
    fun G ⟨hG, eG⟩ => funext fun k => funext fun x => funext fun l => ?_⟩
  · rw [divCurl_apply (F := fun k x l => F l k x) (differentiable_of_isC1 (isC1_twisted hG))]
    exact congrFun (congrFun (hF l).2 k) x
  · have e : ∀ j y, _ = g j y l := fun j y =>
      (divCurl_apply (differentiable_of_isC1 (isC1_twisted hG)) j y l).symm.trans (by rw [eG])
    exact congrFun (congrFun (hu l (fun j y => G j y l)
      ⟨hπ hG l, funext fun j => funext fun y => e j y⟩) k) x

/-! ### The operators -/

variable (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) (ε : ℝ)

/-- The linearised operator is the divergence with half the self-dual curl. -/
theorem linearised_twisted {F : Components} (hF : IsSobolevLimit 5 twisted F) :
    twistedCobordism.linearised α β twistedConnection (formOf F) =
      valueOf fun k x => halfMap (fun j => divCurl F j x) k := by
  rw [ClosedCobordism.linearised_eq twistedCobordism α β twistedConnection (isC1_twisted hF)]
  exact operator_formOf (differentiable_of_isC1 (isC1_twisted hF))

/-- It maps the variations into the values. -/
theorem mapsTo_twisted : MapsTo (twistedCobordism.linearised α β twistedConnection)
    (twistedCobordism.variations twistedConnection ε)
    (twistedCobordism.values twistedConnection ε) := fun u hu => by
  obtain ⟨F, hF, rfl⟩ := (variations_twisted ε).subset hu
  rw [linearised_twisted α β hF]
  refine (values_twisted ε).superset ⟨_, IsSobolevLimit.map (S := twisted) (fun _ h => h.contDiff)
    halfMap (fun F hF l k => ?_) (IsSobolevLimit.divCurl (fun _ h => h.contDiff)
      (fun _ => divCurl_mem_twisted) (differentiable_of_isC1 (isC1_twisted hF)) hF), rfl⟩
  exact ⟨contDiff_const.mul (hF l k).1, fun x n => (congrArg ((if k = 0 then (1 : ℝ) else 2⁻¹) * ·)
    ((hF l k).2 x n)).trans (mul_left_comm _ _ _)⟩

/-- The complex structure on quadruples: pairs `(0, 1)` and `(2, 3)`. -/
def tripleI (F : Components) : Components :=
  ![fun x => -F 1 x, F 0, fun x => -F 3 x, F 2]

/-- The operator commutes with it. -/
theorem divCurl_tripleI (F : Components) : divCurl (tripleI F) = tripleI (divCurl F) := by
  have hn : ∀ i j x, partialAlong i (fun y => -F j y) x = -partialAlong i (F j) x := fun i j x => by
    simp [partialAlong, fderiv_fun_neg]
  funext k x
  fin_cases k <;> simp [tripleI, divCurl, hn] <;> abel

/-- Its square is minus one. -/
theorem tripleI_tripleI (F : Components) : tripleI (tripleI F) = -F := by
  funext k x
  fin_cases k <;> simp [tripleI]

/-- The complex structure of the torus on forms. -/
theorem oneFormI_formOf (F : Components) : torusField.oneFormI (formOf F) = formOf (tripleI F) := by
  funext i z μ
  obtain ⟨o0, o1, o2, o3⟩ := FlatChart.oneFormI_flat (J := torusField) (i := i) (y := z) rfl
    (formOf F)
  by_cases hz : z ∈ torusAtlas.domain i <;>
    fin_cases μ <;> simp [o0, o1, o2, o3] <;> simp [formOf, tripleI, hz]

/-- The complex structure of the torus on values. -/
theorem valueI_valueOf (g : Components) : torusField.valueI (valueOf g) = valueOf (tripleI g) := by
  refine Prod.ext (funext fun i => funext fun z => ?_)
    (funext fun i => funext fun z => funext fun μ => funext fun ν => ?_)
  · rw [(FlatChart.valueI_flat (J := torusField) (i := i) (z := z) rfl rfl (valueOf g)).1]
    by_cases hz : z ∈ torusAtlas.domain i
    · simp [valueOf, tripleI, hz, sdMatrix]
      module
    · simp [valueOf, hz]
  · simp only [ComplexField.valueI, torusMetric, torusField, Fin.sum_univ_four, Matrix.mul_one,
      Matrix.transpose_apply]
    by_cases hz : z ∈ torusAtlas.domain i
    · simp only [valueOf, LinearMap.coe_mk, AddHom.coe_mk, if_pos hz, ofTriple_sdMatrix]
      fin_cases μ <;> fin_cases ν <;>
        simp [FlatChart.flatJ, sdMatrix, tripleI, zero_smul_end, smul_zero_end] <;> module
    · simp [valueOf, hz, smul_zero_end]

/-- Twisted quadruples are closed under the complex structure. -/
theorem isTwistedTriple_tripleI {F : Components} (hF : IsTwistedTriple F) :
    IsTwistedTriple (tripleI F) := fun l k => by
  fin_cases k
  exacts [⟨(hF l 1).1.neg, fun x n => by simp [tripleI, (hF l 1).2 x n]⟩,
    ⟨(hF l 0).1, (hF l 0).2⟩,
    ⟨(hF l 3).1.neg, fun x n => by simp [tripleI, (hF l 3).2 x n]⟩, ⟨(hF l 2).1, (hF l 2).2⟩]

/-- So are their limits. -/
theorem isSobolevLimit_tripleI {k : ℕ} {F : Components} (hF : IsSobolevLimit k twisted F) :
    IsSobolevLimit k twisted (tripleI F) := by
  let p (j : Fin 4) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 3 → ℝ) j
  let T := ContinuousLinearMap.pi ![-p 1, p 0, -p 3, p 2]
  have e (G : Components) : (fun μ x => T (fun ν => G ν x) μ) = tripleI G :=
    funext fun μ => funext fun x => by fin_cases μ <;> simp [T, p, tripleI]
  exact e F ▸ IsSobolevLimit.map (S := twisted) (fun _ h => h.contDiff) T
    (fun G hG => (e G).symm ▸ isTwistedTriple_tripleI hG) hF

/-- Doubling the 2-form doubles the last three components. -/
theorem doubled_valueOf (g : Components) :
    CobordismData.deformed.doubled (valueOf fun k x => halfMap (fun j => g j x) k) = valueOf g := by
  refine Prod.ext (funext fun i => funext fun z => ?_)
    (funext fun i => funext fun z => funext fun μ => funext fun ν => ?_)
  · by_cases hz : z ∈ torusAtlas.domain i <;>
      simp [CobordismData.deformed.doubled, valueOf, hz, halfMap]
  · by_cases hz : z ∈ torusAtlas.domain i
    · simp only [CobordismData.deformed.doubled, valueOf, LinearMap.coe_mk, AddHom.coe_mk, hz,
        if_true, Pi.smul_apply, ← map_smul]
      congr 1
      fin_cases μ <;> fin_cases ν <;> simp [sdMatrix, halfMap]
    · simp [CobordismData.deformed.doubled, valueOf, hz, smul_zero_end]

/-- With the 2-form doubled the operator is complex linear, so the deformed operator is the
divergence with the self-dual curl whatever the switch. -/
theorem deformed_twisted {F : Components} (hF : IsSobolevLimit 5 twisted F) (s : Torus → ℝ) :
    twistedCobordism.deformed α β twistedConnection s (formOf F) = valueOf (divCurl F) := by
  have e₁ : CobordismData.deformed.doubled
      (twistedCobordism.linearised α β twistedConnection (formOf F)) = valueOf (divCurl F) := by
    rw [linearised_twisted α β hF, doubled_valueOf]
  have e₂ : twistedCobordism.complexField.valueI (CobordismData.deformed.doubled
      (twistedCobordism.linearised α β twistedConnection
        (twistedCobordism.complexField.oneFormI (formOf F)))) = -valueOf (divCurl F) := by
    show torusField.valueI (CobordismData.deformed.doubled (twistedCobordism.linearised α β
      twistedConnection (torusField.oneFormI (formOf F)))) = _
    rw [oneFormI_formOf, linearised_twisted α β (isSobolevLimit_tripleI hF), doubled_valueOf,
      valueI_valueOf, divCurl_tripleI, tripleI_tripleI, map_neg]
  refine Prod.ext ?_ ?_
  · funext i z
    simp only [CobordismData.deformed, e₁, e₂, Prod.fst_neg, Pi.neg_apply]
    module
  · funext i z μ ν
    simp only [CobordismData.deformed, e₁, e₂, Prod.snd_neg, Pi.neg_apply]
    module

/-- An operator that agrees with a linear one on its subspace is linear there. -/
theorem isLinearOn_congr {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {D D' : U → T} {U0 : Set U} {T0 : Set T} (h : ∀ u ∈ U0, D u = D' u)
    (hl : IsLinearOn D' U0 T0) : IsLinearOn D U0 T0 := by
  obtain ⟨⟨E, hE, hD⟩, hT⟩ := hl
  have e : (fun u : E => D (u : U)) = fun u : E => D' (u : U) :=
    funext fun u => h _ (hE.subset u.2)
  exact ⟨⟨E, hE, e.symm ▸ hD⟩, hT⟩

/-- With the 2-form doubled, a linear operator is linear. -/
theorem isLinearOn_doubled {U : Type*} [AddCommGroup U] [Module ℝ U]
    {D : U → FrameZeroForm torusAtlas × FrameTwoForm torusAtlas} {U0 : Set U}
    {T0 : Set (FrameZeroForm torusAtlas × FrameTwoForm torusAtlas)} (hl : IsLinearOn D U0 T0) :
    IsLinearOn (fun u => CobordismData.deformed.doubled (D u)) U0 T0 := by
  obtain ⟨⟨E, hE, hD⟩, hT⟩ := hl
  exact ⟨⟨E, hE, fun u v => (congrArg _ (hD.map_add u v)).trans (Prod.ext rfl
      (smul_add (2 : ℝ) (D u).2 (D v).2)),
    fun r u => (congrArg _ (hD.map_smul r u)).trans (Prod.ext rfl
      (smul_comm (2 : ℝ) r (D u).2))⟩, hT⟩

/-- The solutions of an extended equation depend on the operator only on the admitted unknowns. -/
theorem solve_congr {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {D D' : U → T} {U0 : Set U} (h : ∀ u ∈ U0, D u = D' u) {m n : ℕ} {ψ : Fin m → T}
    {Q : U → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} :
    Border.solve D U0 ψ Q M = Border.solve D' U0 ψ Q M := by
  funext w
  unfold Border.solve
  congr 1
  funext x
  exact propext (and_congr_right fun hx => by simp only [Border.extend, h _ hx])

/-- Along a family that agrees on the admitted unknowns with one operator, which every border
without unknowns and equations frames with relative signs one, two such borders have the sign
one. -/
theorem transportSign_level_zero {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : ℝ → U → T} {D' : U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}
    (h : ∀ t, ∀ u ∈ U0, D t u = D' u) (hl : IsLinearOn D' U0 T0)
    (hframe : ∀ t, ∀ b : Border U T, b.m = 0 → b.n = 0 → b.IsFraming (D t) U0 T0 Q0)
    (hrel : ∀ t, ∀ b b' : Border U T, b.m = 0 → b.n = 0 → b'.m = 0 → b'.n = 0 →
      relSign (D t) U0 T0 Q0 b b' = 1)
    {f0 f1 : Border U T} (h0m : f0.m = 0) (h0n : f0.n = 0) (h1m : f1.m = 0) (h1n : f1.n = 0) :
    TransportSign D U0 T0 Q0 f0 f1 1 := by
  let g : Border U T := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  refine ⟨fun t _ => isLinearOn_congr (h t) hl, 0, ![0, 1], fun _ => g, rfl, rfl, ?_,
    fun i t _ => hframe t g rfl rfl, fun i v _ y => ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · have e : ∀ t, Border.solve (D t) U0 g.ψ g.Q g.M = Border.solve D' U0 g.ψ g.Q g.M :=
      fun t => solve_congr (h t)
    simp only [e]
    exact ⟨continuousOn_const, fun e _ => continuousOn_const⟩
  · rw [hrel _ _ g h0m h0n rfl rfl, hrel _ g _ rfl rfl h1m h1n]
    simp

/-- A border without unknowns and equations frames an operator that is bijective. -/
theorem isFraming_level_zero {D : FrameOneForm torusAtlas →
      FrameZeroForm torusAtlas × FrameTwoForm torusAtlas}
    (hD : ∀ g, IsSobolevLimit 4 twisted g →
      ∃! F, IsSobolevLimit 5 twisted F ∧ D (formOf F) = valueOf g)
    {b : Border (FrameOneForm torusAtlas) (FrameZeroForm torusAtlas × FrameTwoForm torusAtlas)}
    (hm : b.m = 0) (hn : b.n = 0) :
    b.IsFraming D (twistedCobordism.variations twistedConnection ε)
      (twistedCobordism.values twistedConnection ε) (oneFormEvals torusAtlas) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  subst hm hn
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun u _ v _ => funext fun i => i.elim0,
    fun r u _ => funext fun i => i.elim0, fun f hf y => ?_⟩
  obtain ⟨g, hg, rfl⟩ := (values_twisted ε).subset hf
  obtain ⟨F, ⟨hF, eF⟩, hu⟩ := hD g hg
  refine ⟨(formOf F, Fin.elim0), ⟨(variations_twisted ε).superset ⟨F, hF, rfl⟩,
    Prod.ext ?_ (funext fun i => i.elim0)⟩, ?_⟩
  · show D (formOf F) + ∑ j : Fin 0, _ = valueOf g
    simp [eF]
  · rintro ⟨u, p⟩ ⟨hu', hx⟩
    have h1 : D u + ∑ j : Fin 0, _ = valueOf g := congrArg Prod.fst hx
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    obtain ⟨G, hG, rfl⟩ := (variations_twisted ε).subset hu'
    exact Prod.ext (congrArg formOf (hu G ⟨hG, h1⟩)) (funext fun i => i.elim0)

/-- The linearised operator is bijective. -/
theorem existsUnique_linearised {g : Components} (hg : IsSobolevLimit 4 twisted g) :
    ∃! F, IsSobolevLimit 5 twisted F ∧
      twistedCobordism.linearised α β twistedConnection (formOf F) = valueOf g := by
  have hd : IsSobolevLimit 4 twisted fun k x => doubleMap (fun j => g j x) k :=
    IsSobolevLimit.map (fun _ h => h.contDiff) doubleMap (fun G hG l k =>
      ⟨show ContDiff ℝ ∞ fun x => (if k = 0 then (1 : ℝ) else 2) • G k x l from
        (hG l k).1.const_smul _, fun x n => by
        simp only [doubleMap_apply, Pi.smul_apply, smul_eq_mul, (hG l k).2 x n]
        ring⟩) hg
  obtain ⟨F, ⟨hF, e⟩, hu⟩ := existsUnique_divCurl_triple hd
  refine ⟨F, ⟨hF, ?_⟩, fun G ⟨hG, eG⟩ => hu G ⟨hG, ?_⟩⟩
  · rw [linearised_twisted α β hF, e]
    exact congrArg valueOf (funext fun k => funext fun x =>
      congrFun (halfMap_doubleMap fun j => g j x) k)
  · rw [linearised_twisted α β hG] at eG
    rw [← valueOf_injective eG]
    exact funext fun k => funext fun x =>
      (congrFun (doubleMap_halfMap fun j => divCurl G j x) k).symm

/-- So are the deformed operators. -/
theorem existsUnique_deformed (s : Torus → ℝ) {g : Components} (hg : IsSobolevLimit 4 twisted g) :
    ∃! F, IsSobolevLimit 5 twisted F ∧
      twistedCobordism.deformed α β twistedConnection s (formOf F) = valueOf g := by
  obtain ⟨F, ⟨hF, e⟩, hu⟩ := existsUnique_divCurl_triple hg
  exact ⟨F, ⟨hF, by rw [deformed_twisted α β hF, e]⟩, fun G ⟨hG, eG⟩ =>
    hu G ⟨hG, valueOf_injective ((deformed_twisted α β hG s).symm.trans eG)⟩⟩

/-- The border without unknowns and equations. -/
def nothing : Border (FrameOneForm torusAtlas)
    (FrameZeroForm torusAtlas × FrameTwoForm torusAtlas) :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

/-- It frames the linearised operator. -/
theorem isFraming_nothing : nothing.IsFraming (twistedCobordism.linearised α β twistedConnection)
    (twistedCobordism.variations twistedConnection ε)
    (twistedCobordism.values twistedConnection ε) (oneFormEvals torusAtlas) :=
  isFraming_level_zero ε (fun _ => existsUnique_linearised α β) rfl rfl

/-- The instanton has the index zero. -/
theorem hasIndex_twisted : twistedCobordism.HasIndex α β twistedConnection 0 :=
  .of_forall fun ε => ⟨ClosedCobordism.isLinearOn twistedCobordism α β twistedConnection ε,
    nothing, rfl, isFraming_nothing α β ε⟩

/-- It has no other index. -/
theorem eq_zero_of_hasIndex_twisted {d : ℤ}
    (h : twistedCobordism.HasIndex α β twistedConnection d) : d = 0 := by
  obtain ⟨ε, ⟨⟨U0, hU, hD⟩, T0, hT⟩, f, rfl, hf⟩ := h.exists
  have hg := isFraming_nothing α β ε
  have hm : nothing.m = 0 := rfl
  have hn : nothing.n = 0 := rfl
  rw [← hU, ← hT] at hf hg
  have := hf.index_eq hD hg
  omega

/-- It is regular. -/
theorem isRegular_twisted : twistedCobordism.IsRegular α β twistedConnection :=
  .of_forall fun ε => ⟨ClosedCobordism.isLinearOn twistedCobordism α β twistedConnection ε,
    nothing, rfl, isFraming_nothing α β ε⟩

/-- It is an instanton. -/
theorem isInstanton_twisted : twistedCobordism.IsInstanton α β twistedConnection := by
  refine ⟨⟨fun i => i.elim, fun p => p.1.elim, fun p => p.1.elim, 1, one_pos, fun i => i.elim⟩,
    ⟨fun i => i.elim, fun p => p.1.elim, fun p => p.1.elim, 1, one_pos, fun i => i.elim⟩,
    fun i z _ μ ν => ?_⟩
  rw [ClosedCobordism.perturb_eq_zero]
  simp [twistedConnection, selfDual, curvature, pderiv]

/-! ### Signs -/

/-- An oriented critical point of the manifold with no points has a framing of level zero. -/
theorem framing_level (p : baseTwisted.OrientedPoint) : p.framing.m = 0 ∧ p.framing.n = 0 := by
  obtain ⟨-, hQ, -, -, hsol⟩ := p.isFraming
  have hn : p.framing.n = 0 := by
    by_contra hn
    obtain ⟨t, i, -⟩ := hQ ⟨0, Nat.pos_of_ne_zero hn⟩
    exact i.elim
  refine ⟨?_, hn⟩
  by_contra hm
  have eU : ∀ u v : PairPaths baseAtlas, u = v := fun u v =>
    funext fun t => Prod.ext (funext fun i => i.elim) (funext fun i => i.elim)
  have h0 : ∀ u : PairPaths baseAtlas, u ∈ orientingSections p.connection.bundle := fun u =>
    ⟨fun t => ⟨⟨nofun, nofun, nofun, nofun⟩, ⟨nofun, nofun, nofun, nofun⟩⟩, nofun,
      ⟨1, one_pos, fun i => i.elim⟩, fun _ _ i => i.elim⟩
  obtain ⟨x, -, hu⟩ := hsol 0 (h0 0) 0
  have any : ∀ r : Fin p.framing.m → ℝ, ((0 : PairPaths baseAtlas), r) = x := fun r =>
    hu _ ⟨h0 0, Prod.ext (eU _ _) (funext fun i => (Fin.cast hn i).elim0)⟩
  simpa using congrFun (congrArg Prod.snd ((any 1).trans (any 0).symm))
    ⟨0, Nat.pos_of_ne_zero hm⟩

/-- The manifold with no points has an oriented critical point. -/
theorem nonempty_orientedPoint : Nonempty baseTwisted.OrientedPoint :=
  ⟨{ point := ⟨marked 3 baseModel NoPoints no_point,
      ⟨(marked 3 baseModel NoPoints no_point).isConnection, nofun⟩⟩
     framing := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
     isFraming := ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
       fun _ _ _ => funext fun i => i.elim0, fun _ _ _ => ⟨(0, Fin.elim0),
        ⟨⟨fun _ => ⟨⟨nofun, nofun, nofun, nofun⟩, ⟨nofun, nofun, nofun, nofun⟩⟩, nofun,
          ⟨1, one_pos, fun i => i.elim⟩, fun _ _ i => i.elim⟩,
          Prod.ext (funext fun _ => Prod.ext (funext fun i => i.elim) (funext fun i => i.elim))
            (funext fun i => i.elim0)⟩,
        fun _ _ => Prod.ext (funext fun _ => Prod.ext (funext fun i => i.elim)
          (funext fun i => i.elim)) (funext fun i => i.elim0)⟩⟩ }⟩

/-- The framings of the ends, placed, have the level zero. -/
theorem placed_level (X : CobordismData baseTwisted baseTwisted noEnd noEnd (∅ : Set Torus)
      dualTorus (⊥ : AddSubgroup (signClasses Torus)))
    (c : MarkedConnection X.atlas univ dualTorus) (p : baseTwisted.OrientedPoint) (T : ℝ) :
    ((X.placeEarly c T p.framing).m = 0 ∧ (X.placeEarly c T p.framing).n = 0) ∧
      (X.placeLate c T p.framing).m = 0 ∧ (X.placeLate c T p.framing).n = 0 := by
  have h := framing_level p
  revert h
  generalize p.framing = b
  obtain ⟨m, n, ψ, Q, M⟩ := b
  exact fun h => ⟨h, h⟩

/-- The relative sign of two framings of level zero is one. -/
theorem relSign_level_zero {D : FrameOneForm torusAtlas →
      FrameZeroForm torusAtlas × FrameTwoForm torusAtlas}
    (hD : ∀ g, IsSobolevLimit 4 twisted g →
      ∃! F, IsSobolevLimit 5 twisted F ∧ D (formOf F) = valueOf g)
    {f g : Border (FrameOneForm torusAtlas) (FrameZeroForm torusAtlas × FrameTwoForm torusAtlas)}
    (hfm : f.m = 0) (hfn : f.n = 0) (hgm : g.m = 0) (hgn : g.n = 0) :
    relSign D (twistedCobordism.variations twistedConnection ε)
      (twistedCobordism.values twistedConnection ε) (oneFormEvals torusAtlas) f g = 1 := by
  have : IsEmpty (Fin (f.m + g.m)) := ⟨fun i => by have := i.2; omega⟩
  have : IsEmpty (Fin (f.n + g.m)) := ⟨fun i => by have := i.2; omega⟩
  rw [relSign, if_pos ⟨isFraming_level_zero ε hD hfm hfn, isFraming_level_zero ε hD hgm hgn,
    by omega⟩, Matrix.det_isEmpty]
  simp

/-- The instanton of the twisted bundle has the sign one. -/
theorem isInstantonSign_twisted (p q : baseTwisted.OrientedPoint) :
    twistedCobordism.IsInstantonSign twistedConnection p q 1 := by
  refine .of_forall fun ε => ?_
  let f : Border (FrameOneForm torusAtlas) (FrameZeroForm torusAtlas × FrameTwoForm torusAtlas) :=
    Border.ofComplex torusField.valueI 0 0 Fin.elim0
      (fun _ : FrameOneForm torusAtlas => (Fin.elim0 : Fin 0 → ℂ)) 0
  have hD (s : Torus → ℝ) (g) (hg : IsSobolevLimit 4 twisted g) :=
    existsUnique_deformed p.connection q.connection s hg
  have eD (s : Torus → ℝ) (u) (hu : u ∈ twistedCobordism.variations twistedConnection ε) :
      twistedCobordism.deformed p.connection q.connection twistedConnection s u =
        CobordismData.deformed.doubled
          (twistedCobordism.linearised p.connection q.connection twistedConnection u) := by
    obtain ⟨F, hF, rfl⟩ := (variations_twisted ε).subset hu
    rw [deformed_twisted _ _ hF, linearised_twisted _ _ hF, doubled_valueOf]
  have appended : ∀ b : Border (FrameOneForm torusAtlas)
      (FrameZeroForm torusAtlas × FrameTwoForm torusAtlas),
      b.m = 0 → b.n = 0 → (f.append b).m = 0 ∧ (f.append b).n = 0 := by
    rintro ⟨m, n, ψ, Q, M⟩ hm hn
    subst hm hn
    exact ⟨rfl, rfl⟩
  refine ⟨f, ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0, rfl, fun _ _ i => i.elim0,
    isFraming_level_zero ε (hD _) rfl rfl⟩, .of_forall fun T => ?_⟩
  obtain ⟨⟨hem, hen⟩, -⟩ := placed_level twistedCobordism twistedConnection p T
  obtain ⟨-, hlm, hln⟩ := placed_level twistedCobordism twistedConnection q T
  obtain ⟨ham, han⟩ := appended _ hlm hln
  exact transportSign_level_zero (fun _ => eD _) (isLinearOn_doubled
    (ClosedCobordism.isLinearOn twistedCobordism p.connection q.connection twistedConnection ε))
    (fun _ _ => isFraming_level_zero ε (hD _)) (fun _ _ _ => relSign_level_zero ε (hD _))
    hem hen ham han

/-- So its class is counted from each oriented point to each with the sign one. -/
theorem exists_isCounted_twisted (p q : baseTwisted.OrientedPoint) :
    ∃ O, twistedCobordism.IsCounted p O q 1 :=
  ⟨_, twistedConnection, isInstanton_twisted p.connection q.connection,
    hasIndex_twisted p.connection q.connection, rfl, isInstantonSign_twisted p q⟩

end GaugeAnalysis.Excision.TwistedTorus

end
