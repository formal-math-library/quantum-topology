/-
The discs over closed curves off the surface.
-/
import Canon.Lemmas.GordonLitherland.Branched.Frame
import Canon.Lemmas.GordonLitherland.Branched.LinkingCochain
import Canon.Lemmas.RelativeCohomology.CapCycle
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.Skein.Homotopy.Dense
import Canon.Lemmas.SingularHomology.LoopSimplex

/-!
# Discs over closed curves off the surface

A closed curve of `ℝ³` off the surface gives a loop in the sphere, which bounds a chain in the
cone domain.  On the lift of such a chain to a sheet a relative cocycle of the cover and a collar
of its boundary takes a value that does not change when the curve moves off the surface.

## Main definitions

* `Knot.GordonLitherland.IsDisc F f x c`: the chain `c` is a disc over the curve `x`.

## Main results

* `Knot.GordonLitherland.BranchFrame.exists_isDisc`.
* `Knot.GordonLitherland.BranchFrame.linearCombination_disc_eq_of_segment`: the value.
-/

open scoped Manifold ContDiff Topology
open Set Metric AlgebraicTopology SingularSimplex CategoryTheory Opposite Simplicial

noncomputable section

namespace Knot.GordonLitherland

/-- The chain `c` of the cone domain is a **disc over the closed curve** `x`: its boundary is the
loop over `x` in the sphere. -/
def IsDisc (F : Set E3) (f : E3 → ℝ) (x : C(ℝ, E3)) (c : singularChain (coneDomain F f) 2) :
    Prop :=
  singularChainPush 1 ((ContinuousMap.id E4).restrict (coneDomain F f))
    (singularChainBoundary _ 2 c) = loopChain 1 x

/-- A relative cocycle takes the same value on two chains that differ by a boundary and a chain
carried by the subset. -/
private theorem linearCombination_eq_of_mem_relativeCocycles {X : Type} [TopologicalSpace X]
    {S : Set X} {A : Type} [AddCommGroup A] {n : ℕ}
    {χ : singularCochain X A n} (hχ : χ ∈ relativeCocycles ℤ X A S n)
    {μ μ' v : singularChain X n} (hv : v ∈ singularChainsIn X S n)
    {w : singularChain X (n + 1)} (h : singularChainBoundary X (n + 1) w = μ - μ' - v) :
    Finsupp.linearCombination ℤ χ μ = Finsupp.linearCombination ℤ χ μ' := by
  have h1 := linearCombination_singularCoboundary_eq (R := ℤ) n χ w
  rw [(mem_relativeCocycles_iff.1 hχ).2, h, map_sub, map_sub,
    linearCombination_eq_zero_of_mem_relativeCochains hχ.1 hv, sub_zero] at h1
  exact sub_eq_zero.1 (h1.symm.trans (LinearMap.congr_fun (Finsupp.linearCombination_zero _ A ℤ) w))

namespace BranchFrame

variable {M : Type} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ} {π : M → E4}
  (D : BranchFrame F C f π)

include D in
/-- The direction of a point off the surface lies in the cone domain. -/
theorem stereoInv_mem_coneDomain {p : E3} (hp : p ∉ F) :
    (stereoInv p : E4) ∈ coneDomain F f := by
  refine Or.inl
    ⟨mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere (stereoInv p)).le, fun hc => hp ?_⟩
  exact ((D.depth.smul_mem_cutSet_iff one_pos).1 (by rwa [one_smul])).1

/-- The loop chain of a curve off the surface is the push of a cycle of any domain that contains
its directions, along a map of the circle. -/
theorem exists_circleMap {S : Set E4} {x : C(ℝ, E3)} (hp : Function.Periodic x (2 * Real.pi))
    (hS : ∀ t, (stereoInv (x t) : E4) ∈ S) :
    ∃ g : C(Circle, S), (∀ t, (g (Circle.exp t) : E4) = stereoInv (x t)) ∧
      singularChainPush 1 ((ContinuousMap.id E4).restrict S) (singularChainPush 1 g
        (Finsupp.single (ofPath (FundamentalGroup.circleLoop (ContinuousMap.id Circle))) 1)) =
          loopChain 1 x := by
  obtain ⟨g, hg⟩ := Skein.Homotopy.exists_loop_of_periodic
    (k := fun s => (⟨stereoInv (x (2 * Real.pi * s)), hS _⟩ : S))
    (((continuous_subtype_val.comp continuous_stereoInv).comp
      (x.continuous.comp (by fun_prop))).subtype_mk _)
    fun s => Subtype.ext (by
      show (stereoInv (x (2 * Real.pi * (s + 1))) : E4) = stereoInv (x (2 * Real.pi * s))
      rw [mul_add, mul_one, hp])
  have hgt : ∀ t, (g (Circle.exp t) : E4) = stereoInv (x t) := fun t => by
    have h := congrArg Subtype.val (hg (t / (2 * Real.pi)))
    have e : 2 * Real.pi * (t / (2 * Real.pi)) = t := by
      field_simp
    rw [e] at h
    exact h
  refine ⟨g, hgt, ?_⟩
  rw [loopChain_eq_single_ofPath 1 hp, singularChainPush_single, singularChainPush_single]
  congr 1
  refine ext_toMap fun u => ?_
  rw [toMap_singularSimplexMap, toMap_singularSimplexMap, ContinuousMap.comp_apply,
    ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
  show (g (FundamentalGroup.circleLoop (ContinuousMap.id Circle) _) : E4) = _
  rw [loopPath_apply, one_smul]
  exact hgt _

include D in
/-- Every closed curve off the surface has a disc. -/
theorem exists_isDisc {x : C(ℝ, E3)} (hp : Function.Periodic x (2 * Real.pi))
    (hF : ∀ t, x t ∉ F) : ∃ c, IsDisc F f x c := by
  obtain ⟨g, -, hg⟩ := exists_circleMap hp fun t => D.stereoInv_mem_coneDomain (hF t)
  obtain ⟨c, hc⟩ := D.exists_boundary_eq (k := 0) (z := singularChainPush 1 g
      (Finsupp.single (ofPath (FundamentalGroup.circleLoop (ContinuousMap.id Circle))) 1)) (by
    rw [singularChainBoundary_singularChainPush, singularChainBoundary_single_succ,
      Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath]
    simp)
  exact ⟨c, by rw [IsDisc, hc, hg]⟩

/-- **The value on a disc does not change when the curve moves off the surface.** -/
theorem linearCombination_disc_eq_of_segment (i : Fin 2) {r : ℝ} (hr : r < 1)
    {α : singularCochain M ℤ 2} (hα : α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2)
    {x x' : C(ℝ, E3)} (hp : Function.Periodic x (2 * Real.pi))
    (hp' : Function.Periodic x' (2 * Real.pi)) (hseg : ∀ t, segment ℝ (x t) (x' t) ⊆ Fᶜ)
    {c c' : singularChain (coneDomain F f) 2} (hc : IsDisc F f x c) (hc' : IsDisc F f x' c') :
    Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap i) c) =
      Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap i) c') := by
  -- the part of the sphere off the surface
  set S : Set E4 := (fun p => (stereoInv p : E4)) '' Fᶜ
  have hSX : S ⊆ coneDomain F f := by
    rintro _ ⟨p, hp, rfl⟩
    exact D.stereoInv_mem_coneDomain hp
  set incl : C(S, coneDomain F f) := ⟨inclusion hSX, continuous_inclusion hSX⟩
  have hx : ∀ t, (stereoInv (x t) : E4) ∈ S := fun t =>
    ⟨_, hseg t (left_mem_segment ℝ _ _), rfl⟩
  have hx' : ∀ t, (stereoInv (x' t) : E4) ∈ S := fun t =>
    ⟨_, hseg t (right_mem_segment ℝ _ _), rfl⟩
  obtain ⟨g, hgt, hg⟩ := exists_circleMap hp hx
  obtain ⟨g', hgt', hg'⟩ := exists_circleMap hp' hx'
  obtain ⟨h, hh⟩ := Skein.Homotopy.exists_loop_of_periodic
    (k := fun s => x (2 * Real.pi * s)) (x.continuous.comp (by fun_prop)) fun s => by
      show x (2 * Real.pi * (s + 1)) = _
      rw [mul_add, mul_one, hp]
  obtain ⟨h', hh'⟩ := Skein.Homotopy.exists_loop_of_periodic
    (k := fun s => x' (2 * Real.pi * s)) (x'.continuous.comp (by fun_prop)) fun s => by
      show x' (2 * Real.pi * (s + 1)) = _
      rw [mul_add, mul_one, hp']
  have hexp : ∀ z, ∃ s, Circle.exp (2 * Real.pi * s) = z := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t / (2 * Real.pi), by field_simp⟩
  have hmem : ∀ q : unitInterval × Circle,
      (stereoInv ((1 - (q.1 : ℝ)) • h q.2 + (q.1 : ℝ) • h' q.2) : E4) ∈ S := by
    rintro ⟨τ, z⟩
    obtain ⟨s, rfl⟩ := hexp z
    refine ⟨_, hseg (2 * Real.pi * s) ?_, rfl⟩
    simp only [hh, hh']
    exact ⟨_, _, sub_nonneg.2 τ.2.2, τ.2.1, sub_add_cancel _ _, rfl⟩
  let H : g.Homotopy g' :=
    { toFun := fun q => ⟨_, hmem q⟩
      continuous_toFun := ((continuous_subtype_val.comp continuous_stereoInv).comp
        (by fun_prop)).subtype_mk hmem
      map_zero_left := fun z => Subtype.ext (by
        obtain ⟨s, rfl⟩ := hexp z
        simp [hh, hgt])
      map_one_left := fun z => Subtype.ext (by
        obtain ⟨s, rfl⟩ := hexp z
        simp [hh', hgt']) }
  set e := Finsupp.single (ofPath (FundamentalGroup.circleLoop (ContinuousMap.id Circle))) (1 : ℤ)
  have he : singularChainBoundary Circle 1 e = 0 := by
    rw [singularChainBoundary_single_succ, Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath]
    simp
  obtain ⟨A, hA⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy H (n := 0) e he
  replace hA : singularChainBoundary S 2 A =
      singularChainPush 1 g' e - singularChainPush 1 g e := hA
  have hbd : ∀ {y : C(ℝ, E3)} {d} {γ : C(Circle, S)}, IsDisc F f y d →
      singularChainPush 1 ((ContinuousMap.id E4).restrict S) (singularChainPush 1 γ e) =
        loopChain 1 y → singularChainBoundary _ 2 d = singularChainPush 1 incl
          (singularChainPush 1 γ e) := fun {y d γ} hd hγ => by
    refine singularChainPush_injective 1 (f := (ContinuousMap.id E4).restrict (coneDomain F f))
      Subtype.val_injective ?_
    rw [← singularChainPush_comp, hd, ← hγ]
    rfl
  obtain ⟨w, hw⟩ := D.exists_boundary_eq (k := 1)
    (z := c' - c - singularChainPush 2 incl A)
    (by rw [map_sub, map_sub, hbd hc hg, hbd hc' hg', singularChainBoundary_singularChainPush, hA,
      map_sub, sub_self])
  have hv : singularChainPush 2 ((D.sheetMap i).comp incl) A ∈
      singularChainsIn M (π ⁻¹' {y | r < ‖y‖}) 2 := by
    refine singularChainPush_mem_singularChainsIn_of_forall _ _ (fun a => ?_) A
    obtain ⟨p, -, hpe⟩ := a.2
    show r < ‖π (D.s i (a : E4))‖
    rw [D.sheets.proj i _ (hSX a.2), ← hpe, norm_eq_of_mem_sphere]
    exact hr
  refine (linearCombination_eq_of_mem_relativeCocycles hα hv
    (w := singularChainPush 3 (D.sheetMap i) w) ?_).symm
  rw [singularChainBoundary_singularChainPush, hw, map_sub, map_sub, singularChainPush_comp]

end BranchFrame

end Knot.GordonLitherland
