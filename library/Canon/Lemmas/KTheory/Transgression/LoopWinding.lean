/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.LoopMonodromy
import Canon.Lemmas.KTheory.Transgression.BorelFrames
import Canon.Lemmas.KTheory.Transgression.CircleValue
import Canon.Lemmas.KTheory.Transgression.PrismLoop
import Canon.Lemmas.KTheory.Transgression.StrongUnitary

/-!
# The monodromy of a twisting and its class

A circle acts on the frames of a twisting over its fixed points.  Along a loop of fixed points the
action changes by a character of the circle, whose weight is the slant of the class of the twisting
along the loop.

## Main results

* `Supplements.slant_eq_zsmul_chern`: the weight is the slant of the class.
-/

open AlgebraicTopology CategoryTheory KTheory Opposite Simplicial SingularCochain SingularSimplex
  TopGSpace TopGSpace.CircleUniversalSphere

noncomputable section

namespace Supplements

variable {G X K P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X K P}

/-- The circle `exp (2 π i y) ↦ σ (exp (2 π i y))` as a torus of dimension one. -/
def circleTorus (σ : Circle →* G) (y : Unit → ℝ) : G :=
  σ (Circle.exp (2 * Real.pi * y ()))

/-- **The slant of the class of a twisting along a loop of fixed points of a circle** is the
monodromy of the twisting along the loop. -/
theorem slant_eq_zsmul_chern [IsTopologicalGroup G] {EG : TopGSpace G} {σ : Circle →* G}
    {f : C(space.obj.V, EG.obj.V)}
    (hf : ∀ z x, f ((space.obj.ρ z).hom x) = (EG.obj.ρ (σ z)).hom (f x)) {γ : ℝ → X}
    (S : CompactOperatorBundle.LoopSplitting τ (circleTorus σ) γ) {w : unitary (K →L[ℂ] K)}
    (hw : S.frame 1 = τ.act (S.frame 0) w)
    {F : C(unitInterval × Action.orbitSpace.obj space.obj,
      (borelConstruction EG).obj (gSpace G X continuous_smul))}
    (hF : ∀ s x, F (s, Action.orbitProjection space.obj x) = Quot.mk _ (f x, γ s))
    (hF₁ : homotopySlice F 1 = homotopySlice F 0)
    {ω : singularCocyclesB ℤ ((borelConstruction EG).obj (gSpace G X continuous_smul)) ℤ 3}
    {β : singularCochain ((borelConstruction EG).obj (gSpace G P τ.continuous_smul)) ℤ 2}
    {α : singularCochain
      ((borelConstruction EG).obj (gSpace G P τ.continuous_smul) × StrongUnitary K) ℤ 1}
    (hβ : singularCoboundary ℤ _ ℤ 2 β = singularCochainMap ℤ ℤ 3 (borelProjection τ EG) ω)
    (hα : IsLiftingCochain (borelAct τ EG) β α) {N : ℤ}
    (hN : ∀ y : Unit → ℝ, (w : K →L[ℂ] K) * S.rep 1 y =
      (Circle.exp (2 * Real.pi * (N * y ())) : ℂ) • ((S.rep 0 y : K →L[ℂ] K) * w)) :
    prismCohomology F hF₁ 2 (Submodule.Quotient.mk ω) = N • chern := by
  have := StrongUnitary.pathConnectedSpace (H := K)
  obtain ⟨M, hM⟩ := exists_eq_zsmul_chern (prismCohomology F hF₁ 2 (Submodule.Quotient.mk ω))
  suffices h : N = M by rw [hM, h]
  let κ : singularCocyclesB ℤ (Action.orbitSpace.obj space.obj) ℤ 2 :=
    ⟨prismCochain F 2 ω.1, prismCochain_mem_singularCocycles hF₁ 2 ω.2⟩
  -- frames along the circle
  have hs : Continuous fun s : unitInterval => S.frame s :=
    continuousOn_iff_continuous_domRestrict.1 S.continuous_frame
  let Φ : C(unitInterval × space.obj.V,
      (borelConstruction EG).obj (gSpace G P τ.continuous_smul)) :=
    ⟨fun z => Quot.mk _ (f z.2, S.frame z.1), continuous_quot_mk.comp
      ((f.continuous.comp continuous_snd).prodMk (hs.comp continuous_fst))⟩
  have hΦ : ∀ s x, borelProjection τ EG (Φ (s, x)) =
      F (s, Action.orbitProjection space.obj x) := fun s x => by
    rw [hF]
    exact congrArg (Quot.mk _) (Prod.ext rfl (S.proj_frame s s.2))
  have hw' : ∀ x, Φ (1, x) = borelAct τ EG (Φ (0, x), StrongUnitary.mk w) := fun x =>
    congrArg (Quot.mk _) (Prod.ext rfl hw)
  have h₂ := hα.singularCochainMap_prismCochain hβ hΦ hw'
  have : ContractibleSpace Point := isUniversalFree.2
  obtain ⟨e⟩ : Nonempty Point := inferInstance
  have h₃ := sub_eq_of_eq_smul_chern κ _ h₂.symm hM e
  -- the orbit of a point under the circle
  let p : C(unitInterval, (borelConstruction EG).obj (gSpace G P τ.continuous_smul)) :=
    ⟨fun s => Φ (s, e), by fun_prop⟩
  have hr : Continuous fun z : unitInterval × unitInterval =>
      ((z.1 : ℝ), fun _ : Unit => -(z.2 : ℝ)) := by fun_prop
  let r : C(unitInterval × unitInterval, StrongUnitary K) :=
    ⟨fun z => StrongUnitary.mk (S.rep z.1 fun _ => -(z.2 : ℝ)), StrongUnitary.continuous_iff.2
      fun v => (S.continuous_rep v).comp_continuous hr fun z => ⟨z.1.2, Set.mem_univ _⟩⟩
  let ℓ := (Supplements.orbitMap space e).comp (Circle.loop 0 1).toContinuousMap
  have k₁ : ∀ s t, Φ (s, ℓ t) = borelAct τ EG (p s, r (s, t)) := fun s t => by
    have hz : (Circle.loop 0 1).toContinuousMap t = Circle.exp (2 * Real.pi * t) := by
      change Circle.exp (0 + (1 : ℤ) * (t : ℝ) * (2 * Real.pi)) = _
      congr 1
      push_cast
      ring
    have h₅ := S.smul_frame s s.2 fun _ => -(t : ℝ)
    have h₆ : (EG.obj.ρ (circleTorus σ fun _ => -(t : ℝ))).hom
        (f ((space.obj.ρ ((Circle.loop 0 1).toContinuousMap t)).hom e)) = f e := by
      rw [hz]
      refine (congrArg (EG.obj.ρ _).hom (hf _ e)).trans ((smul_smul_apply EG _ _ _).trans ?_)
      have e₁ : circleTorus σ (fun _ => -(t : ℝ)) * σ (Circle.exp (2 * Real.pi * t)) = 1 := by
        rw [circleTorus, ← map_mul, ← Circle.exp_add]
        simp
      rw [e₁, map_one]
      rfl
    exact Quot.sound ⟨circleTorus σ fun _ => -(t : ℝ), Prod.ext h₆ h₅⟩
  have k₂ : ∀ s, r (s, 0) = 1 := fun s => by
    have h₅ := S.rep_int s s.2 fun _ => 0
    have e₁ : (fun _ : Unit => -(((0 : unitInterval) : ℝ))) = fun _ => ((0 : ℤ) : ℝ) := by simp
    change StrongUnitary.mk (S.rep s fun _ => -((0 : unitInterval) : ℝ)) = 1
    rw [e₁, h₅]
    rfl
  have k₃ : ∀ s, r (s, 1) = 1 := fun s => by
    have h₅ := S.rep_int s s.2 fun _ => -1
    have e₁ : (fun _ : Unit => -(((1 : unitInterval) : ℝ))) = fun _ => ((-1 : ℤ) : ℝ) := by simp
    change StrongUnitary.mk (S.rep s fun _ => -((1 : unitInterval) : ℝ)) = 1
    rw [e₁, h₅]
    rfl
  have k₄ : ∀ t, StrongUnitary.mk w * r (1, t) =
      IsLiftingCochain.phaseLoop K (-N) t * (r (0, t) * StrongUnitary.mk w) := fun t => by
    refine Subtype.ext ((hN fun _ => -(t : ℝ)).trans ?_)
    have e₁ : AddCircle.toCircle (((-N : ℤ) * (t : ℝ) : ℝ) : UnitAddCircle) =
        Circle.exp (2 * Real.pi * (N * -(t : ℝ))) := by
      rw [AddCircle.toCircle_apply_mk]
      congr 1
      push_cast
      ring
    rw [← e₁]
    exact (coe_phase_mul _ (S.rep 0 (fun _ => -(t : ℝ)) * w)).symm
  have h₄ := hα.boundingCochain_loop (isFrameAction_borelAct τ EG) hw' ℓ p r k₁ k₂ k₃ N k₄
  have h₅ : ℓ 0 = e := by
    have e₁ : (Circle.loop 0 1).toContinuousMap 0 = 1 :=
      (Circle.loop 0 1).source.trans Circle.exp_zero
    change (space.obj.ρ ((Circle.loop 0 1).toContinuousMap 0)).hom e = e
    rw [e₁, map_one]
    rfl
  rw [h₅] at h₄
  exact h₄.symm.trans h₃

end Supplements
