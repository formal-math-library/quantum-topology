/-
The twisted character variety for other standard generators.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.FamilyForm

/-!
# The twisted character variety does not depend on the generators

Along a holomorphic family of representations the logarithmic derivatives are crossed
homomorphisms, and the symplectic form is their antisymmetrised cup product along the relator.  On a
free group the cup product is the coboundary of a function, so the form is a difference of values
of that function at the loop around the point.  The function does not see the generators, and it
takes the same value at conjugate loops on which the representations are constantly `-1`.

## Main results

* `FurtherTheory.LagrangianFloer.twistedSurfaceForm_eq_of_isConj`
* `FurtherTheory.LagrangianFloer.IsTwistedCharacterVariety.of_isConj`
-/

open Matrix FarTopology.SkeinFloer Filter Topology
open scoped Manifold ContDiff MatrixGroups Matrix.Norms.Operator

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u

variable {π : Type u} [Group π] {n : ℕ}

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : E → π →* SL(2, ℂ)} {x : E}

/-- The matrices at the generators along a family of representations. -/
def generatorTuple (e : FreeGroup (Fin n ⊕ Fin n) ≃* π) (R : E → π →* SL(2, ℂ)) (y : E) :
    SurfaceTuple n :=
  fun s => (R y (e (.of s))).1

/-- The matrix at a group element is a polynomial in the matrices at the generators. -/
theorem analyticAt_apply (e : FreeGroup (Fin n ⊕ Fin n) ≃* π)
    (hR : AnalyticAt ℂ (generatorTuple e R) x) (γ : π) :
    AnalyticAt ℂ (fun y => (R y γ).1) x := by
  obtain ⟨w, rfl⟩ := e.surjective γ
  induction w using FreeGroup.induction_on with
  | C1 => simpa using analyticAt_const
  | of s =>
    exact (arrayToMatrix.analyticAt _).comp (x := x)
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ⊕ Fin n => Fin 2 → Fin 2 → ℂ)
        s).analyticAt _).comp (x := x) hR)
  | inv_of s h =>
    simpa only [map_inv, SpecialLinearGroup.coe_inv] using analyticAt_adjugate_matrix h
  | mul a b ha hb =>
    simp only [map_mul, SpecialLinearGroup.coe_mul]
    exact ha.mul hb

/-- The matrices at other generators are holomorphic. -/
theorem analyticAt_generatorTuple (e : FreeGroup (Fin n ⊕ Fin n) ≃* π)
    (hR : ∀ γ, AnalyticAt ℂ (fun y => (R y γ).1) x) : AnalyticAt ℂ (generatorTuple e R) x :=
  AnalyticAt.pi fun _ => AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
    ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp (x := x) (hR _)

/-- The crossed homomorphism of a family of representations in a direction. -/
def familyCocycle (R : E → π →* SL(2, ℂ)) (x v : E) (γ : π) : Matrix (Fin 2) (Fin 2) ℂ :=
  logDeriv' (fun y => (R y γ).1) (fun y => (R y γ).1.adjugate) x v

/-- The logarithmic derivatives are a crossed homomorphism. -/
theorem familyCocycle_mul (hR : ∀ γ, AnalyticAt ℂ (fun y => (R y γ).1) x) (v : E) (γ δ : π) :
    familyCocycle R x v (γ * δ) =
      familyCocycle R x v γ + (R x γ).1 * familyCocycle R x v δ * (R x γ)⁻¹.1 := by
  rw [SpecialLinearGroup.coe_inv]
  exact logDeriv'_mul (hR γ).differentiableAt (hR δ).differentiableAt
    (Eventually.of_forall fun y => by rw [map_mul, SpecialLinearGroup.coe_mul]) (R x δ).2 v

/-- The crossed homomorphism vanishes where the representations are constant. -/
theorem familyCocycle_eq_zero {γ : π} {A : SL(2, ℂ)} (h : ∀ y, R y γ = A) (v : E) :
    familyCocycle R x v γ = 0 :=
  logDeriv'_eq_zero_of_eventuallyEq (Eventually.of_forall fun y => congrArg Subtype.val (h y)) v

/-- The logarithmic derivatives of the prefixes are values of the crossed homomorphism. -/
theorem prefixLog_generatorTuple (e : FreeGroup (Fin n ⊕ Fin n) ≃* π) (j : ℕ) (v : E) :
    prefixLog (generatorTuple e R) j x v =
      familyCocycle R x v (e (FreeGroup.mk ((surfaceWord n).take j))) := by
  have h : familyPrefix (generatorTuple e R) j =
      fun y => (R y (e (FreeGroup.mk ((surfaceWord n).take j)))).1 := by
    funext y
    have hl : (R y).comp e.toMonoidHom = FreeGroup.lift fun s => R y (e (.of s)) :=
      FreeGroup.ext_hom _ _ fun s => by simp
    let c : SL(2, ℂ) →* Matrix (Fin 2) (Fin 2) ℂ :=
      { toFun := fun z => z.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
    rw [familyPrefix_eq]
    show _ = c ((R y).comp e.toMonoidHom (FreeGroup.mk ((surfaceWord n).take j)))
    rw [hl, FreeGroup.lift_mk, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
    rcases a with ⟨s, _ | _⟩ <;> simp [c, familyLetter, generatorTuple, matrixAt] <;> rfl
  rw [prefixLog, h]
  rfl

/-- The cup product of the crossed homomorphisms of two directions is a coboundary. -/
theorem exists_traceCup_eq (e : FreeGroup (Fin n ⊕ Fin n) ≃* π)
    (hR : ∀ γ, AnalyticAt ℂ (fun y => (R y γ).1) x) (v w : E) :
    ∃ H : π → ℂ, traceCup (R x) (familyCocycle R x v) (familyCocycle R x w) =
      fun γ δ => H (γ * δ) - H γ - H δ := by
  obtain ⟨H, hH⟩ := exists_eq_coboundary
    (fun a b => traceCup (R x) (familyCocycle R x v) (familyCocycle R x w) (e a) (e b))
    fun a b c => by
      simp only [map_mul]
      exact traceCup_cocycle (familyCocycle_mul hR v) (familyCocycle_mul hR w) _ _ _
  exact ⟨fun γ => H (e.symm γ), funext₂ fun γ δ => by simpa using hH (e.symm γ) (e.symm δ)⟩

/-- **The form is an antisymmetrised value at the relator.** -/
theorem twistedSurfaceForm_generatorTuple (e : FreeGroup (Fin n ⊕ Fin n) ≃* π)
    (hR : ∀ γ, AnalyticAt ℂ (fun y => (R y γ).1) x) {v w : E} {H H' : π → ℂ}
    (hH : traceCup (R x) (familyCocycle R x v) (familyCocycle R x w) =
      fun γ δ => H (γ * δ) - H γ - H δ)
    (hH' : traceCup (R x) (familyCocycle R x w) (familyCocycle R x v) =
      fun γ δ => H' (γ * δ) - H' γ - H' δ) :
    twistedSurfaceForm (generatorTuple e R) x v w =
      (1 / 2 : ℂ) * (H (e (Surface.surfaceRelator n)) - H 1 -
        (H' (e (Surface.surfaceRelator n)) - H' 1)) := by
  have hlen : (surfaceWord n).length = 4 * n := by
    simp [surfaceWord, List.length_flatten, List.map_ofFn, Function.comp_def, mul_comm]
  have hl : FreeGroup.lift (fun s => e (.of s)) = e.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun s => by simp
  have hz := letterSum_eq_zero (A := ℂ) (mk_surfaceWord n ▸ surfaceRelator_mem_commutator n)
  have key := sum_edgeForm_eq_wordSum_sub (familyCocycle_mul hR v) (familyCocycle_mul hR w)
    (fun s => e (.of s)) (surfaceWord n) 1
  rw [hH, hH', wordSum_coboundary, wordSum_coboundary, hz, hz, hlen, hl, mk_surfaceWord] at key
  simp only [one_mul, sub_zero, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe] at key
  rw [twistedSurfaceForm_eq_sum (analyticAt_generatorTuple e hR).differentiableAt, ← key]
  simp only [prefixLog_generatorTuple]

/-- **The form does not depend on the generators.** -/
theorem twistedSurfaceForm_eq_of_isConj {e e' : FreeGroup (Fin n ⊕ Fin n) ≃* π}
    (h : IsConj (e (Surface.surfaceRelator n)) (e' (Surface.surfaceRelator n)))
    (hR : ∀ γ, AnalyticAt ℂ (fun y => (R y γ).1) x)
    (h1 : ∀ y, R y (e (Surface.surfaceRelator n)) = -1)
    (h1' : ∀ y, R y (e' (Surface.surfaceRelator n)) = -1) (v w : E) :
    twistedSurfaceForm (generatorTuple e R) x v w =
      twistedSurfaceForm (generatorTuple e' R) x v w := by
  have key : ∀ (v w : E) (H : π → ℂ), traceCup (R x) (familyCocycle R x v) (familyCocycle R x w) =
      (fun γ δ => H (γ * δ) - H γ - H δ) →
        H (e (Surface.surfaceRelator n)) = H (e' (Surface.surfaceRelator n)) := by
    intro v w H hH
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    have e1 := congrFun₂ hH c (e (Surface.surfaceRelator n))
    have e2 := congrFun₂ hH (e' (Surface.surfaceRelator n)) c
    rw [← hc, inv_mul_cancel_right, hc] at e2
    simp only [traceCup, familyCocycle_eq_zero h1, familyCocycle_eq_zero h1', Matrix.mul_zero,
      Matrix.zero_mul, Matrix.trace_zero] at e1 e2
    linear_combination e1 - e2
  obtain ⟨H, hH⟩ := exists_traceCup_eq e hR v w
  obtain ⟨H', hH'⟩ := exists_traceCup_eq e hR w v
  rw [twistedSurfaceForm_generatorTuple e hR hH hH', twistedSurfaceForm_generatorTuple e' hR hH hH',
    key v w H hH, key w v H' hH']

end Family

/-- **The twisted character variety does not depend on the standard generators**, as long as they
give the same loop around the point. -/
theorem IsTwistedCharacterVariety.of_isConj {e e' : FreeGroup (Fin n ⊕ Fin n) ≃* π}
    (h : IsConj (e (Surface.surfaceRelator n)) (e' (Surface.surfaceRelator n))) {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M] {σ : (x : M) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ}
    {c : TwistedRep e → M} {c' : TwistedRep e' → M} (hc : IsTwistedCharacterVariety σ c)
    (hcc' : ∀ ρ ρ', ρ.1 = ρ'.1 → c ρ = c' ρ') : IsTwistedCharacterVariety σ c' := by
  have hneg : ∀ {a b : π} (_ : IsConj a b) (ρ : π →* SL(2, ℂ)), ρ a = -1 → ρ b = -1 := by
    intro a b hab ρ ha
    obtain ⟨d, rfl⟩ := isConj_iff.1 hab
    rw [map_mul, map_mul, ha, map_inv]
    simp
  let s : TwistedRep e' → TwistedRep e := fun ρ => ⟨ρ.1, hneg h.symm ρ.1 ρ.2⟩
  obtain rfl : c' = fun ρ => c (s ρ) := funext fun ρ => (hcc' _ _ rfl).symm
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun x => ?_, fun ρ ρ' => h2 _ _, fun m ρ t ht => ?_⟩
  · obtain ⟨ρ, rfl⟩ := h1 x
    exact ⟨⟨ρ.1, hneg h ρ.1 ρ.2⟩, rfl⟩
  · have hR := analyticAt_apply (R := fun y => (ρ y).1) e' ht.analyticAt
    obtain ⟨h4, h5⟩ := h3 m (fun t => s (ρ t)) t (analyticAt_generatorTuple e hR).contDiffAt
    exact ⟨h4, fun v w => (h5 v w).trans (twistedSurfaceForm_eq_of_isConj h hR
      (fun y => (s (ρ y)).2) (fun y => (ρ y).2) v w)⟩

end FurtherTheory.LagrangianFloer

end
