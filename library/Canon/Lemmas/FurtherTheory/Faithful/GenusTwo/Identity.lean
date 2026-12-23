/-
The identity theorem for the action of the mapping classes on flat SU(2)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Intertwiner
import Canon.Lemmas.FurtherTheory.Faithful.Locus.AnalyticFamily
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Action

/-!
# The identity theorem for mapping classes

An automorphism of the extended surface group fixes the class of an irreducible representation in
`SU(2)` exactly when some linear equations with coefficients analytic in the representation have a
solution.  So if the irreducible classes are connected and dense, it acts as the identity on the
whole moduli space as soon as it does on an open set that contains an irreducible class.

## Main definitions and results

* `FurtherTheory.Faithful.intertwinerMap`: the linear equations.
* `FurtherTheory.Faithful.smul_eq_of_isOpen`: the identity theorem.
-/

open Filter Topology Matrix FlatConnection Set QuantumRep.SUn
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g : ℕ} {d : ZMod 2}

/-- The equations for an intertwiner of a tuple and of its values at words. -/
def intertwinerMap (W : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2)) (b : Tuple g 2) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.pi fun x =>
    LinearMap.mulLeft ℂ (FreeGroup.lift b (W x)).1 - LinearMap.mulRight ℂ (b x).1

/-- A tuple in `SU(2)` is conjugate to its values at words when there is an intertwiner. -/
theorem exists_conjTuple_eq_iff (W : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2)) (b : Tuple g 2) :
    (∃ k, conjTuple k b = fun x => FreeGroup.lift b (W x)) ↔
      ¬Function.Injective (intertwinerMap W b) := by
  constructor
  · rintro ⟨k, hk⟩ h
    have h1 : k.1 = 0 := h (funext fun x => by
      have h2 := congrFun hk x
      rw [conjTuple, mul_inv_eq_iff_eq_mul] at h2
      rw [map_zero]
      exact sub_eq_zero.2 (congrArg Subtype.val h2).symm)
    have h2 := (mem_specialUnitaryGroup_iff.1 k.2).2
    rw [h1, det_zero] at h2
    exact zero_ne_one h2
  · intro h
    rw [injective_iff_map_eq_zero] at h
    push Not at h
    obtain ⟨A, hA, hA0⟩ := h
    have h1 : ∀ x, (FreeGroup.lift b (W x)).1 * A = A * (b x).1 := fun x =>
      sub_eq_zero.1 (congrFun hA x)
    obtain ⟨u, hu⟩ := Szego.exists_conj_of_intertwiner (ρ := FreeGroup.lift b)
      (ρ' := FreeGroup.lift fun x => FreeGroup.lift b (W x)) hA0 fun γ => by
        induction γ using FreeGroup.induction_on with
        | C1 => simp
        | of x => simpa using h1 x
        | inv_of x hx =>
          rw [map_inv, map_inv]
          set C := FreeGroup.lift (fun x => FreeGroup.lift b (W x)) (FreeGroup.of x)
          set B := FreeGroup.lift b (FreeGroup.of x)
          calc star C.1 * A = star C.1 * (A * B.1) * star B.1 := by
                rw [mul_assoc, mul_assoc A, su_mul_star, mul_one]
            _ = A * star B.1 := by rw [← hx, ← mul_assoc, su_star_mul, one_mul]
        | mul v w hv hw =>
          rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, mul_assoc, hw, ← mul_assoc,
            hv, mul_assoc]
    exact ⟨u, funext fun x => by simpa [conjTuple] using (hu (FreeGroup.of x)).symm⟩

/-- The determinant of a linear map that depends analytically on a parameter is analytic. -/
theorem contDiffAt_linearMap_det {K V : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {T : K → V →ₗ[ℂ] V} {w : K}
    {k : WithTop ℕ∞}
    (hT : ∀ v, ContDiffAt ℝ k (fun w => T w v) w) :
    ContDiffAt ℝ k (fun w => LinearMap.det (T w)) w := by
  let b := Module.finBasis ℂ V
  simp only [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => ?_)
  exact ((LinearMap.toContinuousLinearMap
    (b.coord (σ i))).restrictScalars ℝ).contDiff.contDiffAt.comp w (hT (b i))

variable {α : SurfaceGroupExtension.centreAut g}

/-- The classes near which an automorphism acts as the identity form a closed set. -/
theorem isClosed_eventually_precompModuli_eq : IsClosed
    {m : irreducibleModuli g 2 d | ∀ᶠ m' in 𝓝 m, precompModuli α m' = m'} := by
  refine isClosed_of_closure_subset fun m hm => ?_
  choose W hW using fun x : Fin g × Fin 2 => exists_mk_map_some_eq
    (α.1 (PresentedGroup.mk _ (FreeGroup.map some (FreeGroup.of x))))
  have hfix : ∀ ρ : IrreducibleRep g 2 d, precompModuli α ρ.toModuli = ρ.toModuli ↔
      ¬Function.Injective (intertwinerMap W (tuple ρ)) := fun ρ => by
    have h1 : tuple (precompRep α ρ) = fun x => FreeGroup.lift (tuple ρ) (W x) :=
      funext fun x => Subtype.ext (((values_tuple _ x).trans (holonomy_precompRep (hW x) ρ)))
    rw [← exists_conjTuple_eq_iff, ← toModuli_precompRep, eq_comm, toModuli_eq_iff_tuple, h1]
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨K, ψ, hψ, hψ0, hψr, hψU⟩ := exists_analyticFamily
    ((isIrreducible_iff two_pos _).1 (isIrreducible_tuple ρ))
  have hψc : ∀ w, (∀ x, ContDiffAt ℝ ω (fun w => (ψ w x).1) w) → ContinuousAt ψ w := fun w h =>
    isInducing_values.continuousAt_iff.2 (continuousAt_pi.2 fun x => (h x).continuousAt)
  have hev : ∀ᶠ w in 𝓝 (0 : K), (∀ x, ContDiffAt ℝ ω (fun w => (ψ w x).1) w) ∧
      ∃ R : IrreducibleRep g 2 d, tuple R = ψ w := by
    filter_upwards [eventually_all.2 fun x => (hψ x).eventually (by simp), hψr,
      (hψc 0 hψ).eventually (hψ0.symm ▸ eventually_isIrreducible (isIrreducible_tuple ρ))] with
      w h1 h2 h3
    exact ⟨h1, exists_tuple_eq h3 (h2.trans (lift_tuple ρ))⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have : Nonempty (IrreducibleRep g 2 d) := ⟨ρ⟩
  choose! R hR using fun w hw => (hball w hw).2
  have hG : {m' | ∃ w ∈ Metric.ball (0 : K) ε, (R w).toModuli = m'} ∈ 𝓝 ρ.toModuli := by
    have h1 : ∀ᶠ ρ' in 𝓝 ρ, tuple ρ' ∈ ψ '' Metric.ball 0 ε := by
      filter_upwards [isInducing_tuple.continuous.continuousAt.eventually
        (hψU _ (Metric.ball_mem_nhds 0 hε))] with ρ' h
      exact h ((lift_tuple ρ').trans (lift_tuple ρ).symm)
    filter_upwards [isOpenQuotientMap_toModuli.isOpenMap.image_mem_nhds h1]
    rintro _ ⟨ρ', ⟨w, hw, hwρ⟩, rfl⟩
    exact ⟨w, hw, congrArg _ (injective_tuple ((hR w hw).trans hwρ))⟩
  obtain ⟨_, ⟨w₁, hw₁, rfl⟩, hm₁⟩ := mem_closure_iff_nhds.1 hm _ hG
  have hRc : ContinuousAt R w₁ := isInducing_tuple.continuousAt_iff.2
    ((hψc w₁ (hball w₁ hw₁).1).congr (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw₁] with w hw using (hR w hw).symm))
  have h2 : ∀ᶠ w in 𝓝 w₁, ¬Function.Injective (intertwinerMap W (ψ w)) := by
    filter_upwards [(isOpenQuotientMap_toModuli.continuous.continuousAt.comp hRc).eventually hm₁,
      Metric.isOpen_ball.mem_nhds hw₁] with w h3 h4
    rw [← hR w h4]
    exact (hfix _).1 h3
  have h3 : ∀ w ∈ Metric.ball (0 : K) ε, ¬Function.Injective (intertwinerMap W (ψ w)) := by
    intro w hw hinj
    obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hinj)
    have h4 : AnalyticOnNhd ℝ (fun w => LinearMap.det (P ∘ₗ intertwinerMap W (ψ w)))
        (Metric.ball 0 ε) := fun w hw => by
      refine (contDiffAt_linearMap_det (k := ω) fun A => ?_).analyticAt
      have h5 : ContDiffAt ℝ ω (fun w => intertwinerMap W (ψ w) A) w := contDiffAt_pi.2 fun x =>
        ((contDiffAt_lift (hball w hw).1 (W x)).mul contDiffAt_const).sub
          (contDiffAt_const.mul ((hball w hw).1 x))
      exact ((LinearMap.toContinuousLinearMap P).restrictScalars ℝ).contDiff.contDiffAt.comp w h5
    have h5 := h4.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : K) ε).isPreconnected hw₁ (g := fun _ => 0) (h2.mono fun w h => by
        by_contra h0
        exact h (Function.Injective.of_comp (f := P)
          (LinearMap.equivOfDetNeZero _ h0).injective)) hw
    simp [hP] at h5
  filter_upwards [hG]
  rintro _ ⟨w, hw, rfl⟩
  refine (hfix _).2 ?_
  rw [hR w hw]
  exact h3 w hw

/-- **The identity theorem** for mapping classes: an automorphism that acts as the identity on an
open set that contains an irreducible class acts as the identity on the whole moduli space. -/
theorem smul_eq_of_isOpen [PreconnectedSpace (irreducibleModuli g 2 d)]
    (hirr : Dense (irreducibleModuli g 2 d)) {V : Set (SpecialUnitaryModuli g 2 d)} (hV : IsOpen V)
    (hne : (V ∩ irreducibleModuli g 2 d).Nonempty) (h : ∀ x ∈ V, α • x = x)
    (x : SpecialUnitaryModuli g 2 d) : α • x = x := by
  obtain ⟨m, hm, hm'⟩ := hne
  have h1 := IsClopen.eq_univ (s := {m : irreducibleModuli g 2 d |
      ∀ᶠ m' in 𝓝 m, precompModuli α m' = m'})
    ⟨isClosed_eventually_precompModuli_eq, isOpen_setOfPred_eventually_nhds⟩ ⟨⟨m, hm'⟩, by
      filter_upwards [(hV.preimage continuous_subtype_val).mem_nhds hm] with m' h2
      exact Subtype.ext (inv_smul_eq_iff.2 (h m'.1 h2).symm)⟩
  have := t2Space_moduli (g := g) (n := 2) (d := d)
  refine congrFun (Continuous.ext_on hirr (isHomeomorph_smul α).continuous continuous_id
    fun m hm => ?_) x
  have h2 : ∀ᶠ m' in 𝓝 (⟨m, hm⟩ : irreducibleModuli g 2 d), precompModuli α m' = m' :=
    h1.ge (mem_univ _)
  exact (inv_smul_eq_iff.1 (congrArg Subtype.val h2.self_of_nhds)).symm

end FurtherTheory.Faithful
