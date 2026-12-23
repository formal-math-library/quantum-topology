/-
Incompressibility and peripheral classes of tori with injective translations.
-/
import Canon.Lemmas.Hyperbolic.Endgame.CollarLift
import Canon.Manifold3.Incompressible
import Mathlib.Analysis.Convex.Contractible

/-!
# Tori seen in a simply connected covering

A torus whose lift to the plane has injective translations is `π₁`-injective: a loop of it that
is null in the ambient space lifts to a closed loop of the plane.  An isomorphism of fundamental
groups that carries peripheral subgroups to peripheral subgroups, every class being met, carries
the peripheral classes onto the peripheral classes.

## Main results

* `Hyperbolic.isPi1Injective_of_collarLift`: injective translations give incompressible tori.
* `FundamentalGroup.image_peripheralClassesB_eq`: the criterion for preserving the classes.
-/

noncomputable section

open Set Topology Function
open scoped unitInterval
open SmoothEulerStructure (torusExp torusExp_surjective)

namespace FundamentalGroup

/-- An isomorphism that carries a peripheral subgroup of each point to a peripheral subgroup, with
every class of the target reached, carries the classes onto the classes. -/
theorem image_peripheralClassesB_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {x : X} {y : Y} (φ : FundamentalGroup X x ≃* FundamentalGroup Y y)
    (h₁ : ∀ a : A, ∃ (γ : Path (a : X) x) (b : B) (γ' : Path (b : Y) y),
      (peripheralSubgroupB A a γ).map φ.toMonoidHom = peripheralSubgroupB B b γ')
    (h₂ : ∀ b : B, ∃ (γ' : Path (b : Y) y) (a : A) (γ : Path (a : X) x),
      (peripheralSubgroupB A a γ).map φ.toMonoidHom = peripheralSubgroupB B b γ') :
    Set.image (Set.image (Subgroup.map φ.toMonoidHom)) (peripheralClassesB A x) =
      peripheralClassesB B y := by
  ext S'
  constructor
  · rintro ⟨_, ⟨a, δ, rfl⟩, rfl⟩
    obtain ⟨γ, b, γ', h⟩ := h₁ a
    refine ⟨b, γ', ?_⟩
    rw [setOf_conj_peripheralSubgroup_eq A a δ γ, image_map_setOf_conj _ φ.surjective, h]
  · rintro ⟨b, δ', rfl⟩
    obtain ⟨γ', a, γ, h⟩ := h₂ b
    refine ⟨_, ⟨a, γ, rfl⟩, ?_⟩
    rw [image_map_setOf_conj _ φ.surjective, h, setOf_conj_peripheralSubgroup_eq B b γ' δ']

end FundamentalGroup

namespace Hyperbolic

variable {M E G : Type*} [TopologicalSpace M] [TopologicalSpace E] [Group G] [MulAction G E]
  {p : E → M}

/-- **Tori with injective translations are `π₁`-injective.** -/
theorem isPi1Injective_of_collarLift (hp : IsQuotientCoveringMap p G) {A : Set M} {n : ℕ}
    (T : Fin n × (Circle × Circle) ≃ₜ A) (k : C(A × I, M)) (hk0 : ∀ y, k (y, 0) = (y : M))
    (κ : Fin n → C((ℝ × ℝ) × I, E)) (α : Fin n → (Multiplicative (ℤ × ℤ) →* G))
    (hα : ∀ j, Injective (α j)) (hκ : ∀ j v s, p (κ j (v, s)) = k (T (j, torusExp v), s))
    (hκα : ∀ j m v s, κ j (v + intVec m, s) = α j (Multiplicative.ofAdd m) • κ j (v, s)) :
    Manifold3.IsPi1Injective A := by
  intro a
  rw [injective_iff_map_eq_one]
  intro δ
  induction δ using Quotient.inductionOn with
  | _ l =>
  intro hl
  have cov := hp.isCoveringMap
  have hconst : ∀ t, (T.symm (l t)).1 = (T.symm a).1 := fun t => by
    have h1 : (T.symm (l t)).1 = (T.symm (l 0)).1 := PreconnectedSpace.constant inferInstance
      (continuous_fst.comp (T.symm.continuous.comp l.continuous))
    rw [h1, l.source]
  set j := (T.symm a).1 with hj
  -- lift the torus coordinates of the loop to the plane
  obtain ⟨v₀, hv₀⟩ := torusExp_surjective (T.symm a).2
  obtain ⟨V₁, hV₁, hV₁0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => (T.symm (l t)).2.1, (continuous_fst.comp continuous_snd).comp
      (T.symm.continuous.comp l.continuous)⟩ (2 * Real.pi * v₀.1) (by
      show (T.symm (l 0)).2.1 = _
      rw [l.source, ← hv₀]; rfl)
  obtain ⟨V₂, hV₂, hV₂0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => (T.symm (l t)).2.2, (continuous_snd.comp continuous_snd).comp
      (T.symm.continuous.comp l.continuous)⟩ (2 * Real.pi * v₀.2) (by
      show (T.symm (l 0)).2.2 = _
      rw [l.source, ← hv₀]; rfl)
  let V : C(I, ℝ × ℝ) := ⟨fun t => (V₁ t / (2 * Real.pi), V₂ t / (2 * Real.pi)), by fun_prop⟩
  have hV : ∀ t, T (j, torusExp (V t)) = l t := fun t => by
    have h1 := congrFun hV₁ t
    have h2 := congrFun hV₂ t
    simp only [comp_apply, ContinuousMap.coe_mk] at h1 h2
    have h3 : torusExp (V t) = (T.symm (l t)).2 := by
      simp only [torusExp, V, ContinuousMap.coe_mk, mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact Prod.ext h1 h2
    rw [h3, ← hconst t]
    exact T.apply_symm_apply _
  have hV0 : V 0 = v₀ := by
    simp only [V, ContinuousMap.coe_mk, hV₁0, hV₂0]
    exact Prod.ext (mul_div_cancel_left₀ _ Real.two_pi_pos.ne')
      (mul_div_cancel_left₀ _ Real.two_pi_pos.ne')
  obtain ⟨m, hm⟩ := (SmoothEulerStructure.torusExp_eq_iff v₀ (V 1)).1 (by
    have h1 := hV 1
    have h0 := hV 0
    rw [l.target, ← l.source, ← h0, hV0] at h1
    exact congrArg Prod.snd (T.injective h1.symm))
  -- the lift of the loop closes as the loop is null
  let L : Path (κ j (v₀, 0)) (κ j (v₀ + intVec m, 0)) :=
    { toFun := fun t => κ j (V t, 0)
      continuous_toFun := by fun_prop
      source' := by rw [hV0]
      target' := by rw [hm] }
  have hpL : ∀ t, p (L t) = (l t : M) := fun t => by
    show p (κ j (V t, 0)) = _
    rw [hκ, hk0, hV]
  have hp0 : p (κ j (v₀, 0)) = (a : M) := by
    rw [hκ, hk0, hv₀]
    exact congrArg Subtype.val (T.apply_symm_apply a)
  have h1 := monodromy_eq_of_lift cov (l.map continuous_subtype_val) L hpL
  have h2 := monodromy_eq_of_lift cov (Path.refl (a : M)) (Path.refl (κ j (v₀, 0))) fun _ => hp0
  have hl' : Path.Homotopic.Quotient.mk (l.map continuous_subtype_val) =
      Path.Homotopic.Quotient.mk (Path.refl (a : M)) := hl
  rw [hl'] at h1
  have h3 : κ j (v₀, 0) = κ j (v₀ + intVec m, 0) := congrArg Subtype.val (h2.symm.trans h1)
  rw [hκα] at h3
  have h4 : α j (Multiplicative.ofAdd m) = 1 := hp.isCancelSMul.right_cancel _ _ (κ j (v₀, 0))
    (by rw [one_smul]; exact h3.symm)
  rw [map_eq_one_iff _ (hα j), ofAdd_eq_one] at h4
  subst h4
  -- a closed loop of the plane is null
  let W : Path v₀ v₀ :=
    { toFun := V
      continuous_toFun := V.continuous
      source' := hV0
      target' := by rw [hm]; simp [intVec] }
  have hτ : Continuous torusExp :=
    (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul continuous_snd))
  let g : C(ℝ × ℝ, A) := ⟨fun v => T (j, torusExp v),
    T.continuous.comp (continuous_const.prodMk hτ)⟩
  have hga : g v₀ = a := by
    show T (j, torusExp v₀) = a
    rw [hv₀]
    exact T.apply_symm_apply a
  have hW : Path.Homotopic.Quotient.mk W = Path.Homotopic.Quotient.mk (Path.refl v₀) :=
    Subsingleton.elim _ _
  have e1 : l = (W.map g.continuous).cast hga.symm hga.symm :=
    Path.ext (funext fun t => (hV t).symm)
  have e2 : Path.refl a = ((Path.refl v₀).map g.continuous).cast hga.symm hga.symm :=
    Path.ext (funext fun _ => hga.symm)
  show Path.Homotopic.Quotient.mk l = Path.Homotopic.Quotient.mk (Path.refl a)
  rw [e1, e2, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast]
  exact congrArg (fun q => Path.Homotopic.Quotient.cast q hga.symm hga.symm)
    (congrArg (fun q : Path.Homotopic.Quotient v₀ v₀ => q.map g) hW)

end Hyperbolic

end
