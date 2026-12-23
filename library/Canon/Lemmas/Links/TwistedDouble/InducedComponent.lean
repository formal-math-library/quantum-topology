/-
The homogeneous components of an induced module over the twisted quantum double.
-/
import Canon.Lemmas.Links.TwistedDouble.InvariantSubspace
import Canon.Lemmas.Links.TwistedDouble.StabilizerRep
import Canon.Published.TwistedDouble.InducedModule

/-!
# Components of induced modules

Let `V` be an `α_g`-projective representation of the centralizer of `g`. The component of degree `g`
of the module over `D^ω G` induced from `V` is `V` itself, through the value at `1`
(`Published.TwistedDouble.stabilizerRepInducedIso`), and the components of degrees that are not
conjugate to `g` vanish (`Published.TwistedDouble.isConj_of_component_ne_bot`).
-/

universe u

open CategoryTheory FurtherTheory.TwistedDouble groupCohomology RepresentationTheory
  TwistedQuantumDouble

noncomputable section

namespace Published.TwistedDouble

variable {k G : Type u} [Field k] [Group G] [Fintype G] [DecidableEq G] {ω : G × G × G → kˣ}
  {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)} {g : G}
  {V : TwistedFDRep.Obj.{u, u, u} k (Subgroup.centralizer {g}) (stabilizerCocycle ω g)}

/-- The action of a basis element of `D^ω G` on the induced module. -/
theorem op_inducedModule_apply (h y x : G) (f : inducedModule g V hω) :
    ((inducedModule g V hω).op h y f).1 x =
      if g = x * h * x⁻¹ then (theta ω g x y : k) • f.1 (x * y) else 0 := by
  rw [RepObj.op]
  exact congrArg (fun F : inducedSpace ω g V →ₗ[k] inducedSpace ω g V => (F f).1 x)
    ((e ω).constr_basis k (fun p => inducedOp (V := V) hω p.1 p.2) (h, y))

omit [Fintype G] [DecidableEq G] in
/-- The defining relation of the vectors of the induced module. -/
theorem ρ_apply (f : inducedSpace ω g V) (c : Subgroup.centralizer {g}) (x : G) :
    (V.ρ c : V.V →ₗ[k] V.V) (f.1 x) = (theta ω g c x : k) • f.1 (c * x) :=
  f.2 c x

/-- The value at `1` of the image of a function under the operator of an element of the
centralizer. -/
theorem op_inducedModule_one (c : Subgroup.centralizer {g}) (f : inducedModule g V hω) :
    ((inducedModule g V hω).op g c f).1 1 = (V.ρ c : V.V →ₗ[k] V.V) (f.1 1) := by
  have h := ρ_apply f c 1
  rw [theta_one_snd hω, Units.val_one, one_smul, mul_one] at h
  rw [op_inducedModule_apply, if_pos (by group), theta_one_fst hω, Units.val_one, one_smul, one_mul]
  exact h.symm

/-- The value at `x` of a function is the value at `1` of its image under `e (g, x)`. -/
theorem op_inducedModule_self (x : G) (f : inducedModule g V hω) :
    ((inducedModule g V hω).op g x f).1 1 = f.1 x := by
  rw [op_inducedModule_apply, if_pos (by group), theta_one_fst hω, Units.val_one, one_smul, one_mul]

/-- The value at `x` of the image of a function under the operator that moves the degree `g` to
`x⁻¹ g x`. -/
theorem op_inv_inducedModule (x : G) (f : inducedModule g V hω) :
    ((inducedModule g V hω).op (x⁻¹ * g * x) x⁻¹ f).1 x = (theta ω g x x⁻¹ : k) • f.1 1 := by
  rw [op_inducedModule_apply, if_pos (by group), mul_inv_cancel]

/-- The projection to the component of degree `h` restricts a function to the elements `x` such that
`g = x h x⁻¹`. -/
theorem proj_inducedModule_apply (h x : G) (f : inducedModule g V hω) :
    ((inducedModule g V hω).proj h f).1 x = if g = x * h * x⁻¹ then f.1 x else 0 := by
  rw [RepObj.proj, op_inducedModule_apply, theta_one_snd hω, Units.val_one, one_smul, mul_one]

/-- The component of degree `h` of an induced module vanishes unless `h` is conjugate to `g`. -/
theorem isConj_of_component_ne_bot {h : G} (hh : component (inducedModule g V hω) h ≠ ⊥) :
    IsConj g h := by
  obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff _).1 hh
  by_contra hc
  refine h0 ((mem_component.1 hf).symm.trans (Subtype.ext (funext fun x => ?_)))
  rw [proj_inducedModule_apply, if_neg fun e => hc (isConj_iff.2 ⟨x, e.symm⟩).symm]
  rfl

/-- A vector of degree `x⁻¹ g x` of the induced module is determined by its value at `x`. -/
theorem ext_of_proj {x : G} {f f' : inducedModule g V hω}
    (hf : (inducedModule g V hω).proj (x⁻¹ * g * x) f = f)
    (hf' : (inducedModule g V hω).proj (x⁻¹ * g * x) f' = f') (h : f.1 x = f'.1 x) : f = f' := by
  refine Subtype.ext (funext fun z => ?_)
  rw [← hf, ← hf', proj_inducedModule_apply, proj_inducedModule_apply]
  split_ifs with hz
  · have hc : z * x⁻¹ ∈ Subgroup.centralizer {g} := by
      rw [Subgroup.mem_centralizer_singleton_iff]
      conv_rhs => rw [hz]
      group
    have h₁ := ρ_apply f ⟨_, hc⟩ x
    rw [h, ρ_apply f' ⟨_, hc⟩ x, inv_mul_cancel_right] at h₁
    exact (smul_right_injective _ (Units.ne_zero _) h₁).symm
  · rfl

variable (hω) in
/-- The vector of degree `g` of the induced module with the value `v` at `1`. -/
def ofValueOne (v : V.V) : inducedModule g V hω :=
  ⟨fun x => if h : x * g = g * x then
    (V.ρ ⟨x, Subgroup.mem_centralizer_singleton_iff.2 h⟩ : V.V →ₗ[k] V.V) v else 0, by
    intro c x
    have hc : c * x * g = g * (c * x) ↔ x * g = g * x := by
      rw [mul_assoc, ← mul_assoc g, ← Subgroup.mem_centralizer_singleton_iff.1 c.2, mul_assoc,
        mul_right_inj]
    by_cases h : x * g = g * x
    · have hx : x ∈ Subgroup.centralizer {g} := Subgroup.mem_centralizer_singleton_iff.2 h
      beta_reduce
      rw [dif_pos h, dif_pos (hc.2 h)]
      refine (LinearMap.congr_fun (V.map_mul c ⟨x, hx⟩) v).trans ?_
      rw [← theta_eq_stabilizerCocycle]
      rfl
    · beta_reduce
      rw [dif_neg h, dif_neg (mt hc.1 h), map_zero, smul_zero]⟩

omit [Fintype G] [DecidableEq G] in
include hω in
/-- The identity acts as the identity in a projective representation with cocycle `α_g`. -/
theorem ρ_one : (V.ρ 1 : V.V →ₗ[k] V.V) = LinearMap.id := by
  have h := V.map_mul 1 1
  have h1 : stabilizerCocycle ω g 1 1 = 1 := by
    rw [← theta_eq_stabilizerCocycle, Subgroup.coe_one, theta_one_fst hω]
  rw [h1, Units.val_one, one_smul, mul_one] at h
  exact LinearMap.ext fun v => (V.ρ 1).toLinearEquiv.injective (LinearMap.congr_fun h v)

@[simp]
theorem ofValueOne_one (v : V.V) : (ofValueOne hω v).1 1 = v :=
  (dif_pos ((one_mul g).trans (mul_one g).symm)).trans (LinearMap.congr_fun (ρ_one (hω := hω)) v)

theorem ofValueOne_of_ne {x : G} (h : ¬x * g = g * x) (v : V.V) : (ofValueOne hω v).1 x = 0 :=
  dif_neg h

theorem proj_ofValueOne (v : V.V) :
    (inducedModule g V hω).proj g (ofValueOne hω v) = ofValueOne hω v := by
  refine Subtype.ext (funext fun x => ?_)
  rw [proj_inducedModule_apply]
  split_ifs with h
  · rfl
  · exact (ofValueOne_of_ne (fun e => h (eq_mul_inv_of_mul_eq e.symm)) v).symm

variable (hω g V) in
/-- The value at `1`, as an isomorphism from the component of degree `g` of the induced module to
`V`. -/
def valueOne : component (inducedModule g V hω) g ≃ₗ[k] V.V where
  toFun f := f.1.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨ofValueOne hω v, mem_component.2 (proj_ofValueOne v)⟩
  left_inv f := by
    have hg : (1 : G)⁻¹ * g * 1 = g := by group
    refine Subtype.ext (ext_of_proj (x := 1) ?_ ?_ (ofValueOne_one (hω := hω) _))
    · rw [hg]
      exact proj_ofValueOne _
    · rw [hg]
      exact mem_component.1 f.2
  right_inv v := ofValueOne_one (hω := hω) v

variable (hω g V) in
/-- The projective representation of the centralizer of `g` on the component of degree `g` of the
module induced from `V` is `V`. -/
def stabilizerRepInducedIso : stabilizerRep (inducedModule g V hω) g ≅ V :=
  projIsoMk (X := stabilizerRep (inducedModule g V hω) g) (valueOne hω g V)
    fun c f => op_inducedModule_one c f.1

end Published.TwistedDouble
