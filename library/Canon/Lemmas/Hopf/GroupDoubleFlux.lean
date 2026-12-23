/-
The modules over the double of a finite group with flux in one conjugacy class.
-/
import Canon.Lemmas.Hopf.GroupDouble
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Modules of the double of a finite group with flux in one conjugacy class

Let `G` be a finite group, `x` an element and `π` a representation of the centraliser `Z` of `x`
on `W`.  The functions `f : G → W` with `f (g z) = π z⁻¹ (f g)` form a module over the Drinfeld
double of `k[G]`: a form `φ` multiplies `f g` by `φ (g x g⁻¹)` and a group element translates.
It has dimension `[G : Z] dim W`, it is simple when `π` is irreducible, and its class determines
the conjugacy class of `x` and, for a fixed `x`, the class of `π`.

## Main results

* `Hopf.DrinfeldDouble.groupHom`: algebra maps out of the double of a group algebra.
* `Hopf.DrinfeldDouble.finrank_fluxModule`: the dimension.
* `Hopf.DrinfeldDouble.isSimpleModule_fluxModule`: simplicity.
* `Hopf.DrinfeldDouble.isConj_of_fluxModule_linearEquiv`,
  `Hopf.DrinfeldDouble.exists_equiv_of_fluxModule_linearEquiv`: the module determines the pair.
-/

open TensorProduct

namespace Hopf.DrinfeldDouble

noncomputable section

variable {k G : Type*} [Field k] [Group G] [Fintype G]

section Hom

variable {A : Type*} [Ring A] [Algebra k A]
  (F : Dual k (MonoidAlgebra k G) →ₐ[k] A) (L : G →* A)

/-- The linear map `φ ⊗ a ↦ F φ * L a` on the double of a group algebra. -/
def groupHomLinear : DrinfeldDouble k (MonoidAlgebra k G) →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map F.toLinearMap (MonoidAlgebra.lift k A G L).toLinearMap

theorem groupHomLinear_inl_mul_inr (φ : Dual k (MonoidAlgebra k G)) (a : MonoidAlgebra k G) :
    groupHomLinear F L (inl k (MonoidAlgebra k G) φ * inr k (MonoidAlgebra k G) a) =
      F φ * MonoidAlgebra.lift k A G L a := by
  rw [inl_mul_inr]
  rfl

/-- The algebra map out of the double of a group algebra given by an algebra map on forms and a
map of monoids on the group, satisfying the commutation relation of the double. -/
def groupHom (h : ∀ (y : G) (φ : Dual k (MonoidAlgebra k G)),
    L y * F φ = F (Hopf.translate k (MonoidAlgebra.single y⁻¹ (1 : k))
      (MonoidAlgebra.single y 1) φ) * L y) :
    DrinfeldDouble k (MonoidAlgebra k G) →ₐ[k] A :=
  AlgHom.ofLinearMap (groupHomLinear F L)
    (by
      rw [show (1 : DrinfeldDouble k (MonoidAlgebra k G)) =
          inl k (MonoidAlgebra k G) 1 * inr k (MonoidAlgebra k G) 1 by
        rw [inl_one, inr_one, one_mul], groupHomLinear_inl_mul_inr, map_one, map_one, one_mul])
    fun u v => by
      induction u using induction_inl_mul_inr with
      | h0 => rw [zero_mul, map_zero, zero_mul]
      | hadd a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
      | hmul φ a =>
        induction v using induction_inl_mul_inr with
        | h0 => rw [mul_zero, map_zero, mul_zero]
        | hadd b c hb hc => rw [mul_add, map_add, map_add, hb, hc, mul_add]
        | hmul ψ b =>
          induction a using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a c ha hc => simp only [map_add, mul_add, add_mul, ha, hc]
          | single y r =>
            rw [← mul_one r, ← MonoidAlgebra.smul_single']
            simp only [map_smul, mul_smul_comm, smul_mul_assoc]
            congr 1
            rw [groupHomLinear_inl_mul_inr, groupHomLinear_inl_mul_inr,
              mul_assoc (inl k _ φ), ← mul_assoc (inr k _ _),
              inr_mul_inl_of_isGroupLikeElem k (MonoidAlgebra k G)
                (MonoidAlgebra.isGroupLikeElem_single_one y), MonoidAlgebra.antipode_single,
              HopfAlgebra.antipode_one, mul_assoc (inl k _ _), inr_mul_inr, ← mul_assoc (inl k _ φ),
              inl_mul_inl, groupHomLinear_inl_mul_inr, map_mul, map_mul, MonoidAlgebra.lift_single,
              one_smul, mul_assoc (F φ), mul_assoc (F φ), ← mul_assoc (L y), h y ψ, mul_assoc]

theorem groupHom_inl_mul_inr (h) (φ : Dual k (MonoidAlgebra k G)) (a : MonoidAlgebra k G) :
    groupHom F L h (inl k (MonoidAlgebra k G) φ * inr k (MonoidAlgebra k G) a) =
      F φ * MonoidAlgebra.lift k A G L a :=
  groupHomLinear_inl_mul_inr F L φ a

end Hom

variable {W W' : Type*} [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W'] {x : G}

omit [Fintype G] in
/-- An element of the centraliser of `x` fixes `x` under conjugation. -/
theorem mul_mul_inv_of_mem_centralizer (g : G) {z : G}
    (hz : z ∈ Subgroup.centralizer ({x} : Set G)) : g * z * x * (g * z)⁻¹ = g * x * g⁻¹ := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hz
  rw [mul_assoc g z x, hz]
  group

omit [Fintype G] in
/-- An element conjugating `x` to the same as `g` lies in `g` times the centraliser. -/
theorem inv_mul_mem_centralizer {g g' : G} (h : g' * x * g'⁻¹ = g * x * g⁻¹) :
    g⁻¹ * g' ∈ Subgroup.centralizer ({x} : Set G) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  calc g⁻¹ * g' * x = g⁻¹ * (g' * x * g'⁻¹) * g' := by group
    _ = g⁻¹ * (g * x * g⁻¹) * g' := by rw [h]
    _ = x * (g⁻¹ * g') := by group

variable (π : Representation k (Subgroup.centralizer ({x} : Set G)) W)
  (π' : Representation k (Subgroup.centralizer ({x} : Set G)) W')

/-- The functions `f : G → W` with `f (g z) = π z⁻¹ (f g)`. -/
def fluxSpace : Submodule k (G → W) where
  carrier := {f | ∀ (g : G) (z : Subgroup.centralizer ({x} : Set G)), f (g * z) = π z⁻¹ (f g)}
  zero_mem' := fun g z => (map_zero (π z⁻¹)).symm
  add_mem' := fun {f f'} hf hf' g z => by simp [hf g z, hf' g z]
  smul_mem' := fun c f hf g z => by simp [hf g z]

/-- The action of a form: `f g` is multiplied by the value at `g x g⁻¹`. -/
def fluxForm : Dual k (MonoidAlgebra k G) →ₐ[k] Module.End k (fluxSpace π) :=
  AlgHom.ofLinearMap
    { toFun := fun φ =>
        { toFun := fun f => ⟨fun g => φ (MonoidAlgebra.single (g * x * g⁻¹) 1) • f.1 g, fun g z =>
            by simp only [mul_mul_inv_of_mem_centralizer g z.2, f.2 g z, map_smul]⟩
          map_add' := fun f f' => Subtype.ext (funext fun g => smul_add _ _ _)
          map_smul' := fun c f => Subtype.ext (funext fun g => smul_comm _ c _) }
      map_add' := fun φ ψ => LinearMap.ext fun f => Subtype.ext (funext fun g => add_smul _ _ _)
      map_smul' := fun c φ =>
        LinearMap.ext fun f => Subtype.ext (funext fun g => smul_assoc c _ _) }
    (LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show (1 : Dual k (MonoidAlgebra k G)) (MonoidAlgebra.single (g * x * g⁻¹) 1) • f.1 g = f.1 g
      rw [Dual.one_apply, MonoidAlgebra.counit_single, Bialgebra.counit_one, one_smul]))
    fun φ ψ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show (φ * ψ) (MonoidAlgebra.single (g * x * g⁻¹) 1) • f.1 g = φ _ • ψ _ • f.1 g
      rw [Dual.mul_apply_eq_dualDistrib,
        (MonoidAlgebra.isGroupLikeElem_single_one (g * x * g⁻¹)).comul_eq_tmul_self, smul_smul]
      rfl)

omit [Fintype G] in
theorem fluxForm_apply (φ : Dual k (MonoidAlgebra k G)) (f : fluxSpace π) (g : G) :
    (fluxForm π φ f).1 g = φ (MonoidAlgebra.single (g * x * g⁻¹) 1) • f.1 g :=
  rfl

omit [Fintype G] in
/-- The translations of the functions. -/
def fluxTranslation : G →* Module.End k (fluxSpace π) where
  toFun y :=
    { toFun := fun f => ⟨fun g => f.1 (y⁻¹ * g), fun g z => by simp only [← mul_assoc, f.2 _ z]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show f.1 (1⁻¹ * g) = f.1 g
    rw [inv_one, one_mul])
  map_mul' y y' := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show f.1 ((y * y')⁻¹ * g) = f.1 (y'⁻¹ * (y⁻¹ * g))
    rw [mul_inv_rev, mul_assoc])

omit [Fintype G] in
theorem fluxTranslation_apply (y : G) (f : fluxSpace π) (g : G) :
    (fluxTranslation π y f).1 g = f.1 (y⁻¹ * g) :=
  rfl

omit [Fintype G] in
/-- The commutation relation of the translations and the forms. -/
theorem fluxTranslation_mul_fluxForm (y : G) (φ : Dual k (MonoidAlgebra k G)) :
    fluxTranslation π y * fluxForm π φ = fluxForm π (Hopf.translate k
      (MonoidAlgebra.single y⁻¹ (1 : k)) (MonoidAlgebra.single y 1) φ) * fluxTranslation π y :=
  LinearMap.ext fun f => Subtype.ext (funext fun g => by
    rw [Module.End.mul_apply, Module.End.mul_apply, fluxTranslation_apply, fluxForm_apply,
      fluxForm_apply, fluxTranslation_apply, translate_single_apply_single]
    rw [show y⁻¹ * (g * x * g⁻¹) * y = y⁻¹ * g * x * (y⁻¹ * g)⁻¹ by group])

/-- The action of the double on the functions. -/
def fluxHom : DrinfeldDouble k (MonoidAlgebra k G) →ₐ[k] Module.End k (fluxSpace π) :=
  groupHom (A := Module.End k (fluxSpace π)) (fluxForm π) (fluxTranslation π)
    (fluxTranslation_mul_fluxForm π)

/-- The module over the double of `k[G]` of flux in the class of `x` and charge `π`. -/
def FluxModule : Type _ := fluxSpace π

instance : AddCommGroup (FluxModule π) := inferInstanceAs (AddCommGroup (fluxSpace π))

instance : Module k (FluxModule π) := inferInstanceAs (Module k (fluxSpace π))

instance : Module (DrinfeldDouble k (MonoidAlgebra k G)) (FluxModule π) :=
  Module.compHom (fluxSpace π)
    (fluxHom π : DrinfeldDouble k (MonoidAlgebra k G) →+* Module.End k (fluxSpace π))

instance : IsScalarTower k (DrinfeldDouble k (MonoidAlgebra k G)) (FluxModule π) where
  smul_assoc c a f := by
    show fluxHom π (c • a) (f : fluxSpace π) = c • fluxHom π a (f : fluxSpace π)
    rw [map_smul]
    rfl

variable {π} in
/-- An element of the module as a function on the group. -/
def FluxModule.toFun (f : FluxModule π) : G → W := Subtype.val (p := (· ∈ fluxSpace π)) f

variable {π} in
omit [Fintype G] in
/-- Elements of the module with the same values are equal. -/
theorem FluxModule.ext {f f' : FluxModule π} (h : ∀ g, f.toFun g = f'.toFun g) : f = f' :=
  Subtype.ext (funext h)

variable {π} in
omit [Fintype G] in
/-- The values at a translate by the centraliser. -/
theorem FluxModule.toFun_mul (f : FluxModule π) (g : G)
    (z : Subgroup.centralizer ({x} : Set G)) : f.toFun (g * z) = π z⁻¹ (f.toFun g) :=
  Subtype.prop (p := (· ∈ fluxSpace π)) f g z

omit [Fintype G] in
/-- The values of a multiple of an element of the module. -/
theorem FluxModule.toFun_smul (c : k) (f : FluxModule π) (g : G) :
    (c • f).toFun g = c • f.toFun g :=
  rfl

/-- A form multiplies the value at `g` by its value at `g x g⁻¹`. -/
theorem inl_smul (φ : Dual k (MonoidAlgebra k G)) (f : FluxModule π) (g : G) :
    (inl k (MonoidAlgebra k G) φ • f).toFun g =
      φ (MonoidAlgebra.single (g * x * g⁻¹) 1) • f.toFun g := by
  show (fluxHom π (inl k (MonoidAlgebra k G) φ) (f : fluxSpace π)).1 g = _
  rw [← mul_one (inl k (MonoidAlgebra k G) φ), ← inr_one, fluxHom, groupHom_inl_mul_inr, map_one,
    mul_one]
  rfl

/-- A group element acts on the module by translation. -/
theorem inr_single_smul (y : G) (f : FluxModule π) (g : G) :
    (inr k (MonoidAlgebra k G) (MonoidAlgebra.single y 1) • f).toFun g = f.toFun (y⁻¹ * g) := by
  show (fluxHom π (inr k (MonoidAlgebra k G) (MonoidAlgebra.single y 1)) (f : fluxSpace π)).1 g = _
  rw [← one_mul (inr k (MonoidAlgebra k G) (MonoidAlgebra.single y 1)), ← inl_one, fluxHom,
    groupHom_inl_mul_inr, map_one, one_mul, MonoidAlgebra.lift_single, one_smul]
  rfl

/-- The element of the centraliser by which `g` differs from the chosen element of its coset. -/
def cosetDefect (g : G) : Subgroup.centralizer ({x} : Set G) :=
  ⟨(QuotientGroup.mk g : G ⧸ Subgroup.centralizer ({x} : Set G)).out⁻¹ * g,
    QuotientGroup.eq.1 (Quotient.out_eq' _)⟩

/-- A function of the module is given freely by its values on the chosen elements of the cosets of
the centraliser. -/
def fluxSpaceEquiv : fluxSpace π ≃ₗ[k] ((G ⧸ Subgroup.centralizer ({x} : Set G)) → W) where
  toFun f q := f.1 q.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨fun g => π (cosetDefect g)⁻¹ (u (QuotientGroup.mk g)), fun g z => by
    have h : (cosetDefect (g * z) : Subgroup.centralizer ({x} : Set G)) = cosetDefect g * z := by
      refine Subtype.ext ?_
      simp only [cosetDefect, QuotientGroup.mk_mul_of_mem g z.2, Subgroup.coe_mul, mul_assoc]
    simp only [h, QuotientGroup.mk_mul_of_mem g z.2, mul_inv_rev, map_mul, Module.End.mul_apply]⟩
  left_inv f := Subtype.ext (funext fun g => by
    have h := f.2 (QuotientGroup.mk g : G ⧸ Subgroup.centralizer ({x} : Set G)).out (cosetDefect g)
    simp only [cosetDefect, mul_inv_cancel_left] at h
    exact h.symm)
  right_inv u := funext fun q => by
    have h : (cosetDefect q.out : Subgroup.centralizer ({x} : Set G)) = 1 := by
      refine Subtype.ext ?_
      simp [cosetDefect]
    simp only [h, inv_one, map_one, QuotientGroup.out_eq', Module.End.one_apply]

/-- The dimension of the module is the index of the centraliser times the dimension of `W`. -/
theorem finrank_fluxModule [FiniteDimensional k W] :
    Module.finrank k (FluxModule π) =
      (Subgroup.centralizer ({x} : Set G)).index * Module.finrank k W := by
  classical
  rw [show Module.finrank k (FluxModule π) = Module.finrank k (fluxSpace π) from rfl,
    (fluxSpaceEquiv π).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    smul_eq_mul, Subgroup.index, Nat.card_eq_fintype_card, Finset.card_univ]

instance [FiniteDimensional k W] : FiniteDimensional k (FluxModule π) :=
  (fluxSpaceEquiv π).symm.finiteDimensional

omit [Group G] in
/-- The coefficient forms add up to the counit. -/
theorem sum_groupForm [DecidableEq G] :
    ∑ y : G, groupForm k G y = (1 : Dual k (MonoidAlgebra k G)) := by
  refine dual_ext_single fun a => ?_
  rw [Dual.one_apply, MonoidAlgebra.counit_single, Bialgebra.counit_one]
  show Dual.linearEquiv k (MonoidAlgebra k G) (∑ y : G, groupForm k G y)
    (MonoidAlgebra.single a 1) = 1
  rw [map_sum, LinearMap.sum_apply]
  show ∑ y : G, groupForm k G y (MonoidAlgebra.single a 1) = 1
  simp [groupForm_single]

/-- A submodule contains the functions that it contains after restriction to each fibre of
`g ↦ g x g⁻¹`. -/
theorem mem_of_forall_inl_smul_mem [DecidableEq G]
    (N : Submodule (DrinfeldDouble k (MonoidAlgebra k G)) (FluxModule π)) {f : FluxModule π}
    (h : ∀ g : G, inl k (MonoidAlgebra k G) (groupForm k G (g * x * g⁻¹)) • f ∈ N) : f ∈ N := by
  rw [← one_smul (DrinfeldDouble k (MonoidAlgebra k G)) f, ← inl_one, ← sum_groupForm, map_sum,
    Finset.sum_smul]
  refine N.sum_mem fun y _ => ?_
  by_cases hy : ∃ g : G, g * x * g⁻¹ = y
  · obtain ⟨g, rfl⟩ := hy
    exact h g
  · convert N.zero_mem
    refine FluxModule.ext (fun g => ?_)
    rw [inl_smul, groupForm_single, if_neg fun e => hy ⟨g, e⟩, zero_smul]
    rfl

/-- **The module of an irreducible representation of a centraliser is simple.** -/
theorem isSimpleModule_fluxModule [Nontrivial W]
    (hπ : ∀ U : Submodule k W, (∀ z, ∀ w ∈ U, π z w ∈ U) → U = ⊥ ∨ U = ⊤) :
    IsSimpleModule (DrinfeldDouble k (MonoidAlgebra k G)) (FluxModule π) := by
  classical
  have : Nontrivial (FluxModule π) := (fluxSpaceEquiv π).toEquiv.nontrivial
  refine (isSimpleModule_iff _ _).2 { eq_bot_or_eq_top := fun N => ?_ }
  by_cases hN : N = ⊥
  · exact Or.inl hN
  refine Or.inr (eq_top_iff.2 fun f _ => mem_of_forall_inl_smul_mem π N fun g => ?_)
  -- the values at `1` of the functions in `N` fill `W`
  let U : Submodule k W :=
    { carrier := {w | ∃ n ∈ N, n.toFun 1 = w}
      zero_mem' := ⟨0, N.zero_mem, rfl⟩
      add_mem' := fun ⟨a, ha, ea⟩ ⟨b, hb, eb⟩ => ⟨a + b, N.add_mem ha hb, by rw [← ea, ← eb]; rfl⟩
      smul_mem' := fun c _ ⟨a, ha, ea⟩ =>
        ⟨c • a, N.smul_of_tower_mem c ha, by rw [← ea]; rfl⟩ }
  have hU : U = ⊤ := by
    refine (hπ U fun z w ⟨n, hn, e⟩ =>
      ⟨_, N.smul_mem (inr k (MonoidAlgebra k G) (MonoidAlgebra.single (z : G) 1)) hn, ?_⟩).resolve_left
        fun hbot => ?_
    · rw [inr_single_smul, mul_one, ← e,
        show (z : G)⁻¹ = 1 * ((z⁻¹ : Subgroup.centralizer ({x} : Set G)) : G) by simp,
        n.toFun_mul 1 z⁻¹, inv_inv]
    · obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff N).1 hN
      refine hn0 (FluxModule.ext (fun a => ?_))
      have : n.toFun a ∈ U := ⟨_,
        N.smul_mem (inr k (MonoidAlgebra k G) (MonoidAlgebra.single a⁻¹ 1)) hn, by
          rw [inr_single_smul, inv_inv, mul_one]⟩
      rw [hbot, Submodule.mem_bot] at this
      exact this
  obtain ⟨n, hn, hfn⟩ : f.toFun g ∈ U := hU ▸ Submodule.mem_top
  have hm := N.smul_mem (inl k (MonoidAlgebra k G) (groupForm k G (g * x * g⁻¹)))
    (N.smul_mem (inr k (MonoidAlgebra k G) (MonoidAlgebra.single g 1)) hn)
  convert hm using 1
  refine FluxModule.ext (fun a => ?_)
  rw [inl_smul, inl_smul, inr_single_smul, groupForm_single]
  split_ifs with ha
  · have hz := inv_mul_mem_centralizer ha
    rw [show g⁻¹ * a = 1 * ((⟨_, hz⟩ : Subgroup.centralizer ({x} : Set G)) : G) by simp,
      n.toFun_mul, hfn]
    conv_lhs => rw [show a = g * ((⟨_, hz⟩ : Subgroup.centralizer ({x} : Set G)) : G) by simp,
      f.toFun_mul]
  · rw [zero_smul, zero_smul]

/-- Isomorphic modules have fluxes in the same conjugacy class. -/
theorem isConj_of_fluxModule_linearEquiv {x' : G} {V : Type*} [AddCommGroup V] [Module k V]
    [Nontrivial W] (σ : Representation k (Subgroup.centralizer ({x'} : Set G)) V)
    (e : FluxModule π ≃ₗ[DrinfeldDouble k (MonoidAlgebra k G)] FluxModule σ) : IsConj x x' := by
  classical
  by_contra hne
  have : Nontrivial (FluxModule π) := (fluxSpaceEquiv π).toEquiv.nontrivial
  obtain ⟨f, hf⟩ := exists_ne (0 : FluxModule π)
  refine hf ((Submodule.mem_bot (DrinfeldDouble k (MonoidAlgebra k G))).1
    (mem_of_forall_inl_smul_mem π ⊥ fun g => (Submodule.mem_bot _).2 (e.injective ?_)))
  rw [map_smul, map_zero]
  refine FluxModule.ext (fun a => ?_)
  rw [inl_smul, groupForm_single, if_neg fun h => hne ?_, zero_smul]
  · rfl
  · rw [isConj_iff]
    refine ⟨a⁻¹ * g, ?_⟩
    calc a⁻¹ * g * x * (a⁻¹ * g)⁻¹ = a⁻¹ * (g * x * g⁻¹) * a := by group
      _ = a⁻¹ * (a * x' * a⁻¹) * a := by rw [h]
      _ = x' := by group

omit [Fintype G] in
/-- The function supported on the centraliser with the value `w` at `1`. -/
def centralFun (w : W) : FluxModule π :=
  open scoped Classical in
  (⟨fun g => if h : g ∈ Subgroup.centralizer ({x} : Set G) then π ⟨g, h⟩⁻¹ w else 0, fun g z => by
    beta_reduce
    by_cases h : g ∈ Subgroup.centralizer ({x} : Set G)
    · rw [dif_pos h, dif_pos ((Subgroup.mul_mem_cancel_right _ z.2).2 h), ← Module.End.mul_apply,
        ← map_mul, ← mul_inv_rev]
      rfl
    · rw [dif_neg h, dif_neg fun h' => h ((Subgroup.mul_mem_cancel_right _ z.2).1 h'),
        map_zero]⟩ : fluxSpace π)

omit [Fintype G] in
theorem centralFun_one (w : W) : (centralFun π w).toFun 1 = w := by
  classical
  show dite _ _ _ = w
  rw [dif_pos (one_mem _), show (⟨(1 : G), one_mem _⟩ : Subgroup.centralizer ({x} : Set G)) = 1
    from rfl, inv_one, map_one, Module.End.one_apply]

/-- A function supported on the centraliser is determined by its value at `1`. -/
theorem eq_centralFun [DecidableEq G] (f : FluxModule π)
    (hf : inl k (MonoidAlgebra k G) (groupForm k G x) • f = f) :
    f = centralFun π (f.toFun 1) := by
  classical
  refine FluxModule.ext (fun g => ?_)
  show _ = dite _ _ _
  by_cases h : g ∈ Subgroup.centralizer ({x} : Set G)
  · rw [dif_pos h, ← f.toFun_mul 1 ⟨g, h⟩, one_mul]
  · rw [dif_neg h]
    conv_lhs => rw [← hf, inl_smul, groupForm_single,
      if_neg fun e => h (by simpa using inv_mul_mem_centralizer (g := 1) (g' := g) (by simpa using e))]
    exact zero_smul k _

/-- The form of `x` fixes the functions supported on the centraliser. -/
theorem inl_smul_centralFun [DecidableEq G] (w : W) :
    inl k (MonoidAlgebra k G) (groupForm k G x) • centralFun π w = centralFun π w := by
  classical
  refine FluxModule.ext (fun g => ?_)
  rw [inl_smul, groupForm_single]
  show _ • dite _ _ _ = dite _ _ _
  by_cases h : g ∈ Subgroup.centralizer ({x} : Set G)
  · have := mul_mul_inv_of_mem_centralizer (x := x) 1 h
    rw [one_mul, one_mul, inv_one, mul_one] at this
    rw [if_pos this, one_smul]
  · rw [dif_neg h, smul_zero]

/-- Translation by an element of the centraliser is the representation at the value at `1`. -/
theorem inr_single_smul_apply_one (z : Subgroup.centralizer ({x} : Set G)) (f : FluxModule π) :
    (inr k (MonoidAlgebra k G) (MonoidAlgebra.single (z : G) 1) • f).toFun 1 =
      π z (f.toFun 1) := by
  rw [inr_single_smul, mul_one,
    show (z : G)⁻¹ = 1 * ((z⁻¹ : Subgroup.centralizer ({x} : Set G)) : G) by simp,
    f.toFun_mul 1 z⁻¹, inv_inv]

/-- **With the flux fixed, the module determines the representation of the centraliser.** -/
theorem exists_equiv_of_fluxModule_linearEquiv
    (e : FluxModule π ≃ₗ[DrinfeldDouble k (MonoidAlgebra k G)] FluxModule π') :
    ∃ T : W ≃ₗ[k] W', ∀ z w, T (π z w) = π' z (T w) := by
  classical
  have key : ∀ w, e (centralFun π w) = centralFun π' ((e (centralFun π w)).toFun 1) := fun w =>
    eq_centralFun π' _ (by rw [← map_smul, inl_smul_centralFun])
  have key' : ∀ w, e.symm (centralFun π' w) =
      centralFun π ((e.symm (centralFun π' w)).toFun 1) := fun w =>
    eq_centralFun π _ (by rw [← map_smul, inl_smul_centralFun])
  have hadd : ∀ w w', centralFun π (w + w') = centralFun π w + centralFun π w' := fun w w' => by
    refine FluxModule.ext fun g => ?_
    show dite (g ∈ Subgroup.centralizer ({x} : Set G)) (fun h => π ⟨g, h⟩⁻¹ (w + w')) (fun _ => 0) =
      dite (g ∈ Subgroup.centralizer ({x} : Set G)) (fun h => π ⟨g, h⟩⁻¹ w) (fun _ => 0) +
        dite (g ∈ Subgroup.centralizer ({x} : Set G)) (fun h => π ⟨g, h⟩⁻¹ w') (fun _ => 0)
    split_ifs with h <;> simp
  have hsmul : ∀ (c : k) w, centralFun π (c • w) = c • centralFun π w := fun c w => by
    refine FluxModule.ext fun g => ?_
    rw [FluxModule.toFun_smul]
    show dite _ _ _ = c • dite (g ∈ Subgroup.centralizer ({x} : Set G)) _ _
    split_ifs with h <;> simp
  let T : W ≃ₗ[k] W' :=
    { toFun := fun w => (e (centralFun π w)).toFun 1
      map_add' := fun w w' => by rw [hadd, map_add]; rfl
      map_smul' := fun c w => by
        rw [hsmul]
        exact congrArg (FluxModule.toFun · 1)
          ((e.toLinearMap.restrictScalars k).map_smul c (centralFun π w))
      invFun := fun w => (e.symm (centralFun π' w)).toFun 1
      left_inv := fun w => by
        beta_reduce
        rw [← key w, e.symm_apply_apply, centralFun_one]
      right_inv := fun w => by
        beta_reduce
        rw [← key' w, e.apply_symm_apply, centralFun_one] }
  refine ⟨T, fun z w => ?_⟩
  show (e (centralFun π (π z w))).toFun 1 = π' z _
  rw [show centralFun π (π z w) =
      inr k (MonoidAlgebra k G) (MonoidAlgebra.single (z : G) 1) • centralFun π w by
    rw [eq_centralFun π (inr k (MonoidAlgebra k G) (MonoidAlgebra.single (z : G) 1) • _) ?_,
      inr_single_smul_apply_one, centralFun_one]
    rw [← mul_smul, show inl k (MonoidAlgebra k G) (groupForm k G x) *
          inr k (MonoidAlgebra k G) (MonoidAlgebra.single (z : G) 1) =
        inr k (MonoidAlgebra k G) (MonoidAlgebra.single (z : G) 1) *
          inl k (MonoidAlgebra k G) (groupForm k G x) by
      rw [inr_single_mul_inl_groupForm, Subgroup.mem_centralizer_singleton_iff.1 z.2,
        mul_inv_cancel_right], mul_smul, inl_smul_centralFun],
    map_smul, inr_single_smul_apply_one]
  rfl

end

end Hopf.DrinfeldDouble
