import Canon.Lemmas.LanglandsStatement.Semipurity.RegularOnExt
import Canon.Lemmas.LanglandsStatement.Semipurity.InducedModule
import Canon.Lemmas.LanglandsStatement.Semipurity.TransversalRegular
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Extensions out of induced modules by a torsion module

If multiplication by `z` is locally nilpotent on a `D`-module `L` and `F` is finitely generated
over `R`, every extension of `D ⊗ F` by `L` is killed by a power of `z`. When the `z_i` are dual to
commuting vector fields acting on `F`, the induced endomorphisms therefore act by a regular family
on these extensions, and those of their quotient by `L` vanish below the number of the `z_i`.

## Main results

* `Semipurity.exists_extPrecomp_scalarEnd_eq_zero`: the torsion.
* `Semipurity.subsingleton_ext_induced`: the vanishing.
-/

universe t w u

open CategoryTheory Abelian TensorProduct CochainComplex

open scoped ModuleCat

noncomputable section

namespace Semipurity

variable {k : Type t} [Field k] {R D : Type u} [CommRing R] [Ring D] {ψ : R →+* D} [Module R D]
  [SMulCommClass R D D] (hright : ∀ (r : R) (P : D), r • P = P * ψ r) [Algebra k D]

section

variable {F G : Type u} [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]

/-- The map of induced modules given by a map of coefficients. -/
def inducedMap (g : F →ₗ[R] G) : ModuleCat.of D (D ⊗[R] F) ⟶ ModuleCat.of D (D ⊗[R] G) :=
  ModuleCat.ofHom
    { toFun := g.lTensor D
      map_add' := map_add _
      map_smul' := fun P x => by
        rw [RingHom.id_apply]
        induction x using TensorProduct.induction_on with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | tmul Q m => rw [smul_tmul', LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, smul_tmul']
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }

variable (D F) in
/-- Multiplication of the coefficients by a function. -/
def scalarEnd (a : R) : ModuleCat.of D (D ⊗[R] F) ⟶ ModuleCat.of D (D ⊗[R] F) :=
  inducedMap (a • LinearMap.id)

@[simp]
theorem scalarEnd_tmul (a : R) (P : D) (m : F) :
    (scalarEnd D F a).hom (P ⊗ₜ[R] m) = P ⊗ₜ[R] (a • m) :=
  rfl

theorem scalarEnd_apply (a : R) (x : D ⊗[R] F) : (scalarEnd D F a).hom x = a • x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | tmul P m => rw [scalarEnd_tmul, tmul_smul]
  | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (smul_add a x y).symm)

theorem scalarEnd_mul (a b : R) : scalarEnd D F (a * b) = scalarEnd D F a ≫ scalarEnd D F b :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    change (scalarEnd D F (a * b)).hom x = (scalarEnd D F b).hom ((scalarEnd D F a).hom x)
    rw [scalarEnd_apply, scalarEnd_apply, scalarEnd_apply, mul_comm, mul_smul])

theorem scalarEnd_comm (g : F →ₗ[R] G) (a : R) :
    inducedMap g ≫ scalarEnd D G a = scalarEnd D F a ≫ inducedMap g :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    change (scalarEnd D G a).hom ((inducedMap g).hom x) =
      (inducedMap g).hom ((scalarEnd D F a).hom x)
    rw [scalarEnd_apply, scalarEnd_apply]
    exact ((g.lTensor D).map_smul a x).symm)

end

/-- Endomorphisms that satisfy the relations of the Weyl algebra with endomorphisms acting locally
nilpotently on extensions act by a regular family on them. -/
theorem exists_isRegularFamily_ext [CharZero k] [HasExt.{w} (ModuleCat.{u} D)] {e : ℕ}
    {M L : ModuleCat.{u} D} (f x : Fin e → (M ⟶ M)) (hff : ∀ i l, f i ≫ f l = f l ≫ f i)
    (hxx : ∀ i l, x i ≫ x l = x l ≫ x i) (hfx : ∀ l, f l ≫ x l = 𝟙 M + x l ≫ f l)
    (hfx' : ∀ i l, i ≠ l → f i ≫ x l = x l ≫ f i) (j : ℕ)
    (htor : ∀ l (α : Ext.{w} M L j), ∃ a, (extPrecomp k (x l) L j ^ a) α = 0) :
    ∃ b : Ext.{w} M L j →ₗ[k] ↥(⨅ l, LinearMap.ker (extPrecomp k (x l) L j)),
      (∀ β : ↥(⨅ l, LinearMap.ker (extPrecomp k (x l) L j)), b β = β) ∧
        IsRegularFamily (fun l => extPrecomp k (f l) L j) b := by
  have hcomp : ∀ (g g' : M ⟶ M) (α : Ext.{w} M L j),
      (extPrecomp k g L j * extPrecomp k g' L j) α = extPrecomp k (g ≫ g') L j α :=
    fun g g' α => extPrecomp_comp g g' α
  exact WeylTorsion.exists_isRegularFamily
    (x := fun l => extPrecomp k (x l) L j) (d := fun l => extPrecomp k (f l) L j)
    (fun l => LinearMap.ext fun α => by
      rw [LinearMap.sub_apply, hcomp, hcomp, hfx, Module.End.one_apply, sub_eq_iff_eq_add]
      change (Ext.mk₀ _).comp α (zero_add j) = α + (Ext.mk₀ _).comp α (zero_add j)
      rw [Ext.mk₀_add, Ext.add_comp, Ext.mk₀_id_comp])
    (fun l l' h => LinearMap.ext fun α => by rw [hcomp, hcomp, hfx' l' l h.symm])
    (fun l l' => LinearMap.ext fun α => by rw [hcomp, hcomp, hxx])
    (fun l l' => LinearMap.ext fun α => by rw [hcomp, hcomp, hff])
    htor

/-- Powers of a scalar acting on extensions. -/
theorem extPrecomp_scalarEnd_pow [HasExt.{w} (ModuleCat.{u} D)] {F : Type u} [AddCommGroup F]
    [Module R F] {L : ModuleCat.{u} D} (z : R) (j a : ℕ)
    (α : Ext.{w} (ModuleCat.of D (D ⊗[R] F)) L j) :
    (extPrecomp k (scalarEnd D F z) L j ^ a) α = extPrecomp k (scalarEnd D F (z ^ a)) L j α := by
  induction a with
  | zero =>
    rw [pow_zero, pow_zero, Module.End.one_apply]
    refine (Ext.mk₀_id_comp α).symm.trans (congrArg (fun g => (Ext.mk₀ g).comp α (zero_add j))
      (ModuleCat.hom_ext (LinearMap.ext fun y => ?_)))
    rw [scalarEnd_apply, one_smul]
    rfl
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', scalarEnd_mul]
    exact extPrecomp_comp _ _ α

variable [HasExt.{w} (ModuleCat.{u} D)] {L : ModuleCat.{u} D} {z : R}
  (hz : ∀ ℓ : L, ∃ a : ℕ, ψ (z ^ a) • ℓ = 0)

omit [HasExt.{w} (ModuleCat.{u} D)] in
include hright hz in
/-- A homomorphism out of an induced module with finitely generated coefficients into a torsion
module is killed by a power. -/
theorem exists_scalarEnd_comp_eq_zero {F : Type u} [AddCommGroup F] [Module R F]
    [Module.Finite R F] (φ : ModuleCat.of D (D ⊗[R] F) ⟶ L) :
    ∃ a : ℕ, scalarEnd D F (z ^ a) ≫ φ = 0 := by
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := F)
  choose a ha using fun i => hz (φ.hom ((1 : D) ⊗ₜ[R] g i))
  refine ⟨∑ i, a i, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  change φ.hom ((scalarEnd D F _).hom x) = 0
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul P m =>
    have hm : m ∈ Submodule.span R (Set.range g) := hg ▸ Submodule.mem_top
    induction hm using Submodule.span_induction generalizing P with
    | mem _ hm =>
      obtain ⟨i, rfl⟩ := hm
      rw [scalarEnd_tmul, ← smul_tmul,
        show (z ^ ∑ l, a l) • P = (P * ψ (z ^ (∑ l, a l - a i))) • ((z ^ a i) • (1 : D)) by
          rw [hright, hright, one_mul, smul_eq_mul, mul_assoc, ← map_mul, ← pow_add,
            Nat.sub_add_cancel (Finset.single_le_sum (fun l _ => Nat.zero_le (a l))
              (Finset.mem_univ i))],
        ← smul_tmul' (P * ψ (z ^ (∑ l, a l - a i))) ((z ^ a i) • (1 : D)) (g i), map_smul]
      have h1 : ((z ^ a i) • (1 : D)) ⊗ₜ[R] g i = ψ (z ^ a i) • ((1 : D) ⊗ₜ[R] g i) := by
        rw [hright, one_mul, smul_tmul', smul_eq_mul, mul_one]
      rw [h1, map_smul, ha, smul_zero]
    | zero => rw [tmul_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [tmul_add, map_add, map_add, hx, hy, add_zero]
    | smul c x _ hx =>
      rw [← smul_tmul]
      exact hx (c • P)

/-- An induced module on free coefficients is free. -/
def inducedPiEquiv (r : ℕ) : (D ⊗[R] (Fin r → R)) ≃ₗ[D] (Fin r → D) :=
  LinearEquiv.ofLinearMap
    { toFun := fun x i => (TensorProduct.rid R D) ((LinearMap.proj i).lTensor D x)
      map_add' := fun x y => funext fun i => by simp
      map_smul' := fun P x => funext fun i => by
        simp only [RingHom.id_apply, Pi.smul_apply]
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul Q m => simp [smul_tmul', mul_smul_comm]
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
    { toFun := fun c => ∑ i, c i ⊗ₜ[R] (Pi.single i 1 : Fin r → R)
      map_add' := fun c d => by simp [add_tmul, Finset.sum_add_distrib]
      map_smul' := fun P c => by simp [Finset.smul_sum, smul_tmul'] }
    (LinearMap.ext fun c => funext fun i => by
      simp [Pi.single_apply])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul Q m =>
        simp only [LinearMap.lTensor_tmul, rid_tmul, LinearMap.proj_apply, smul_tmul, ← tmul_sum]
        congr 1
        funext j
        simp [Pi.single_apply]
      | add x y hx hy => simp only [map_add, add_tmul, Finset.sum_add_distrib, hx, hy])

include hright hz in
/-- Extensions of an induced module with finitely generated coefficients by a torsion module are
killed by powers. -/
theorem exists_extPrecomp_scalarEnd_eq_zero [IsNoetherianRing R] [Module.Flat R D] :
    ∀ (i : ℕ) {F : Type u} [AddCommGroup F] [Module R F] [Module.Finite R F]
      (α : Ext.{w} (ModuleCat.of D (D ⊗[R] F)) L i),
      ∃ a : ℕ, extPrecomp k (scalarEnd D F (z ^ a)) L i α = 0
  | 0, F, _, _, _, α => by
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 α
    obtain ⟨a, ha⟩ := exists_scalarEnd_comp_eq_zero hright hz φ
    refine ⟨a, ?_⟩
    change (Ext.mk₀ _).comp (Ext.mk₀ φ) (zero_add 0) = 0
    rw [Ext.mk₀_comp_mk₀, ha, Ext.mk₀_zero]
  | i + 1, F, _, _, _, α => by
    obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' R F
    let S : ShortComplex (ModuleCat.{u} D) := ShortComplex.mk
      (inducedMap (D := D) (LinearMap.ker p).subtype) (inducedMap (D := D) p)
      (ModuleCat.hom_ext (LinearMap.ext fun x => by
        have h := (lTensor_exact D (LinearMap.exact_subtype_ker_map p) hp).apply_apply_eq_zero x
        exact h))
    have hS : S.ShortExact :=
      { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx =>
          (lTensor_exact D (LinearMap.exact_subtype_ker_map p) hp x).1 hx
        mono_f := (ModuleCat.mono_iff_injective _).2
          (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _))
        epi_g := (ModuleCat.epi_iff_surjective _).2 (LinearMap.lTensor_surjective D hp) }
    have : Projective S.X₂ := by
      have := Module.Projective.of_equiv (inducedPiEquiv (D := D) (R := R) r).symm
      exact (IsProjective.iff_projective (R := D) (D ⊗[R] (Fin r → R))).1 this
    obtain ⟨β, rfl⟩ := Ext.contravariant_sequence_exact₃ hS L α (Ext.eq_zero_of_projective _)
      (add_comm 1 i)
    obtain ⟨a, ha⟩ := exists_extPrecomp_scalarEnd_eq_zero i β
    refine ⟨a, ?_⟩
    have h := ShortComplex.ShortExact.extClass_naturality hS hS
      { τ₁ := scalarEnd D (LinearMap.ker p) (z ^ a)
        τ₂ := scalarEnd D (Fin r → R) (z ^ a)
        τ₃ := scalarEnd D F (z ^ a)
        comm₁₂ := (scalarEnd_comm _ _).symm
        comm₂₃ := (scalarEnd_comm _ _).symm }
    change (Ext.mk₀ (scalarEnd D F (z ^ a))).comp (hS.extClass.comp β (add_comm 1 i))
      (zero_add (i + 1)) = 0
    refine (Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 i) (by omega)).symm.trans ?_
    refine (congrArg (fun e => Ext.comp e β (add_comm 1 i)) h.symm).trans ?_
    refine (Ext.comp_assoc _ _ _ (add_zero 1) (zero_add i) (by omega)).trans ?_
    exact (congrArg (fun γ => hS.extClass.comp γ (add_comm 1 i)) ha).trans (Ext.comp_zero _ _ _ _ _)

variable {e : ℕ} {w : Fin e → D} {δ : Fin e → Derivation ℤ R R}
  (hw : ∀ j a, w j * ψ a = ψ a * w j + ψ (δ j a)) (hwc : ∀ i j, Commute (w i) (w j))
  {B : Type*} (b : Module.Basis (B × (Fin e →₀ ℕ)) R D)
  (hb : ∀ β α j, b (β, α + Finsupp.single j 1) = b (β, α) * w j)
  {zs : Fin e → R} (hdual : ∀ i j, δ j (zs i) = if i = j then 1 else 0)
  {L' : ModuleCat.{u} D} (hzs : ∀ j (ℓ : L'), ∃ a : ℕ, ψ (zs j ^ a) • ℓ = 0)
  {F : Type u} [AddCommGroup F] [Module R F] [Module.Finite R F] {wF : Fin e → F →+ F}
  (hwF : ∀ j a m, wF j (a • m) = a • wF j m + δ j a • m)
  (hwFc : ∀ i j m, wF i (wF j m) = wF j (wF i m))

variable (k) in
include hwc hwFc hb hdual hzs in
/-- The quotient of an induced module by the induced endomorphisms has no extensions by a torsion
module below the number of the endomorphisms. -/
theorem subsingleton_ext_induced [CharZero k] [IsNoetherianRing R] {i : ℕ} (hi : i < e) :
    Subsingleton (Ext.{w} (ModuleCat.of D
      ((D ⊗[R] F) ⧸ ⨆ l, LinearMap.range (inducedEnd hright hw hwF l))) L' i) := by
  have : Module.Free R D := Module.Free.of_basis b
  let M := ModuleCat.of D (D ⊗[R] F)
  let f : Fin e → (M ⟶ M) := fun l => ModuleCat.ofHom (inducedEnd hright hw hwF l)
  have hcomm : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom :=
    inducedEnd_comm hright hw hwF hwc hwFc
  have hf : ∀ l a (y : D ⊗[R] F), (scalarEnd D F a).hom (inducedEnd hright hw hwF l y) =
      inducedEnd hright hw hwF l ((scalarEnd D F a).hom y) + δ l a • y := fun l a y => by
    rw [scalarEnd_apply, scalarEnd_apply, inducedEnd_smul, sub_add_cancel]
  refine subsingleton_ext_quotient_of_regularOnExt k f hcomm
    (ModuleCat.ofHom (Submodule.mkQ (⨆ l, LinearMap.range (inducedEnd hright hw hwF l))))
    (isRegularFamily_inducedEnd hright hw hwF hwc hwFc b hb) L' (fun j => ?_) hi
  obtain ⟨q, -, hq⟩ := exists_isRegularFamily_ext f (fun l => scalarEnd D F (zs l))
    (fun i l => ModuleCat.hom_ext (hcomm l i))
    (fun i l => by rw [← scalarEnd_mul, ← scalarEnd_mul, mul_comm])
    (fun l => ModuleCat.hom_ext (LinearMap.ext fun y => (hf l (zs l) y).trans (by
      rw [hdual, if_pos rfl, one_smul, add_comm]
      rfl)))
    (fun i l h => ModuleCat.hom_ext (LinearMap.ext fun y => (hf i (zs l) y).trans (by
      rw [hdual, if_neg h.symm, zero_smul, add_zero]
      rfl)))
    j fun l α => (exists_extPrecomp_scalarEnd_eq_zero (k := k) hright (hzs l) j α).imp
      fun a ha => (extPrecomp_scalarEnd_pow (k := k) (zs l) j a α).trans ha
  exact ⟨_, inferInstance, inferInstance, q, hq⟩

end Semipurity
