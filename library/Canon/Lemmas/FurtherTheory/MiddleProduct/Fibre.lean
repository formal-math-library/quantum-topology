/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MiddleProduct.Existence
import Canon.Lemmas.FurtherTheory.MiddleProduct.Sections
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Basic

/-!
# The middle cluster algebras of the fibres of `A_prin`

The characters of the torus `T_M` are theta functions of `A_prin` and act on its middle cluster
algebra by the product.  Gross, Hacking, Keel and Kontsevich define the middle cluster algebra of
the fibre `A_t` as the tensor product with the line `k`, on which the characters act by their values
at `t`.  For every section of the projection `M° ⊕ N → M°` the theta functions of its points
restrict to a basis, and the structure constants in it are those of `A_t`.

## Main definitions

* `FurtherTheory.MiddleProduct.characterRep`: the action of the characters on `mid(A_prin)`.
* `FurtherTheory.MiddleProduct.Fibre`: the tensor product.

## Main statements

* `FurtherTheory.MiddleProduct.isMiddleProductA_iff_tensorProduct`: the product of `mid(A_t)`.
* `FurtherTheory.MiddleProduct.existsUnique_isMiddleProductA`: there is exactly one.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherTheory.MiddleProduct

open Cluster Cluster.ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+}
  {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}

variable (h : 𝔇.IsClusterDiagram (Sum.elim d d))

/-- The set `Θ` of `A_prin`. -/
abbrev prinSet : Set (ι ⊕ ι → ℤ) :=
  {g | dualBasisPoint (Sum.elim d d) g ∈ 𝔇.thetaIndexSet h}

/-- The set `Θ` of the fibres of `A_prin`. -/
abbrev fibreSet : Set (ι → ℤ) :=
  {g | dualBasisPoint (Sum.elim d d) (Sum.elim g 0) ∈ 𝔇.thetaIndexSet h}

variable {h}

/-- The theta function of the point `(p, n)` over `p`. -/
def liftTheta (p : fibreSet h) (n : ι → ℤ) : prinSet h →₀ k :=
  .single ⟨Sum.elim p n, (mem_thetaIndexSet_translate_iff h p n).2 p.2⟩ 1

open scoped Classical in
theorem liftTheta_apply (p : fibreSet h) (n r j : ι → ℤ) (hr : Sum.elim r j ∈ prinSet h) :
    liftTheta (k := k) p n ⟨Sum.elim r j, hr⟩ = if p.1 = r ∧ n = j then 1 else 0 := by
  simp only [liftTheta, Finsupp.single_apply, Subtype.mk.injEq, Sum.elim_eq_iff]

/-- Linear maps that agree on the theta functions are equal. -/
theorem hom_ext {V : Type*} [AddCommMonoid V] [Module k V] {f g : (prinSet h →₀ k) →ₗ[k] V}
    (e : ∀ p n, f (liftTheta p n) = g (liftTheta p n)) : f = g := by
  refine Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_
  have hq : Sum.elim (q.1 ∘ Sum.inl) (q.1 ∘ Sum.inr) = q.1 := Sum.elim_comp_inl_inr _
  have h1 := e ⟨q.1 ∘ Sum.inl, (mem_thetaIndexSet_translate_iff h _ (q.1 ∘ Sum.inr)).1
    (by rw [hq]; exact q.2)⟩ (q.1 ∘ Sum.inr)
  simp only [liftTheta, hq, Subtype.coe_eta] at h1
  exact h1

section Product

variable {m : (prinSet h →₀ k) →ₗ[k] (prinSet h →₀ k) →ₗ[k] (prinSet h →₀ k)}

/-- The product of `mid(A_prin)` is associative and commutative, with the unit `ϑ_0`. -/
theorem prin_laws (hm : 𝔇.IsMiddleProductPrin h m) : ∃ h₀ : 0 ∈ fibreSet h,
    (∀ u v w, m (m u v) w = m u (m v w)) ∧ (∀ u v, m u v = m v u) ∧
      ∀ u, m (liftTheta ⟨0, h₀⟩ 0) u = u := by
  obtain ⟨h₀, m', hm', h1, h2, h3⟩ := exists_isMiddleProductPrin h rfl
  obtain rfl : m = m' := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.lhom_ext' fun q =>
      LinearMap.ext_ring (Finsupp.ext fun r => ?_))
    exact (hm.2.2 p q r).unique (hm'.2.2 p q r)
  have e : Sum.elim (0 : ι → ℤ) (0 : ι → ℤ) = 0 := by
    ext i
    cases i <;> rfl
  refine ⟨by simpa only [Set.mem_ofPred_eq, e] using h₀, h1, h2, fun u => ?_⟩
  simpa only [liftTheta, e] using h3 u

/-- The product with a character is the translation by its exponent. -/
theorem prin_translate (hm : 𝔇.IsMiddleProductPrin h m) (h₀ : 0 ∈ fibreSet h) (p : fibreSet h)
    (n l : ι → ℤ) : m (liftTheta ⟨0, h₀⟩ n) (liftTheta p l) = liftTheta p (n + l) := by
  obtain ⟨h₁, -, -, hu⟩ := prin_laws hm
  ext ⟨r, hr⟩
  obtain ⟨r', j, rfl⟩ : ∃ r' j, r = Sum.elim r' (j + (n + l)) :=
    ⟨r ∘ Sum.inl, r ∘ Sum.inr - (n + l), by rw [sub_add_cancel, Sum.elim_comp_inl_inr]⟩
  have hr' := (mem_thetaIndexSet_translate_iff h _ _).1 hr
  have h1 := hm.2.2 ⟨Sum.elim 0 n, (mem_thetaIndexSet_translate_iff h 0 n).2 h₀⟩
    ⟨Sum.elim p l, (mem_thetaIndexSet_translate_iff h p l).2 p.2⟩ ⟨_, hr⟩
  have h2 := hm.2.2 ⟨Sum.elim 0 0, h₀⟩ ⟨Sum.elim p 0, p.2⟩
    ⟨Sum.elim r' j, (mem_thetaIndexSet_translate_iff h r' j).2 hr'⟩
  refine (((hasStructureConstant_lift_iff h _ _ _ _ _ _ _).1 h1).unique h2).trans
    ((DFunLike.congr_fun (hu (liftTheta p 0)) _).trans ?_)
  rw [liftTheta_apply, liftTheta_apply]
  simp only [right_eq_add, eq_comm]

/-- **The action of the characters** of `T_M` on the middle cluster algebra of `A_prin`, by the
product. -/
def characterRep (hm : 𝔇.IsMiddleProductPrin h m) :
    Representation k (Multiplicative (ι → ℤ)) (prinSet h →₀ k) where
  toFun n := m (liftTheta ⟨0, (prin_laws hm).1⟩ n.toAdd)
  map_one' := LinearMap.ext fun u => (prin_laws hm).2.2.2 u
  map_mul' a b := LinearMap.ext fun u => by
    rw [Module.End.mul_apply, ← (prin_laws hm).2.1, prin_translate hm]
    rfl

variable (t : Representation k (Multiplicative (ι → ℤ)) k) (σ : (ι → ℤ) → ι → ℤ)

/-- The tensor product of the middle cluster algebra of `A_prin` with the line on which the
characters act by their values at `t`. -/
abbrev Fibre (hm : 𝔇.IsMiddleProductPrin h m) : Type _ :=
  (characterRep hm).asModule ⊗[MonoidAlgebra k (Multiplicative (ι → ℤ))] t.asModule

/-- The restriction of an element of `mid(A_prin)` to the fibre. -/
def toFibre (hm : 𝔇.IsMiddleProductPrin h m) : (prinSet h →₀ k) →ₗ[k] Fibre t hm where
  toFun x := (characterRep hm).asModuleEquiv.symm x ⊗ₜ t.asModuleEquiv.symm 1
  map_add' x y := by rw [map_add, TensorProduct.add_tmul]
  map_smul' c x := by rw [map_smul, TensorProduct.smul_tmul', RingHom.id_apply]

/-- The linear map `mid(A_prin) → k ^ Θ(A_t)` that restricts the theta functions to the fibre. -/
def fibreMap : (prinSet h →₀ k) →ₗ[k] (fibreSet h →₀ k) :=
  Finsupp.lsum k fun q => Finsupp.lsingle ⟨q.1 ∘ Sum.inl,
    (mem_thetaIndexSet_translate_iff h _ (q.1 ∘ Sum.inr)).1 (by
      rw [Sum.elim_comp_inl_inr]; exact q.2)⟩ ∘ₗ t (.ofAdd (q.1 ∘ Sum.inr - σ (q.1 ∘ Sum.inl)))

theorem fibreMap_liftTheta (p : fibreSet h) (n : ι → ℤ) :
    fibreMap t σ (liftTheta p n) = .single p (t (.ofAdd (n - σ p)) 1) := by
  rw [fibreMap, liftTheta, Finsupp.lsum_single]
  rfl

theorem fibreMap_section (p : fibreSet h) : fibreMap t σ (liftTheta p (σ p)) = .single p 1 := by
  simp only [fibreMap_liftTheta, sub_self, ofAdd_zero, map_one, Module.End.one_apply]

/-- The coefficient of `ϑ_r` in the restriction is the sum over the lifts of `r`. -/
theorem fibreMap_apply (x : prinSet h →₀ k) (r : fibreSet h) :
    ∃ β : (ι → ℤ) →₀ k,
      (∀ n, β n = x ⟨Sum.elim r n, (mem_thetaIndexSet_translate_iff h r n).2 r.2⟩) ∧
        (β.sum fun n b => t (.ofAdd (n - σ r)) b) = fibreMap t σ x r := by
  have hf : Function.Injective fun n : ι → ℤ => (⟨Sum.elim r n,
      (mem_thetaIndexSet_translate_iff h r n).2 r.2⟩ : prinSet h) := fun n l e =>
    (Sum.elim_eq_iff.1 (Subtype.mk.inj e)).2
  refine ⟨x.comapDomain _ hf.injOn, fun n => rfl, ?_⟩
  have e : (Finsupp.lsum k fun n => t (.ofAdd (n - σ r))) ∘ₗ Finsupp.lcomapDomain _ hf =
      Finsupp.lapply r ∘ₗ fibreMap t σ := hom_ext fun p n => by
    classical
    rw [LinearMap.comp_apply, LinearMap.comp_apply, fibreMap_liftTheta, Finsupp.lapply_apply,
      Finsupp.single_apply]
    split_ifs with hp
    · subst hp
      rw [show Finsupp.lcomapDomain _ hf (liftTheta p n) = Finsupp.single n 1 from ?_,
        Finsupp.lsum_single]
      ext j
      exact (liftTheta_apply _ _ _ _ _).trans (by simp [Finsupp.single_apply])
    · rw [show Finsupp.lcomapDomain _ hf (liftTheta p n) = 0 from ?_, map_zero]
      ext j
      exact (liftTheta_apply _ _ _ _ _).trans (if_neg fun e => hp (Subtype.ext e.1))
  exact LinearMap.congr_fun e x

/-- The restriction turns the product with a character into its value at `t`. -/
theorem fibreMap_translate (hm : 𝔇.IsMiddleProductPrin h m) (h₀ : 0 ∈ fibreSet h) (n : ι → ℤ)
    (x : prinSet h →₀ k) :
    fibreMap t σ (m (liftTheta ⟨0, h₀⟩ n) x) = t (.ofAdd n) 1 • fibreMap t σ x := by
  refine LinearMap.congr_fun (f := fibreMap t σ ∘ₗ m (liftTheta ⟨0, h₀⟩ n))
    (g := t (.ofAdd n) 1 • fibreMap t σ) (hom_ext fun p l => ?_) x
  rw [LinearMap.comp_apply, LinearMap.smul_apply, prin_translate hm, fibreMap_liftTheta,
    fibreMap_liftTheta, Finsupp.smul_single, add_sub_assoc, ofAdd_add, map_mul,
    Module.End.mul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul (t (.ofAdd (l - σ p)) 1),
    ← map_smul, smul_eq_mul, mul_one]

/-- The structure constants of `A_t` are the coefficients of the restricted products. -/
theorem hasAStructureConstant_fibreMap (hm : 𝔇.IsMiddleProductPrin h m) (p q : fibreSet h)
    (r : ι → ℤ) : (∀ hr : r ∈ fibreSet h, 𝔇.HasAStructureConstant h p q r
      (fibreMap t σ (m (liftTheta p (σ p)) (liftTheta q (σ q))) ⟨r, hr⟩) t σ) ∧
      (r ∉ fibreSet h → 𝔇.HasAStructureConstant h p q r 0 t σ) := by
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨β, hβ, e⟩ := fibreMap_apply t σ (m (liftTheta p (σ p)) (liftTheta q (σ q))) ⟨r, hr⟩
    exact (hasAStructureConstant_iff_sum_lifts h t σ p q r _).2
      ⟨β, fun n => (hβ n).symm ▸ hm.2.2 ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩, e⟩
  · exact (hasAStructureConstant_iff_sum_lifts h t σ p q r _).2 ⟨0, fun n => hm.2.1
      ⟨_, (mem_thetaIndexSet_translate_iff h p _).2 p.2⟩
      ⟨_, (mem_thetaIndexSet_translate_iff h q _).2 q.2⟩ _
      fun h1 => hr ((mem_thetaIndexSet_translate_iff h r n).1 h1), rfl⟩

/-- The product of the middle cluster algebra of `A_t` is the one that the restriction to the fibre
respects. -/
theorem isMiddleProductA_iff_fibreMap (hm : 𝔇.IsMiddleProductPrin h m)
    (mul : (fibreSet h →₀ k) →ₗ[k] (fibreSet h →₀ k) →ₗ[k] (fibreSet h →₀ k)) :
    𝔇.IsMiddleProductA h mul t σ ↔
      ∀ x y, mul (fibreMap t σ x) (fibreMap t σ y) = fibreMap t σ (m x y) := by
  constructor
  · intro hM x y
    obtain ⟨h₀, hassoc, hcomm, -⟩ := prin_laws hm
    have key (p q : fibreSet h) : mul (.single p 1) (.single q 1) =
        fibreMap t σ (m (liftTheta p (σ p)) (liftTheta q (σ q))) := Finsupp.ext fun r => by
      obtain ⟨β, hβ, -, e⟩ := hM.2.2 p q r
      obtain ⟨β', hβ', -, e'⟩ := (hasAStructureConstant_fibreMap t σ hm p q r).1 r.2
      rw [← e, Finsupp.ext fun n => (hβ n).unique (hβ' n), e']
    have hp (p : fibreSet h) (n : ι → ℤ) : liftTheta (k := k) p n =
        m (liftTheta ⟨0, h₀⟩ (n - σ p)) (liftTheta p (σ p)) := by
      rw [prin_translate hm, sub_add_cancel]
    refine LinearMap.congr_fun₂ (f := mul.compl₁₂ (fibreMap t σ) (fibreMap t σ))
      (g := m.compr₂ (fibreMap t σ)) (hom_ext fun p n => hom_ext fun q l => ?_) x y
    have ht := fibreMap_translate t σ hm h₀
    rw [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, hp p n, hp q l, hassoc, ht, ht, ht,
      hcomm (liftTheta p _), hassoc, ht, fibreMap_section, fibreMap_section, map_smul, map_smul,
      LinearMap.smul_apply, key, hcomm (liftTheta p _), smul_comm]
  · intro e
    have key (p q : fibreSet h) : mul (.single p 1) (.single q 1) =
        fibreMap t σ (m (liftTheta p (σ p)) (liftTheta q (σ q))) := by
      rw [← e, fibreMap_section, fibreMap_section]
    refine ⟨subset_rfl, fun p q r hr => (hasAStructureConstant_fibreMap t σ hm p q r).2 hr,
      fun p q r => ?_⟩
    rw [key]
    exact (hasAStructureConstant_fibreMap t σ hm p q r).1 r.2

/-- The restriction respects the actions of `k[N]` on `mid(A_prin)` and on the line. -/
theorem fibreMap_smul (hm : 𝔇.IsMiddleProductPrin h m)
    (r : MonoidAlgebra k (Multiplicative (ι → ℤ))) (x : prinSet h →₀ k) (c : k) :
    c • fibreMap t σ ((characterRep hm).asAlgebraHom r x) =
      t.asAlgebraHom r c • fibreMap t σ x := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero, zero_smul]
  | add r s hr hs => simp only [map_add, LinearMap.add_apply, smul_add, add_smul, hr, hs]
  | single n a =>
    have e := fibreMap_translate t σ hm (prin_laws hm).1 n.toAdd x
    have e1 : t n c = c * t n 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul, e1, smul_eq_mul, mul_left_comm,
      mul_smul, mul_smul]
    exact congrArg (c • a • ·) e

/-- The restriction to the fibre as a balanced map. -/
def fibrePairing (hm : 𝔇.IsMiddleProductPrin h m) :
    (characterRep hm).asModule →+ t.asModule →+ (fibreSet h →₀ k) :=
  LinearMap.toAddMonoidHom'.comp ((LinearMap.lsmul k (fibreSet h →₀ k)).flip.compl₁₂
    (fibreMap t σ ∘ₗ (characterRep hm).asModuleEquiv.toLinearMap)
      t.asModuleEquiv.toLinearMap).toAddMonoidHom

theorem fibrePairing_apply (hm : 𝔇.IsMiddleProductPrin h m) (x : (characterRep hm).asModule)
    (c : t.asModule) : fibrePairing t σ hm x c =
      t.asModuleEquiv c • fibreMap t σ ((characterRep hm).asModuleEquiv x) :=
  rfl

/-- The restriction to the fibre as a linear map on the tensor product. -/
def fibreLift (hm : 𝔇.IsMiddleProductPrin h m) : Fibre t hm →ₗ[k] (fibreSet h →₀ k) where
  toFun := TensorProduct.liftAddHom (fibrePairing t σ hm) fun r x c => by
    rw [fibrePairing_apply, fibrePairing_apply, Representation.asModuleEquiv_map_smul,
      Representation.asModuleEquiv_map_smul, fibreMap_smul]
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul x y =>
      rw [TensorProduct.smul_tmul', TensorProduct.liftAddHom_tmul, TensorProduct.liftAddHom_tmul,
        fibrePairing_apply, fibrePairing_apply, map_smul, map_smul, smul_comm, RingHom.id_apply]

theorem fibreLift_tmul (hm : 𝔇.IsMiddleProductPrin h m) (x : (characterRep hm).asModule)
    (c : t.asModule) : fibreLift t σ hm (x ⊗ₜ c) = fibrePairing t σ hm x c :=
  rfl

theorem fibreLift_toFibre (hm : 𝔇.IsMiddleProductPrin h m) (x : prinSet h →₀ k) :
    fibreLift t σ hm (toFibre t hm x) = fibreMap t σ x :=
  (fibreLift_tmul ..).trans (one_smul k (fibreMap t σ x))

/-- Every element of the tensor product is the restriction of an element of `mid(A_prin)`. -/
theorem tmul_eq_toFibre (hm : 𝔇.IsMiddleProductPrin h m) (x : (characterRep hm).asModule)
    (c : t.asModule) : (x ⊗ₜ c : Fibre t hm) =
      toFibre t hm (t.asModuleEquiv c • (characterRep hm).asModuleEquiv x) := by
  rw [map_smul]
  refine Eq.trans ?_ (TensorProduct.tmul_smul (t.asModuleEquiv c) x (t.asModuleEquiv.symm 1))
  rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

/-- In the tensor product the characters are their values at `t`. -/
theorem toFibre_liftTheta (hm : 𝔇.IsMiddleProductPrin h m) (p : fibreSet h) (n : ι → ℤ) :
    toFibre t hm (liftTheta p n) = t (.ofAdd (n - σ p)) 1 • toFibre t hm (liftTheta p (σ p)) := by
  have h₀ := (prin_laws hm).1
  set g : Multiplicative (ι → ℤ) := .ofAdd (n - σ p) with hg
  have e : liftTheta p n = characterRep hm g (liftTheta p (σ p)) := by
    refine Eq.trans ?_ (prin_translate hm h₀ p (n - σ p) (σ p)).symm
    rw [sub_add_cancel]
  rw [e, ← map_smul]
  change (characterRep hm).asModuleEquiv.symm _ ⊗ₜ t.asModuleEquiv.symm 1 = _
  rw [Representation.asModuleEquiv_symm_map_rho, TensorProduct.smul_tmul,
    ← Representation.asModuleEquiv_symm_map_rho, tmul_eq_toFibre]
  rfl

/-- **The restriction to the fibre** is an isomorphism of the tensor product with the vector space
with the basis `Θ(A_t)`. -/
def fibreEquiv (hm : 𝔇.IsMiddleProductPrin h m) : Fibre t hm ≃ₗ[k] (fibreSet h →₀ k) :=
  .ofLinearMap (fibreLift t σ hm)
    (Finsupp.lsum k fun p => LinearMap.toSpanSingleton k _ (toFibre t hm (liftTheta p (σ p))))
    (Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by
      simp [fibreLift_toFibre, fibreMap_section]))
    (LinearMap.ext fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x c =>
        rw [tmul_eq_toFibre]
        refine LinearMap.congr_fun (f := (Finsupp.lsum k fun p => LinearMap.toSpanSingleton k _
          (toFibre t hm (liftTheta p (σ p)))) ∘ₗ fibreLift t σ hm ∘ₗ toFibre t hm)
          (g := toFibre t hm) (hom_ext fun p n => ?_) _
        rw [LinearMap.comp_apply, LinearMap.comp_apply, fibreLift_toFibre, fibreMap_liftTheta,
          toFibre_liftTheta t σ, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply])

/-- **The middle cluster algebra of `A_t`** is the tensor product of that of `A_prin` over `k[N]`
with the line on which `k[N]` acts by its values at `t`: `mul` is its product exactly when it is
that of the tensor product, `x ⊗ 1` times `y ⊗ 1` being `m x y ⊗ 1`, in the basis of the
restrictions `ϑ_(p, σ p) ⊗ 1` of theta functions. -/
theorem isMiddleProductA_iff_tensorProduct (hm : 𝔇.IsMiddleProductPrin h m)
    (mul : (fibreSet h →₀ k) →ₗ[k] (fibreSet h →₀ k) →ₗ[k] (fibreSet h →₀ k)) :
    𝔇.IsMiddleProductA h mul t σ ↔
      ∃ e : (characterRep hm).asModule ⊗[MonoidAlgebra k (Multiplicative (ι → ℤ))] t.asModule ≃ₗ[k]
          (fibreSet h →₀ k),
        (∀ p, e (toFibre t hm (liftTheta p (σ p))) = .single p 1) ∧
          ∀ x y, e (toFibre t hm (m x y)) = mul (e (toFibre t hm x)) (e (toFibre t hm y)) := by
  rw [isMiddleProductA_iff_fibreMap t σ hm]
  constructor
  · intro hM
    have e (x) : fibreEquiv t σ hm (toFibre t hm x) = fibreMap t σ x := fibreLift_toFibre t σ hm x
    exact ⟨fibreEquiv t σ hm, fun p => (e _).trans (fibreMap_section t σ p),
      fun x y => by rw [e, e, e, hM]⟩
  · rintro ⟨e, he, hM⟩ x y
    have e1 : e.toLinearMap ∘ₗ toFibre t hm = fibreMap t σ := hom_ext fun p n => by
      rw [LinearMap.comp_apply, toFibre_liftTheta t σ, map_smul, fibreMap_liftTheta,
        LinearEquiv.coe_coe, he, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact e1 ▸ (hM x y).symm

/-- **There is exactly one** middle cluster algebra of `A_t`, for all points and sections. -/
theorem existsUnique_isMiddleProductA (h : 𝔇.IsClusterDiagram (Sum.elim d d))
    (t : Representation k (Multiplicative (ι → ℤ)) k) (σ : (ι → ℤ) → ι → ℤ) :
    ∃! mul : (fibreSet h →₀ k) →ₗ[k] (fibreSet h →₀ k) →ₗ[k] (fibreSet h →₀ k),
      𝔇.IsMiddleProductA h mul t σ := by
  obtain ⟨-, m, hm, -⟩ := exists_isMiddleProductPrin h rfl
  let s : (fibreSet h →₀ k) →ₗ[k] (prinSet h →₀ k) :=
    Finsupp.linearCombination k fun p => liftTheta p (σ p)
  have hs (p) : s (.single p 1) = liftTheta p (σ p) := by
    rw [Finsupp.linearCombination_single, one_smul]
  refine ⟨(m.compl₁₂ s s).compr₂ (fibreMap t σ), ⟨subset_rfl, fun p q r hr =>
    (hasAStructureConstant_fibreMap t σ hm p q r).2 hr, fun p q r => ?_⟩, fun mul hM => ?_⟩
  · rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, hs, hs]
    exact (hasAStructureConstant_fibreMap t σ hm p q r).1 r.2
  · refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.lhom_ext' fun q =>
      LinearMap.ext_ring ?_)
    have e := (isMiddleProductA_iff_fibreMap t σ hm mul).1 hM (liftTheta p (σ p))
      (liftTheta q (σ q))
    rw [fibreMap_section, fibreMap_section] at e
    refine e.trans ?_
    change _ = fibreMap t σ (m (s (.single p 1)) (s (.single q 1)))
    rw [hs, hs]

end Product

end FurtherTheory.MiddleProduct

end
