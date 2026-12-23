import Canon.GradedModule.GradedBimoduleCat
import Canon.Other.Proofs.LinkHomology.Soergel.GradedBimodule
import Canon.RepresentationTheory.Soergel.GradedBimodule

/-!
# Graded bimodules over a polynomial ring

Let `R = k[x₁, …, xₙ]` with every variable in degree two. The library has three categories of
`ℤ`-graded `R`-bimodules on which `k` acts centrally.

* `Canon.LinkHomology.GradedBimodule k n`: modules over `R ⊗[k] R` on which the variables raise the
  degree by two.
* `GradedBimodule 𝒜`, for every graded algebra `𝒜`: modules over `R ⊗[k] Rᵐᵒᵖ` on which homogeneous
  elements add their degrees.
* `RightGradedModuleCat.GradedBimodule 𝒜 ℬ Λ`, for two graded algebras and every group of degrees:
  groups with commuting actions from the left and from the right.

The first category is the case of the polynomial ring in the other two. The equivalences keep the
underlying group, the two actions, the degrees and the maps, and they commute with the shifts of the
degree.

## Main results

* `homEquiv`: the maps `Canon.LinkHomology.GradedBimodule.Hom` are the maps `GradedBimodule.Hom`.
* `equivalence`: the first category is equivalent to the second.
* `shift_eq`, `shiftFunctor_comp`: the shifts `Canon.LinkHomology.GradedBimodule.shift` are the
  shifts `RightGradedModuleCat.GradedBimodule.shift`.
* `rightEquivalence`: the first category is equivalent to the third.
-/

universe u

open CategoryTheory MvPolynomial MulOpposite
open Canon.LinkHomology (SoergelRing EnvelopingRing)
open scoped TensorProduct

noncomputable section

namespace Published.Links.PolynomialBimodule

attribute [local instance] weightedGradedAlgebra

section Action

variable {k : Type*} [CommRing k] {n : ℕ} {E M : Type*} [Ring E] [Algebra k E] [AddCommGroup M]
  [Module k M] [Module E M] (φ : MvPolynomial (Fin n) k →ₐ[k] E) {grading : ℤ → Submodule k M}

/-- If every variable raises the degree by two, then a monomial raises it by its own degree. -/
theorem monomial_smul_mem
    (h : ∀ (i : Fin n) {d : ℤ} {x : M}, x ∈ grading d → φ (X i) • x ∈ grading (d + 2))
    (s : Fin n →₀ ℕ) : ∀ {d : ℤ} {x : M}, x ∈ grading d →
      φ (monomial s 1) • x ∈ grading (Finsupp.weight (fun _ : Fin n ↦ (2 : ℤ)) s + d) := by
  induction s using Finsupp.induction_linear with
  | zero => intro d x hx; simpa using hx
  | add s t hs ht =>
    intro d x hx
    have := hs (ht hx)
    rwa [smul_smul, ← map_mul, monomial_mul, mul_one, ← add_assoc, ← map_add] at this
  | single i m =>
    induction m with
    | zero => intro d x hx; simpa using hx
    | succ m ih =>
      intro d x hx
      have := h i (ih hx)
      rw [smul_smul, ← map_mul, ← pow_one (X i), X_pow_eq_monomial, monomial_mul, mul_one,
        ← Finsupp.single_add, add_comm 1 m] at this
      convert this using 2
      rw [Finsupp.weight_single, Finsupp.weight_single, succ_nsmul]
      ring

/-- If every variable raises the degree by two, then the action of the polynomials adds the
degrees. -/
theorem smul_mem_of_forall_X [IsScalarTower k E M]
    (h : ∀ (i : Fin n) {d : ℤ} {x : M}, x ∈ grading d → φ (X i) • x ∈ grading (d + 2))
    {a d : ℤ} {f : MvPolynomial (Fin n) k} {x : M}
    (hf : f ∈ weightedHomogeneousSubmodule k (fun _ : Fin n ↦ (2 : ℤ)) a) (hx : x ∈ grading d) :
    φ f • x ∈ grading (a + d) := by
  rw [f.as_sum, map_sum, Finset.sum_smul]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hw : Finsupp.weight (fun _ : Fin n ↦ (2 : ℤ)) s = a := hf (mem_support_iff.1 hs)
  have hm : monomial s (coeff s f) = coeff s f • monomial s (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, smul_assoc, ← hw]
  exact Submodule.smul_mem _ _ (monomial_smul_mem φ h s hx)

end Action

variable {k : Type u} [CommRing k] {n : ℕ}

variable (k n) in
/-- The grading of the polynomial ring `k[x₁, …, xₙ]` in which every variable has degree two. -/
abbrev polyGrading : ℤ → Submodule k (SoergelRing k n) :=
  weightedHomogeneousSubmodule k fun _ ↦ (2 : ℤ)

/-- Polynomials acting from the left add their degree. -/
theorem left_smul_mem (M : Canon.LinkHomology.GradedBimodule k n) {a d : ℤ} {f : SoergelRing k n}
    {x : M.carrier} (hf : f ∈ polyGrading k n a) (hx : x ∈ M.grading d) :
    (f ⊗ₜ 1 : EnvelopingRing k n) • x ∈ M.grading (a + d) :=
  smul_mem_of_forall_X (Algebra.TensorProduct.includeLeft : SoergelRing k n →ₐ[k] _)
    M.leftVar_smul_mem hf hx

/-- Polynomials acting from the right add their degree. -/
theorem right_smul_mem (M : Canon.LinkHomology.GradedBimodule k n) {a d : ℤ} {f : SoergelRing k n}
    {x : M.carrier} (hf : f ∈ polyGrading k n a) (hx : x ∈ M.grading d) :
    (1 ⊗ₜ f : EnvelopingRing k n) • x ∈ M.grading (d + a) := by
  rw [add_comm]
  exact smul_mem_of_forall_X
    (Algebra.TensorProduct.includeRight : SoergelRing k n →ₐ[k] EnvelopingRing k n)
    M.rightVar_smul_mem hf hx

/-! ### Modules over the enveloping algebra -/

variable (k n) in
/-- The enveloping algebra of the polynomial ring with and without the opposite ring. -/
def envelopingEquiv :
    SoergelRing k n ⊗[k] (SoergelRing k n)ᵐᵒᵖ ≃ₐ[k] EnvelopingRing k n :=
  Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.toOpposite k _).symm

theorem envelopingEquiv_symm_smul (c : k) (e : EnvelopingRing k n) :
    (envelopingEquiv k n).symm (c • e) = algebraMap k _ c * (envelopingEquiv k n).symm e := by
  rw [Algebra.smul_def c e, map_mul, AlgEquiv.commutes]

/-- A graded bimodule `Canon.LinkHomology.GradedBimodule` as a graded bimodule `GradedBimodule` over
the graded ring of polynomials. -/
def obj (M : Canon.LinkHomology.GradedBimodule k n) : GradedBimodule.{u, u} (polyGrading k n) :=
  letI := Module.compHom M.carrier (envelopingEquiv k n).toRingHom
  { bimod := ModuleCat.of _ M.carrier
    grading := fun d ↦ (M.grading d).toAddSubgroup
    isGrading := ⟨M.isInternal, left_smul_mem M, right_smul_mem M⟩ }

/-- The underlying group of a graded bimodule and that of its translation. -/
def carrierEquiv (M : Canon.LinkHomology.GradedBimodule k n) : M.carrier ≃+ (obj M).bimod :=
  AddEquiv.refl M.carrier

/-- The two actions agree. -/
theorem carrierEquiv_smul (M : Canon.LinkHomology.GradedBimodule k n) (f g : SoergelRing k n)
    (x : M.carrier) : carrierEquiv M ((f ⊗ₜ g : EnvelopingRing k n) • x) =
      (f ⊗ₜ[k] op g) • carrierEquiv M x :=
  rfl

/-- The degrees agree. -/
theorem carrierEquiv_mem (M : Canon.LinkHomology.GradedBimodule k n) {d : ℤ} {x : M.carrier} :
    carrierEquiv M x ∈ (obj M).grading d ↔ x ∈ M.grading d :=
  Iff.rfl

/-- The maps `Canon.LinkHomology.GradedBimodule.Hom` of graded bimodules over the polynomial ring
are the maps `GradedBimodule.Hom`. -/
def homEquiv (M N : Canon.LinkHomology.GradedBimodule k n) :
    Canon.LinkHomology.GradedBimodule.Hom M N ≃ GradedBimodule.Hom (obj M) (obj N) where
  toFun f :=
    { hom := ModuleCat.ofHom (X := (obj M).bimod) (Y := (obj N).bimod)
        { toFun := f.toLinearMap
          map_add' := map_add f.toLinearMap
          map_smul' := fun e ↦ f.toLinearMap.map_smul (envelopingEquiv k n e) }
      map_mem := f.map_mem }
  invFun g :=
    { toLinearMap :=
        { toFun := g.hom.hom
          map_add' := map_add g.hom.hom
          map_smul' := fun e x ↦ by
            obtain ⟨e, rfl⟩ := (envelopingEquiv k n).surjective e
            exact g.hom.hom.map_smul e x }
      map_mem := g.map_mem }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding maps of graded bimodules have the same values. -/
theorem homEquiv_apply {M N : Canon.LinkHomology.GradedBimodule k n}
    (f : Canon.LinkHomology.GradedBimodule.Hom M N) (x : M.carrier) :
    (homEquiv M N f).hom.hom (carrierEquiv M x) = carrierEquiv N (f.toLinearMap x) :=
  rfl

/-- The ground ring keeps the pieces of a graded bimodule. -/
theorem algebraMap_smul_mem (N : GradedBimodule.{u, u} (polyGrading k n)) (c : k) {d : ℤ}
    {x : N.bimod} (hx : x ∈ N.grading d) :
    algebraMap k (SoergelRing k n ⊗[k] (SoergelRing k n)ᵐᵒᵖ) c • x ∈ N.grading d := by
  have := N.isGrading.left_mem (SetLike.algebraMap_mem_graded (polyGrading k n) c) hx
  rwa [zero_add] at this

/-- A graded bimodule `GradedBimodule` over the graded ring of polynomials as a graded bimodule
`Canon.LinkHomology.GradedBimodule`. -/
def invObj (N : GradedBimodule.{u, u} (polyGrading k n)) : Canon.LinkHomology.GradedBimodule k n :=
  letI : Module k N.bimod := Module.compHom N.bimod
    (algebraMap k (SoergelRing k n ⊗[k] (SoergelRing k n)ᵐᵒᵖ))
  letI : Module (EnvelopingRing k n) N.bimod :=
    Module.compHom N.bimod (envelopingEquiv k n).symm.toRingHom
  { carrier := N.bimod
    isScalarTower := ⟨fun c e x ↦
      (congrArg (· • x) (envelopingEquiv_symm_smul c e)).trans (mul_smul _ _ x)⟩
    grading := fun d ↦ ⟨(N.grading d).toAddSubmonoid, fun c _ ↦ algebraMap_smul_mem N c⟩
    isInternal := N.isGrading.isInternal
    leftVar_smul_mem := fun i d x hx ↦ by
      rw [add_comm]
      exact N.isGrading.left_mem (isWeightedHomogeneous_X k _ i) hx
    rightVar_smul_mem := fun i d x hx ↦ N.isGrading.right_mem (isWeightedHomogeneous_X k _ i) hx }

/-- Translating a graded bimodule and translating it back changes nothing. -/
def unitIso (M : Canon.LinkHomology.GradedBimodule k n) : M ≅ invObj (obj M) where
  hom :=
    { toLinearMap :=
        { toFun := id
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun e (x : M.carrier) ↦
            congrArg (· • x) ((envelopingEquiv k n).apply_symm_apply e).symm }
      map_mem := fun h ↦ h }
  inv :=
    { toLinearMap :=
        { toFun := id
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun e (x : M.carrier) ↦
            congrArg (· • x) ((envelopingEquiv k n).apply_symm_apply e) }
      map_mem := fun h ↦ h }

/-- Translating a graded bimodule back and translating it again changes nothing. -/
def counitIso (N : GradedBimodule.{u, u} (polyGrading k n)) : obj (invObj N) ≅ N where
  hom :=
    { hom := ModuleCat.ofHom (X := (obj (invObj N)).bimod) (Y := N.bimod)
        { toFun := id
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun e (x : N.bimod) ↦
            congrArg (· • x) ((envelopingEquiv k n).symm_apply_apply e) }
      map_mem := fun h ↦ h }
  inv :=
    { hom := ModuleCat.ofHom (X := N.bimod) (Y := (obj (invObj N)).bimod)
        { toFun := id
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun e (x : N.bimod) ↦
            congrArg (· • x) ((envelopingEquiv k n).symm_apply_apply e).symm }
      map_mem := fun h ↦ h }

variable (k n) in
/-- The translation of graded bimodules and their maps. -/
def functor : Canon.LinkHomology.GradedBimodule k n ⥤ GradedBimodule.{u, u} (polyGrading k n) where
  obj := obj
  map {M N} f := homEquiv M N f

variable (k n) in
/-- The translation of graded bimodules and their maps back. -/
def inverse : GradedBimodule.{u, u} (polyGrading k n) ⥤ Canon.LinkHomology.GradedBimodule k n where
  obj := invObj
  map {M N} g :=
    { toLinearMap :=
        { toFun := g.hom.hom
          map_add' := map_add g.hom.hom
          map_smul' := fun e x ↦ g.hom.hom.map_smul ((envelopingEquiv k n).symm e) x }
      map_mem := g.map_mem }

variable (k n) in
/-- The category `Canon.LinkHomology.GradedBimodule` of graded bimodules over the polynomial ring is
equivalent to the category `GradedBimodule`. The equivalence keeps the underlying group, the two
actions and the degrees (`carrierEquiv`), and the maps (`homEquiv`). -/
def equivalence :
    Canon.LinkHomology.GradedBimodule k n ≌ GradedBimodule.{u, u} (polyGrading k n) where
  functor := functor k n
  inverse := inverse k n
  unitIso := NatIso.ofComponents unitIso
  counitIso := NatIso.ofComponents counitIso

/-! ### Groups with an action from either side -/

/-- A graded bimodule `Canon.LinkHomology.GradedBimodule` as a graded bimodule
`RightGradedModuleCat.GradedBimodule` over the graded ring of polynomials. -/
def rightObj (M : Canon.LinkHomology.GradedBimodule k n) :
    RightGradedModuleCat.GradedBimodule (polyGrading k n) (polyGrading k n) ℤ :=
  letI := Module.compHom M.carrier
    (Algebra.TensorProduct.includeLeft : SoergelRing k n →ₐ[k] EnvelopingRing k n).toRingHom
  letI := Module.compHom M.carrier
    ((Algebra.TensorProduct.includeRight : SoergelRing k n →ₐ[k] EnvelopingRing k n).comp
      (AlgEquiv.toOpposite k (SoergelRing k n)).symm.toAlgHom).toRingHom
  { carrier := M.carrier
    smulComm := ⟨fun f g x ↦ by
      change (f ⊗ₜ 1 : EnvelopingRing k n) • (1 ⊗ₜ unop g : EnvelopingRing k n) • x =
        (1 ⊗ₜ unop g : EnvelopingRing k n) • (f ⊗ₜ 1 : EnvelopingRing k n) • x
      rw [smul_smul, smul_smul, mul_comm]⟩
    central := fun r x ↦ by
      change (algebraMap k _ r ⊗ₜ 1 : EnvelopingRing k n) • x =
        (1 ⊗ₜ algebraMap k _ r : EnvelopingRing k n) • x
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    deg := fun d ↦ (M.grading d).toAddSubgroup
    isInternal := M.isInternal
    smul_mem := left_smul_mem M
    op_smul_mem := right_smul_mem M
    algebraMap_smul_mem := fun r d x hx ↦ by
      have := left_smul_mem M (SetLike.algebraMap_mem_graded (polyGrading k n) r) hx
      rwa [zero_add] at this }

/-- The underlying group of a graded bimodule and that of its translation. -/
def rightCarrierEquiv (M : Canon.LinkHomology.GradedBimodule k n) :
    M.carrier ≃+ (rightObj M).carrier :=
  AddEquiv.refl M.carrier

/-- The actions from the left agree. -/
theorem rightCarrierEquiv_smul (M : Canon.LinkHomology.GradedBimodule k n) (f : SoergelRing k n)
    (x : M.carrier) :
    rightCarrierEquiv M ((f ⊗ₜ 1 : EnvelopingRing k n) • x) = f • rightCarrierEquiv M x :=
  rfl

/-- The actions from the right agree. -/
theorem rightCarrierEquiv_op_smul (M : Canon.LinkHomology.GradedBimodule k n) (f : SoergelRing k n)
    (x : M.carrier) :
    rightCarrierEquiv M ((1 ⊗ₜ f : EnvelopingRing k n) • x) = op f • rightCarrierEquiv M x :=
  rfl

/-- The degrees agree. -/
theorem rightCarrierEquiv_mem (M : Canon.LinkHomology.GradedBimodule k n) {d : ℤ} {x : M.carrier} :
    rightCarrierEquiv M x ∈ (rightObj M).deg d ↔ x ∈ M.grading d :=
  Iff.rfl

/-- An additive map that commutes with the polynomials on either side is linear over the enveloping
algebra. -/
def linearMapOfAddHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (EnvelopingRing k n) M] [Module (EnvelopingRing k n) N] (φ : M →+ N)
    (hl : ∀ (f : SoergelRing k n) (x : M),
      φ ((f ⊗ₜ 1 : EnvelopingRing k n) • x) = (f ⊗ₜ 1 : EnvelopingRing k n) • φ x)
    (hr : ∀ (f : SoergelRing k n) (x : M),
      φ ((1 ⊗ₜ f : EnvelopingRing k n) • x) = (1 ⊗ₜ f : EnvelopingRing k n) • φ x) :
    M →ₗ[EnvelopingRing k n] N where
  toFun := φ
  map_add' := map_add φ
  map_smul' e x := by
    rw [RingHom.id_apply]
    induction e using TensorProduct.induction_on with
    | zero =>
      exact (congrArg φ (zero_smul (EnvelopingRing k n) x)).trans
        ((map_zero φ).trans (zero_smul (EnvelopingRing k n) (φ x)).symm)
    | tmul f g =>
      have h : (f ⊗ₜ g : EnvelopingRing k n) = (f ⊗ₜ 1) * (1 ⊗ₜ g) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h, mul_smul, mul_smul, hl, hr]
    | add e e' h h' => rw [add_smul, add_smul, map_add, h, h']

/-- The maps of graded bimodules over the polynomial ring are the maps of their translations. -/
def rightHomEquiv (M N : Canon.LinkHomology.GradedBimodule k n) :
    (M ⟶ N) ≃+ (rightObj M ⟶ rightObj N) where
  toFun f := ⟨f.toLinearMap.toAddMonoidHom, fun a ↦ f.toLinearMap.map_smul (a ⊗ₜ 1),
    fun b ↦ f.toLinearMap.map_smul (1 ⊗ₜ unop b), fun _ _ ↦ f.map_mem⟩
  invFun g := ⟨linearMapOfAddHom (M := M.carrier) (N := N.carrier) g.1 g.2.1
    fun b ↦ g.2.2.1 (op b), g.2.2.2 _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- A graded bimodule `RightGradedModuleCat.GradedBimodule` over the graded ring of polynomials as a
graded bimodule `Canon.LinkHomology.GradedBimodule`. -/
def rightInvObj (G : RightGradedModuleCat.GradedBimodule (polyGrading k n) (polyGrading k n) ℤ) :
    Canon.LinkHomology.GradedBimodule k n :=
  letI : Module k G.carrier := Module.compHom G.carrier (algebraMap k (SoergelRing k n))
  haveI : IsScalarTower k (SoergelRing k n) G.carrier := ⟨fun c f x ↦
    (congrArg (· • x) (Algebra.smul_def c f)).trans (mul_smul _ _ x)⟩
  haveI : IsScalarTower k (SoergelRing k n)ᵐᵒᵖ G.carrier := ⟨fun c f x ↦
    (congrArg (· • x) (Algebra.smul_def c f)).trans ((mul_smul _ _ x).trans (G.central c _).symm)⟩
  letI : Module (SoergelRing k n ⊗[k] (SoergelRing k n)ᵐᵒᵖ) G.carrier :=
    TensorProduct.Algebra.module
  letI : Module (EnvelopingRing k n) G.carrier :=
    Module.compHom G.carrier (envelopingEquiv k n).symm.toRingHom
  { carrier := G.carrier
    isScalarTower := ⟨fun c e x ↦
      (congrArg (· • x) (envelopingEquiv_symm_smul c e)).trans ((mul_smul _ _ x).trans
        (congrArg (algebraMap k (SoergelRing k n) c • ·)
          (one_smul (SoergelRing k n)ᵐᵒᵖ ((envelopingEquiv k n).symm e • x))))⟩
    grading := fun d ↦ ⟨(G.deg d).toAddSubmonoid, fun c _ ↦ G.algebraMap_smul_mem c⟩
    isInternal := G.isInternal
    leftVar_smul_mem := fun i d x hx ↦ by
      change (X i : SoergelRing k n) • (1 : (SoergelRing k n)ᵐᵒᵖ) • x ∈ G.deg (d + 2)
      rw [add_comm, one_smul]
      exact G.smul_mem (isWeightedHomogeneous_X k _ i) hx
    rightVar_smul_mem := fun i d x hx ↦ by
      change (1 : SoergelRing k n) • op (X i : SoergelRing k n) • x ∈ G.deg (d + 2)
      rw [one_smul]
      exact G.op_smul_mem (isWeightedHomogeneous_X k _ i) hx }

variable (k n) in
/-- The translation of graded bimodules and their maps. -/
def rightFunctor : Canon.LinkHomology.GradedBimodule k n ⥤
    RightGradedModuleCat.GradedBimodule (polyGrading k n) (polyGrading k n) ℤ where
  obj := rightObj
  map {M N} f := rightHomEquiv M N f

variable (k n) in
/-- The translation of graded bimodules and their maps back. -/
def rightInverse : RightGradedModuleCat.GradedBimodule (polyGrading k n) (polyGrading k n) ℤ ⥤
    Canon.LinkHomology.GradedBimodule k n where
  obj := rightInvObj
  map {M N} g :=
    ⟨linearMapOfAddHom (M := (rightInvObj M).carrier) (N := (rightInvObj N).carrier) g.1
      (fun a x ↦ (g.2.1 a _).trans (congrArg (a • ·) (g.2.2.1 1 x)))
      fun b x ↦ (g.2.1 1 _).trans (congrArg ((1 : SoergelRing k n) • ·) (g.2.2.1 (op b) x)),
    g.2.2.2 _ _⟩

/-- Translating a graded bimodule and translating it back changes nothing. -/
def rightUnitIso (M : Canon.LinkHomology.GradedBimodule k n) : M ≅ rightInvObj (rightObj M) where
  hom := ⟨linearMapOfAddHom (M := M.carrier) (N := (rightInvObj (rightObj M)).carrier)
    (AddMonoidHom.id _)
    (fun f (x : M.carrier) ↦ congrArg ((f ⊗ₜ 1 : EnvelopingRing k n) • ·)
      (one_smul (EnvelopingRing k n) x).symm)
    fun f (x : M.carrier) ↦ (one_smul (EnvelopingRing k n)
      ((1 ⊗ₜ f : EnvelopingRing k n) • x)).symm, fun h ↦ h⟩
  inv := ⟨linearMapOfAddHom (M := (rightInvObj (rightObj M)).carrier) (N := M.carrier)
    (AddMonoidHom.id _)
    (fun f (x : M.carrier) ↦ congrArg ((f ⊗ₜ 1 : EnvelopingRing k n) • ·)
      (one_smul (EnvelopingRing k n) x))
    fun f (x : M.carrier) ↦ one_smul (EnvelopingRing k n)
      ((1 ⊗ₜ f : EnvelopingRing k n) • x), fun h ↦ h⟩

/-- Translating a graded bimodule back and translating it again changes nothing. -/
def rightCounitIso (G : RightGradedModuleCat.GradedBimodule (polyGrading k n) (polyGrading k n) ℤ) :
    rightObj (rightInvObj G) ≅ G where
  hom := ⟨AddMonoidHom.id G.carrier,
    fun a (x : G.carrier) ↦ congrArg (a • ·) (one_smul (SoergelRing k n)ᵐᵒᵖ x),
    fun b (x : G.carrier) ↦ one_smul (SoergelRing k n) (b • x), fun _ _ h ↦ h⟩
  inv := ⟨AddMonoidHom.id G.carrier,
    fun a (x : G.carrier) ↦ congrArg (a • ·) (one_smul (SoergelRing k n)ᵐᵒᵖ x).symm,
    fun b (x : G.carrier) ↦ (one_smul (SoergelRing k n) (b • x)).symm, fun _ _ h ↦ h⟩

variable (k n) in
/-- The category `Canon.LinkHomology.GradedBimodule` of graded bimodules over the polynomial ring is
equivalent to the category `RightGradedModuleCat.GradedBimodule`. The equivalence keeps the
underlying group, the two actions and the degrees (`rightCarrierEquiv`), and the maps
(`rightHomEquiv`). -/
def rightEquivalence : Canon.LinkHomology.GradedBimodule k n ≌
    RightGradedModuleCat.GradedBimodule (polyGrading k n) (polyGrading k n) ℤ where
  functor := rightFunctor k n
  inverse := rightInverse k n
  unitIso := NatIso.ofComponents rightUnitIso
  counitIso := NatIso.ofComponents rightCounitIso

/-- The shift `Canon.LinkHomology.GradedBimodule.shift` of a graded bimodule over the polynomial
ring is the shift `RightGradedModuleCat.GradedBimodule.shift` by the same number. -/
theorem shift_eq (M : Canon.LinkHomology.GradedBimodule k n) (s : ℤ) :
    (rightEquivalence k n).functor.obj (M.shift s) =
      ((rightEquivalence k n).functor.obj M).shift s :=
  rfl

/-- The shifts of the degree agree as functors. -/
theorem shiftFunctor_comp (s : ℤ) :
    Canon.LinkHomology.GradedBimodule.shiftFunctor s ⋙ (rightEquivalence k n).functor =
      (rightEquivalence k n).functor ⋙ RightGradedModuleCat.GradedBimodule.shiftFunctor s :=
  rfl

end Published.Links.PolynomialBimodule
