/-
First-order deformations of flat frames along curves of representations.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.FamilyDerivative
import Canon.Lemmas.FurtherProofs.UnitaryBundles.TorsorShift
import Mathlib.Algebra.DualNumber

/-!
# Jets of flat frames

Two curves `a` and `b` of representations through `ρ` give the complex tangent vector `b' - i a'`.
The derivatives of the frames of a smooth family of flat bundles along this vector are frames with
values in the dual numbers.

## Main definitions

* `UnitaryBundles.jet`: the value of a function and its derivative along `b' - i a'`.
* `UnitaryBundles.dualHolomorphic`: holomorphic functions with values in the dual numbers.
* `UnitaryBundles.IsCurvePair.rep`, `UnitaryBundles.IsCurvePair.family`: the deformations of the
  representation and of families of functions.

## Main results

* `UnitaryBundles.IsCurvePair.act_family`: the deformation of a flat frame changes by that of the
  representation.
-/

noncomputable section

open Filter Topology UpperHalfPlane TensorProduct TrivSqZeroExt WithConv
open HopfAlgebra (AffineTorsor)
open scoped ContDiff MatrixGroups DualNumber

namespace UnitaryBundles

/-! ### Jets of functions -/

section Jet

variable {X : Type*} {a b : ℝ → X}

variable (a b) in
/-- The functions that are differentiable along two curves. -/
def differentiableAlong : Subalgebra ℂ (X → ℂ) where
  carrier := {f | DifferentiableAt ℝ (fun t => f (a t)) 0 ∧ DifferentiableAt ℝ (fun t => f (b t)) 0}
  algebraMap_mem' _ := ⟨differentiableAt_const _, differentiableAt_const _⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- The value of a function at the common point of the curves `a` and `b`, and its derivative along
`b' - i a'`. -/
def jet (h : b 0 = a 0) : differentiableAlong a b →ₐ[ℂ] ℂ[ε] where
  toFun f := inl (f.1 (a 0)) +
    inr (deriv (fun t => f.1 (b t)) 0 - Complex.I * deriv (fun t => f.1 (a t)) 0)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' f g := by
    ext
    · simp
    · have h1 := deriv_fun_mul f.2.1 g.2.1
      have h2 := deriv_fun_mul f.2.2 g.2.2
      simp [h1, h2, h]
      ring
  map_add' f g := by
    ext
    · simp
    · have h1 := deriv_fun_add f.2.1 g.2.1
      have h2 := deriv_fun_add f.2.2 g.2.2
      simp [h1, h2]
      ring
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

/-- The jet depends on the values next to the common point. -/
theorem jet_congr (h : b 0 = a 0) {f g : differentiableAlong a b}
    (ha : (fun t => f.1 (a t)) =ᶠ[𝓝 0] fun t => g.1 (a t))
    (hb : (fun t => f.1 (b t)) =ᶠ[𝓝 0] fun t => g.1 (b t)) :
    jet h f = jet h g := by
  ext
  · simpa [jet] using ha.eq_of_nhds
  · simp [jet, ha.deriv_eq, hb.deriv_eq]

end Jet

/-- The holomorphic functions off `D` with values in the dual numbers. -/
def dualHolomorphic (D : Set ℍ) : Subalgebra ℂ ({z // z ∉ D} → ℂ[ε]) where
  carrier := {u | ∃ f : ℂ → ℂ[ε], (∀ z, u z = f z.1) ∧ ∀ z : ℍ, z ∉ D →
    DifferentiableAt ℂ (fun w => (f w).fst) z ∧ DifferentiableAt ℂ (fun w => (f w).snd) z}
  algebraMap_mem' c := ⟨fun _ => algebraMap ℂ _ c, fun _ => rfl, fun _ _ =>
    ⟨differentiableAt_const _, differentiableAt_const _⟩⟩
  mul_mem' := by
    rintro u u' ⟨f, hf, hd⟩ ⟨f', hf', hd'⟩
    exact ⟨f * f', fun z => congrArg₂ (· * ·) (hf z) (hf' z), fun z hz =>
      ⟨(hd z hz).1.mul (hd' z hz).1, by
        simpa using ((hd z hz).1.fun_mul (hd' z hz).2).fun_add
          ((hd z hz).2.fun_mul (hd' z hz).1)⟩⟩
  add_mem' := by
    rintro u u' ⟨f, hf, hd⟩ ⟨f', hf', hd'⟩
    exact ⟨f + f', fun z => congrArg₂ (· + ·) (hf z) (hf' z), fun z hz =>
      ⟨(hd z hz).1.add (hd' z hz).1, (hd z hz).2.add (hd' z hz).2⟩⟩

/-! ### Jets of frames -/

variable {Γ : Type} [Group Γ] {A : Type} [CommRing A] [HopfAlgebra ℂ A] {K : Type} [Group K]

/-- Two curves of representations through `ρ` with differentiable coefficients, in the set `U` next
to the parameter `0`. -/
structure IsCurvePair (ι : K →* WithConv (A →ₐ[ℂ] ℂ)) (ρ : Γ →* K) (U : Set (Γ →* K))
    (a b : ℝ → (Γ →* K)) : Prop where
  left_zero : a 0 = ρ
  right_zero : b 0 = ρ
  left_differentiableAt : ∀ γ f, DifferentiableAt ℝ (fun t => (ι (a t γ)).ofConv f) 0
  right_differentiableAt : ∀ γ f, DifferentiableAt ℝ (fun t => (ι (b t γ)).ofConv f) 0
  left_mem : ∀ᶠ t in 𝓝 0, a t ∈ U
  right_mem : ∀ᶠ t in 𝓝 0, b t ∈ U

namespace IsCurvePair

variable {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : Γ →* K} {U : Set (Γ →* K)} {a b : ℝ → (Γ →* K)}
  (h : IsCurvePair ι ρ U a b)

/-- The coefficients of the representations at an element of the group. -/
def coefficient (γ : Γ) : A →ₐ[ℂ] differentiableAlong a b :=
  (AlgHom.pi fun φ : Γ →* K => (ι (φ γ)).ofConv).codRestrict _ fun f =>
    ⟨h.left_differentiableAt γ f, h.right_differentiableAt γ f⟩

/-- The values of the first-order deformation of `ρ`. -/
def rep (γ : Γ) : WithConv (A →ₐ[ℂ] ℂ[ε]) :=
  toConv ((jet (h.right_zero.trans h.left_zero.symm)).comp (h.coefficient γ))

/-- The values of the deformation. -/
theorem rep_apply (γ : Γ) (f : A) : (h.rep γ).ofConv f = inl ((ι (ρ γ)).ofConv f) +
    inr (deriv (fun t => (ι (b t γ)).ofConv f) 0 -
      Complex.I * deriv (fun t => (ι (a t γ)).ofConv f) 0) := by
  obtain rfl := h.left_zero
  rfl

variable {D : Set ℍ} (hD : IsClosed D)

/-- The values of the families at a point. -/
def value (z : {z // z ∉ D}) : smoothFamilies ι ρ D →ₐ[ℂ] differentiableAlong a b :=
  (AlgHom.pi fun φ : Γ →* K => familyEval ι ρ D φ z).codRestrict _ fun F =>
    ⟨(exists_deriv_family hD h.left_zero h.left_differentiableAt F).1 z,
      (exists_deriv_family hD h.right_zero h.right_differentiableAt F).1 z⟩

/-- The first-order deformation of the values of the families at a point. -/
def family (z : {z // z ∉ D}) : smoothFamilies ι ρ D →ₐ[ℂ] ℂ[ε] :=
  (jet (h.right_zero.trans h.left_zero.symm)).comp (h.value hD z)

/-- The deformation of a family of functions is holomorphic. -/
theorem family_mem (F : smoothFamilies ι ρ D) : (fun z => h.family hD z F) ∈ dualHolomorphic D := by
  obtain ⟨-, f, hf, hf'⟩ := exists_deriv_family hD h.left_zero h.left_differentiableAt F
  obtain ⟨-, f', hg, hg'⟩ := exists_deriv_family hD h.right_zero h.right_differentiableAt F
  obtain ⟨n, hn⟩ := F.2.2
  obtain ⟨f₀, h₀, h₀', -⟩ := hn (a 0)
  refine ⟨fun w => inl (f₀ w) + inr (f' w - Complex.I * f w), fun z => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [← h₀, ← hf, ← hg]
    rfl
  · simpa using (h₀' z hz).differentiableAt
  · simpa using (hg' z hz).fun_sub ((hf' z hz).const_mul Complex.I)

/-- The deformation depends on the values in `U`. -/
theorem family_congr {D' : Set ℍ} (hD' : IsClosed D') {z : {z // z ∉ D}} {z' : {z // z ∉ D'}}
    {F : smoothFamilies ι ρ D} {F' : smoothFamilies ι ρ D'}
    (hF : ∀ φ ∈ U, F.1 (φ, z) = F'.1 (φ, z')) : h.family hD z F = h.family hD' z' F' :=
  jet_congr (h.right_zero.trans h.left_zero.symm) (h.left_mem.mono fun _ ht => hF _ ht)
    (h.right_mem.mono fun _ ht => hF _ ht)

variable {j : Γ →* SL(2, ℝ)} {R E : Type} [CommRing R] [Algebra ℂ R] [CommRing E] [Algebra ℂ E]
  {χ : (Γ →* K) → R →ₐ[ℂ] ℂ} {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ} {X : AffineTorsor ℂ A (R ⊗[ℂ] E)}
  {σ : X →ₐ[ℂ] smoothFamilies ι ρ D} (hσ : ∀ φ ∈ U, IsFlatFrame j ι φ
    (fun z => Algebra.TensorProduct.lift (χ φ) (v z) fun _ _ => .all _ _) X
    fun z => (familyEval ι ρ D φ z).comp σ)

include hσ in
/-- The deformation of a flat frame changes by the deformation of the representation. -/
theorem act_family {γ : Γ} {z z' : {z // z ∉ D}} (hz : j γ • z.1 = z') :
    X.isAlgebraCoaction.act ((h.family hD z').comp σ) (h.rep γ) = (h.family hD z).comp σ := by
  have h1 : ∀ φ ∈ U, ∀ x, (X.isAlgebraCoaction.act ((h.value hD z').comp σ)
      (toConv (h.coefficient γ)) x).1 φ = (σ x).1 (φ, z) := fun φ hφ x => by
    let e : differentiableAlong a b →ₐ[ℂ] ℂ :=
      (Pi.evalAlgHom ℂ (fun _ : Γ →* K => ℂ) φ).comp (differentiableAlong a b).val
    have h2 : e.comp ((h.value hD z').comp σ) = (familyEval ι ρ D φ z').comp σ :=
      AlgHom.ext fun _ => rfl
    have h3 : toConv (e.comp (toConv (h.coefficient γ)).ofConv) = ι (φ γ) :=
      WithConv.ofConv_injective (AlgHom.ext fun _ => rfl)
    have h4 := X.isAlgebraCoaction.comp_act e ((h.value hD z').comp σ) (toConv (h.coefficient γ))
    rw [h2, h3] at h4
    exact DFunLike.congr_fun (h4.trans ((hσ φ hφ).apply_smul γ z z' hz)) x
  have h2 := X.isAlgebraCoaction.comp_act (jet (h.right_zero.trans h.left_zero.symm))
    ((h.value hD z').comp σ) (toConv (h.coefficient γ))
  rw [family, AlgHom.comp_assoc, rep]
  refine h2.symm.trans (AlgHom.ext fun x => ?_)
  exact jet_congr (h.right_zero.trans h.left_zero.symm) (h.left_mem.mono fun t ht => h1 _ ht x)
    (h.right_mem.mono fun t ht => h1 _ ht x)

include hσ in
/-- The points of the base under the deformation of a frame. -/
theorem family_algebraMap {θ : R →ₐ[ℂ] ℂ[ε]} (hθ : ∀ r, θ r = inl (χ ρ r) +
      inr (deriv (fun t => χ (b t) r) 0 - Complex.I * deriv (fun t => χ (a t) r) 0))
    (z : {z // z ∉ D}) (c : R ⊗[ℂ] E) : h.family hD z (σ (algebraMap _ X c)) =
      Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ[ε]) ((inlAlgHom ℂ ℂ ℂ).comp (v z))
        (fun _ _ => .all _ _) (Algebra.TensorProduct.map θ (AlgHom.id ℂ E) c) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r e =>
    set F := σ (algebraMap (R ⊗[ℂ] E) X (r ⊗ₜ e))
    have h1 : ∀ φ ∈ U, F.1 (φ, z) = χ φ r * v z e := fun φ hφ =>
      ((hσ φ hφ).apply_algebraMap z (r ⊗ₜ e)).trans (by simp)
    have h2 : (fun t => F.1 (a t, z)) =ᶠ[𝓝 0] fun t => χ (a t) r * v z e :=
      h.left_mem.mono fun t ht => h1 _ ht
    have h3 : (fun t => F.1 (b t, z)) =ᶠ[𝓝 0] fun t => χ (b t) r * v z e :=
      h.right_mem.mono fun t ht => h1 _ ht
    have h4 : h.family hD z F = inl (F.1 (a 0, z)) + inr (deriv (fun t => F.1 (b t, z)) 0 -
      Complex.I * deriv (fun t => F.1 (a t, z)) 0) := rfl
    rw [h4, h2.deriv_eq, h3.deriv_eq, h2.eq_of_nhds, deriv_mul_const_field, deriv_mul_const_field,
      h.left_zero, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
      hθ]
    ext
    · simp
    · simp
      ring

end IsCurvePair

end UnitaryBundles
