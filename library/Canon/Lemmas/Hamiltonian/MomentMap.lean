/-
Hamiltonian actions on the functions of a variety are actions on its points with a moment map.
-/
import Canon.Lemmas.Hamiltonian.InfinitesimalEquivariance
import Canon.Lemmas.Unicity.Density

/-!
# Moment maps

A complex algebraic group `G` acts on an affine variety `X` with a moment map `μ : X → 𝔤*`.  In
terms of the functions on `X` this is a coaction and a comoment map.  The two are the same.

## Main definitions

* `HamiltonianAction.IsHamiltonian`: an action on the points with a moment map.

## Main results

* `HamiltonianAction.bijOn_isHamiltonian`: Hamiltonian actions on the functions are actions on the
  points with a moment map.
-/

noncomputable section

open TensorProduct HopfAlgebra Set

namespace HamiltonianAction

variable {A : Type} [CommRing A] [Algebra ℂ A] {G : ComplexAlgebraicGroup} {P : PoissonAlgebra ℂ A}

/-- **A Hamiltonian action on the points** of the affine variety `X` with the functions `A`: the
complex points of the algebraic group `G` act on those of `X` by `ρ`, and `μ : X → 𝔤*` is the moment
map. -/
structure IsHamiltonian (P : PoissonAlgebra ℂ A)
    (ρ : WithConv G.Point →* Equiv.Perm (A →ₐ[ℂ] ℂ))
    (μ : (A →ₐ[ℂ] ℂ) → Module.Dual ℂ G.LieAlg) : Prop where
  /-- The action `G × X → X` is algebraic. -/
  exists_function : ∀ f : A, ∃ F : A ⊗[ℂ] G.functions, ∀ g x,
    ρ g x f = Algebra.TensorProduct.lift x g.ofConv (fun _ _ => .all _ _) F
  /-- The group preserves the Poisson bracket. -/
  bracket : ∀ g (f₁ f₂ f₁' f₂' : A), (∀ x : A →ₐ[ℂ] ℂ, x f₁' = ρ g x f₁) →
    (∀ x : A →ₐ[ℂ] ℂ, x f₂' = ρ g x f₂) →
      ∀ x : A →ₐ[ℂ] ℂ, x (P.bracket f₁' f₂') = ρ g x (P.bracket f₁ f₂)
  /-- The moment map is algebraic. -/
  exists_comoment : ∀ ξ, ∃ h : A, ∀ x : A →ₐ[ℂ] ℂ, x h = μ x ξ
  /-- The moment map is equivariant. -/
  map_apply : ∀ g x ξ, μ (ρ g x) ξ = μ x (PointDerivation.adjoint (g⁻¹).ofConv ξ)
  /-- The Hamiltonian vector field of the function `⟨μ, ξ⟩` is the action of `ξ`: it sends a
  function `f` to the derivative of `g ↦ f (g⁻¹ x)` in the direction `ξ`. -/
  bracket_comoment : ∀ ξ (h : A), (∀ x : A →ₐ[ℂ] ℂ, x h = μ x ξ) → ∀ f x (F : G.functions),
    (∀ g : WithConv G.Point, g.ofConv F = ρ g⁻¹ x f) →
      x (P.bracket h f) = PointDerivation.toForm ℂ G.functions ξ F

/-- The unit acts trivially. -/
theorem act_one (a : HamiltonianAction P G) :
    a.act (1 : WithConv G.Point).ofConv = AlgHom.id ℂ A :=
  AlgHom.ext fun f => (a.act_apply _ f).trans (LinearMap.congr_fun a.coaction.coact_counit f)

/-- Contraction with two points. -/
private theorem rid_lTensor_lift (g h : G.Point) (w : A ⊗[ℂ] G.functions ⊗[ℂ] G.functions) :
    TensorProduct.rid ℂ A ((Algebra.TensorProduct.lift g h fun _ _ => .all _ _).toLinearMap.lTensor
        A (TensorProduct.assoc ℂ A G.functions G.functions w)) =
      TensorProduct.rid ℂ A (g.toLinearMap.lTensor A
        (TensorProduct.rid ℂ _ (h.toLinearMap.lTensor _ w))) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u c =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
    | tmul x b => simp [mul_comm, smul_smul]

/-- Contraction of a map with a point of the group. -/
private theorem rid_lTensor_rTensor (c : A →ₗ[ℂ] A ⊗[ℂ] G.functions) (h : G.Point)
    (z : A ⊗[ℂ] G.functions) :
    TensorProduct.rid ℂ _ (h.toLinearMap.lTensor _ (c.rTensor G.functions z)) =
      c (TensorProduct.rid ℂ A (h.toLinearMap.lTensor A z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u c => simp

/-- The action of a product. -/
theorem act_mul (a : HamiltonianAction P G) (g h : WithConv G.Point) :
    a.act (g * h).ofConv = (a.act g.ofConv).comp (a.act h.ofConv) := by
  refine AlgHom.ext fun f => ?_
  rw [AlgHom.comp_apply, act_apply, act_apply, act_apply, RightComodule.formAction_apply,
    RightComodule.formAction_apply, RightComodule.formAction_apply, ← rid_lTensor_rTensor,
    ← rid_lTensor_lift]
  refine congrArg (TensorProduct.rid ℂ A) ?_
  refine Eq.trans ?_ (congrArg (LinearMap.lTensor A _)
    (LinearMap.congr_fun a.coaction.coassoc f).symm)
  refine Eq.trans ?_ (LinearMap.lTensor_comp_apply ..)
  refine LinearMap.congr_fun (congrArg (LinearMap.lTensor A) (LinearMap.ext fun c => ?_)) _
  exact AlgHom.convMul_apply g h c

/-- The action on the points. -/
def pointAction (a : HamiltonianAction P G) : WithConv G.Point →* Equiv.Perm (A →ₐ[ℂ] ℂ) :=
  MonoidHom.toHomPerm
    { toFun := fun g x => x.comp (a.act (g⁻¹).ofConv)
      map_one' := funext fun x => by
        rw [inv_one, act_one]
        rfl
      map_mul' := fun g h => funext fun x => by
        rw [mul_inv_rev, act_mul]
        rfl }

/-- The moment map. -/
def momentMap (a : HamiltonianAction P G) (x : A →ₐ[ℂ] ℂ) : Module.Dual ℂ G.LieAlg :=
  x.toLinearMap ∘ₗ a.comoment

/-- The value of a function at a moved point. -/
theorem pointAction_apply (a : HamiltonianAction P G) (g : WithConv G.Point) (x : A →ₐ[ℂ] ℂ)
    (f : A) : a.pointAction g x f = x (a.act (g⁻¹).ofConv f) :=
  rfl

/-- The value of a function on a product at a pair of points. -/
private theorem lift_eq (x : A →ₐ[ℂ] ℂ) (g : G.Point) (z : A ⊗[ℂ] G.functions) :
    Algebra.TensorProduct.lift x g (fun _ _ => .all _ _) z =
      x (TensorProduct.rid ℂ A (g.toLinearMap.lTensor A z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u c => simp [mul_comm]

/-- Contraction with a point of the variety and a linear form on the functions of the group. -/
private theorem apply_lid_rTensor_point (x : A →ₐ[ℂ] ℂ) (φ : G.functions →ₗ[ℂ] ℂ)
    (z : A ⊗[ℂ] G.functions) :
    φ (TensorProduct.lid ℂ _ (x.toLinearMap.rTensor _ z)) =
      x (TensorProduct.rid ℂ A (φ.lTensor A z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u c => simp [mul_comm]

/-- A function on a variety is determined by its values. -/
private theorem ext_points {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    [IsReduced B] {f f' : B} (h : ∀ x : B →ₐ[ℂ] ℂ, x f = x f') : f = f' := by
  by_contra hf
  obtain ⟨x, hx⟩ := Unicity.exists_algHom_apply_ne_zero (k := ℂ) (sub_ne_zero.2 hf)
  exact hx (by rw [map_sub, h, sub_self])

variable [Algebra.FiniteType ℂ A] [IsReduced A]

/-- A Hamiltonian action on the functions is one on the points. -/
theorem isHamiltonian (a : HamiltonianAction P G) : IsHamiltonian P a.pointAction a.momentMap where
  exists_function f := by
    refine ⟨(antipode ℂ).lTensor A (a.coaction.coact f), fun g x => ?_⟩
    rw [lift_eq, ← LinearMap.lTensor_comp_apply, pointAction_apply, act_apply,
      RightComodule.formAction_apply]
    rfl
  bracket g f₁ f₂ f₁' f₂' h₁ h₂ x := by
    obtain rfl : f₁' = a.act (g⁻¹).ofConv f₁ := ext_points h₁
    obtain rfl : f₂' = a.act (g⁻¹).ofConv f₂ := ext_points h₂
    rw [pointAction_apply, act_apply, act_apply, act_apply, a.act_bracket]
  exists_comoment ξ := ⟨a.comoment ξ, fun _ => rfl⟩
  map_apply g x ξ := by
    refine congrArg x ((a.act_apply _ _).trans (a.comoment_adjoint _ ξ))
  bracket_comoment ξ h hh f x F hF := by
    have : IsReduced G.functions := isReduced_of_charZero (k := ℂ)
    obtain rfl : h = a.comoment ξ := ext_points hh
    obtain rfl : F = TensorProduct.lid ℂ _ (x.toLinearMap.rTensor _ (a.coaction.coact f)) :=
      ext_points fun g => by
        refine (hF (.toConv g)).trans ?_
        rw [pointAction_apply, inv_inv, act_apply]
        exact (apply_lid_rTensor_point x g.toLinearMap _).symm
    rw [apply_lid_rTensor_point, a.bracket_comoment]
    rfl

/-- **Hamiltonian actions are actions on the points with a moment map**, for a complex algebraic
group and an affine variety with a Poisson bracket. -/
theorem bijOn_isHamiltonian : BijOn (fun a : HamiltonianAction P G => (a.pointAction, a.momentMap))
    univ {p | IsHamiltonian P p.1 p.2} := by
  refine ⟨fun a _ => a.isHamiltonian, fun a _ b _ h => ?_, ?_⟩
  · have h1 (g : G.Point) (f : A) : a.act g f = b.act g f := ext_points fun x => by
      have h2 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun (congrArg Prod.fst h)
        (WithConv.toConv g)⁻¹) x) f
      simpa only [pointAction_apply, inv_inv] using h2
    have h2 (f : A) : a.coaction.coact f = b.coaction.coact f := tensor_ext_of_points fun g =>
      (a.act_apply g f).symm.trans ((h1 g f).trans (b.act_apply g f))
    have h3 (ξ) : a.comoment ξ = b.comoment ξ := ext_points fun x =>
      DFunLike.congr_fun (congrFun (congrArg Prod.snd h) x) ξ
    obtain ⟨⟨c, _, _⟩, _, _, _, φ, _, _, _⟩ := a
    obtain ⟨⟨c', _, _⟩, _, _, _, φ', _, _, _⟩ := b
    obtain rfl : c = c' := LinearMap.ext h2
    obtain rfl : φ = φ' := LinearMap.ext h3
    rfl
  rintro ⟨ρ, μ⟩ (hρ : IsHamiltonian P ρ μ)
  choose F hF using hρ.exists_function
  choose φ hφ using hρ.exists_comoment
  have hc (g : WithConv G.Point) (x : A →ₐ[ℂ] ℂ) (f : A) : x (TensorProduct.rid ℂ A
      (g.ofConv.toLinearMap.lTensor A ((antipode ℂ).lTensor A (F f)))) = ρ g⁻¹ x f := by
    rw [hF, lift_eq, ← LinearMap.lTensor_comp_apply]
    rfl
  have hext {z w : A ⊗[ℂ] G.functions} (h : ∀ (g : WithConv G.Point) (x : A →ₐ[ℂ] ℂ),
      x (TensorProduct.rid ℂ A (g.ofConv.toLinearMap.lTensor A z)) =
        x (TensorProduct.rid ℂ A (g.ofConv.toLinearMap.lTensor A w))) : z = w :=
    tensor_ext_of_points fun g => ext_points (h (.toConv g))
  let c : A →ₗ[ℂ] A ⊗[ℂ] G.functions :=
    { toFun := fun f => (antipode ℂ).lTensor A (F f)
      map_add' := fun f f' => hext fun g x => by simp only [map_add, hc]
      map_smul' := fun r f => hext fun g x => by simp only [map_smul, hc, RingHom.id_apply] }
  have hc' (g : WithConv G.Point) (x : A →ₐ[ℂ] ℂ) (f : A) :
      x (TensorProduct.rid ℂ A (g.ofConv.toLinearMap.lTensor A (c f))) = ρ g⁻¹ x f := hc g x f
  let C : RightComodule ℂ G.functions A :=
    { coact := c
      coassoc := LinearMap.ext fun f => by
        change TensorProduct.assoc ℂ A _ _ (c.rTensor G.functions (c f)) =
          (Coalgebra.comul (R := ℂ)).lTensor A (c f)
        refine (LinearEquiv.eq_symm_apply _).1 (tensor_ext_of_points fun h => hext fun g x => ?_)
        rw [rid_lTensor_rTensor, hc', ← rid_lTensor_lift, LinearEquiv.apply_symm_apply,
          ← LinearMap.lTensor_comp_apply]
        refine (hc' (.toConv h) (ρ g⁻¹ x) f).trans (Eq.trans ?_ ((hc' (g * .toConv h) x
          f).symm.trans (congrArg (fun φ => x (TensorProduct.rid ℂ A (LinearMap.lTensor A φ (c f))))
            (LinearMap.ext fun y => AlgHom.convMul_apply g (.toConv h) y))))
        rw [mul_inv_rev, map_mul]
        rfl
      coact_counit := LinearMap.ext fun f => ext_points fun x => by
        have h := hc' 1 x f
        rw [inv_one, map_one] at h
        exact h }
  have h1 (g : G.Point) (x : A →ₐ[ℂ] ℂ) (f : A) :
      x (C.formAction g.toLinearMap f) = ρ (WithConv.toConv g)⁻¹ x f := hc' (.toConv g) x f
  let Φ : G.LieAlg →ₗ[ℂ] A :=
    { toFun := φ
      map_add' := fun ξ η => ext_points fun x => by simp only [map_add, hφ]
      map_smul' := fun r ξ => ext_points fun x => by simp only [map_smul, hφ, RingHom.id_apply] }
  have h2 (g : G.Point) (ξ : G.LieAlg) :
      C.formAction g.toLinearMap (Φ ξ) = Φ (PointDerivation.adjoint g ξ) := ext_points fun x => by
    refine (h1 g x _).trans ((hφ ξ _).trans ((hρ.map_apply _ x ξ).trans ?_))
    rw [inv_inv]
    exact (hφ _ x).symm
  have h3 (ξ : G.LieAlg) (f : A) :
      P.bracket (Φ ξ) f = C.formAction (PointDerivation.toForm ℂ G.functions ξ) f :=
    ext_points fun x => by
      refine (hρ.bracket_comoment ξ _ (hφ ξ) f x
        (TensorProduct.lid ℂ _ (x.toLinearMap.rTensor _ (c f))) fun g => ?_).trans
          (apply_lid_rTensor_point x _ _)
      exact (apply_lid_rTensor_point x g.ofConv.toLinearMap _).trans (hc' g x f)
  refine ⟨⟨C, ?_, fun f f' => ?_, fun g f f' => ?_, Φ, map_lie_of_adjoint C Φ h2 h3, h2, h3⟩,
    trivial, Prod.ext (MonoidHom.ext fun g => Equiv.ext fun x => AlgHom.ext fun f => ?_)
      (funext fun x => LinearMap.ext fun ξ => hφ ξ x)⟩
  · exact hext fun g x => by rw [hc', map_one, ← lift_eq, map_one]
  · exact hext fun g x => by rw [hc', map_mul, ← lift_eq, map_mul, lift_eq, lift_eq, hc', hc']
  · exact ext_points fun x => ((h1 g x _).trans (hρ.bracket _ _ _ _ _ (fun x => h1 g x f)
      (fun x => h1 g x f') x).symm)
  · rw [pointAction_apply, act_apply]
    refine (h1 _ x f).trans ?_
    rw [WithConv.toConv_ofConv, inv_inv]

end HamiltonianAction
