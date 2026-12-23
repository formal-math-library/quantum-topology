/-
Reading factors of a Hamiltonian algebra through an involution of the group.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Product

/-!
# Twists by an involution of the group

An involutive automorphism `θ` of an algebraic group turns a Hamiltonian action into another, the
point `g` acting as `θ g` and the comoment map composed with the differential of `θ`.  Doing this
at some factors of a Hamiltonian algebra of `G^α` changes neither the algebra nor its bracket, and
commutes with contracting pairs of which both or neither factor is twisted.

## Main definitions

* `GarsideBaxter.MooreTachikawa.GroupInvolution G`: involutive automorphisms of the group.
* `GarsideBaxter.MooreTachikawa.twist θ X t`: the factors marked by `t` read through `θ`.

## Main results

* `GarsideBaxter.MooreTachikawa.IsContraction.twist`: twists commute with contraction.
* `GarsideBaxter.MooreTachikawa.IsContraction.twist_congr`: only the twist of each pair relative
  to its partner matters.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α β κ : Type}

/-- An involutive automorphism of an algebraic group, as one of its Hopf algebra. -/
structure GroupInvolution (G : ComplexAlgebraicGroup) where
  /-- The pullback of functions. -/
  hom : G.functions →ₐc[ℂ] G.functions
  /-- It is an involution. -/
  involutive : ∀ f, hom (hom f) = f

namespace GroupInvolution

variable (G) in
/-- The identity. -/
protected def refl : GroupInvolution G :=
  ⟨BialgHom.id ℂ G.functions, fun _ ↦ rfl⟩

variable (θ : GroupInvolution G)

/-- The image of a point. -/
def point (g : G.Point) : G.Point := g.comp (θ.hom : G.functions →ₐ[ℂ] G.functions)

/-- The values of the image of a point. -/
theorem point_apply (g : G.Point) (f : G.functions) : θ.point g f = g (θ.hom f) := rfl

/-- The points are moved by an involution. -/
theorem point_point (g : G.Point) : θ.point (θ.point g) = g :=
  AlgHom.ext fun f ↦ congrArg g (θ.involutive f)

/-- The counit is fixed. -/
theorem counit_apply (f : G.functions) :
    Coalgebra.counit (R := ℂ) (θ.hom f) = Coalgebra.counit f :=
  CoalgHomClass.counit_comp_apply θ.hom f

/-- The automorphism of the Lie algebra. -/
def lie : G.LieAlg →ₗ[ℂ] G.LieAlg where
  toFun ξ := PointDerivation.mk
    (PointDerivation.toForm ℂ G.functions ξ ∘ₗ
      (θ.hom : G.functions →ₗ[ℂ] G.functions)) fun a b ↦ by
      simp [PointDerivation.toForm_mul, θ.counit_apply]
  map_add' ξ η := PointDerivation.ext fun a ↦ by simp; rfl
  map_smul' c ξ := PointDerivation.ext fun a ↦ by simp; exact Or.inl rfl

/-- The Lie algebra is moved by an involution. -/
theorem lie_lie (ξ : G.LieAlg) : θ.lie (θ.lie ξ) = ξ :=
  PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ G.functions ξ) (θ.involutive f)

/-- The values of the image of a point derivation. -/
theorem toForm_lie (ξ : G.LieAlg) (f : G.functions) :
    PointDerivation.toForm ℂ G.functions (θ.lie ξ) f =
      PointDerivation.toForm ℂ G.functions ξ (θ.hom f) :=
  rfl

/-- The comultiplication commutes with the involution. -/
theorem comul_hom (f : G.functions) :
    Coalgebra.comul (R := ℂ) (θ.hom f) =
      TensorProduct.map (θ.hom : G.functions →ₗ[ℂ] G.functions)
        (θ.hom : G.functions →ₗ[ℂ] G.functions) (Coalgebra.comul f) :=
  (CoalgHomClass.map_comp_comul_apply θ.hom f).symm

/-- The differential is a homomorphism of Lie algebras. -/
theorem lie_bracket (ξ η : G.LieAlg) : θ.lie ⁅ξ, η⁆ = ⁅θ.lie ξ, θ.lie η⁆ := by
  refine PointDerivation.ext fun f ↦ ?_
  rw [toForm_lie, PointDerivation.toForm_lie, PointDerivation.toForm_lie]
  simp only [LinearMap.convMul_apply, comul_hom, TensorProduct.map_map]
  rfl

/-- The involution intertwines translations. -/
theorem hom_shift (g : G.Point) (f : G.functions) :
    θ.hom (leftShift (θ.point g) f) = leftShift g (θ.hom f) ∧
      θ.hom (rightShift (θ.point g) f) = rightShift g (θ.hom f) := by
  simp only [leftShift, rightShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_hom,
    AlgEquiv.coe_toAlgHom]
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add]; exact ⟨by rw [hx.1, hy.1], by rw [hx.2, hy.2]⟩
  | tmul a b => simp [point_apply]

/-- The involution commutes with inversion. -/
theorem pointInv_point (g : G.Point) : pointInv (θ.point g) = θ.point (pointInv g) := by
  have h : WithConv.toConv g * WithConv.toConv (pointInv g) = 1 := mul_inv_cancel _
  have h₁ : WithConv.toConv (θ.point g) * WithConv.toConv (θ.point (pointInv g)) = 1 := by
    refine WithConv.ofConv_injective
      ((AlgHom.convMul_comp_bialgHom_distrib _ _ θ.hom).symm.trans ?_)
    refine (congrArg (fun u : WithConv G.Point ↦
      u.ofConv.comp (θ.hom : G.functions →ₐ[ℂ] G.functions)) h).trans ?_
    exact AlgHom.ext fun f ↦ congrArg (algebraMap ℂ ℂ) (θ.counit_apply f)
  exact WithConv.toConv_injective (eq_inv_of_mul_eq_one_right h₁).symm

/-- The differential is equivariant for the adjoint actions. -/
theorem lie_adjoint (g : G.Point) (ξ : G.LieAlg) :
    θ.lie (PointDerivation.adjoint g ξ) = PointDerivation.adjoint (θ.point g) (θ.lie ξ) := by
  refine PointDerivation.ext fun f ↦ ?_
  rw [toForm_lie, PointDerivation.adjoint_apply, PointDerivation.adjoint_apply, toForm_lie]
  simp only [pointConjugation, AlgHom.comp_apply]
  rw [(θ.hom_shift g _).1, pointInv_point, (θ.hom_shift (pointInv g) f).2]

end GroupInvolution

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}

/-- The coaction composed with the involution is coassociative. -/
theorem coassoc_twist (θ : GroupInvolution G) (a : HamiltonianAction P G) (x : A) :
    let ρ := (θ.hom : G.functions →ₗ[ℂ] G.functions).lTensor A ∘ₗ a.coaction.coact
    TensorProduct.assoc ℂ A G.functions G.functions (ρ.rTensor G.functions (ρ x)) =
      (Coalgebra.comul (R := ℂ)).lTensor A (ρ x) := by
  intro ρ
  have key : ∀ z : A ⊗[ℂ] G.functions,
      TensorProduct.assoc ℂ A G.functions G.functions (ρ.rTensor G.functions
        ((θ.hom : G.functions →ₗ[ℂ] G.functions).lTensor A z)) =
      (TensorProduct.map (θ.hom : G.functions →ₗ[ℂ] G.functions)
        (θ.hom : G.functions →ₗ[ℂ] G.functions)).lTensor A
        (TensorProduct.assoc ℂ A G.functions G.functions
          (a.coaction.coact.rTensor G.functions z)) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b f =>
      simp only [ρ, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
      induction a.coaction.coact b using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
      | tmul c h => simp
  rw [show ρ x = (θ.hom : G.functions →ₗ[ℂ] G.functions).lTensor A (a.coaction.coact x) from rfl,
    key, RightComodule.assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply,
    ← LinearMap.lTensor_comp_apply]
  congr 2
  exact LinearMap.ext fun f ↦ (θ.comul_hom f).symm

/-- A form acts through the twisted coaction as its pullback does through the coaction. -/
theorem formAction_twist (θ : GroupInvolution G) (a : HamiltonianAction P G)
    (φ : G.functions →ₗ[ℂ] ℂ) (x : A) :
    TensorProduct.rid ℂ A (φ.lTensor A
      ((θ.hom : G.functions →ₗ[ℂ] G.functions).lTensor A (a.coaction.coact x))) =
      a.coaction.formAction (φ ∘ₗ (θ.hom : G.functions →ₗ[ℂ] G.functions)) x := by
  rw [RightComodule.formAction_apply, LinearMap.lTensor_comp_apply]

/-- An action read through an automorphism of the group. -/
def twistAction (θ : GroupInvolution G) (a : HamiltonianAction P G) : HamiltonianAction P G where
  coaction :=
    { coact := (θ.hom : G.functions →ₗ[ℂ] G.functions).lTensor A ∘ₗ
        a.coaction.coact
      coassoc := LinearMap.ext fun x ↦ coassoc_twist θ a x
      coact_counit := LinearMap.ext fun x ↦ by
        refine Eq.trans ?_ (LinearMap.congr_fun a.coaction.coact_counit x)
        simp only [LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply]
        congr 3
        exact LinearMap.ext fun f ↦ θ.counit_apply f }
  coact_one := by simp [a.coact_one, Algebra.TensorProduct.one_def]
  coact_mul x y := by
    show Algebra.TensorProduct.map (AlgHom.id ℂ A) (θ.hom : G.functions →ₐ[ℂ] G.functions)
      (a.coaction.coact (x * y)) = _
    rw [a.coact_mul, map_mul]
    rfl
  act_bracket g x y := by
    simp only [RightComodule.formAction_apply, LinearMap.comp_apply, formAction_twist]
    exact a.act_bracket (θ.point g) x y
  comoment := a.comoment ∘ₗ θ.lie
  comoment_lie ξ η := by simp [θ.lie_bracket, a.comoment_lie]
  comoment_adjoint g ξ := by
    simp only [RightComodule.formAction_apply, LinearMap.comp_apply, formAction_twist,
      θ.lie_adjoint]
    exact a.comoment_adjoint (θ.point g) (θ.lie ξ)
  bracket_comoment ξ x := by
    simp only [RightComodule.formAction_apply, LinearMap.comp_apply, formAction_twist]
    exact a.bracket_comoment (θ.lie ξ) x

/-- A point acts as its image. -/
theorem twistAction_act (θ : GroupInvolution G) (a : HamiltonianAction P G) (g : G.Point) :
    (twistAction θ a).act g = a.act (θ.point g) := by
  refine AlgHom.ext fun x ↦ ?_
  rw [HamiltonianAction.act_apply, HamiltonianAction.act_apply]
  exact formAction_twist θ a g.toLinearMap x

/-- The action read through the involution when `b` holds. -/
def twistIf (θ : GroupInvolution G) (b : Bool) (a : HamiltonianAction P G) :
    HamiltonianAction P G :=
  cond b (twistAction θ a) a

/-- The action of a point. -/
theorem twistIf_act (θ : GroupInvolution G) (b : Bool) (a : HamiltonianAction P G) (g : G.Point) :
    (twistIf θ b a).act g = a.act (cond b (θ.point g) g) := by
  cases b
  · rfl
  · exact twistAction_act θ a g

/-- The comoment map. -/
theorem twistIf_comoment (θ : GroupInvolution G) (b : Bool) (a : HamiltonianAction P G)
    (ξ : G.LieAlg) : (twistIf θ b a).comoment ξ = a.comoment (cond b (θ.lie ξ) ξ) := by
  cases b <;> rfl

/-- The algebra with the factors marked by `t` read through the involution. -/
abbrev twist (θ : GroupInvolution G) (X : HamiltonianAlgebra fun _ : α ↦ G) (t : α → Bool) :
    HamiltonianAlgebra fun _ : α ↦ G where
  carrier := X.carrier
  poisson := X.poisson
  action a := twistIf θ (t a) (X.action a)
  act_comm i j h g g' x := by simp only [twistIf_act]; exact X.act_comm i j h _ _ x
  act_comoment i j h g ξ := by
    simp only [twistIf_act, twistIf_comoment]; exact X.act_comoment i j h _ _

/-- Twists commute with relabelling. -/
theorem twist_reindex (θ : GroupInvolution G) (X : HamiltonianAlgebra fun _ : α ↦ G)
    (t : α → Bool) (σ : β ≃ α) : (twist θ X t).reindex σ = twist θ (X.reindex σ) (t ∘ σ) := rfl

/-- Twisting a relabelled algebra. -/
theorem twist_reindex_symm (θ : GroupInvolution G) (X : HamiltonianAlgebra fun _ : α ↦ G)
    (σ : α ≃ β) (t : β → Bool) :
    twist θ (X.reindex σ.symm) t = (twist θ X (t ∘ σ)).reindex σ.symm := by
  rw [twist_reindex, Function.comp_assoc, σ.self_comp_symm, Function.comp_id]

/-- Applying an involution twice, or not at all, changes nothing. -/
theorem cond_involutive {T : Type} (f : T → T) (hf : ∀ x, f (f x) = x) (b : Bool) (x : T) :
    cond b (f (cond b (f x) x)) (cond b (f x) x) = x := by cases b <;> simp [hf]

variable (θ : GroupInvolution G)

/-- Twisting both or neither factor of each pair does not change the ideal of the pairs. -/
theorem pairIdeal_twist (X : HamiltonianAlgebra fun _ : α ↦ G) {i j : κ → α} (t : α → Bool)
    (ht : ∀ k, t (i k) = t (j k)) :
    (pairIdeal (twist θ X t) i j : Ideal X.carrier) = pairIdeal X i j := by
  refine congrArg Ideal.span (Set.ext fun x ↦ ⟨?_, ?_⟩) <;> rintro ⟨⟨k, ξ⟩, rfl⟩ <;>
    refine ⟨(k, cond (t (i k)) (θ.lie ξ) ξ), ?_⟩ <;>
    cases h : t (i k) <;> simp [twistIf_comoment, ← ht k, h, θ.lie_lie]

/-- Twisting both or neither factor of each pair does not change the invariants of the pairs. -/
theorem pairInvariants_twist (X : HamiltonianAlgebra fun _ : α ↦ G) {i j : κ → α} (t : α → Bool)
    (ht : ∀ k, t (i k) = t (j k)) :
    (pairInvariants (twist θ X t) i j : Subalgebra ℂ X.carrier) = pairInvariants X i j := by
  have hact : ∀ k g, pairAct (twist θ X t) i j k g =
      pairAct X i j k (cond (t (i k)) (θ.point g) g) := fun k g ↦ by
    show (((twist θ X t).action (i k)).act g).comp (((twist θ X t).action (j k)).act g) = _
    refine congrArg₂ AlgHom.comp (twistIf_act ..) ((twistIf_act ..).trans ?_)
    show (X.action (j k)).act _ = (X.action (j k)).act _
    rw [ht k]
  refine SetLike.ext fun z ↦ ?_
  rw [mem_pairInvariants (X := X)]
  refine (mem_pairInvariants (X := twist θ X t) (z := z)).trans
    ⟨fun h k g ↦ ?_, fun h k g ↦ ?_⟩
  · have := h k (cond (t (i k)) (θ.point g) g)
    rwa [hact, cond_involutive _ θ.point_point] at this
  · rw [hact]
    exact h k _

/-- **Twists commute with contraction** along pairs of which both or neither factor is twisted. -/
theorem IsContraction.twist {X : HamiltonianAlgebra fun _ : α ↦ G}
    {Z : HamiltonianAlgebra fun _ : β ↦ G} {i j : κ → α} {e : β → α}
    (h : IsContraction X i j e Z) (t : α → Bool) (ht : ∀ k, t (i k) = t (j k)) :
    IsContraction (MooreTachikawa.twist θ X t) i j e (MooreTachikawa.twist θ Z (t ∘ e)) := by
  obtain ⟨π, hπ⟩ := h
  have hI := pairIdeal_twist θ X t ht
  have hS := pairInvariants_twist θ X t ht
  let φ : pairInvariants (MooreTachikawa.twist θ X t) i j →ₐ[ℂ] pairInvariants X i j :=
    Subalgebra.inclusion (S := pairInvariants (MooreTachikawa.twist θ X t) i j) hS.le
  have hv : ∀ z, (φ z : X.carrier) = z := fun z ↦ Subalgebra.coe_inclusion (h := hS.le) z
  have hφ : Function.Surjective φ := fun z ↦ ⟨⟨z.1, hS.ge z.2⟩, Subtype.ext (hv _)⟩
  refine ⟨π.comp φ, ⟨hπ.isInvariantQuotient.1.comp hφ, fun x ↦
    (hπ.isInvariantQuotient.2 (φ x)).trans (by rw [hv, hI])⟩, fun x y ↦ ?_, fun b g x ↦ ?_,
    fun b ξ ↦ ?_⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.bracket (φ x) (φ y)
    obtain ⟨r, rfl⟩ := hφ r
    rw [hv, hv, hv] at hr
    exact ⟨r, hr, hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.act b (cond (t (e b)) (θ.point g) g) (φ x)
    obtain ⟨r, rfl⟩ := hφ r
    rw [hv, hv] at hr
    exact ⟨r, hr.trans (DFunLike.congr_fun (twistIf_act ..) _).symm,
      hr'.trans (DFunLike.congr_fun (twistIf_act ..) _).symm⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.comoment b (cond (t (e b)) (θ.lie ξ) ξ)
    obtain ⟨r, rfl⟩ := hφ r
    rw [hv] at hr
    exact ⟨r, hr.trans (twistIf_comoment ..).symm, hr'.trans (twistIf_comoment ..).symm⟩

/-- Twisting twice is twisting the factors marked once. -/
theorem twist_twist (X : HamiltonianAlgebra fun _ : α ↦ G)
    (t t' : α → Bool) :
    (twist θ (twist θ X t) t').Isomorphic (twist θ X fun a ↦ t a ^^ t' a) := by
  refine isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun a g x ↦ ?_, fun a ξ ↦ ?_⟩
  · refine (DFunLike.congr_fun ((twistIf_act ..).trans (twistIf_act ..)) x).trans
      (Eq.trans ?_ (DFunLike.congr_fun (twistIf_act ..) _).symm)
    show (X.action a).act _ x = (X.action a).act _ x
    cases h : t a <;> cases h' : t' a <;> simp [h, h', θ.point_point]
  · refine ((twistIf_comoment ..).trans (twistIf_comoment ..)).trans
      (Eq.trans ?_ (twistIf_comoment ..).symm)
    cases h : t a <;> cases h' : t' a <;> simp [h, h', θ.lie_lie]

/-- Twisting no factor changes nothing. -/
theorem twist_of_eq_false (X : HamiltonianAlgebra fun _ : α ↦ G) {t : α → Bool}
    (ht : ∀ a, t a = false) : (twist θ X t).Isomorphic X :=
  isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl,
    fun a g x ↦ (DFunLike.congr_fun (twistIf_act ..) x).trans (by rw [ht a]; rfl),
    fun a ξ ↦ (twistIf_comoment ..).trans (by rw [ht a]; rfl)⟩

/-- Twisting by the identity changes nothing. -/
theorem twist_refl (X : HamiltonianAlgebra fun _ : α ↦ G) (t : α → Bool) :
    (twist (GroupInvolution.refl G) X t).Isomorphic X := by
  refine isomorphic_iff.2
      ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun a g x ↦ (DFunLike.congr_fun (twistIf_act ..) x).trans
    ?_, fun a ξ ↦ (twistIf_comoment ..).trans ?_⟩ <;> cases t a <;> rfl

/-- Isomorphic algebras stay isomorphic when twisted. -/
theorem isomorphic_twist {X X' : HamiltonianAlgebra fun _ : α ↦ G} (h : X.Isomorphic X')
    (t : α → Bool) : (twist θ X t).Isomorphic (twist θ X' t) := by
  obtain ⟨f, hf, hact, hmom⟩ := isomorphic_iff.1 h
  exact isomorphic_iff.2
      ⟨f, hf, fun a g x ↦ ((congrArg f (DFunLike.congr_fun (twistIf_act ..) x)).trans
      (hact a _ x)).trans (DFunLike.congr_fun (twistIf_act ..) _).symm,
    fun a ξ ↦ ((congrArg f (twistIf_comoment ..)).trans (hmom a _)).trans
      (twistIf_comoment ..).symm⟩

/-- Twisting the same factors twice changes nothing. -/
theorem twist_twist_self (X : HamiltonianAlgebra fun _ : α ↦ G) (t : α → Bool) :
    (twist θ (twist θ X t) t).Isomorphic X :=
  isomorphic_trans (twist_twist θ X t t) (twist_of_eq_false θ X fun a ↦ Bool.xor_self (t a))

/-- Algebras with isomorphic twists are isomorphic. -/
theorem isomorphic_of_twist {X X' : HamiltonianAlgebra fun _ : α ↦ G} {t : α → Bool}
    (h : (twist θ X t).Isomorphic (twist θ X' t)) : X.Isomorphic X' :=
  isomorphic_trans (isomorphic_symm (twist_twist_self θ X t))
    (isomorphic_trans (isomorphic_twist θ h t) (twist_twist_self θ X' t))

/-- The twist of a product is the product of the twists. -/
theorem twist_prod (X : HamiltonianAlgebra fun _ : α ↦ G) (Y : HamiltonianAlgebra fun _ : β ↦ G)
    (t : α ⊕ β → Bool) :
    (twist θ (prod X Y) t).Isomorphic
      (prod (twist θ X (t ∘ Sum.inl)) (twist θ Y (t ∘ Sum.inr))) := by
  refine isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, ?_, ?_⟩
  · rintro (a | b) g x <;> refine ((DFunLike.congr_fun (twistIf_act ..) x).trans ?_)
    · refine ((DFunLike.congr_fun (prod_act_inl a _) x).trans ?_).trans
        (DFunLike.congr_fun (prod_act_inl
          (X := twist θ X (t ∘ Sum.inl)) (Y := twist θ Y (t ∘ Sum.inr)) a g) x).symm
      rw [twistIf_act]
      rfl
    · refine ((DFunLike.congr_fun (prod_act_inr b _) x).trans ?_).trans
        (DFunLike.congr_fun (prod_act_inr
          (X := twist θ X (t ∘ Sum.inl)) (Y := twist θ Y (t ∘ Sum.inr)) b g) x).symm
      rw [twistIf_act]
      rfl
  · rintro (a | b) ξ
    · refine (twistIf_comoment θ _ ((prod X Y).action (Sum.inl a)) ξ).trans ?_
      refine ((prod_comoment_inl a _).trans ?_).trans (prod_comoment_inl
        (X := twist θ X (t ∘ Sum.inl)) (Y := twist θ Y (t ∘ Sum.inr)) a ξ).symm
      rw [twistIf_comoment]
      rfl
    · refine (twistIf_comoment θ _ ((prod X Y).action (Sum.inr b)) ξ).trans ?_
      refine ((prod_comoment_inr b _).trans ?_).trans (prod_comoment_inr
        (X := twist θ X (t ∘ Sum.inl)) (Y := twist θ Y (t ∘ Sum.inr)) b ξ).symm
      rw [twistIf_comoment]
      rfl

/-- Contraction only depends on how the twists of the two factors of each pair differ. -/
theorem IsContraction.twist_congr {X : HamiltonianAlgebra fun _ : α ↦ G}
    {Z : HamiltonianAlgebra fun _ : β ↦ G} {i j : κ → α} {e : β → α} {t t' : α → Bool}
    (h : IsContraction (MooreTachikawa.twist θ X t) i j e Z)
    (ht : ∀ k, (t (i k) ^^ t' (i k)) = (t (j k) ^^ t' (j k))) {s : β → Bool}
    (hs : ∀ b, (t (e b) ^^ t' (e b)) = s b) :
    IsContraction (MooreTachikawa.twist θ X t') i j e (MooreTachikawa.twist θ Z s) := by
  have h' := IsContraction.of_isomorphic_source (h.twist θ (fun a ↦ t a ^^ t' a) ht)
    (isomorphic_symm (twist_twist θ X t fun a ↦ t a ^^ t' a))
  have he : (fun a ↦ t a ^^ (t a ^^ t' a)) = t' :=
    funext fun a ↦ by cases t a <;> cases t' a <;> rfl
  rw [he, show (fun a ↦ t a ^^ t' a) ∘ e = s from funext hs] at h'
  exact h'

end GarsideBaxter.MooreTachikawa
