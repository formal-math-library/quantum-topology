/-
The gluing of balanced functions respects the Poisson brackets.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.Pairing
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Opposite
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Split

/-!
# The bracket of glued functions

Let `S` be a Kostant slice and `θ` an involution of the group that is `-1` on `S`.  An element of
the tensor product of the balanced functions on `G^(Option γ) × S` and on `G^(Option δ) × S` that
the group fixes, acting on one new factor directly and on the other through `θ`, restricts to a
balanced function on `G^(γ ⊕ δ) × S`.  This restriction respects the brackets.

## Main results

* `FurtherTheory.GinzburgKazhdan.balancedPoisson_eq`: the bracket of balanced functions in terms of
  the factors and of the gradients along `S`.
* `FurtherTheory.GinzburgKazhdan.balancedPoisson_restriction`: the restriction respects brackets.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra TensorProduct WithConv

namespace FurtherTheory.GinzburgKazhdan

section Characters

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- A character applied to the second factor of a tensor product. -/
def evalRight (ψ : B →ₐ[ℂ] ℂ) : A ⊗[ℂ] B →ₐ[ℂ] A :=
  (Algebra.TensorProduct.rid ℂ ℂ A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℂ A) ψ)

/-- A character applied to the first factor of a tensor product. -/
def evalLeft (χ : A →ₐ[ℂ] ℂ) : A ⊗[ℂ] B →ₐ[ℂ] B :=
  (Algebra.TensorProduct.lid ℂ B).toAlgHom.comp
    (Algebra.TensorProduct.map χ (AlgHom.id ℂ B))

/-- A character applied to the second factor of a pure tensor. -/
@[simp]
theorem evalRight_tmul (ψ : B →ₐ[ℂ] ℂ) (a : A) (b : B) : evalRight ψ (a ⊗ₜ b) = ψ b • a := by
  simp [evalRight]

/-- A character applied to the first factor of a pure tensor. -/
@[simp]
theorem evalLeft_tmul (χ : A →ₐ[ℂ] ℂ) (a : A) (b : B) : evalLeft χ (a ⊗ₜ b) = χ a • b := by
  simp [evalLeft]

/-- The value of an element of a tensor product through its value in the first factor. -/
theorem apply_evalRight (χ : A →ₐ[ℂ] ℂ) (ψ : B →ₐ[ℂ] ℂ) (z : A ⊗[ℂ] B) :
    χ (evalRight ψ z) = Algebra.TensorProduct.lift χ ψ (fun _ _ ↦ Commute.all _ _) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [mul_comm]

/-- The value of an element of a tensor product through its value in the second factor. -/
theorem apply_evalLeft (χ : A →ₐ[ℂ] ℂ) (ψ : B →ₐ[ℂ] ℂ) (z : A ⊗[ℂ] B) :
    ψ (evalLeft χ z) = Algebra.TensorProduct.lift χ ψ (fun _ _ ↦ Commute.all _ _) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

/-- The value of the bracket of a tensor product of Poisson algebras at a pair of characters. -/
theorem lift_tensorProduct_bracket (P : PoissonAlgebra ℂ A) (Q : PoissonAlgebra ℂ B)
    (χ : A →ₐ[ℂ] ℂ) (ψ : B →ₐ[ℂ] ℂ) (z z' : A ⊗[ℂ] B) :
    Algebra.TensorProduct.lift χ ψ (fun _ _ ↦ Commute.all _ _)
        ((P.tensorProduct Q).bracket z z') =
      χ (P.bracket (evalRight ψ z) (evalRight ψ z')) +
        ψ (Q.bracket (evalLeft χ z) (evalLeft χ z')) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
    exact add_add_add_comm _ _ _ _
  | tmul x y =>
    induction z' using TensorProduct.induction_on with
    | zero => simp
    | add x' y' hx hy =>
      simp only [map_add, hx, hy]
      exact add_add_add_comm _ _ _ _
    | tmul x' y' =>
      refine (congrArg _ (PoissonAlgebra.tensorProductBracket_tmul P Q x x' y y')).trans ?_
      simp only [evalRight_tmul, evalLeft_tmul, map_add, Algebra.TensorProduct.lift_tmul, map_mul,
        map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring

end Characters

variable {G : ComplexAlgebraicGroup} {α β : Type} [DecidableEq α] [DecidableEq β]

section Slice

variable [Algebra.Smooth ℂ G.functions] {S : Set (Module.Dual ℂ G.LieAlg)}

/-- The restriction of a balanced function to `{g} × S`, as a function on `G × S`. -/
def balancedSlice (g : α → PointGroup G) : balancedFunctions S α →ₐ[ℂ] bundleFunctions S :=
  ((AlgHom.pi fun y : PointGroup G × S ↦ (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) y.2).comp
    (Pi.evalAlgHom ℂ (fun _ ↦ S → ℂ) g)).comp (balancedFunctions S α).val).codRestrict _ fun F ↦ by
      have h : regularFunctions S α ≤ (bundleFunctions S).comap
          (AlgHom.pi fun y : PointGroup G × S ↦ (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) y.2).comp
            (Pi.evalAlgHom ℂ (fun _ ↦ S → ℂ) g)) := by
        refine Algebra.adjoin_le ?_
        rintro _ (⟨⟨b, φ⟩, rfl⟩ | ⟨ξ, rfl⟩)
        · exact (bundleFunctions S).algebraMap_mem ((g b).ofConv φ)
        · exact ⟨fibreFunction ξ, funext fun y ↦ cotangentEval_fibreFunction _ _ _⟩
      exact h F.2.1

/-- The values of the restriction to `{g} × S`. -/
theorem balancedSlice_apply (g : α → PointGroup G) (F : balancedFunctions S α)
    (y : PointGroup G × S) : (balancedSlice g F).1 y = F.1 g y.2 :=
  rfl

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  (e : A ≃ₐ[ℂ] balancedFunctions S α) (e' : B ≃ₐ[ℂ] balancedFunctions S β)

/-- The values of an element of a product with the point of the second factor fixed. -/
theorem evalRight_pointEval_apply (z : A ⊗[ℂ] B) (g : α → PointGroup G) (s : S)
    (g' : β → PointGroup G) (s' : S) :
    (e (evalRight (pointEval e' g' s') z)).1 g s = pairEval e e' g s g' s' z :=
  apply_evalRight (pointEval e g s) (pointEval e' g' s') z

/-- The values of an element of a product with the point of the first factor fixed. -/
theorem evalLeft_pointEval_apply (z : A ⊗[ℂ] B) (g : α → PointGroup G) (s : S)
    (g' : β → PointGroup G) (s' : S) :
    (e' (evalLeft (pointEval e g s) z)).1 g' s' = pairEval e e' g s g' s' z :=
  apply_evalLeft (pointEval e g s) (pointEval e' g' s') z

end Slice

variable [IsSemisimple ℂ G.LieAlg] [Algebra.Smooth ℂ G.functions] {e h f : G.LieAlg}
  (hehf : IsPrincipalSl2Triple e h f)

/-- A balanced function as a function of one factor. -/
def factorPart (c : α) (g : α → PointGroup G) (s : kostantSlice hehf) :
    balancedFunctions (kostantSlice hehf) α →ₐ[ℂ] bundleFunctions (kostantSlice hehf) :=
  (levelPart s).comp (legFunction hehf c c g s)

/-- The values as a function of one factor. -/
theorem factorPart_apply (c : α) (g : α → PointGroup G) (s : kostantSlice hehf)
    (F : balancedFunctions (kostantSlice hehf) α) (y : PointGroup G × kostantSlice hehf) :
    (factorPart hehf c g s F).1 y = F.1 (Function.update g c y.1) s :=
  legFunction_self hehf c g s F (y.1, s)

/-- The derivatives of a balanced function along one factor. -/
theorem legDerivative_eq_factorPart (x : G.LieAlg) (a : α)
    (F : balancedFunctions (kostantSlice hehf) α) (g : α → PointGroup G) (s : kostantSlice hehf) :
    legDerivative x a F.1 g s =
      unitDerivative x fun k ↦ (factorPart hehf a g s F).1 (g a * k, s) := by
  refine congrArg (unitDerivative x) (funext fun k ↦ ?_)
  rw [factorPart_apply]
  refine congrArg (F.1 · s) (funext fun b ↦ ?_)
  rcases eq_or_ne b a with rfl | hb
  · simp
  · simp [hb]

/-- The bracket of balanced functions is the sum over the factors of the brackets of `G × S`,
corrected at any one factor `a` by the derivatives along the gradients in the direction of `S`. -/
theorem balancedPoisson_eq [Fintype α] [Nonempty α] (a : α)
    {F F' : balancedFunctions (kostantSlice hehf) α} {g : α → PointGroup G} {s : kostantSlice hehf}
    {x x' : G.LieAlg} (hx : IsSliceGradient hehf (balancedSlice g F) s x)
    (hx' : IsSliceGradient hehf (balancedSlice g F') s x') :
    ((balancedPoisson hehf α).bracket F F').1 g s =
      ∑ c, ((bundlePoisson hehf).bracket (factorPart hehf c g s F)
        (factorPart hehf c g s F')).1 (g c, s) +
          (legDerivative x' a F.1 g s - legDerivative x a F'.1 g s) := by
  have hs : ∀ F, slicePart (g a) (legFunction hehf a a g s F) = balancedSlice g F := fun F ↦
    Subtype.ext (funext fun y ↦ by
      rw [slicePart_apply, legFunction_self, Function.update_eq_self, balancedSlice_apply])
  have hc : ∀ c ≠ a, ∀ F, legFunction hehf a c g s F = factorPart hehf c g s F := fun c hc F ↦
    Subtype.ext (funext fun y ↦ by rw [legFunction_of_ne hehf hc, factorPart_apply])
  have hd : ∀ x (F : balancedFunctions (kostantSlice hehf) α),
      (unitDerivative x fun k ↦ (legFunction hehf a a g s F).1 (g a * k, s)) =
        legDerivative x a F.1 g s := fun x F ↦ (legDerivative_eq_factorPart hehf x a F g s).symm
  rw [balancedPoisson_apply hehf a, ← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    ← Finset.sum_erase_add (a := a) Finset.univ _ (Finset.mem_univ a),
    bundlePoisson_eq (x := x) (x' := x') ((hs F).symm ▸ hx) ((hs F').symm ▸ hx'), hd, hd,
    ← add_assoc, Finset.sum_congr rfl fun c h ↦ by
      rw [hc c (Finset.ne_of_mem_erase h), hc c (Finset.ne_of_mem_erase h)]]
  rfl

section Tensor

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  (ε : A ≃ₐ[ℂ] balancedFunctions (kostantSlice hehf) α)
  (ε' : B ≃ₐ[ℂ] balancedFunctions (kostantSlice hehf) β)

/-- The restriction of an element of a product to the diagonal of `S` over a pair of points. -/
def diagonalSlice (g : α → PointGroup G) (g' : β → PointGroup G) :
    A ⊗[ℂ] B →ₐ[ℂ] bundleFunctions (kostantSlice hehf) :=
  Algebra.TensorProduct.lift ((balancedSlice g).comp ε.toAlgHom)
    ((balancedSlice g').comp ε'.toAlgHom) fun _ _ ↦ Commute.all _ _

/-- The values on the diagonal. -/
theorem diagonalSlice_apply (g : α → PointGroup G) (g' : β → PointGroup G) (z : A ⊗[ℂ] B)
    (y : PointGroup G × kostantSlice hehf) :
    (diagonalSlice hehf ε ε' g g' z).1 y = pairEval ε ε' g y.2 g' y.2 z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]; rfl
  | tmul x y =>
    rw [pairEval_tmul, diagonalSlice, Algebra.TensorProduct.lift_tmul]
    rfl

/-- The gradient on the diagonal is the sum of those in the two factors. -/
theorem exists_isSliceGradient_diagonalSlice (g : α → PointGroup G) (g' : β → PointGroup G)
    (s : kostantSlice hehf) (z : A ⊗[ℂ] B) : ∃ x x',
      IsSliceGradient hehf (balancedSlice g (ε (evalRight (pointEval ε' g' s) z))) s x ∧
      IsSliceGradient hehf (balancedSlice g' (ε' (evalLeft (pointEval ε g s) z))) s x' ∧
      IsSliceGradient hehf (diagonalSlice hehf ε ε' g g' z) s (x + x') := by
  have hex : ∀ {α : Type} [DecidableEq α] (g : α → PointGroup G)
      (F : balancedFunctions (kostantSlice hehf) α),
      ∃ x, IsSliceGradient hehf (balancedSlice g F) s x := fun g F ↦
    exists_isSliceGradient (balancedSlice g F) 1 s
  induction z using TensorProduct.induction_on with
  | zero =>
    have h0 := isSliceGradient_algebraMap (hehf := hehf) 0 s
    rw [map_zero] at h0
    exact ⟨0, 0, by simpa using h0, by simpa using h0, by simpa using h0⟩
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨x₁, x₁', h₁, h₁', h₁''⟩ := h₁
    obtain ⟨x₂, x₂', h₂, h₂', h₂''⟩ := h₂
    refine ⟨x₁ + x₂, x₁' + x₂', ?_, ?_, ?_⟩
    · simp only [map_add]
      exact h₁.add h₂
    · simp only [map_add]
      exact h₁'.add h₂'
    · rw [map_add, add_add_add_comm]
      exact h₁''.add h₂''
  | tmul a b =>
    obtain ⟨x, hx⟩ := hex g (ε a)
    obtain ⟨x', hx'⟩ := hex g' (ε' b)
    refine ⟨pointEval ε' g' s b • x, pointEval ε g s a • x', ?_, ?_, ?_⟩
    · rw [evalRight_tmul, map_smul, map_smul]
      exact hx.smul _
    · rw [evalLeft_tmul, map_smul, map_smul]
      exact hx'.smul _
    · rw [diagonalSlice, Algebra.TensorProduct.lift_tmul]
      exact hx.mul hx' (fun _ ↦ rfl) fun _ ↦ rfl

end Tensor

section Derivative

omit [IsSemisimple ℂ G.LieAlg] [DecidableEq β]

/-- Along one factor a balanced function is a function on the group. -/
theorem exists_legDerivative_eq {S : Set (Module.Dual ℂ G.LieAlg)} (a : α)
    (F : balancedFunctions S α) (g : α → PointGroup G) (s : S) : ∃ φ : G.functions,
      (∀ k, F.1 (g * Pi.mulSingle a k) s = k.ofConv φ) ∧
        ∀ x, legDerivative x a F.1 g s = PointDerivation.toForm ℂ G.functions x φ := by
  obtain ⟨φ, hφ⟩ := exists_legFunction F.2.1 a g s
  exact ⟨φ, hφ, legDerivative_eq hφ⟩

end Derivative

section Restriction

open GarsideBaxter.MooreTachikawa

variable {γ δ : Type} [DecidableEq γ] [Fintype γ] [DecidableEq δ] [Fintype δ]
  {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  (ε : A ≃ₐ[ℂ] balancedFunctions (kostantSlice hehf) (Option γ))
  (ε' : B ≃ₐ[ℂ] balancedFunctions (kostantSlice hehf) (Option δ)) {θ : GroupInvolution G}

omit [IsSemisimple ℂ G.LieAlg] [Fintype γ] [Algebra.Smooth ℂ G.functions] in
/-- Translations of the new factor of a point with the unit there. -/
theorem unitLeg_mul_mulSingle (g : γ → PointGroup G) (k : PointGroup G) :
    unitLeg g * Pi.mulSingle none k = Pi.mulSingle none k * unitLeg g :=
  funext fun a ↦ by cases a <;> simp [unitLeg]

variable (θ) in
/-- The group fixes the element `z`, acting on the second new factor through the involution. -/
def IsTwistInvariant (z : A ⊗[ℂ] B) : Prop :=
  ∀ (k : PointGroup G) g s g' s', pairEval ε ε' (Pi.mulSingle none k * g) s
    (Pi.mulSingle none (involutionPoint θ k) * g') s' z = pairEval ε ε' g s g' s' z

omit [Fintype γ] [Fintype δ] in
/-- An element that the translations of the new factors fix is invariant. -/
theorem isTwistInvariant_of_forall_map_eq {t : PointGroup G → A →ₐ[ℂ] A}
    {t' : PointGroup G → B →ₐ[ℂ] B}
    (ht : ∀ k a g s, (ε (t k a)).1 g s = (ε a).1 (Pi.mulSingle none k⁻¹ * g) s)
    (ht' : ∀ k b g s, (ε' (t' k b)).1 g s = (ε' b).1 (Pi.mulSingle none k⁻¹ * g) s)
    {z : A ⊗[ℂ] B}
    (hz : ∀ k, Algebra.TensorProduct.map (t k) (t' (involutionPoint θ k)) z = z) :
    IsTwistInvariant hehf ε ε' θ z := by
  intro k g s g' s'
  have key : (pairEval ε ε' g s g' s').comp
      (Algebra.TensorProduct.map (t k⁻¹) (t' (involutionPoint θ k⁻¹))) =
        pairEval ε ε' (Pi.mulSingle none k * g) s
          (Pi.mulSingle none (involutionPoint θ k) * g') s' := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ ?_) (AlgHom.ext fun b ↦ ?_)
    · simp [ht]
    · simp [ht']
  rw [← key, AlgHom.comp_apply, hz]

omit [Fintype γ] [Fintype δ] in
/-- The derivatives of an invariant element along the two new factors are opposite. -/
theorem legDerivative_evalLeft {z : A ⊗[ℂ] B}
    (hz : IsTwistInvariant hehf ε ε' θ z)
    (g : γ → PointGroup G) (g' : δ → PointGroup G) (s : kostantSlice hehf) (x : G.LieAlg) :
    legDerivative x none (ε' (evalLeft (pointEval ε (unitLeg g) s) z)).1 (unitLeg g') s =
      -legDerivative (θ.lie x) none (ε (evalRight (pointEval ε' (unitLeg g') s) z)).1
        (unitLeg g) s := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_legDerivative_eq none
    (ε (evalRight (pointEval ε' (unitLeg g') s) z)) (unitLeg g) s
  rw [hφ', ← PointDerivation.toForm_antipode, θ.toForm_lie]
  refine legDerivative_eq (fun k ↦ ?_) x
  have h := hz (involutionPoint θ k)⁻¹ (unitLeg g) s (Pi.mulSingle none k * unitLeg g') s
  have hk : involutionPoint θ (involutionPoint θ k) = k :=
    ofConv_injective (θ.point_point k.ofConv)
  rw [map_inv, hk, ← mul_assoc, ← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one, one_mul,
    ← unitLeg_mul_mulSingle, ← unitLeg_mul_mulSingle, ← evalRight_pointEval_apply, hφ] at h
  rw [evalLeft_pointEval_apply, ← h]
  rfl

variable [Nonempty (γ ⊕ δ)] {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B}

/-- **Restriction respects brackets.**  Let two elements `z` and `z'` of the product of the
balanced functions on `G^(Option γ) × S` and on `G^(Option δ) × S` be invariant under the group,
which acts on the second new factor through an involution that is `-1` on `S` and on its
centralisers.  Then the bracket of their restrictions to the unit of the new factors and to the
diagonal of `S` is the restriction of their bracket. -/
theorem balancedPoisson_restriction (hθf : θ.lie f = -f)
    (hθ : ∀ s ∈ kostantSlice hehf, ∀ x, s (θ.lie x) = -s x)
    (hθc : ∀ (s : kostantSlice hehf) x, (∀ y, s.1 ⁅x, y⁆ = 0) → θ.lie x = -x)
    (hP : ∀ a b, ε (P.bracket a b) = (balancedPoisson hehf (Option γ)).bracket (ε a) (ε b))
    (hQ : ∀ a b, ε' (Q.bracket a b) = (balancedPoisson hehf (Option δ)).bracket (ε' a) (ε' b))
    {z z' : A ⊗[ℂ] B}
    (hz : IsTwistInvariant hehf ε ε' θ z)
    (hz' : IsTwistInvariant hehf ε ε' θ z')
    {F F' : balancedFunctions (kostantSlice hehf) (γ ⊕ δ)}
    (hF : ∀ g s, F.1 g s =
      pairEval ε ε' (unitLeg (g ∘ Sum.inl)) s (unitLeg (g ∘ Sum.inr)) s z)
    (hF' : ∀ g s, F'.1 g s =
      pairEval ε ε' (unitLeg (g ∘ Sum.inl)) s (unitLeg (g ∘ Sum.inr)) s z')
    (g : γ ⊕ δ → PointGroup G) (s : kostantSlice hehf) :
    ((balancedPoisson hehf (γ ⊕ δ)).bracket F F').1 g s =
      pairEval ε ε' (unitLeg (g ∘ Sum.inl)) s (unitLeg (g ∘ Sum.inr)) s
        ((P.tensorProduct Q).bracket z z') := by
  let g₁ := unitLeg (g ∘ Sum.inl)
  let g₂ := unitLeg (g ∘ Sum.inr)
  -- the functions of the two algebras with the other point fixed
  let u : A ⊗[ℂ] B → balancedFunctions (kostantSlice hehf) (Option γ) := fun z ↦
    ε (evalRight (pointEval ε' g₂ s) z)
  let v : A ⊗[ℂ] B → balancedFunctions (kostantSlice hehf) (Option δ) := fun z ↦
    ε' (evalLeft (pointEval ε g₁ s) z)
  have hbr : pairEval ε ε' g₁ s g₂ s ((P.tensorProduct Q).bracket z z') =
      ((balancedPoisson hehf (Option γ)).bracket (u z) (u z')).1 g₁ s +
        ((balancedPoisson hehf (Option δ)).bracket (v z) (v z')).1 g₂ s := by
    refine (lift_tensorProduct_bracket P Q _ _ z z').trans ?_
    rw [pointEval_apply, pointEval_apply, hP, hQ]
  have hup : ∀ {γ : Type} [DecidableEq γ] (g : γ → PointGroup G) c k,
      unitLeg (Function.update g c k) = Function.update (unitLeg g) (some c) k := fun g c k ↦
    funext fun a ↦ by
      cases a with
      | none => simp [unitLeg]
      | some a =>
        rcases eq_or_ne a c with rfl | h
        · simp [unitLeg]
        · simp [unitLeg, h]
  -- the restriction and the two functions agree as functions of a remaining factor
  have hl : ∀ {z : A ⊗[ℂ] B} {F : balancedFunctions (kostantSlice hehf) (γ ⊕ δ)},
      (∀ g s, F.1 g s = pairEval ε ε' (unitLeg (g ∘ Sum.inl)) s (unitLeg (g ∘ Sum.inr)) s z) →
        ∀ c, factorPart hehf (.inl c) g s F = factorPart hehf (some c) g₁ s (u z) :=
    fun {z F} hF c ↦ Subtype.ext (funext fun y ↦ by
      rw [factorPart_apply, factorPart_apply, hF, evalRight_pointEval_apply,
        Sum.update_inl_comp_inl, Sum.update_inl_comp_inr, hup])
  have hr : ∀ {z : A ⊗[ℂ] B} {F : balancedFunctions (kostantSlice hehf) (γ ⊕ δ)},
      (∀ g s, F.1 g s = pairEval ε ε' (unitLeg (g ∘ Sum.inl)) s (unitLeg (g ∘ Sum.inr)) s z) →
        ∀ c, factorPart hehf (.inr c) g s F = factorPart hehf (some c) g₂ s (v z) :=
    fun {z F} hF c ↦ Subtype.ext (funext fun y ↦ by
      rw [factorPart_apply, factorPart_apply, hF, evalLeft_pointEval_apply, Sum.update_inr_comp_inl,
        Sum.update_inr_comp_inr, hup])
  -- along the centraliser of `s` the derivatives at all factors agree
  have hv : ∀ {z : A ⊗[ℂ] B}, IsTwistInvariant hehf ε ε' θ z → ∀ x, (∀ y, s.1 ⁅x, y⁆ = 0) →
      legDerivative x none (v z).1 g₂ s = legDerivative x none (u z).1 g₁ s := fun {z} hz x hx ↦ by
    obtain ⟨φ, -, hφ⟩ := exists_legDerivative_eq none (u z) g₁ s
    refine (legDerivative_evalLeft hehf ε ε' hz _ _ s x).trans ?_
    rw [hθc s x hx]
    refine (congrArg Neg.neg (hφ (-x))).trans ?_
    rw [hφ, map_neg, LinearMap.neg_apply, neg_neg]
  have hd : ∀ {z : A ⊗[ℂ] B} {F : balancedFunctions (kostantSlice hehf) (γ ⊕ δ)},
      IsTwistInvariant hehf ε ε' θ z →
      (∀ g s, F.1 g s = pairEval ε ε' (unitLeg (g ∘ Sum.inl)) s (unitLeg (g ∘ Sum.inr)) s z) →
        ∀ x, (∀ y, s.1 ⁅x, y⁆ = 0) → ∀ a,
          legDerivative x a F.1 g s = legDerivative x none (u z).1 g₁ s := by
    intro z F hz hF x hx a
    rw [legDerivative_eq_factorPart hehf]
    rcases a with c | c
    · rw [hl hF]
      exact (legDerivative_eq_factorPart hehf x (some c) (u z) g₁ s).symm.trans
        ((u z).2.2 s x hx g₁ (some c) none)
    · rw [hr hF]
      exact ((legDerivative_eq_factorPart hehf x (some c) (v z) g₂ s).symm.trans
        ((v z).2.2 s x hx g₂ (some c) none)).trans (hv hz x hx)
  -- the brackets at the two new factors cancel
  have hbase : ∀ {γ : Type} [DecidableEq γ] (g : γ → PointGroup G)
      (F : balancedFunctions (kostantSlice hehf) (Option γ)),
      ∃ φ, factorPart hehf none (unitLeg g) s F = bundleMap _ (baseFunction φ) := fun g F ↦ by
    obtain ⟨φ, hφ⟩ := exists_legFunction F.2.1 none (unitLeg g) s
    refine ⟨φ, Subtype.ext (funext fun y ↦ ?_)⟩
    rw [factorPart_apply, bundleMap_apply, cotangentEval_baseFunction, ← hφ]
    refine congrArg (F.1 · s) (funext fun a ↦ ?_)
    cases a <;> simp [unitLeg]
  have hnone : ((bundlePoisson hehf).bracket (factorPart hehf none g₁ s (u z))
      (factorPart hehf none g₁ s (u z'))).1 (g₁ none, s) +
        ((bundlePoisson hehf).bracket (factorPart hehf none g₂ s (v z))
          (factorPart hehf none g₂ s (v z'))).1 (g₂ none, s) = 0 := by
    have key : ∀ {z : A ⊗[ℂ] B} {φ ψ : G.functions}, IsTwistInvariant hehf ε ε' θ z →
        factorPart hehf none g₁ s (u z) = bundleMap _ (baseFunction φ) →
        factorPart hehf none g₂ s (v z) = bundleMap _ (baseFunction ψ) → ∀ y,
          (unitDerivative y fun k : PointGroup G ↦ (1 * k).ofConv ψ) =
            -unitDerivative (θ.lie y) fun k : PointGroup G ↦ (1 * k).ofConv φ :=
      fun {z φ ψ} hz hφ hψ y ↦ by
        have h := legDerivative_evalLeft hehf ε ε' hz (g ∘ Sum.inl) (g ∘ Sum.inr) s y
        rw [legDerivative_eq_factorPart hehf, legDerivative_eq_factorPart hehf] at h
        simp only [u, v, g₁, g₂] at hφ hψ
        simp only [hφ, hψ, bundleMap_apply, cotangentEval_baseFunction] at h
        exact h
    obtain ⟨φ, hφ⟩ := hbase (g ∘ Sum.inl) (u z)
    obtain ⟨φ', hφ'⟩ := hbase (g ∘ Sum.inl) (u z')
    obtain ⟨ψ, hψ⟩ := hbase (g ∘ Sum.inr) (v z)
    obtain ⟨ψ', hψ'⟩ := hbase (g ∘ Sum.inr) (v z')
    have h := bundlePoisson_add_eq_zero hehf hθf hθ (key hz hφ hψ) (key hz' hφ' hψ') s
    rw [← hφ, ← hφ', ← hψ, ← hψ'] at h
    exact h
  obtain ⟨x₁, x₂, hx₁, hx₂, hx⟩ := exists_isSliceGradient_diagonalSlice hehf ε ε' g₁ g₂ s z
  obtain ⟨y₁, y₂, hy₁, hy₂, hy⟩ := exists_isSliceGradient_diagonalSlice hehf ε ε' g₁ g₂ s z'
  have hs : ∀ {z : A ⊗[ℂ] B} {F : balancedFunctions (kostantSlice hehf) (γ ⊕ δ)},
      (∀ g s, F.1 g s = pairEval ε ε' (unitLeg (g ∘ Sum.inl)) s (unitLeg (g ∘ Sum.inr)) s z) →
        diagonalSlice hehf ε ε' g₁ g₂ z = balancedSlice g F := fun {z F} hF ↦
    Subtype.ext (funext fun y ↦ (diagonalSlice_apply hehf ε ε' g₁ g₂ z y).trans (hF g y.2).symm)
  rw [hs hF] at hx
  rw [hs hF'] at hy
  have hsum : ∑ c, ((bundlePoisson hehf).bracket (factorPart hehf c g s F)
      (factorPart hehf c g s F')).1 (g c, s) =
        ∑ c, ((bundlePoisson hehf).bracket (factorPart hehf (some c) g₁ s (u z))
          (factorPart hehf (some c) g₁ s (u z'))).1 (g₁ (some c), s) +
        ∑ c, ((bundlePoisson hehf).bracket (factorPart hehf (some c) g₂ s (v z))
          (factorPart hehf (some c) g₂ s (v z'))).1 (g₂ (some c), s) := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ ↦ by rw [hl hF, hl hF']; rfl)
      (Finset.sum_congr rfl fun c _ ↦ by rw [hr hF, hr hF']; rfl)
  obtain ⟨φ, -, hφ⟩ := exists_legDerivative_eq none (u z) g₁ s
  obtain ⟨φ', -, hφ'⟩ := exists_legDerivative_eq none (u z') g₁ s
  have h₁ := balancedPoisson_eq hehf none (F := u z) (F' := u z') hx₁ hy₁
  have h₂ := balancedPoisson_eq hehf none (F := v z) (F' := v z') hx₂ hy₂
  rw [Fintype.sum_option, hφ, hφ'] at h₁
  rw [Fintype.sum_option, hv hz _ hy₂.1, hv hz' _ hx₂.1, hφ, hφ'] at h₂
  refine Eq.trans ?_ hbr.symm
  rw [balancedPoisson_eq hehf (Classical.arbitrary (γ ⊕ δ)) hx hy, hsum, h₁, h₂,
    hd hz hF _ hy.1, hd hz' hF' _ hx.1, hφ, hφ', map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply]
  linear_combination -hnone

end Restriction

end FurtherTheory.GinzburgKazhdan
