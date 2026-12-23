/-
The balanced functions with two factors are the functions on the cotangent bundle.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.Legs
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentPoints
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Twist

/-!
# Balanced functions with two factors

Let `S` be the image under the Killing form of a section of the invariants of a connected semisimple
group `G`, and let `θ` be an involution of `G` that is `-1` on the centralisers of the members of
`S`.  The map `(g, s) ↦ (g 0 * θ (g 1)⁻¹, Ad* (θ (g 1)) s)` identifies the balanced functions on
`G² × S` with the functions on `T*G`.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.cotangentHom`: the pullback of functions on `T*G`.

## Main results

* `FurtherTheory.GinzburgKazhdan.cotangentHom_injective`: it is injective.
* `FurtherTheory.GinzburgKazhdan.mem_balancedFunctions_iff`: its image consists of the balanced
  functions.
-/

noncomputable section

open HopfAlgebra WithConv ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {α β : Type} {S : Set (Module.Dual ℂ G.LieAlg)}

section Regular

/-- A function of a product of two points that depend algebraically on the factors is regular. -/
theorem mul_mem_regularFunctions {φ ψ : (α → PointGroup G) → PointGroup G}
    (hφ : ∀ f, (fun g _ ↦ (φ g).ofConv f) ∈ regularFunctions S α)
    (hψ : ∀ f, (fun g _ ↦ (ψ g).ofConv f) ∈ regularFunctions S α) (f : G.functions) :
    (fun g _ ↦ (φ g * ψ g).ofConv f) ∈ regularFunctions S α := by
  simp only [AlgHom.convMul_apply]
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact zero_mem _
  | add t t' ht ht' =>
    simp only [map_add]
    exact add_mem ht ht'
  | tmul u v => exact mul_mem (hφ u) (hψ v)

/-- Regular functions stay regular after an algebraic substitution in the factors. -/
theorem comp_mem_regularFunctions {φ : (α → PointGroup G) → β → PointGroup G}
    (hφ : ∀ b f, (fun g _ ↦ (φ g b).ofConv f) ∈ regularFunctions S α)
    {F : (β → PointGroup G) → S → ℂ} (hF : F ∈ regularFunctions S β) :
    F ∘ φ ∈ regularFunctions S α := by
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨⟨b, f⟩, rfl⟩ | ⟨ξ, rfl⟩ := hF
    · exact hφ b f
    · exact linear_mem_regularFunctions ξ
  | algebraMap r => exact algebraMap_mem _ r
  | add F F' _ _ h h' => exact add_mem h h'
  | mul F F' _ _ h h' => exact mul_mem h h'

/-- A moment function is regular. -/
theorem legMoment_mem_regularFunctions (a : α) (ξ : G.LieAlg) :
    legMoment S a ξ ∈ regularFunctions S α := by
  obtain ⟨Φ, hΦ, -⟩ := PointDerivation.exists_adjointCoaction (k := ℂ) (H := G.functions)
  have h : legMoment S a ξ = fun g s ↦ s.1 (TensorProduct.rid ℂ _
      ((g a)⁻¹.ofConv.toLinearMap.lTensor _ (Φ ξ))) :=
    funext₂ fun g s ↦ congrArg s.1 (hΦ _ ξ).symm
  rw [h]
  clear h
  induction Φ ξ using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact zero_mem _
  | add t t' ht ht' =>
    simp only [map_add]
    exact add_mem ht ht'
  | tmul η f =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, smul_eq_mul]
    exact mul_mem (leg_mem_regularFunctions a (antipode ℂ f)) (linear_mem_regularFunctions η)

variable [DecidableEq α] [Algebra.Smooth ℂ G.functions]

/-- The derivative of a function on the factor. -/
theorem legDerivative_leg (a : α) (f : G.functions) (y : G.LieAlg) (g : α → PointGroup G) (s : S) :
    legDerivative y a (fun g _ ↦ (g a).ofConv f) g s =
      PointDerivation.toForm ℂ G.functions y (leftShift (g a).ofConv f) :=
  legDerivative_eq (fun h ↦ by simp [apply_leftShift]) y

/-- The derivative of a function that does not depend on the factor. -/
theorem legDerivative_eq_zero {F : (α → PointGroup G) → S → ℂ} {a : α} {g : α → PointGroup G}
    {s : S} (h : ∀ h, F (g * Pi.mulSingle a h) s = F g s) (y : G.LieAlg) :
    legDerivative y a F g s = 0 := by
  rw [legDerivative_eq (f := algebraMap ℂ _ (F g s)) fun x ↦ (h x).trans
    (AlgHom.commutes x.ofConv _).symm, Algebra.algebraMap_eq_smul_one, map_smul,
    PointDerivation.toForm_one, smul_zero]

/-- The derivative changes its sign with the tangent vector. -/
theorem legDerivative_neg {F : (α → PointGroup G) → S → ℂ} (hF : F ∈ regularFunctions S α)
    (y : G.LieAlg) (a : α) (g : α → PointGroup G) (s : S) :
    legDerivative (-y) a F g s = -legDerivative y a F g s := by
  obtain ⟨f, hf⟩ := exists_legFunction hF a g s
  rw [legDerivative_eq hf, legDerivative_eq hf, map_neg, LinearMap.neg_apply]

/-- The derivative of a moment function. -/
theorem legDerivative_legMoment (a : α) (ξ y : G.LieAlg) (g : α → PointGroup G) (s : S) :
    legDerivative y a (legMoment S a ξ) g s =
      -s.1 ⁅y, lieAdjointRepresentation ℂ G.functions (g a)⁻¹ ξ⁆ := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := PointDerivation.exists_adjointCoaction (k := ℂ) (H := G.functions)
  have key : ∀ (φ : G.functions →ₗ[ℂ] ℂ) t, φ (TensorProduct.lid ℂ _ (s.1.rTensor G.functions t)) =
      s.1 (TensorProduct.rid ℂ _ (φ.lTensor G.LieAlg t)) := fun φ t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul η f => simp [mul_comm]
  rw [← hΦ', ← key, ← PointDerivation.toForm_antipode]
  refine legDerivative_eq (fun h ↦ ?_) y
  refine Eq.trans ?_ (key (h⁻¹).ofConv.toLinearMap _).symm
  rw [hΦ]
  change _ = s.1 (lieAdjointRepresentation ℂ G.functions h⁻¹ _)
  rw [← Module.End.mul_apply, ← map_mul, legMoment, Pi.mul_apply, Pi.mulSingle_eq_same, mul_inv_rev]

end Regular

variable (θ : GroupInvolution G)

/-- An involution on the group of points. -/
def pointHom : PointGroup G →* PointGroup G where
  toFun g := toConv (θ.point g.ofConv)
  map_one' := ofConv_injective (AlgHom.ext fun f ↦ congrArg (algebraMap ℂ ℂ) (θ.counit_apply f))
  map_mul' g h := ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib g h θ.hom)

/-- The points are moved by an involution. -/
@[simp]
theorem pointHom_pointHom (g : PointGroup G) : pointHom θ (pointHom θ g) = g :=
  ofConv_injective (θ.point_point g.ofConv)

/-- The pair `(g 0 * g 1, θ (g 1))`. -/
def legShift (g : Fin 2 → PointGroup G) : Fin 2 → PointGroup G :=
  ![g 0 * g 1, pointHom θ (g 1)]

/-- The pair `(g 0 * θ (g 1)⁻¹, θ (g 1))`. -/
def legUnshift (g : Fin 2 → PointGroup G) : Fin 2 → PointGroup G :=
  ![g 0 * (pointHom θ (g 1))⁻¹, pointHom θ (g 1)]

/-- The two maps are inverse. -/
@[simp]
theorem legShift_legUnshift (g : Fin 2 → PointGroup G) : legShift θ (legUnshift θ g) = g := by
  ext i
  fin_cases i <;> simp [legShift, legUnshift]

/-- Regular functions after the shift. -/
theorem comp_legShift_mem {F : (Fin 2 → PointGroup G) → S → ℂ}
    (hF : F ∈ regularFunctions S (Fin 2)) : F ∘ legShift θ ∈ regularFunctions S (Fin 2) := by
  refine comp_mem_regularFunctions (fun b ↦ ?_) hF
  fin_cases b
  · exact mul_mem_regularFunctions (leg_mem_regularFunctions 0) (leg_mem_regularFunctions 1)
  · exact fun f ↦ leg_mem_regularFunctions 1 (θ.hom f)

/-- A function that is regular after the shift is regular. -/
theorem mem_regularFunctions_of_comp_legShift {F : (Fin 2 → PointGroup G) → S → ℂ}
    (hF : F ∘ legShift θ ∈ regularFunctions S (Fin 2)) : F ∈ regularFunctions S (Fin 2) := by
  have h : (F ∘ legShift θ) ∘ legUnshift θ = F := funext fun g ↦ congrArg F (by simp)
  rw [← h]
  refine comp_mem_regularFunctions (fun b ↦ ?_) hF
  fin_cases b
  · exact mul_mem_regularFunctions (leg_mem_regularFunctions 0)
      fun f ↦ leg_mem_regularFunctions 1 (θ.hom (antipode ℂ f))
  · exact fun f ↦ leg_mem_regularFunctions 1 (θ.hom f)

variable (S) in
/-- The pullback of the functions on `G × 𝔤*` under the map
`(g, s) ↦ (g 0 * θ (g 1)⁻¹, Ad* (θ (g 1)) s)`. -/
def cotangentHom : G.CotangentFunctions →ₐ[ℂ] ((Fin 2 → PointGroup G) → S → ℂ) :=
  AlgHom.pi fun g ↦ AlgHom.pi fun s ↦ cotangentEval (g 0 * (pointHom θ (g 1))⁻¹).ofConv
    (s.1 ∘ₗ lieAdjointRepresentation ℂ G.functions (pointHom θ (g 1))⁻¹)

/-- The pullback of a function on the group. -/
theorem cotangentHom_base (f : G.functions) (g : Fin 2 → PointGroup G) (s : S) :
    cotangentHom S θ (baseFunction f) g s = (g 0 * (pointHom θ (g 1))⁻¹).ofConv f := by
  change cotangentEval _ _ (baseFunction f) = _
  simp [cotangentEval, restrictFibre]

/-- The pullback of a linear function on the fibre. -/
theorem cotangentHom_fibre (η : G.LieAlg) (g : Fin 2 → PointGroup G) (s : S) :
    cotangentHom S θ (fibreFunction η) g s =
      s.1 (lieAdjointRepresentation ℂ G.functions (pointHom θ (g 1))⁻¹ η) := by
  change cotangentEval _ _ (fibreFunction η) = _
  simp [cotangentEval, restrictFibre]

/-- After the shift the pullback is the value at `g 0` and `Ad* (g 1) s`. -/
theorem cotangentHom_legShift (t : G.CotangentFunctions) (g : Fin 2 → PointGroup G) (s : S) :
    cotangentHom S θ t (legShift θ g) s =
      cotangentEval (g 0).ofConv (s.1 ∘ₗ lieAdjointRepresentation ℂ G.functions (g 1)⁻¹) t := by
  change cotangentEval (g 0 * g 1 * (pointHom θ (pointHom θ (g 1)))⁻¹).ofConv
    (s.1 ∘ₗ lieAdjointRepresentation ℂ G.functions (pointHom θ (pointHom θ (g 1)))⁻¹) t = _
  rw [pointHom_pointHom, mul_inv_cancel_right]

/-- After the shift, the pullback of a function on the group. -/
theorem cotangentHom_base_comp (f : G.functions) :
    cotangentHom S θ (baseFunction f) ∘ legShift θ = fun g _ ↦ (g 0).ofConv f :=
  funext₂ fun g s ↦ by
    rw [Function.comp_apply, cotangentHom_legShift]
    simp [cotangentEval, restrictFibre]

/-- After the shift, the pullback of a linear function on the fibre. -/
theorem cotangentHom_fibre_comp (η : G.LieAlg) :
    cotangentHom S θ (fibreFunction η) ∘ legShift θ = legMoment S 1 η :=
  funext₂ fun g s ↦ by
    rw [Function.comp_apply, cotangentHom_legShift]
    simp [cotangentEval, restrictFibre, legMoment]

variable [Algebra.Smooth ℂ G.functions]

/-- The chain rule for the shift. -/
theorem legDerivative_comp_legShift {F : (Fin 2 → PointGroup G) → S → ℂ}
    (hF : F ∈ regularFunctions S (Fin 2)) (y : G.LieAlg) (g : Fin 2 → PointGroup G) (s : S) :
    legDerivative y 1 (F ∘ legShift θ) g s =
      legDerivative y 0 F (legShift θ g) s + legDerivative (θ.lie y) 1 F (legShift θ g) s := by
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨⟨b, f⟩, rfl⟩ | ⟨ξ, rfl⟩ := hF
    · fin_cases b
      · refine Eq.trans ?_ (congrArg₂ (· + ·) (legDerivative_leg 0 f y _ s).symm
          (legDerivative_eq_zero (fun h ↦ ?_) _).symm)
        · rw [add_zero]
          refine legDerivative_eq (fun h ↦ ?_) y
          rw [apply_leftShift]
          simp [legShift, mul_assoc]
        · simp
      · refine Eq.trans ?_ (congrArg₂ (· + ·) (legDerivative_eq_zero (fun h ↦ ?_) _).symm
          (legDerivative_leg 1 f (θ.lie y) _ s).symm)
        · rw [zero_add, θ.toForm_lie]
          refine legDerivative_eq (fun h ↦ ?_) y
          rw [show h.ofConv (θ.hom (leftShift (legShift θ g 1).ofConv f)) =
            (pointHom θ h).ofConv _ from rfl, apply_leftShift]
          simp [legShift]
        · simp
    · rw [legDerivative_eq_zero, legDerivative_eq_zero, legDerivative_eq_zero, add_zero]
      all_goals exact fun _ ↦ rfl
  | algebraMap r =>
    exact (legDerivative_algebraMap r y 1 g s).trans (by
      rw [legDerivative_algebraMap, legDerivative_algebraMap, add_zero])
  | add F F' hF hF' h h' =>
    refine (legDerivative_add (comp_legShift_mem θ hF) (comp_legShift_mem θ hF') y 1 g s).trans ?_
    rw [h, h', legDerivative_add hF hF', legDerivative_add hF hF']
    ring
  | mul F F' hF hF' h h' =>
    refine (legDerivative_mul (comp_legShift_mem θ hF) (comp_legShift_mem θ hF') y 1 g s).trans ?_
    rw [h, h', legDerivative_mul hF hF', legDerivative_mul hF hF', Function.comp_apply,
      Function.comp_apply]
    ring

variable {θ}

/-- Balanced functions become functions constant along the second factor. -/
theorem mem_balancedFunctions_iff_legShift
    (hθ : ∀ (s : S) y, (∀ z, s.1 ⁅y, z⁆ = 0) → θ.lie y = -y)
    {F : (Fin 2 → PointGroup G) → S → ℂ} (hF : F ∈ regularFunctions S (Fin 2)) :
    F ∈ balancedFunctions S (Fin 2) ↔ ∀ (s : S) (y : G.LieAlg), (∀ z, s.1 ⁅y, z⁆ = 0) →
      ∀ g, legDerivative y 1 (F ∘ legShift θ) g s = 0 := by
  have key : ∀ (s : S) (y : G.LieAlg), (∀ z, s.1 ⁅y, z⁆ = 0) → ∀ g,
      legDerivative y 1 (F ∘ legShift θ) g s =
        legDerivative y 0 F (legShift θ g) s - legDerivative y 1 F (legShift θ g) s :=
    fun s y hy g ↦ by
      rw [legDerivative_comp_legShift θ hF, hθ s y hy, legDerivative_neg hF, sub_eq_add_neg]
  refine ⟨fun h s y hy g ↦ by rw [key s y hy, h.2 s y hy _ 0 1, sub_self], fun h ↦ ⟨hF, ?_⟩⟩
  have h01 : ∀ (s : S) (y : G.LieAlg), (∀ z, s.1 ⁅y, z⁆ = 0) → ∀ g,
      legDerivative y 0 F g s = legDerivative y 1 F g s := fun s y hy g ↦ by
    have h1 := h s y hy (legUnshift θ g)
    rwa [key s y hy, sub_eq_zero, legShift_legUnshift] at h1
  intro s y hy g a b
  fin_cases a <;> fin_cases b
  · rfl
  · exact h01 s y hy g
  · exact (h01 s y hy g).symm
  · rfl

/-- The pullbacks are balanced. -/
theorem cotangentHom_mem_balancedFunctions
    (hθ : ∀ (s : S) y, (∀ z, s.1 ⁅y, z⁆ = 0) → θ.lie y = -y) (t : G.CotangentFunctions) :
    cotangentHom S θ t ∈ balancedFunctions S (Fin 2) := by
  have h : (⊤ : Subalgebra ℂ G.CotangentFunctions) ≤
      (balancedFunctions S (Fin 2)).comap (cotangentHom S θ) := by
    rw [← adjoin_cotangentFunctions]
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
    · change cotangentHom S θ (baseFunction f) ∈ balancedFunctions S (Fin 2)
      refine (mem_balancedFunctions_iff_legShift hθ
        (mem_regularFunctions_of_comp_legShift θ ?_)).2 fun s y hy g ↦ ?_
      · rw [cotangentHom_base_comp]
        exact leg_mem_regularFunctions 0 f
      · rw [cotangentHom_base_comp]
        exact legDerivative_eq_zero (fun h ↦ by simp) y
    · change cotangentHom S θ (fibreFunction η) ∈ balancedFunctions S (Fin 2)
      refine (mem_balancedFunctions_iff_legShift hθ
        (mem_regularFunctions_of_comp_legShift θ ?_)).2 fun s y hy g ↦ ?_
      · rw [cotangentHom_fibre_comp]
        exact legMoment_mem_regularFunctions 1 η
      · rw [cotangentHom_fibre_comp, legDerivative_legMoment, hy, neg_zero]
  exact h Algebra.mem_top

variable {κ : Type} [Finite κ] {x : (κ → ℂ) → G.LieAlg} [ConnectedSpace (PrimeSpectrum G.functions)]
  [LieAlgebra.IsSemisimple ℂ G.LieAlg]

/-- **The balanced functions with two factors** are the pullbacks of the functions on `T*G`. -/
theorem mem_balancedFunctions_iff (hx : IsInvariantSection x)
    (hS : S = Set.range fun c ↦ killingForm ℂ G.LieAlg (x c))
    (hθ : ∀ (s : S) y, (∀ z, s.1 ⁅y, z⁆ = 0) → θ.lie y = -y) {F : (Fin 2 → PointGroup G) → S → ℂ} :
    F ∈ balancedFunctions S (Fin 2) ↔ ∃ t, cotangentHom S θ t = F := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · have h1 := mem_sup_of_legDerivative_eq_zero hx hS 1 (comp_legShift_mem θ hF.1)
      ((mem_balancedFunctions_iff_legShift hθ hF.1).1 hF)
    let Ψ : G.CotangentFunctions →ₐ[ℂ] ((Fin 2 → PointGroup G) → S → ℂ) :=
      AlgHom.pi fun g ↦ (Pi.evalAlgHom ℂ (fun _ ↦ S → ℂ) (legShift θ g)).comp (cotangentHom S θ)
    have hval : ∀ t, Ψ t = cotangentHom S θ t ∘ legShift θ := fun _ ↦ rfl
    have hΨ : otherLegs S 1 ⊔ Algebra.adjoin ℂ (Set.range (legMoment S 1)) ≤ Ψ.range := by
      refine sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
      · rintro _ ⟨⟨⟨b, hb⟩, f⟩, rfl⟩
        obtain rfl : b = 0 := by
          fin_cases b
          · rfl
          · exact absurd rfl hb
        exact ⟨baseFunction f, (hval _).trans (cotangentHom_base_comp θ f)⟩
      · rintro _ ⟨η, rfl⟩
        exact ⟨fibreFunction η, (hval _).trans (cotangentHom_fibre_comp θ η)⟩
    obtain ⟨t, ht⟩ := hΨ h1
    refine ⟨t, funext fun g ↦ ?_⟩
    have h2 := congrFun ((hval t).symm.trans ht) (legUnshift θ g)
    rwa [Function.comp_apply, Function.comp_apply, legShift_legUnshift] at h2
  · rintro ⟨t, rfl⟩
    exact cotangentHom_mem_balancedFunctions hθ t

omit [Finite κ] in
/-- **The pullback is injective**, as the coadjoint translates of `S` are dense. -/
theorem cotangentHom_injective (hx : IsInvariantSection x)
    (hS : S = Set.range fun c ↦ killingForm ℂ G.LieAlg (x c)) :
    Function.Injective (cotangentHom S θ) := by
  have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ G.LieAlg
  refine (injective_iff_map_eq_zero _).2 fun t ht ↦ restrictFibre_ext fun g₀ ↦ ?_
  rw [map_zero]
  have hpoly : ∀ p : SymmetricAlgebra ℂ G.LieAlg,
      (fun v ↦ SymmetricAlgebra.lift (killingForm ℂ G.LieAlg v) p) ∈
        Module.polynomialFunctions ℂ G.LieAlg := fun p ↦ by
    induction p using SymmetricAlgebra.induction with
    | algebraMap r =>
      simp only [AlgHom.commutes]
      exact algebraMap_mem _ r
    | ι ξ =>
      simp only [SymmetricAlgebra.lift_ι_apply]
      exact Algebra.subset_adjoin ⟨(killingForm ℂ G.LieAlg).flip ξ, rfl⟩
    | add p q hp hq =>
      simp only [map_add]
      exact add_mem hp hq
    | mul p q hp hq =>
      simp only [map_mul]
      exact mul_mem hp hq
  have h0 := hx.eq_zero_of_forall_conj (hpoly (restrictFibre g₀ t)) fun g c ↦ by
    have h1 := congrFun₂ ht (legShift θ ![toConv g₀, g])
      ⟨killingForm ℂ G.LieAlg (x c), hS ▸ ⟨c, rfl⟩⟩
    rw [cotangentHom_legShift] at h1
    refine Eq.trans (congrArg (fun ν ↦ SymmetricAlgebra.lift ν (restrictFibre g₀ t)) ?_) h1
    exact LinearMap.ext (killingForm_adjoint_apply g (x c))
  refine eq_of_forall_lift fun ν ↦ ?_
  obtain ⟨v, rfl⟩ := (LinearMap.BilinForm.toDual _ hnd).surjective ν
  rw [map_zero]
  exact congrFun h0 v

end FurtherTheory.GinzburgKazhdan

end
