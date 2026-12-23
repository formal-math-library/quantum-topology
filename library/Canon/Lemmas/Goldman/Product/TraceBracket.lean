/-
The crossing cocycle of a trace function of a representation in the units of an algebra.
-/
import Canon.Lemmas.Goldman.Product.Duality
import Canon.Lemmas.Goldman.Product.TraceFunction
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The crossing cocycle of a trace function

For a representation `φ` of the fundamental group of a closed oriented surface in the units of an
algebra with a trace `τ`, every element has a cocycle for the conjugation action which is dual to
the derivative of the trace of its value, and whose own pairing with the values of `φ` is the
trace of the bracket of the free classes.

* `Goldman.conjRepresentation`: the action of the group on the algebra by conjugation.
* `Goldman.exists_classTrace`: the trace of the value of a free class.
* `Goldman.exists_traceCocycle`: the cocycle.
-/

open Set MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {k : Type} [CommRing k] {R : Type*} [Ring R] [Algebra k R]

/-- The action of a group on an algebra by conjugation through a homomorphism to its units. -/
def conjRepresentation {π : Type*} [Monoid π] (φ : π →* Rˣ) : Representation k π R where
  toFun δ := (LinearMap.mulLeft k (φ δ : R)).comp (LinearMap.mulRight k (↑(φ δ)⁻¹ : R))
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

/-- The value of the action by conjugation. -/
theorem conjRepresentation_apply {π : Type*} [Monoid π] (φ : π →* Rˣ) (δ : π) (X : R) :
    conjRepresentation (k := k) φ δ X = (φ δ : R) * X * (↑(φ δ)⁻¹ : R) := by
  simp [conjRepresentation, mul_assoc]

/-- A trace of the values of a representation is a function of the free class. -/
theorem exists_classTrace {S : Type} [TopologicalSpace S] {x : S} {τ : R →ₗ[k] k}
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (φ : (FundamentalGroup S x)ᵐᵒᵖ →* Rˣ) :
    ∃ f : FreeLoopClass S → k, ∀ δ, f (freeClassOf (loopClassOf δ)) = τ (φ δ : R) := by
  classical
  refine ⟨fun y => if h : ∃ δ : (FundamentalGroup S x)ᵐᵒᵖ, freeClassOf (loopClassOf δ) = y
    then τ (φ h.choose : R) else 0, fun δ => ?_⟩
  have h : ∃ δ' : (FundamentalGroup S x)ᵐᵒᵖ,
      freeClassOf (loopClassOf δ') = freeClassOf (loopClassOf δ) := ⟨δ, rfl⟩
  dsimp only
  rw [dif_pos h]
  obtain ⟨e, he⟩ := exists_conj_of_freeClassOf_loopClassOf_eq h.choose_spec
  conv_rhs => rw [he, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, hτ]
  simp [← mul_assoc]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [PathConnectedSpace S] {x : S}

/-- **The crossing cocycle of a trace function.**  Its cup product with a cocycle `v` on the
fundamental class is the trace of `v γ * φ γ`, and its value at `γ'` gives the trace of the
bracket of the classes of `γ'` and `γ`. -/
theorem exists_traceCocycle (o : Manifold.Orientation (𝓡 2) S) {τ : R →ₗ[k] k}
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (φ : (FundamentalGroup S x)ᵐᵒᵖ →* Rˣ)
    {f : FreeLoopClass S → k} (hf : ∀ δ, f (freeClassOf (loopClassOf δ)) = τ (φ δ : R))
    (γ : (FundamentalGroup S x)ᵐᵒᵖ) :
    ∃ w : (FundamentalGroup S x)ᵐᵒᵖ → R,
      (∀ a b, w (a * b) = w a + (φ a : R) * w b * (↑(φ a)⁻¹ : R)) ∧
      (∀ c, IsFundamentalGroupCycle o x c → ∀ v : (FundamentalGroup S x)ᵐᵒᵖ → R,
        (∀ a b, v (a * b) = v a + (φ a : R) * v b * (↑(φ a)⁻¹ : R)) →
          Finsupp.linearCombination ℤ
              (fun ab => τ (w ab.1 * ((φ ab.1 : R) * v ab.2 * (↑(φ ab.1)⁻¹ : R)))) c =
            τ (v γ * (φ γ : R))) ∧
      ∀ γ', Finsupp.linearCombination ℤ f (classPairing o
          (Finsupp.single (freeClassOf (loopClassOf γ')) 1)
          (Finsupp.single (freeClassOf (loopClassOf γ)) 1)) = τ (w γ' * (φ γ' : R)) := by
  let B : LinearMap.BilinForm k R := (LinearMap.mul k R).compr₂ τ
  have hB : ∀ δ a b, B (conjRepresentation (k := k) φ δ a) (conjRepresentation (k := k) φ δ b) =
      B a b :=
    fun δ a b => by
      show τ (conjRepresentation (k := k) φ δ a * conjRepresentation (k := k) φ δ b) = τ (a * b)
      rw [conjRepresentation_apply, conjRepresentation_apply,
        show (φ δ : R) * a * (↑(φ δ)⁻¹ : R) * ((φ δ : R) * b * (↑(φ δ)⁻¹ : R)) =
          (φ δ : R) * (a * b * (↑(φ δ)⁻¹ : R)) by simp [mul_assoc], hτ]
      simp [mul_assoc]
  obtain ⟨w, hw, hdual, hval⟩ := exists_crossingCocycle (ρ := conjRepresentation (k := k) φ)
    (B := B) o hB (E := fun δ => (φ δ : R)) (fun δ γ => by
      rw [conjRepresentation_apply, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]) γ
  refine ⟨w, fun a b => by rw [hw, conjRepresentation_apply], fun c hc v hv => ?_, fun γ' => ?_⟩
  · have h := hdual c hc v fun a b => by rw [hv, conjRepresentation_apply]
    rw [show (fun ab : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ =>
        τ (w ab.1 * ((φ ab.1 : R) * v ab.2 * (↑(φ ab.1)⁻¹ : R)))) =
        fun ab => B (w ab.1) (conjRepresentation (k := k) φ ab.1 (v ab.2)) from
      funext fun ab => by rw [conjRepresentation_apply]; rfl, h]
    exact hτ _ _
  · refine (hval γ' (φ γ' : R) ?_ (Finsupp.linearCombination ℤ f).toAddMonoidHom fun δ _ => ?_)
    · rw [conjRepresentation_apply, Units.mul_inv_cancel_right]
    · show Finsupp.linearCombination ℤ f _ = τ ((φ δ : R) * (φ γ' : R))
      rw [Finsupp.linearCombination_single, one_smul, hf, map_mul, Units.val_mul, hτ]

end Goldman

end
