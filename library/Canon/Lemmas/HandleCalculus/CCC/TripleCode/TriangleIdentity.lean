/-
The identity of a triangle of three crossings of three colours, for all orientations.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Doublet

/-!
# The triangle identity for all orientations

In a triangle each of the three curves meets the other two; one bit for each curve says which
of the two crossings it meets first.  For positive crossings the identity that moves a curve
over the crossing of the other two is `Hopf.IsTriplet.compat`.  The case of one negative
crossing follows by dividing by the pairing there in a convolution algebra, and all others by
applying the antipode to one of the three elements, which reverses the curve.

## Main results

* `HandleCalculus.triangleSum_eq_triangleSum_neg`: the triangle move for all orientations.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct MulOpposite

noncomputable section

namespace HandleCalculus

open Trisection.Code (signMap)
open Module (finBasis finrank)

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]

/-- The product of two forms in the order given by a bit, at an element. -/
def pairAt {M : Type*} [AddCommGroup M] [Module k M] [Coalgebra k M] (o : Bool)
    (f g : WithConv (M →ₗ[k] k)) (z : M) : k :=
  bif o then (f * g) z else (g * f) z

/-- The two legs of an element in the order given by a bit. -/
theorem pairAt_eq_sum {M : Type*} [AddCommGroup M] [Module k M] [Coalgebra k M] (o : Bool)
    (f g : WithConv (M →ₗ[k] k)) {z : M} {ι : Type*} (s : Finset ι) (l r : ι → M)
    (hs : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul z) :
    pairAt o f g z = ∑ i ∈ s, f (bif o then l i else r i) * g (bif o then r i else l i) := by
  cases o <;> simp [pairAt, LinearMap.convMul_apply, ← hs, mul_comm]

variable (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)

/-- The contribution of a triangle with the signs `σ₁`, `σ₂`, `σ₃` of its crossings of the
pairs `(A, B)`, `(B, C)`, `(C, A)`; the bit of each curve is true when the crossing with the
following colour comes first. -/
def triangleSum (σ₁ σ₂ σ₃ : ℤˣ) (oA oB oC : Bool) (z : A) (w : B) (t : C) : k :=
  ∑ a, ∑ b, ∑ c,
    pairAt oA (toConv ((finBasis k A).coord a))
        (toConv (R (signMap k σ₃ (finBasis k C c)))) z *
      pairAt oB (toConv ((finBasis k B).coord b))
        (toConv (P (signMap k σ₁ (finBasis k A a)))) w *
      pairAt oC (toConv ((finBasis k C).coord c))
        (toConv (Q (signMap k σ₂ (finBasis k B b)))) t

variable {P Q R}

/-- The contribution of a triangle through the legs of the three elements. -/
theorem triangleSum_eq_sum (σ₁ σ₂ σ₃ : ℤˣ) (oA oB oC : Bool) {z : A} {w : B} {t : C}
    {ι κ μ : Type*} (sA : Finset ι) (lA rA : ι → A)
    (hA : ∑ i ∈ sA, lA i ⊗ₜ[k] rA i = comul z) (sB : Finset κ) (lB rB : κ → B)
    (hB : ∑ j ∈ sB, lB j ⊗ₜ[k] rB j = comul w) (sC : Finset μ) (lC rC : μ → C)
    (hC : ∑ m ∈ sC, lC m ⊗ₜ[k] rC m = comul t) :
    triangleSum P Q R σ₁ σ₂ σ₃ oA oB oC z w t = ∑ i ∈ sA, ∑ j ∈ sB, ∑ m ∈ sC,
      P (signMap k σ₁ (bif oA then lA i else rA i)) (bif oB then rB j else lB j) *
        Q (signMap k σ₂ (bif oB then lB j else rB j)) (bif oC then rC m else lC m) *
        R (signMap k σ₃ (bif oC then lC m else rC m)) (bif oA then rA i else lA i) := by
  classical
  simp only [triangleSum, pairAt_eq_sum _ _ _ sA lA rA hA, pairAt_eq_sum _ _ _ sB lB rB hB,
    pairAt_eq_sum _ _ _ sC lC rC hC]
  have e : ∀ (f : ι → k) (g : κ → k) (h : μ → k),
      (∑ i ∈ sA, f i) * (∑ j ∈ sB, g j) * ∑ m ∈ sC, h m =
        ∑ i ∈ sA, ∑ j ∈ sB, ∑ m ∈ sC, f i * g j * h m := fun f g h => by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  simp only [e]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm_cycle, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm_cycle, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm_cycle, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  set x := bif oA then lA i else rA i
  set y := bif oB then lB j else rB j
  set u := bif oC then lC m else rC m
  conv_rhs => rw [← (finBasis k A).sum_repr x, ← (finBasis k B).sum_repr y,
    ← (finBasis k C).sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, Module.Basis.coord_apply]
  conv_rhs => rw [Finset.sum_comm_cycle, Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

variable (P Q R) in
/-- The triangle move holds for the signs `σ₁`, `σ₂`, `σ₃`: the two positions of the triangle
give the same contribution. -/
def IsTriangleInvariant (σ₁ σ₂ σ₃ : ℤˣ) : Prop :=
  ∀ z w t, triangleSum P Q R σ₁ σ₂ σ₃ (decide (σ₂ = 1)) (decide (σ₃ = 1)) (decide (σ₁ = 1))
      z w t =
    triangleSum P Q R σ₁ σ₂ σ₃ (decide (σ₂ = -1)) (decide (σ₃ = -1)) (decide (σ₁ = -1)) z w t

variable {σ₁ σ₂ σ₃ : ℤˣ}

private theorem decide_neg_eq (σ τ : ℤˣ) : decide (-σ = τ) = decide (σ = -τ) :=
  decide_eq_decide.2 neg_eq_iff_eq_neg

private theorem decide_eq_neg (σ : ℤˣ) : decide (σ = -1) = !decide (σ = 1) := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> decide

/-- Reversing the curve of the first colour. -/
theorem triangleSum_antipode (hSA : Hopf.IsInvolutory k A) (hSC : Hopf.IsInvolutory k C)
    (hR : Hopf.IsDoubletPairing R) (oA oB oC : Bool) (z : A) (w : B) (t : C) :
    triangleSum P Q R σ₁ σ₂ σ₃ oA oB oC (antipode k z) w t =
      triangleSum P Q R (-σ₁) σ₂ (-σ₃) (!oA) oB oC z w t := by
  rw [triangleSum_eq_sum σ₁ σ₂ σ₃ oA oB oC (ℛ k z).index
      (fun i => antipode k ((ℛ k z).right i)) (fun i => antipode k ((ℛ k z).left i))
      (Hopf.comul_antipode_eq_sum _ _ _ (ℛ k z).eq.symm).symm
      _ _ _ (ℛ k w).eq _ _ _ (ℛ k t).eq,
    triangleSum_eq_sum (-σ₁) σ₂ (-σ₃) (!oA) oB oC _ _ _ (ℛ k z).eq _ _ _ (ℛ k w).eq _ _ _
      (ℛ k t).eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun m _ => ?_
  cases oA <;>
    simp only [cond_true, cond_false, Bool.not_true, Bool.not_false, signMap_neg hSA,
      ← apply_antipode_eq hR hSA, antipode_signMap hSC]

/-- A cyclic shift of the colours. -/
theorem triangleSum_rotate (oA oB oC : Bool) (z : A) (w : B) (t : C) :
    triangleSum Q R P σ₂ σ₃ σ₁ oB oC oA w t z = triangleSum P Q R σ₁ σ₂ σ₃ oA oB oC z w t := by
  simp only [triangleSum]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

theorem IsTriangleInvariant.antipode (hSA : Hopf.IsInvolutory k A) (hSC : Hopf.IsInvolutory k C)
    (hR : Hopf.IsDoubletPairing R) (h : IsTriangleInvariant P Q R σ₁ σ₂ σ₃) :
    IsTriangleInvariant P Q R (-σ₁) σ₂ (-σ₃) := fun z w t => by
  have e := h (HopfAlgebra.antipode k z) w t
  rw [triangleSum_antipode hSA hSC hR, triangleSum_antipode hSA hSC hR] at e
  simp only [decide_neg_eq, decide_eq_neg, Bool.not_not] at e ⊢
  exact e.symm

theorem IsTriangleInvariant.rotate (h : IsTriangleInvariant P Q R σ₁ σ₂ σ₃) :
    IsTriangleInvariant Q R P σ₂ σ₃ σ₁ := fun w t z =>
  (triangleSum_rotate _ _ _ z w t).trans
    ((h z w t).trans (triangleSum_rotate _ _ _ z w t).symm)

variable (h : Hopf.IsTriplet P Q R)
include h

/-- The triangle of three positive crossings. -/
theorem isTriangleInvariant_one : IsTriangleInvariant P Q R 1 1 1 := fun z w t => by
  rw [triangleSum_eq_sum 1 1 1 _ _ _ _ _ _ (ℛ k z).eq _ _ _ (ℛ k w).eq _ _ _ (ℛ k t).eq,
    triangleSum_eq_sum 1 1 1 _ _ _ _ _ _ (ℛ k z).eq _ _ _ (ℛ k w).eq _ _ _ (ℛ k t).eq]
  simpa [signMap] using (h.compat z w t).symm

/-- The triangle with one negative crossing, of the third and the first colour. -/
theorem isTriangleInvariant_neg (hSC : Hopf.IsInvolutory k C) :
    IsTriangleInvariant P Q R 1 1 (-1) := fun z w t => by
  let X : (A →ₗ[k] C →ₗ[k] k) → WithConv (A →ₗ[k] (WithConv (C →ₗ[k] k))ᵐᵒᵖ) := fun f =>
    toConv ((opLinearEquiv k).toLinearMap ∘ₗ
      (WithConv.linearEquiv k (C →ₗ[k] k)).symm.toLinearMap ∘ₗ f)
  let val : WithConv (A →ₗ[k] (WithConv (C →ₗ[k] k))ᵐᵒᵖ) → A → C → k :=
    fun F a c => (unop (F a)).ofConv c
  have hval : ∀ f g a c, val (X f * X g) a c = ∑ i ∈ (ℛ k a).index, ∑ m ∈ (ℛ k c).index,
      f ((ℛ k a).left i) ((ℛ k c).right m) * g ((ℛ k a).right i) ((ℛ k c).left m) := by
    intro f g a c
    simp only [val, X]
    rw [(ℛ k a).convMul_apply, Finset.unop_sum, WithConv.ofConv_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (Finset.sum_congr rfl fun m _ => mul_comm _ _)
    exact (ℛ k c).convMul_apply _ _
  have hext : ∀ F G : WithConv (A →ₗ[k] (WithConv (C →ₗ[k] k))ᵐᵒᵖ),
      (∀ a c, val F a c = val G a c) → F = G := fun F G e =>
    WithConv.ext (LinearMap.ext fun a => unop_injective (WithConv.ext (LinearMap.ext (e a))))
  have hone : ∀ a c, val 1 a c = counit (R := k) a * counit (R := k) c := fun a c => by
    simp [val, LinearMap.convOne_def, Algebra.algebraMap_eq_smul_one]
  let r := X R.flip
  let r' := X (R.flip.compl₂ (antipode k))
  have hr : r * r' = 1 := hext _ _ fun a c => by
    rw [hval, hone, Finset.sum_comm]
    have e : ∀ m, ∑ i ∈ (ℛ k a).index, R.flip ((ℛ k a).left i) ((ℛ k c).right m) *
        R.flip.compl₂ (antipode k) ((ℛ k a).right i) ((ℛ k c).left m) =
          R ((ℛ k c).right m * antipode k ((ℛ k c).left m)) a := fun m => by
      rw [h.isDoubletPairing_trd.mul_left, ← (ℛ k a).eq]
      simp [LinearMap.compl₂_apply]
    rw [Finset.sum_congr rfl fun m _ => e m, ← LinearMap.sum_apply, ← map_sum,
      sum_right_mul_antipode_left hSC _ _ _ (ℛ k c).eq, map_smul, LinearMap.smul_apply,
      h.isDoubletPairing_trd.one_left, smul_eq_mul, mul_comm]
  have hr' : r' * r = 1 := hext _ _ fun a c => by
    rw [hval, hone, Finset.sum_comm]
    have e : ∀ m, ∑ i ∈ (ℛ k a).index,
        R.flip.compl₂ (antipode k) ((ℛ k a).left i) ((ℛ k c).right m) *
          R.flip ((ℛ k a).right i) ((ℛ k c).left m) =
          R (antipode k ((ℛ k c).right m) * (ℛ k c).left m) a := fun m => by
      rw [h.isDoubletPairing_trd.mul_left, ← (ℛ k a).eq]
      simp [LinearMap.compl₂_apply]
    rw [Finset.sum_congr rfl fun m _ => e m, ← LinearMap.sum_apply, ← map_sum,
      sum_antipode_right_mul_left hSC _ _ _ (ℛ k c).eq, map_smul, LinearMap.smul_apply,
      h.isDoubletPairing_trd.one_left, smul_eq_mul, mul_comm]
  let Φ : (B → B → B) → A →ₗ[k] C →ₗ[k] k := fun o => ∑ j ∈ (ℛ k w).index,
    (P.flip (o ((ℛ k w).left j) ((ℛ k w).right j))).smulRight
      (Q (o ((ℛ k w).right j) ((ℛ k w).left j)))
  have hΦ : ∀ o a c, Φ o a c = ∑ j ∈ (ℛ k w).index,
      P a (o ((ℛ k w).left j) ((ℛ k w).right j)) *
        Q (o ((ℛ k w).right j) ((ℛ k w).left j)) c := fun o a c => by
    simp [Φ, LinearMap.sum_apply]
  have hkey : r * X (Φ fun x _ => x) = X (Φ fun _ y => y) * r := hext _ _ fun a c => by
    rw [hval, hval]
    simp only [hΦ, Finset.mul_sum, Finset.sum_mul, LinearMap.flip_apply]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm,
      Finset.sum_congr rfl fun i _ => Finset.sum_comm (s := (ℛ k c).index)]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => ?_).trans ((h.compat a w c).trans ?_)
    · ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun m _ => by ring
  have hconj : X (Φ fun x _ => x) * r' = r' * X (Φ fun _ y => y) := by
    have conj : ∀ {M : Type _} [Monoid M] {a a' u v : M},
        a * a' = 1 → a' * a = 1 → a * u = v * a → u * a' = a' * v :=
      fun {M} _ {a a' u v} h₁ h₂ h₃ => by
        rw [← one_mul u, ← h₂, mul_assoc a' a u, h₃, mul_assoc, mul_assoc, h₁, mul_one]
    exact conj (M := WithConv (A →ₗ[k] (WithConv (C →ₗ[k] k))ᵐᵒᵖ)) hr hr' hkey
  have e := congrArg (fun F => val F z t) hconj
  rw [hval, hval] at e
  rw [triangleSum_eq_sum 1 1 (-1) _ _ _ _ _ _ (ℛ k z).eq _ _ _ (ℛ k w).eq _ _ _ (ℛ k t).eq,
    triangleSum_eq_sum 1 1 (-1) _ _ _ _ _ _ (ℛ k z).eq _ _ _ (ℛ k w).eq _ _ _ (ℛ k t).eq]
  simp only [hΦ, Finset.mul_sum, Finset.sum_mul, LinearMap.compl₂_apply,
    LinearMap.flip_apply] at e
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm,
    Finset.sum_congr rfl fun i _ => Finset.sum_comm (s := (ℛ k t).index)] at e
  simp only [show (-1 : ℤˣ) ≠ 1 by decide, show (1 : ℤˣ) ≠ -1 by decide, decide_true, decide_false, cond_true, cond_false,
    signMap, if_true, if_false, LinearMap.id_apply]
  refine Eq.trans ?_ (e.trans ?_) <;>
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => by ring

omit h

/-- The triangle move for all orientations. -/
theorem triangleSum_eq_triangleSum_neg (h : Hopf.IsTriplet P Q R) (hSA : Hopf.IsInvolutory k A)
    (hSB : Hopf.IsInvolutory k B) (hSC : Hopf.IsInvolutory k C) (σ₁ σ₂ σ₃ δ : ℤˣ)
    (z : A) (w : B) (t : C) :
    triangleSum P Q R σ₁ σ₂ σ₃ (decide (σ₂ = δ)) (decide (σ₃ = δ)) (decide (σ₁ = δ)) z w t =
      triangleSum P Q R σ₁ σ₂ σ₃ (decide (σ₂ = -δ)) (decide (σ₃ = -δ)) (decide (σ₁ = -δ))
        z w t := by
  have flipA : ∀ {a b c}, IsTriangleInvariant P Q R a b c →
      IsTriangleInvariant P Q R (-a) b (-c) :=
    fun hI => hI.antipode hSA hSC h.isDoubletPairing_trd
  have flipB : ∀ {a b c}, IsTriangleInvariant P Q R a b c →
      IsTriangleInvariant P Q R (-a) (-b) c :=
    fun hI => ((hI.rotate.antipode hSB hSA h.isDoubletPairing_fst).rotate).rotate
  have flipC : ∀ {a b c}, IsTriangleInvariant P Q R a b c →
      IsTriangleInvariant P Q R a (-b) (-c) :=
    fun hI => (hI.rotate.rotate.antipode hSC hSB h.isDoubletPairing_snd).rotate
  have h1 := isTriangleInvariant_one h
  have h2 := isTriangleInvariant_neg h hSC
  have all : IsTriangleInvariant P Q R σ₁ σ₂ σ₃ := by
    have e1 := flipA h1
    have e2 := flipB h1
    have e3 := flipC h1
    have e4 := flipA h2
    have e5 := flipB h2
    have e6 := flipC h2
    simp only [neg_neg] at e1 e2 e3 e4 e5 e6
    rcases Int.units_eq_one_or σ₁ with rfl | rfl <;> rcases Int.units_eq_one_or σ₂ with rfl | rfl <;>
      rcases Int.units_eq_one_or σ₃ with rfl | rfl <;> with_reducible assumption
  rcases Int.units_eq_one_or δ with rfl | rfl
  · exact all z w t
  · simpa using (all z w t).symm

end HandleCalculus

end
