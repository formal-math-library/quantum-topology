/-
The invariants of a product of two algebras of balanced functions are the pairings.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.Pairing
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.StableComodule

/-!
# Invariants are pairings

The elements of the tensor product of two algebras of balanced functions that the twisted diagonal
copy of the group fixes are the pairings along representations.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.IsBalancedAlgebra X e`: the Hamiltonian algebra `X` is the algebra
  of balanced functions.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_legPairing_eq`: invariants are pairings.
-/

noncomputable section

open HopfAlgebra WithConv SatakeCategory TensorProduct

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)} {γ δ : Type}

variable [DecidableEq γ] [DecidableEq δ] [Algebra.Smooth ℂ G.functions]

/-- The isomorphism `e` reads the Hamiltonian algebra `X` of `G^α` as the balanced functions on
`G^α × S`, on which the factors act by translations, with the moment functions. -/
structure IsBalancedAlgebra {α : Type} [DecidableEq α] (X : HamiltonianAlgebra fun _ : α ↦ G)
    (e : X.carrier ≃ₐ[ℂ] balancedFunctions S α) : Prop where
  /-- The factors act by translations. -/
  act : ∀ a (h : PointGroup G) x g s,
    (e ((X.action a).act h.ofConv x)).1 g s = (e x).1 (Pi.mulSingle a h⁻¹ * g) s
  /-- The moment functions. -/
  comoment : ∀ a ξ, (e ((X.action a).comoment ξ)).1 = legMoment S a ξ

variable {θ : GarsideBaxter.MooreTachikawa.GroupInvolution G} (hG : IsGluingSlice θ S)
  [Fintype γ] [Fintype δ] {X : HamiltonianAlgebra fun _ : Option γ ↦ G}
  {X' : HamiltonianAlgebra fun _ : Option δ ↦ G}
  {e : X.carrier ≃ₐ[ℂ] balancedFunctions S (Option γ)}
  {e' : X'.carrier ≃ₐ[ℂ] balancedFunctions S (Option δ)}
  (hX : IsBalancedAlgebra X e) (hX' : IsBalancedAlgebra X' e')

include hX hX' in
/-- The invariants of the twisted diagonal copy of the group are the pairings. -/
theorem exists_legPairing_eq {z : X.carrier ⊗[ℂ] X'.carrier}
    (hz : ∀ h : PointGroup G, Algebra.TensorProduct.map ((X.action none).act h.ofConv)
      ((X'.action none).act (involutionPoint θ h).ofConv) z = z) :
    ∃ (C : CyclicFamily G γ) (D : CyclicFamily G δ) (V : FDComod ℂ G.functions)
      (Y : C.Tensor hG.1 →ₗ[CentraliserAlgebra S] Lattice hG.1 V)
      (y : Lattice hG.1 V ⊗[CentraliserAlgebra S] D.Tensor hG.1 →ₗ[SliceRing S] SliceRing S),
      legPairing hG e e' Y y = z := by
  obtain ⟨V, i, hi, hact, t, rfl⟩ := exists_comodule_lTensor_eq (X'.action none).coaction z
  have hact' (h : PointGroup G) (v : V) :
      i (pointAct V h v) = (X'.action none).act h.ofConv (i v) :=
    (hact _ v).trans ((X'.action none).act_apply _ _).symm
  -- the value of the tensor at a point of the first factor
  let E (g : Option γ → PointGroup G) (s : S) : V :=
    TensorProduct.lid ℂ V ((pointEval e g s).toLinearMap.rTensor V t)
  have hunit (g s) : E g s =
      pointAct V (involutionPoint θ (g none)) (E (unitLeg (g ∘ some)) s) := by
    refine hi (e'.injective (Subtype.ext (funext₂ fun g' s' ↦ ?_)))
    have h := congrArg (pairEval e e' g s g' s') (hz (g none))
    rw [pairEval_map (fun x ↦ hX.act none _ x g s) fun x ↦ hX'.act none _ x g' s',
      pairEval_lTensor, pairEval_lTensor] at h
    rw [hact', hX'.act, ← h, mulSingle_inv_mul]
  have hcoord (η : V →ₗ[ℂ] ℂ) : ∃ x : X.carrier, ∀ g s, η (E g s) = (e x).1 g s :=
    ⟨TensorProduct.rid ℂ _ (η.lTensor _ t), fun g s ↦
      apply_lid_rTensor (pointEval e g s).toLinearMap η t⟩
  have hneg (s : S) (x : G.LieAlg) (hx : ∀ y, s.1 ⁅x, y⁆ = 0) (a : γ) (η : V →ₗ[ℂ] ℂ)
      (g : γ → PointGroup G) : legDerivative x a (fun g s ↦ η (E (unitLeg g) s)) g s =
        -η (V.lieAction x (E (unitLeg g) s)) := by
    obtain ⟨x', hx'⟩ := hcoord η
    simp only [hx']
    rw [legDerivative_unitLeg, (e x').2.2 s x hx (unitLeg g) (some a) none, legDerivative]
    simp only [← hx']
    have h (h) : E (unitLeg g * Pi.mulSingle none h) s =
        pointAct V (involutionPoint θ h) (E (unitLeg g) s) := by
      rw [hunit, (mul_mulSingle_none _ _).1, (mul_mulSingle_none _ _).2]
      exact congrArg (fun h ↦ pointAct V (involutionPoint θ h) _) (one_mul h)
    simp only [h]
    rw [unitDerivative_apply_pointAct_involutionPoint, hG.lie_eq_neg s x hx, map_neg,
      LinearMap.neg_apply, map_neg]
  obtain ⟨C, Y, hY⟩ := exists_linearMap_of_legDerivative hG.1 (Φ := fun g s ↦ E (unitLeg g) s)
    (fun η ↦ by
      obtain ⟨x, hx⟩ := hcoord η
      simp only [hx]
      exact unitLeg_mem_regularFunctions (e x).2.1) hneg
  let Ψ : V →ₗ[ℂ] (δ → PointGroup G) → S → ℂ :=
    { toFun v g s := (e' (i v)).1 (unitLeg g) s
      map_add' v w := by simp only [map_add]; rfl
      map_smul' c v := by simp only [map_smul]; rfl }
  have hΨ (g s v) : (e' (i v)).1 g s = Ψ (pointAct V (g none)⁻¹ v) (g ∘ some) s := by
    change _ = (e' (i _)).1 _ s
    rw [hact', hX'.act, inv_inv, ← mulSingle_inv_mul, ← mul_assoc, ← Pi.mulSingle_mul,
      mul_inv_cancel, Pi.mulSingle_one, one_mul]
  obtain ⟨D, y, hy⟩ := exists_form_of_legDerivative hG.1 (Ψ := Ψ)
    (fun v ↦ unitLeg_mem_regularFunctions (e' (i v)).2.1) fun s x hx b v g ↦ by
      refine (legDerivative_unitLeg (e' (i v)).1 x b g s).trans ?_
      rw [(e' (i v)).2.2 s x hx (unitLeg g) (some b) none, legDerivative]
      simp only [hΨ, (mul_mulSingle_none _ _).1, (mul_mulSingle_none _ _).2]
      refine Eq.trans (congrArg (unitDerivative x) (funext fun h ↦ ?_))
        (unitDerivative_apply_pointAct_inv V x
          (LinearMap.proj s ∘ₗ LinearMap.proj g ∘ₗ Ψ) v)
      exact congrArg (fun h ↦ Ψ (pointAct V h⁻¹ v) g s) (one_mul h)
  refine ⟨C, D, V, Y, y, ext_pairEval (e := e) (e' := e') fun g s g' s' ↦ ?_⟩
  rw [pairEval_legPairing, pairEval_lTensor]
  refine Eq.trans ?_ (hΨ _ _ _).symm
  rw [hy]
  change _ = valueForm y (D.point hG.1 (g' ∘ some)) s' (pointAct V (g' none)⁻¹ (E g s))
  rw [hunit, ← hY]
  rfl

end FurtherTheory.GinzburgKazhdan
