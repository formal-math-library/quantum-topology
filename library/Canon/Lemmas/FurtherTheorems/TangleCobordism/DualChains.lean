import Canon.Lemmas.FurtherTheorems.TangleCobordism.Diagonal
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Extension

/-!
# The chains of a closed union as maps of chains

The chains of the union of a marked tangle diagram with the mirror image of another one are the maps
from the chains of the second diagram to those of the first, with the internal variables of the
second one added.

## Main results

* `FurtherTheorems.TangleCobordism.exists_dual`: the complex of the mirror image is the dual complex.
* `FurtherTheorems.TangleCobordism.ClosureDatum.apply_tensor`: the differentials of the union on
  functions on the basis outside.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial TensorProduct
  FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

section copairing

theorem factorCopairing_ne_zero {A : Type} [CommRing A] (n : ℕ) (c : A) :
    ∀ (k : Bool ⊕ (Unit ⊕ Unit)) (g : FactorGen n k) (h : FactorGen n (mirrorKind k)),
      factorCopairing n c k g h ≠ 0 →
        genParity n (mirrorKind k) h = genParity n k g + pairingParity k ∧
          genHeight n (mirrorKind k) h = -genHeight n k g
  | .inl s, g, h, e => by
    obtain ⟨b, h⟩ := h
    obtain ⟨b', g⟩ := g
    have hb : b' = b := by
      by_contra hb
      exact e (if_neg hb)
    subst hb
    refine ⟨?_, ?_⟩
    · rcases h with h | h <;> rcases g with g | g
      · rfl
      · exact absurd (by simp [factorCopairing, resolutionCopairing]) e
      · exact absurd (by simp [factorCopairing, resolutionCopairing]) e
      · rfl
    · cases s <;> cases b' <;> rfl
  | .inr (.inl _), g, h, e => by
    change Fin 2 at h g
    refine ⟨?_, rfl⟩
    fin_cases h <;> fin_cases g
    · exact absurd (by simp [factorCopairing]) e
    · rfl
    · rfl
    · exact absurd (by simp [factorCopairing]) e
  | .inr (.inr _), _, _, _ => ⟨rfl, rfl⟩

/-- An identity of matrices for a pairing gives one for the inverse of the pairing. -/
theorem sum_copairing {A G H : Type} [CommRing A] [Fintype G] [Fintype H] [DecidableEq G]
    [DecidableEq H] {B : G → H → A} {C : H → G → A}
    (hBC : ∀ a b, ∑ h, B a h * C h b = if a = b then 1 else 0)
    (hCB : ∀ a b, ∑ g, C a g * B g b = if a = b then 1 else 0) {M : G → G → A} {M' : H → H → A}
    {s : H → ℤ} (hM : ∀ g h, ∑ a, B a h * M a g = s h • ∑ a, B g a * M' a h) (a : G) (c : H) :
    ∑ h, M a h * C c h = ∑ b, C b a * (s b • M' c b) := by
  let B' : Matrix G H A := Matrix.of B
  let C' : Matrix H G A := Matrix.of C
  let N : Matrix G G A := Matrix.of M
  let N' : Matrix H H A := Matrix.of fun b c => s b • M' c b
  have e₁ : B' * C' = 1 := Matrix.ext fun a b => by
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hBC a b
  have e₂ : C' * B' = 1 := Matrix.ext fun a b => by
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hCB a b
  have e₃ : B'.transpose * N = N' * B'.transpose := Matrix.ext fun h g => by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (hM g h).trans ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_smul_comm, mul_comm]
    rfl
  have e₄ : N * C'.transpose = C'.transpose * N' := by
    have h₁ : C'.transpose * B'.transpose = 1 := by
      rw [← Matrix.transpose_mul, e₁, Matrix.transpose_one]
    have h₂ : B'.transpose * C'.transpose = 1 := by
      rw [← Matrix.transpose_mul, e₂, Matrix.transpose_one]
    calc N * C'.transpose = C'.transpose * B'.transpose * N * C'.transpose := by
          rw [h₁, Matrix.one_mul]
      _ = C'.transpose * N' * (B'.transpose * C'.transpose) := by
          rw [Matrix.mul_assoc C'.transpose, e₃]
          simp only [Matrix.mul_assoc]
      _ = C'.transpose * N' := by rw [h₂, Matrix.mul_one]
  have := congrFun (congrFun e₄ a) c
  rw [Matrix.mul_apply, Matrix.mul_apply] at this
  exact this

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} (n : ℕ) (D₀ : MarkedCode ε)

/-- The complex of the mirror image is the dual of the complex, on functions of a choice with
values in any module. -/
theorem exists_dual :
    ∃ (κ : MirrorIndex n D₀ → ℤ) (B : ∀ r : D₀.Position, FactorGen n (mirrorKind (D₀.kind r)) →
        FactorGen n (D₀.kind r) → MvPolynomial D₀.Mark ℚ),
      ∀ (N : Type) [AddCommGroup N] [Module (MvPolynomial D₀.Mark ℚ) N],
        Function.Bijective (changeAll (N := N) κ B) ∧
        (∀ v : D₀.Index n → N,
          changeOne (ClosureDatum.mirrorSign (1, 0)) (fun r : D₀.Position =>
              factorMatrix n (mirrorKind (D₀.kind r)) (endValues (D₀.ends r) ∘ Fin.rev))
              (changeAll κ B v) =
            changeAll κ B (changeOne (passingSign (opposite (placeOrder D₀.positionEquiv))
              (fun r : D₀.Position => bidegree n (D₀.kind r)) (1, 0))
              (dualMatrix (fun r : D₀.Position => bidegree n (D₀.kind r)) (1, 0)
                (ClosureDatum.factorMatrices n D₀)) v)) ∧
        ∀ v : D₀.Index n → N,
          changeOne (ClosureDatum.mirrorSign (0, 1)) (fun r : D₀.Position =>
              edgeMatrix n (mirrorKind (D₀.kind r)) (endValues (D₀.ends r) ∘ Fin.rev))
              (changeAll κ B v) =
            changeAll κ B (changeOne (passingSign (opposite (placeOrder D₀.positionEquiv))
              (fun r : D₀.Position => bidegree n (D₀.kind r)) (0, 1))
              (dualMatrix (fun r : D₀.Position => bidegree n (D₀.kind r)) (0, 1)
                (ClosureDatum.edgeMatrices n D₀)) v) := by
  choose c h₁ h₂ using fun r : D₀.Position =>
    exists_factorPairing n (D₀.kind r) (endValues (D₀.ends r))
  obtain ⟨κ, -, h⟩ := exists_changeAll (isOrder_placeOrder D₀.positionEquiv).opposite
    (isOrder_placeOrder D₀.positionEquiv).opposite
    (p := fun r : D₀.Position => bidegree n (mirrorKind (D₀.kind r)))
    (p' := fun r : D₀.Position => bidegree n (D₀.kind r))
    (fun r : D₀.Position => (pairingParity (D₀.kind r), 0))
    (fun r x y => factorCopairing n (c r) (D₀.kind r) y x)
    (fun r y x => factorPairing n (c r) (D₀.kind r) x y)
    (fun r x y e => by
      obtain ⟨e₁, e₂⟩ := factorCopairing_ne_zero n (c r) (D₀.kind r) y x e
      refine Prod.ext ?_ ?_
      · show genParity n (D₀.kind r) y =
          genParity n (mirrorKind (D₀.kind r)) x + pairingParity (D₀.kind r)
        rw [e₁, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · show ((genHeight n (D₀.kind r) y : ℤ) : ZMod 2) =
          (genHeight n (mirrorKind (D₀.kind r)) x : ℤ) + 0
        rw [e₂, Int.cast_neg, ZMod.neg_eq_self_mod_two, add_zero])
    (fun r x y => (Finset.sum_congr rfl fun z _ => mul_comm _ _).trans
      ((sum_factorCopairing n (c r) (D₀.kind r) y x).trans (if_congr eq_comm rfl rfl)))
    (fun r x y => (Finset.sum_congr rfl fun z _ => mul_comm _ _).trans
      ((sum_factorPairing n (c r) (D₀.kind r) y x).trans (if_congr eq_comm rfl rfl)))
  refine ⟨κ, _, fun N _ _ => ⟨(h N).1, (h N).2 (1, 0) _ _ ?_ ?_, (h N).2 (0, 1) _ _ ?_ ?_⟩⟩
  · exact fun r x y e => factorMatrix_ne_zero n _ _ x y e
  · intro r x y
    refine (sum_copairing (sum_factorCopairing n (c r) (D₀.kind r))
      (sum_factorPairing n (c r) (D₀.kind r)) (h₁ r) x y).trans
      (Finset.sum_congr rfl fun z _ => congrArg _ ?_)
    refine congrArg (fun e => paritySign e • _) ?_
    simp [koszul, bidegree]
  · exact fun r x y e => edgeMatrix_ne_zero n _ _ x y e
  · intro r x y
    refine (sum_copairing (sum_factorCopairing n (c r) (D₀.kind r))
      (sum_factorPairing n (c r) (D₀.kind r)) (h₂ r) x y).trans
      (Finset.sum_congr rfl fun z _ => congrArg _ ?_)
    rw [← paritySign_intCast]
    refine congrArg (fun e => paritySign e • _) ?_
    simp [koszul, bidegree]

end copairing

/-- A linear map of the values passes the change of all choices. -/
theorem changeAll_comp {A N N' P : Type} [CommRing A] [AddCommGroup N] [Module A N]
    [AddCommGroup N'] [Module A N'] [Fintype P] [DecidableEq P] {G G' : P → Type}
    [∀ r, Fintype (G r)] [∀ r, Fintype (G' r)] (κ : (∀ r, G r) → ℤ) (B : ∀ r, G r → G' r → A)
    (g : N →ₗ[A] N') (v : (∀ r, G' r) → N) :
    (fun γ => g (changeAll κ B v γ)) = changeAll κ B fun γ => g (v γ) := by
  funext γ
  simp only [changeAll_apply, map_zsmul, map_sum, map_smul]

/-- A map on the chains of the source as a function on its basis. -/
def basisValues {n a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {D₀ : MarkedCode ε} {N : Type}
    [AddCommGroup N] [Module (MvPolynomial D₀.Mark ℚ) N] :
    (D₀.Chain n →ₗ[MvPolynomial D₀.Mark ℚ] N) ≃+ (D₀.Index n → N) where
  toFun a γ := a (Finsupp.single γ 1)
  invFun F := Finsupp.linearCombination _ F
  left_inv a := Finsupp.lhom_ext fun γ q => by
    rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  right_inv F := funext fun γ => (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  map_add' _ _ := rfl

/-- The dual operator on the values of a map at the basis. -/
theorem changeOne_basisValues {n a b : ℕ} {ε : Fin a ⊕ Fin b → Bool}
    {D₀ : MarkedCode ε} {N : Type} [AddCommGroup N] [Module (MvPolynomial D₀.Mark ℚ) N]
    (ρ : ZMod 2 × ZMod 2) (M : ∀ r : D₀.Position, FactorGen n (D₀.kind r) →
      FactorGen n (D₀.kind r) → MvPolynomial D₀.Mark ℚ)
    (f : D₀.Chain n →ₗ[MvPolynomial D₀.Mark ℚ] N) :
    changeOne (passingSign (opposite (placeOrder D₀.positionEquiv))
        (fun r : D₀.Position => bidegree n (D₀.kind r)) ρ)
      (dualMatrix (fun r : D₀.Position => bidegree n (D₀.kind r)) ρ M) (basisValues f) =
      basisValues (f ∘ₗ changeChain ρ M ∘ₗ gradingChain ρ) := by
  funext γ
  have h := sum_smul_changeOne_dual (isOrder_placeOrder D₀.positionEquiv)
    (fun r : D₀.Position => bidegree n (D₀.kind r)) ρ M
    (Pi.single γ 1 : D₀.Index n → MvPolynomial D₀.Mark ℚ) (basisValues f)
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h
  rw [h]
  have e : ∀ v : D₀.Chain n, f v = ∑ δ, v δ • basisValues f δ := fun v => by
    conv_lhs => rw [← basisValues.symm_apply_apply f]
    exact (Finsupp.linearCombination_apply _ _).trans (Finsupp.sum_fintype _ _ fun _ => by simp)
  show _ = f (changeChain ρ M (gradingChain ρ (Finsupp.single γ 1)))
  rw [e, changeChain_apply]
  refine Finset.sum_congr rfl fun δ _ => congrArg (fun w => changeOne _ _ w δ • _) ?_
  funext δ'
  rw [gradingChain_apply, Finsupp.single_apply]
  simp only [eq_comm]

namespace ClosureDatum

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ : MarkedCode ε} {m : LinkMarking X} (c : ClosureDatum D₀ D₁ m)

omit c in
theorem mirrorSign_update (ρ : ZMod 2 × ZMod 2) (r : D₀.Position) (γ : MirrorIndex n D₀)
    (h : FactorGen n (mirrorKind (D₀.kind r))) :
    mirrorSign ρ r (Function.update γ r h) = mirrorSign ρ r γ :=
  passingSign_update (isOrder_placeOrder _).opposite _ ρ r γ h

variable {S : Type} [CommRing S] [Algebra S (MvPolynomial D₀.Mark ℚ)]
  [Algebra S (MvPolynomial D₁.Mark ℚ)]

/-- An operator on the chains of the union, on functions on the basis outside with values in the
chains inside with additional variables. -/
theorem apply_tensor {Θ : (MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S]
      D₁.Chain n) ≃+ m.Chain n}
    (hΘ : ∀ γ q v, Θ (Pi.single γ (q ⊗ₜ v)) = c.glue γ q v) (T : m.Chain n →+ m.Chain n)
    (D ς : D₁.Chain n →ₗ[S] D₁.Chain n) (ρ : ZMod 2 × ZMod 2)
    (M : ∀ r : D₀.Position, FactorGen n (mirrorKind (D₀.kind r)) →
      FactorGen n (mirrorKind (D₀.kind r)) → MvPolynomial D₀.Mark ℚ)
    (hT : ∀ γ q v, T (c.glue γ q v) = c.glue γ q (D v) + ∑ r, ∑ h, mirrorSign ρ r γ •
      c.glue (Function.update γ r h) (M r h (γ r) * q) (ς v))
    (F : MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) :
    T (Θ F) = Θ ((fun γ => D.baseChange (MvPolynomial D₀.Mark ℚ) (F γ)) +
      changeOne (mirrorSign ρ) M fun γ => ς.baseChange (MvPolynomial D₀.Mark ℚ) (F γ)) := by
  let K : (MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) →+
      (MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) :=
    AddMonoidHom.compLeft (D.baseChange (MvPolynomial D₀.Mark ℚ)).toAddMonoidHom _ +
      (changeOne (mirrorSign ρ) M).toAddMonoidHom.comp
        (AddMonoidHom.compLeft (ς.baseChange (MvPolynomial D₀.Mark ℚ)).toAddMonoidHom _)
  suffices h : T.comp Θ.toAddMonoidHom = Θ.toAddMonoidHom.comp K from DFunLike.congr_fun h F
  refine AddMonoidHom.functions_ext _ _ _ fun γ x => ?_
  show T (Θ (Pi.single γ x)) = Θ (K (Pi.single γ x))
  induction x using TensorProduct.induction_on with
  | zero => simp only [Pi.single_zero, map_zero]
  | add x y hx hy => simp only [Pi.single_add, map_add, hx, hy]
  | tmul q v =>
    have e : ∀ f : D₁.Chain n →ₗ[S] D₁.Chain n,
        (fun γ' => f.baseChange (MvPolynomial D₀.Mark ℚ)
          ((Pi.single γ (q ⊗ₜ[S] v) : MirrorIndex n D₀ → _) γ')) = Pi.single γ (q ⊗ₜ f v) := by
      intro f
      funext γ'
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs
      · rfl
      · exact map_zero _
    rw [hΘ, hT]
    show _ = Θ ((fun γ' => D.baseChange (MvPolynomial D₀.Mark ℚ)
        ((Pi.single γ (q ⊗ₜ[S] v) : MirrorIndex n D₀ → _) γ')) +
      changeOne (mirrorSign ρ) M fun γ' => ς.baseChange (MvPolynomial D₀.Mark ℚ)
        ((Pi.single γ (q ⊗ₜ[S] v) : MirrorIndex n D₀ → _) γ'))
    rw [e D, e ς, changeOne_single (mirrorSign_update ρ), map_add, hΘ]
    simp only [map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun h _ => ?_)
    rw [← hΘ, ← map_zsmul]
    refine congrArg Θ ?_
    rw [← Pi.single_smul, TensorProduct.smul_tmul' (M r h (γ r)), smul_eq_mul]

end ClosureDatum

end FurtherTheorems.TangleCobordism
