import Canon.Lemmas.FurtherTheorems.TangleCobordism.CodeElements
import Canon.Lemmas.FurtherTheorems.TangleCobordism.CodeMatrices
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ComposedDiagonal
import Canon.Lemmas.FurtherTheorems.TangleCobordism.DualChains
import Canon.Lemmas.FurtherTheorems.TangleCobordism.GradedParts
import Canon.Lemmas.KhovanovRozansky.ForgetBijective

/-!
# Duality for the chains of a closed diagram

A marked tangle diagram `D₁` is closed by the mirror image of a marked tangle diagram `D₀`.  The
chains of the closed diagram are the maps from the chains of `D₀` to those of `D₁`, with the inner
variables of `D₀` added.  Under this correspondence the diagonal of the complex of `D₀`, seen in the
chains of `D₀` closed by itself, stands for the identity.  So a morphism from the complex of `D₀` to
that of `D₁` is null-homotopic when the map of closed diagrams that extends it takes the diagonal to
a boundary.

## Main definitions

* `FurtherTheorems.TangleCobordism.ClosureDatum.toClosed`: a map of chains as a chain of the closed
  diagram.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isDiagonal_chain`: the complex has a diagonal.
* `FurtherTheorems.TangleCobordism.exists_nullHomotopy_of_algebra`: the null-homotopy.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking FurtherTheorems.TangleMovie TensorProduct

namespace FurtherTheorems.TangleCobordism

section signs

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {D : MarkedCode ε} {n : ℕ}

theorem paritySign_mul_self : ∀ x : ZMod 2, paritySign x * paritySign x = 1 := by decide

theorem gradingChain_gradingChain (ρ : ZMod 2 × ZMod 2) (v : D.Chain n) :
    gradingChain ρ (gradingChain ρ v) = v := Finsupp.ext fun γ => by
  rw [gradingChain_apply, gradingChain_apply, smul_smul, gradingSign, paritySign_mul_self, one_smul]

theorem gradingChain_comm (ρ ρ' : ZMod 2 × ZMod 2) (v : D.Chain n) :
    gradingChain ρ (gradingChain ρ' v) = gradingChain ρ' (gradingChain ρ v) :=
  Finsupp.ext fun γ => by
    rw [gradingChain_apply, gradingChain_apply, gradingChain_apply, gradingChain_apply, smul_comm]

/-- The signs of the grading pass a change of one choice of a bidegree. -/
theorem gradingChain_changeChain (ρ' : ZMod 2 × ZMod 2) {ρ : ZMod 2 × ZMod 2}
    {M : ∀ r : D.Position, FactorGen n (D.kind r) → FactorGen n (D.kind r) → MvPolynomial D.Mark ℚ}
    (hM : ∀ r x y, M r x y ≠ 0 → bidegree n (D.kind r) x + bidegree n (D.kind r) y = ρ)
    (v : D.Chain n) :
    gradingChain ρ' (changeChain ρ M v) =
      paritySign (koszul ρ' ρ) • changeChain ρ M (gradingChain ρ' v) := Finsupp.ext fun γ => by
  classical
  rw [gradingChain_apply, changeChain_apply, changeOne_apply, Finsupp.smul_apply, changeChain_apply,
    changeOne_apply, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [smul_comm (gradingSign _ _ _), smul_comm (paritySign _)]
  congr 1
  by_cases hr : M r (γ r) h = 0
  · rw [hr, zero_smul, zero_smul, smul_zero, smul_zero]
  · rw [gradingChain_apply, smul_comm (gradingSign _ _ _), smul_comm (paritySign _), smul_smul]
    refine congrArg (fun s : ℤ => M r (γ r) h • s • v (Function.update γ r h)) ?_
    rw [gradingSign, gradingSign, ← KhovanovRozansky.DiscMatching.paritySign_add,
      ← koszul_add_right]
    refine congrArg (fun x => paritySign (koszul ρ' x)) ?_
    rw [← hM r _ _ hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase _ (fun s => bidegree n (D.kind s) (Function.update γ r h s))
        (Finset.mem_univ r), Function.update_self]
    have e : ∑ s ∈ Finset.univ.erase r, bidegree n (D.kind s) (Function.update γ r h s) =
        ∑ s ∈ Finset.univ.erase r, bidegree n (D.kind s) (γ s) :=
      Finset.sum_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [e, add_assoc (bidegree n (D.kind r) (γ r)), ← add_assoc (bidegree n (D.kind r) h),
      add_self_bidegree, zero_add]

theorem gradingChain_factorDifferential (ρ : ZMod 2 × ZMod 2) (v : D.Chain n) :
    gradingChain ρ (D.factorDifferential n v) =
      paritySign (koszul ρ (1, 0)) • D.factorDifferential n (gradingChain ρ v) := by
  rw [factorDifferential_eq_changeChain]
  exact gradingChain_changeChain ρ (fun r x y h => factorMatrix_ne_zero n _ _ x y h) v

theorem gradingChain_edgeDifferential (ρ : ZMod 2 × ZMod 2) (v : D.Chain n) :
    gradingChain ρ (D.edgeDifferential n v) =
      paritySign (koszul ρ (0, 1)) • D.edgeDifferential n (gradingChain ρ v) := by
  rw [edgeDifferential_eq_changeChain]
  exact gradingChain_changeChain ρ (fun r x y h => edgeMatrix_ne_zero n _ _ x y h) v

/-- The chains of a marked tangle diagram are a complex of factorizations. -/
theorem isComplex_chain : IsComplex (D.factorDifferential n) (D.edgeDifferential n)
    (gradingChain (1, 0)) (gradingChain (0, 1)) where
  parity_parity := gradingChain_gradingChain _
  height_height := gradingChain_gradingChain _
  parity_height := gradingChain_comm _ _
  parity_d v := (gradingChain_factorDifferential _ v).trans (neg_one_smul ℤ _)
  parity_δ v := (gradingChain_edgeDifferential _ v).trans (one_smul ℤ _)
  height_d v := (gradingChain_factorDifferential _ v).trans (one_smul ℤ _)
  height_δ v := (gradingChain_edgeDifferential _ v).trans (neg_one_smul ℤ _)
  δ_d := edgeDifferential_factorDifferential D n

end signs

section parts

variable {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} {n : ℕ}

/-- A chain of a closed diagram is the sum of finitely many of its parts. -/
theorem exists_sum_tridegreePart (v : m.Chain n) :
    ∃ T : Finset (ZMod 2 × ℤ × ℤ), ∑ t ∈ T, m.tridegreePart n t v = v := by
  classical
  let T := (v.support.sigma fun γ => (v γ).support).image fun x => m.monomialTridegree n x.1 x.2
  refine ⟨T, ?_⟩
  rw [← LinearMap.sum_apply]
  conv_lhs => rw [← sum_single_monomial v]
  conv_rhs => rw [← sum_single_monomial v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [LinearMap.sum_apply]
  simp only [tridegreePart_single]
  have hT : m.monomialTridegree n γ a ∈ T :=
    Finset.mem_image.2 ⟨⟨γ, a⟩, Finset.mem_sigma.2 ⟨hγ, ha⟩, rfl⟩
  rw [Finset.sum_ite_eq, if_pos hT]

end parts

namespace ClosureDatum

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X X' : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ D₁' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking X'}
  {c : ClosureDatum D₀ D₁ m} {c' : ClosureDatum D₀ D₁' m'} {S : Type} [CommRing S]
  [Algebra S (MvPolynomial D₀.Mark ℚ)] [Algebra S (MvPolynomial D₁.Mark ℚ)]
  [Algebra S (MvPolynomial D₁'.Mark ℚ)]

/-- A map of chains as a chain of the closed diagram. -/
def toClosed (κ : MirrorIndex n D₀ → ℤ)
    (B : ∀ r : D₀.Position, FactorGen n (mirrorKind (D₀.kind r)) → FactorGen n (D₀.kind r) →
      MvPolynomial D₀.Mark ℚ)
    (Θ : (MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) ≃+ m.Chain n) :
    (D₀.Chain n →ₗ[MvPolynomial D₀.Mark ℚ] MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) →+ m.Chain n :=
  Θ.toAddMonoidHom.comp ((changeAll κ B).toAddMonoidHom.comp basisValues.toAddMonoidHom)

theorem toClosed_apply (κ : MirrorIndex n D₀ → ℤ) (B : ∀ r : D₀.Position,
      FactorGen n (mirrorKind (D₀.kind r)) → FactorGen n (D₀.kind r) → MvPolynomial D₀.Mark ℚ)
    (Θ : (MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) ≃+ m.Chain n)
    (g : D₀.Chain n →ₗ[MvPolynomial D₀.Mark ℚ] MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) :
    toClosed κ B Θ g = Θ (changeAll κ B (basisValues g)) := rfl

theorem apply_toClosed {κ : MirrorIndex n D₀ → ℤ} {B : ∀ r : D₀.Position,
      FactorGen n (mirrorKind (D₀.kind r)) → FactorGen n (D₀.kind r) → MvPolynomial D₀.Mark ℚ}
    {Θ : (MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) ≃+ m.Chain n}
    (hΘ : ∀ γ q v, Θ (Pi.single γ (q ⊗ₜ v)) = c.glue γ q v) {T : m.Chain n →+ m.Chain n}
    {D ς : D₁.Chain n →ₗ[S] D₁.Chain n} {ρ : ZMod 2 × ZMod 2}
    {M : ∀ r : D₀.Position, FactorGen n (mirrorKind (D₀.kind r)) →
      FactorGen n (mirrorKind (D₀.kind r)) → MvPolynomial D₀.Mark ℚ}
    {N : ∀ r : D₀.Position, FactorGen n (D₀.kind r) → FactorGen n (D₀.kind r) →
      MvPolynomial D₀.Mark ℚ}
    (hT : ∀ γ q v, T (c.glue γ q v) = c.glue γ q (D v) + ∑ r, ∑ h, mirrorSign ρ r γ •
      c.glue (Function.update γ r h) (M r h (γ r) * q) (ς v))
    (hB : ∀ v : D₀.Index n → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n,
      changeOne (mirrorSign ρ) M (changeAll κ B v) = changeAll κ B
        (changeOne (passingSign (opposite (placeOrder D₀.positionEquiv))
          (fun r : D₀.Position => bidegree n (D₀.kind r)) ρ)
          (dualMatrix (fun r : D₀.Position => bidegree n (D₀.kind r)) ρ N) v))
    (g : D₀.Chain n →ₗ[MvPolynomial D₀.Mark ℚ] MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) :
    T (toClosed κ B Θ g) = toClosed κ B Θ (IsComplex.homDifferential (changeChain ρ N)
      (gradingChain ρ) (D.baseChange (MvPolynomial D₀.Mark ℚ))
      (ς.baseChange (MvPolynomial D₀.Mark ℚ)) g) := by
  rw [toClosed_apply, c.apply_tensor hΘ T D ς ρ M hT, toClosed_apply,
    changeAll_comp κ B (D.baseChange (MvPolynomial D₀.Mark ℚ)) (basisValues g),
    changeAll_comp κ B (ς.baseChange (MvPolynomial D₀.Mark ℚ)) (basisValues g), hB, ← map_add]
  refine congrArg (fun v => Θ (changeAll κ B v)) ?_
  have e : (fun γ => ς.baseChange (MvPolynomial D₀.Mark ℚ) (basisValues g γ)) =
      basisValues (ς.baseChange (MvPolynomial D₀.Mark ℚ) ∘ₗ g) := rfl
  rw [e, changeOne_basisValues]
  rfl

/-- The differential of the factorizations of the closed diagram on maps of chains. -/
theorem factorDifferential_toClosed {κ : MirrorIndex n D₀ → ℤ} {B : ∀ r : D₀.Position,
      FactorGen n (mirrorKind (D₀.kind r)) → FactorGen n (D₀.kind r) → MvPolynomial D₀.Mark ℚ}
    {Θ : (MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) ≃+ m.Chain n}
    (hΘ : ∀ γ q v, Θ (Pi.single γ (q ⊗ₜ v)) = c.glue γ q v)
    (hB : ∀ v : D₀.Index n → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n,
      changeOne (mirrorSign (1, 0)) (fun r : D₀.Position =>
          factorMatrix n (mirrorKind (D₀.kind r)) (endValues (D₀.ends r) ∘ Fin.rev))
          (changeAll κ B v) =
        changeAll κ B (changeOne (passingSign (opposite (placeOrder D₀.positionEquiv))
          (fun r : D₀.Position => bidegree n (D₀.kind r)) (1, 0))
          (dualMatrix (fun r : D₀.Position => bidegree n (D₀.kind r)) (1, 0)
            (factorMatrices n D₀)) v))
    (g : D₀.Chain n →ₗ[MvPolynomial D₀.Mark ℚ] MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) :
    m.factorDifferential n (toClosed κ B Θ g) =
      toClosed κ B Θ (IsComplex.homDifferential (D₀.factorDifferential n) (gradingChain (1, 0))
        (((D₁.factorDifferential n).restrictScalars S).baseChange (MvPolynomial D₀.Mark ℚ))
        (((gradingChain (1, 0)).restrictScalars S).baseChange (MvPolynomial D₀.Mark ℚ)) g) := by
  rw [factorDifferential_eq_changeChain D₀]
  exact apply_toClosed (c := c) hΘ (T := (m.factorDifferential n).toAddMonoidHom)
    (D := (D₁.factorDifferential n).restrictScalars S)
    (ς := (gradingChain (1, 0)).restrictScalars S) (fun γ q v =>
      (c.factorDifferential_glue γ q v).trans (by
        rw [← factorDifferential_eq_changeChain]
        rfl)) hB g

/-- The differential of the complex of the closed diagram on maps of chains. -/
theorem edgeDifferential_toClosed {κ : MirrorIndex n D₀ → ℤ} {B : ∀ r : D₀.Position,
      FactorGen n (mirrorKind (D₀.kind r)) → FactorGen n (D₀.kind r) → MvPolynomial D₀.Mark ℚ}
    {Θ : (MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) ≃+ m.Chain n}
    (hΘ : ∀ γ q v, Θ (Pi.single γ (q ⊗ₜ v)) = c.glue γ q v)
    (hB : ∀ v : D₀.Index n → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n,
      changeOne (mirrorSign (0, 1)) (fun r : D₀.Position =>
          edgeMatrix n (mirrorKind (D₀.kind r)) (endValues (D₀.ends r) ∘ Fin.rev))
          (changeAll κ B v) =
        changeAll κ B (changeOne (passingSign (opposite (placeOrder D₀.positionEquiv))
          (fun r : D₀.Position => bidegree n (D₀.kind r)) (0, 1))
          (dualMatrix (fun r : D₀.Position => bidegree n (D₀.kind r)) (0, 1)
            (edgeMatrices n D₀)) v))
    (g : D₀.Chain n →ₗ[MvPolynomial D₀.Mark ℚ] MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) :
    m.edgeDifferential n (toClosed κ B Θ g) =
      toClosed κ B Θ (IsComplex.homDifferential (D₀.edgeDifferential n) (gradingChain (0, 1))
        (((D₁.edgeDifferential n).restrictScalars S).baseChange (MvPolynomial D₀.Mark ℚ))
        (((gradingChain (0, 1)).restrictScalars S).baseChange (MvPolynomial D₀.Mark ℚ)) g) := by
  rw [edgeDifferential_eq_changeChain D₀]
  exact apply_toClosed (c := c) hΘ (T := (m.edgeDifferential n).toAddMonoidHom)
    (D := (D₁.edgeDifferential n).restrictScalars S)
    (ς := (gradingChain (0, 1)).restrictScalars S) (fun γ q v =>
      (c.edgeDifferential_glue γ q v).trans (by
        rw [← edgeDifferential_eq_changeChain]
        rfl)) hB g

/-- The identity outside tensored with a map inside, on maps of chains. -/
theorem Extends.apply_toClosed {κ : MirrorIndex n D₀ → ℤ} {B : ∀ r : D₀.Position,
      FactorGen n (mirrorKind (D₀.kind r)) → FactorGen n (D₀.kind r) → MvPolynomial D₀.Mark ℚ}
    {Θ : (MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) ≃+ m.Chain n}
    (hΘ : ∀ γ q v, Θ (Pi.single γ (q ⊗ₜ v)) = c.glue γ q v)
    {Θ' : (MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁'.Chain n) ≃+ m'.Chain n}
    (hΘ' : ∀ γ q v, Θ' (Pi.single γ (q ⊗ₜ v)) = c'.glue γ q v)
    {f : D₁.Chain n →ₗ[ℚ] D₁'.Chain n} {F : m.Chain n →ₗ[ℚ] m'.Chain n} (h : c.Extends c' f F)
    {f' : D₁.Chain n →ₗ[S] D₁'.Chain n} (hf : ∀ v, f' v = f v)
    (g : D₀.Chain n →ₗ[MvPolynomial D₀.Mark ℚ] MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) :
    F (toClosed κ B Θ g) = toClosed κ B Θ' (f'.baseChange (MvPolynomial D₀.Mark ℚ) ∘ₗ g) := by
  have key : ∀ G : MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n,
      F (Θ G) = Θ' fun γ => f'.baseChange (MvPolynomial D₀.Mark ℚ) (G γ) := by
    let K : (MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁.Chain n) →+
        (MirrorIndex n D₀ → MvPolynomial D₀.Mark ℚ ⊗[S] D₁'.Chain n) :=
      AddMonoidHom.compLeft (f'.baseChange (MvPolynomial D₀.Mark ℚ)).toAddMonoidHom _
    intro G
    suffices e : F.toAddMonoidHom.comp Θ.toAddMonoidHom = Θ'.toAddMonoidHom.comp K from
      DFunLike.congr_fun e G
    refine AddMonoidHom.functions_ext _ _ _ fun γ x => ?_
    show F (Θ (Pi.single γ x)) = Θ' (K (Pi.single γ x))
    induction x using TensorProduct.induction_on with
    | zero => simp only [Pi.single_zero, map_zero]
    | add x y hx hy => simp only [Pi.single_add, map_add, hx, hy]
    | tmul q v =>
      have e : K (Pi.single γ (q ⊗ₜ[S] v)) = Pi.single γ (q ⊗ₜ f' v) := by
        funext γ'
        show f'.baseChange (MvPolynomial D₀.Mark ℚ)
          ((Pi.single γ (q ⊗ₜ[S] v) : MirrorIndex n D₀ → _) γ') = _
        rw [Pi.single_apply, Pi.single_apply]
        split_ifs
        · rfl
        · exact map_zero _
      rw [hΘ, h, e, hΘ', hf]
  rw [toClosed_apply, key, toClosed_apply,
    changeAll_comp κ B (f'.baseChange (MvPolynomial D₀.Mark ℚ)) (basisValues g)]
  rfl

end ClosureDatum

section duality

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X X' : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ : MarkedCode ε} {m₀ : LinkMarking X} {m₁ : LinkMarking X'}

section algebra

variable [Algebra (MvPolynomial (Fin a ⊕ Fin b) ℚ) (MvPolynomial D₀.Mark ℚ)]
  [Algebra (MvPolynomial (Fin a ⊕ Fin b) ℚ) (MvPolynomial D₁.Mark ℚ)]

/-- The complex of a marked tangle diagram has a diagonal over the end points. -/
theorem exists_isDiagonal_chain
    (h₀ : ∀ p, algebraMap (MvPolynomial (Fin a ⊕ Fin b) ℚ) (MvPolynomial D₀.Mark ℚ) p =
      MvPolynomial.rename (D₀.marking.boundaryMark D₀.orientation) p) :
    ∃ (σ : ℤ) (u : D₀.Chain n →ₗ[MvPolynomial D₀.Mark ℚ] MvPolynomial D₀.Mark ℚ
        ⊗[MvPolynomial (Fin a ⊕ Fin b) ℚ] D₀.Chain n),
      IsDiagonal σ (D₀.factorDifferential n) u ∧
      (∀ v, inner (MvPolynomial (Fin a ⊕ Fin b) ℚ) (gradingChain (1, 0)) (u v) =
        σ • u (gradingChain (1, 0) v)) ∧
      ∀ v, inner (MvPolynomial (Fin a ⊕ Fin b) ℚ) (gradingChain (0, 1)) (u v) =
        u (gradingChain (0, 1) v) := by
  have hA := isComplex_chain (D := D₀) (n := n)
  obtain ⟨u, hu, hu'⟩ := exists_isDiagonal (n := n) _ (D₀.marking.boundaryMark D₀.orientation)
    (D₀.marking.boundaryMark_injective D₀.orientation) rfl h₀ Finsupp.basisSingleOne
    (D₀.factorDifferential n) (boundaryPotential n ε)
    (fun v => (factorDifferential_factorDifferential D₀ n v).trans (by
      rw [← h₀, algebraMap_smul]))
    (fun i hi => exists_homotopy_X D₀ n i hi)
  have hgr : ∀ (ρ : ZMod 2 × ZMod 2) (γ : D₀.Index n), ∃ c : ℤ,
      gradingChain ρ (Finsupp.basisSingleOne (R := MvPolynomial D₀.Mark ℚ) γ) =
        c • Finsupp.basisSingleOne (R := MvPolynomial D₀.Mark ℚ) γ := fun ρ γ => by
    refine ⟨gradingSign (fun r : D₀.Position => bidegree n (D₀.kind r)) ρ γ,
      Finsupp.ext fun δ => ?_⟩
    rw [gradingChain_apply, Finsupp.coe_basisSingleOne, Finsupp.smul_apply]
    by_cases h : γ = δ
    · rw [h]
    · rw [Finsupp.single_eq_of_ne' h, smul_zero, smul_zero]
  refine ⟨_, u, hu, hu' (gradingChain (1, 0)) (-1) (hgr _) fun v =>
    (hA.parity_d v).trans (neg_one_smul ℤ _).symm, fun v => ?_⟩
  rw [hu' (gradingChain (0, 1)) 1 (hgr _) (fun v => (hA.height_d v).trans (one_smul ℤ _).symm),
    one_pow, one_smul]

/-- A map inside whose closure takes a cycle that stands for the identity to a boundary. -/
theorem exists_nullHomotopy_of_algebra {c₀ : ClosureDatum D₀ D₀ m₀} {c₁ : ClosureDatum D₀ D₁ m₁}
    (h₀ : ∀ p, algebraMap (MvPolynomial (Fin a ⊕ Fin b) ℚ) (MvPolynomial D₀.Mark ℚ) p =
      MvPolynomial.rename (D₀.marking.boundaryMark D₀.orientation) p)
    (h₁ : ∀ p, algebraMap (MvPolynomial (Fin a ⊕ Fin b) ℚ) (MvPolynomial D₁.Mark ℚ) p =
      MvPolynomial.rename (D₁.marking.boundaryMark D₁.orientation) p) {τ : ℤ}
    (hτ : τ * τ = 1) {f : D₀.Chain n →ₗ[ℚ] D₁.Chain n}
    {f' : D₀.Chain n →ₗ[MvPolynomial (Fin a ⊕ Fin b) ℚ] D₁.Chain n} (hf : ∀ v, f' v = f v)
    (hd : ∀ v, f' (D₀.factorDifferential n v) = τ • D₁.factorDifferential n (f' v))
    (hθ : ∀ v, gradingChain (1, 0) (f' v) = τ • f' (gradingChain (1, 0) v))
    (hχ : ∀ v, gradingChain (0, 1) (f' v) = f' (gradingChain (0, 1) v))
    {F : m₀.Chain n →ₗ[ℚ] m₁.Chain n} (h : c₀.Extends c₁ f F)
    (H : ∀ v, m₀.factorDifferential n v = 0 →
      m₀.edgeDifferential n v ∈ LinearMap.range (m₀.factorDifferential n) →
      ∃ x z, m₁.factorDifferential n z = 0 ∧
        F v = m₁.factorDifferential n x + m₁.edgeDifferential n z) :
    ∃ η K : D₀.Chain n →ₗ[MvPolynomial (Fin a ⊕ Fin b) ℚ] D₁.Chain n,
      (∀ v, η (D₀.factorDifferential n v) = τ • D₁.factorDifferential n (η v)) ∧
      ∀ v, f' v = D₁.edgeDifferential n (η v) + η (D₀.edgeDifferential n v) +
        (D₁.factorDifferential n (K v) + τ • K (D₀.factorDifferential n v)) := by
  obtain ⟨σ, u, hu, uθ, uχ⟩ := exists_isDiagonal_chain (n := n) h₀
  obtain ⟨κ, B, hB⟩ := exists_dual n D₀
  obtain ⟨Θ₀, hΘ₀⟩ := c₀.exists_tensorEquiv (n := n) h₀ h₀ fun _ _ => Iff.rfl
  obtain ⟨Θ₁, hΘ₁⟩ := c₁.exists_tensorEquiv (n := n) h₀ h₁ fun _ _ => Iff.rfl
  have hA := isComplex_chain (D := D₀) (n := n)
  have hC := isComplex_chain (D := D₁) (n := n)
  have hC' : IsComplex ((D₁.factorDifferential n).restrictScalars (MvPolynomial (Fin a ⊕ Fin b) ℚ))
      ((D₁.edgeDifferential n).restrictScalars (MvPolynomial (Fin a ⊕ Fin b) ℚ))
      ((gradingChain (1, 0)).restrictScalars (MvPolynomial (Fin a ⊕ Fin b) ℚ))
      ((gradingChain (0, 1)).restrictScalars (MvPolynomial (Fin a ⊕ Fin b) ℚ)) :=
    ⟨hC.1, hC.2, hC.3, hC.4, hC.5, hC.6, hC.7, hC.8⟩
  have hh : (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial D₀.Mark ℚ) + MvPolynomial.C (1 / 2) = 1 := by
    rw [← MvPolynomial.C_add, add_halves, MvPolynomial.C_1]
  have dΨ₀ := ClosureDatum.factorDifferential_toClosed hΘ₀ (hB _).2.1
  have δΨ₀ := ClosureDatum.edgeDifferential_toClosed hΘ₀ (hB _).2.2
  have dΨ₁ := ClosureDatum.factorDifferential_toClosed hΘ₁ (hB _).2.1
  have δΨ₁ := ClosureDatum.edgeDifferential_toClosed hΘ₁ (hB _).2.2
  have bij : Function.Bijective (ClosureDatum.toClosed κ B Θ₁) :=
    Θ₁.bijective.comp ((hB _).1.comp basisValues.bijective)
  obtain ⟨x₀, hx₀⟩ := hu.exists_homDifferential_eq hA hh uθ uχ
  obtain ⟨x, z, hz, hx⟩ := H (ClosureDatum.toClosed κ B Θ₀ u)
    (by rw [dΨ₀, hu.homDifferential_eq_zero hA uθ, map_zero])
    ⟨ClosureDatum.toClosed κ B Θ₀ x₀, by rw [dΨ₀, hx₀, δΨ₀]⟩
  obtain ⟨x, rfl⟩ := bij.2 x
  obtain ⟨z, rfl⟩ := bij.2 z
  rw [dΨ₁] at hz
  rw [h.apply_toClosed hΘ₀ hΘ₁ hf, dΨ₁, δΨ₁, ← map_add] at hx
  exact hu.exists_nullHomotopy hA hC' hh hτ uθ uχ hd hθ hχ (bij.1 hx)
    (bij.1 (hz.trans (map_zero _).symm))

end algebra

end duality

end FurtherTheorems.TangleCobordism
