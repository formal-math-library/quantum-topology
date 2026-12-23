import Canon.Lemmas.FurtherTheorems.TangleCobordism.Glue

/-!
# The complex of a marked tangle diagram by changes of one choice

The differentials of a marked tangle diagram and the exchanges of basis elements in one of its
tensor factors change one choice at a time by matrices, and the three degrees of a basis element are
the sums of those of the choices.

## Main results

* `FurtherTheorems.TangleCobordism.factorDifferential_eq_changeChain`,
  `FurtherTheorems.TangleCobordism.edgeDifferential_eq_changeChain`,
  `FurtherTheorems.TangleCobordism.replaceGen_eq_changeChain`: the three operators.
* `FurtherTheorems.TangleCobordism.hasTridegree_iff`: the degrees of a chain.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} (D : MarkedCode ε) (n : ℕ)

/-- One factor of the complex of a marked tangle diagram on its labelled basis. -/
theorem factor_coordinates : ∀ (r : D.Position) (g : FactorGen n (D.kind r)),
    pieceD (D.factor n r) (Finsupp.single (D.genEquiv n r g) 1) =
        ∑ h, Finsupp.single (D.genEquiv n r h) (ClosureDatum.factorMatrices n D r h g) ∧
      pieceE (D.factor n r) (Finsupp.single (D.genEquiv n r g) 1) =
        ∑ h, Finsupp.single (D.genEquiv n r h) (ClosureDatum.edgeMatrices n D r h g) ∧
      (D.genEquiv n r g).1 = genHeight n (D.kind r) g ∧
      pieceParity (D.factor n r) (D.genEquiv n r g) = genParity n (D.kind r) g ∧
      pieceDeg (D.factor n r) (D.genEquiv n r g) = genDeg n (D.kind r) g
  | .inl c, g => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := crossingPiece_coordinates n _ _ _ _
      (complex.isPositive _ D.orientation c) g
    obtain ⟨s, g⟩ := g
    refine ⟨h₁.trans ?_, h₂.trans ?_, rfl, h₃, h₄⟩
    · cases s <;> rfl
    · cases s <;> rfl
  | .inr (.inl j), g => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := singlePiece_coordinates
      (arcFactorizationB n (D.arcs.get j).2 (D.arcs.get j).1) g
    refine ⟨h₁.trans ?_, h₂.trans (Finset.sum_eq_zero fun h _ => Finsupp.single_zero _).symm, h₃,
      h₄.trans ?_, h₅⟩
    · refine (congrArg (Finsupp.mapDomain _)
        (repr_toLin'_basisFun (G := Fin 2) (H := Fin 2) _ g)).trans ?_
      exact Finsupp.mapDomain_finsetSum.trans
        (Finset.sum_congr rfl fun h _ => Finsupp.mapDomain_single)
    · revert g
      exact fun g _ _ _ _ _ => (show ∀ g : Fin 2, (if g = 0 then (0 : ZMod 2) else 1) = (g : ℕ) by
        decide) g
  | .inr (.inr l), g => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := singlePiece_coordinates (loopFactor D.Mark n) g
    refine ⟨h₁.trans ?_, h₂.trans (Finset.sum_eq_zero fun h _ => Finsupp.single_zero _).symm, h₃,
      h₄, h₅⟩
    refine ((congrArg (Finsupp.mapDomain _) (map_zero _)).trans Finsupp.mapDomain_zero).trans ?_
    exact (Finset.sum_eq_zero fun h _ => Finsupp.single_zero _).symm

/-- The basis element of a choice is that of the product of the factors in their places. -/
theorem indexEquiv_eq (γ : D.Index n) :
    D.indexEquiv n γ = cast (congrArg (fun l => PieceGen (complex.Piece.tensorList l))
        (D.pieces_eq n).symm)
      (tensorListIndexEquiv _ (listChoice (fun i => D.factor n (D.positionEquiv.symm i))
        fun i => D.genEquiv n (D.positionEquiv.symm i) (γ (D.positionEquiv.symm i)))) :=
  rfl

/-- The places before a factor, as factors. -/
theorem sum_lt_positionEquiv {A : Type*} [AddCommMonoid A] (F : D.Position → A) (r : D.Position) :
    ∑ j with j < D.positionEquiv r, F (D.positionEquiv.symm j) =
      ∑ s, if D.positionEquiv s < D.positionEquiv r then F s else 0 := by
  rw [Finset.sum_filter, ← D.positionEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- The basis element obtained by changing one choice. -/
theorem genEquiv_update (γ : D.Index n) (i : Fin (D.code.numCrossings +
    (D.arcs.length + D.marking.marklessLoops.length)))
    (h : FactorGen n (D.kind (D.positionEquiv.symm i))) :
    (fun j => D.genEquiv n (D.positionEquiv.symm j)
        (Function.update γ (D.positionEquiv.symm i) h (D.positionEquiv.symm j))) =
      Function.update (fun j => D.genEquiv n (D.positionEquiv.symm j)
        (γ (D.positionEquiv.symm j))) i (D.genEquiv n (D.positionEquiv.symm i) h) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj,
      Function.update_of_ne fun e => hj (D.positionEquiv.symm.injective e)]

/-- The parity, the cohomological degree and the internal degree of a basis element. -/
theorem degrees_indexEquiv (γ : D.Index n) :
    pieceParity (D.tensorProduct n) (D.indexEquiv n γ) = ∑ r, genParity n (D.kind r) (γ r) ∧
      (D.indexEquiv n γ).1 = ∑ r, genHeight n (D.kind r) (γ r) ∧
      pieceDeg (D.tensorProduct n) (D.indexEquiv n γ) = ∑ r, genDeg n (D.kind r) (γ r) := by
  obtain ⟨-, -, h₁, h₂, h₃⟩ := tensor_ofFn_coordinates
    (fun i => D.factor n (D.positionEquiv.symm i))
    fun i => D.genEquiv n (D.positionEquiv.symm i) (γ (D.positionEquiv.symm i))
  obtain ⟨-, -, t₁, t₂, t₃⟩ := piece_transport
    (congrArg complex.Piece.tensorList (D.pieces_eq n).symm)
    (tensorListIndexEquiv _ (listChoice (fun i => D.factor n (D.positionEquiv.symm i))
      fun i => D.genEquiv n (D.positionEquiv.symm i) (γ (D.positionEquiv.symm i))))
  rw [indexEquiv_eq]
  refine ⟨(t₂.trans h₂).trans ?_, (t₁.trans h₁).trans ?_, (t₃.trans h₃).trans ?_⟩
  · rw [← D.positionEquiv.symm.sum_comp fun r => genParity n (D.kind r) (γ r)]
    exact Finset.sum_congr rfl fun i _ => (factor_coordinates D n _ _).2.2.2.1
  · rw [← D.positionEquiv.symm.sum_comp fun r => genHeight n (D.kind r) (γ r)]
    exact Finset.sum_congr rfl fun i _ => (factor_coordinates D n _ _).2.2.1
  · rw [← D.positionEquiv.symm.sum_comp fun r => genDeg n (D.kind r) (γ r)]
    exact Finset.sum_congr rfl fun i _ => (factor_coordinates D n _ _).2.2.2.2

/-- An operator that changes one factor of the product at a time, on a basis element. -/
theorem mapDomain_indexEquiv_symm (γ : D.Index n) (i : Fin (D.code.numCrossings +
    (D.arcs.length + D.marking.marklessLoops.length)))
    (F : FactorGen n (D.kind (D.positionEquiv.symm i)) → MvPolynomial D.Mark ℚ) :
    Finsupp.mapDomain (D.indexEquiv n).symm (Finsupp.mapDomain
      (cast (congrArg (fun l => PieceGen (complex.Piece.tensorList l)) (D.pieces_eq n).symm))
      (Finsupp.mapDomain (fun x => tensorListIndexEquiv _ (listChoice
          (fun i => D.factor n (D.positionEquiv.symm i)) (Function.update
            (fun j => D.genEquiv n (D.positionEquiv.symm j) (γ (D.positionEquiv.symm j))) i x)))
        (∑ h, Finsupp.single (D.genEquiv n (D.positionEquiv.symm i) h) (F h)))) =
      ∑ h, Finsupp.single (Function.update γ (D.positionEquiv.symm i) h) (F h) := by
  simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  refine Finset.sum_congr rfl fun h _ => congrArg (fun x => Finsupp.single x _) ?_
  rw [Equiv.symm_apply_eq]
  refine Eq.trans ?_ (indexEquiv_eq D n _).symm
  exact congrArg (fun v => cast _ (tensorListIndexEquiv _ (listChoice _ v)))
    (genEquiv_update D n γ i h).symm

/-- The differential of the factorizations on a basis element changes one choice. -/
theorem factorDifferential_single (γ : D.Index n) :
    D.factorDifferential n (Finsupp.single γ 1) =
      ∑ r, paritySign (∑ s, if D.positionEquiv s < D.positionEquiv r then
          genParity n (D.kind s) (γ s) else 0) •
        ∑ h, Finsupp.single (Function.update γ r h)
          (ClosureDatum.factorMatrices n D r h (γ r)) := by
  let e := D.indexEquiv n
  have hD : D.factorDifferential n (Finsupp.single γ 1) =
      Finsupp.mapDomain e.symm (pieceD (D.tensorProduct n) (Finsupp.single (e γ) 1)) := by
    rw [MarkedCode.factorDifferential, Finsupp.linearCombination_single, one_smul, pieceD_single]
    exact Finsupp.mapDomain_comp
  rw [hD, show e γ = _ from indexEquiv_eq D n γ]
  refine (congrArg (Finsupp.mapDomain e.symm) ((piece_transport
    (congrArg complex.Piece.tensorList (D.pieces_eq n).symm) _).1)).trans ?_
  rw [(tensor_ofFn_coordinates (fun i => D.factor n (D.positionEquiv.symm i)) _).1,
    ← D.positionEquiv.symm.sum_comp]
  rw [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]
  refine congrArg₂ (fun (a : ℤ) b => a • b) (congrArg paritySign ?_) ?_
  · rw [← sum_lt_positionEquiv D (fun s => genParity n (D.kind s) (γ s)), Equiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun j _ => (factor_coordinates D n _ _).2.2.2.1
  · rw [(factor_coordinates D n _ _).1]
    exact mapDomain_indexEquiv_symm D n γ i _

/-- The differential of the complex on a basis element changes one choice. -/
theorem edgeDifferential_single (γ : D.Index n) :
    D.edgeDifferential n (Finsupp.single γ 1) =
      ∑ r, ((∑ s, if D.positionEquiv s < D.positionEquiv r then
          genHeight n (D.kind s) (γ s) else 0).negOnePow : ℤ) •
        ∑ h, Finsupp.single (Function.update γ r h) (ClosureDatum.edgeMatrices n D r h (γ r)) := by
  let e := D.indexEquiv n
  have hE : D.edgeDifferential n (Finsupp.single γ 1) =
      Finsupp.mapDomain e.symm (pieceE (D.tensorProduct n) (Finsupp.single (e γ) 1)) := by
    rw [MarkedCode.edgeDifferential, Finsupp.linearCombination_single, one_smul, pieceE_single]
    exact Finsupp.mapDomain_comp
  rw [hE, show e γ = _ from indexEquiv_eq D n γ]
  refine (congrArg (Finsupp.mapDomain e.symm) ((piece_transport
    (congrArg complex.Piece.tensorList (D.pieces_eq n).symm) _).2.1)).trans ?_
  rw [(tensor_ofFn_coordinates (fun i => D.factor n (D.positionEquiv.symm i)) _).2.1,
    ← D.positionEquiv.symm.sum_comp]
  rw [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]
  refine congrArg₂ (fun (a : ℤ) b => a • b) (congrArg (fun a => (Int.negOnePow a : ℤ)) ?_) ?_
  · rw [← sum_lt_positionEquiv D (fun s => genHeight n (D.kind s) (γ s)), Equiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun j _ => (factor_coordinates D n _ _).2.2.1
  · rw [(factor_coordinates D n _ _).2.1]
    exact mapDomain_indexEquiv_symm D n γ i _

variable {D n}

/-- An operator that changes one choice at a time, on a basis element. -/
theorem changeChain_single (ρ : ZMod 2 × ZMod 2)
    (M : ∀ r : D.Position, FactorGen n (D.kind r) → FactorGen n (D.kind r) →
      MvPolynomial D.Mark ℚ) (γ : D.Index n) (x : MvPolynomial D.Mark ℚ) :
    changeChain ρ M (Finsupp.single γ x) =
      ∑ r, passingSign (placeOrder D.positionEquiv) (fun r => bidegree n (D.kind r)) ρ r γ •
        ∑ h, Finsupp.single (Function.update γ r h) (M r h (γ r) * x) := by
  refine DFunLike.coe_injective ?_
  rw [changeChain_apply, Finsupp.single_eq_pi_single, changeOne_single fun r γ b =>
    passingSign_update (isOrder_placeOrder _) _ ρ r γ b, Finsupp.coe_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finsupp.coe_smul, Finsupp.coe_finsetSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finsupp.single_eq_pi_single, ← Pi.single_smul]
  rfl

variable (D n)

/-- The differential of the factorizations changes one choice at a time. -/
theorem factorDifferential_eq_changeChain :
    D.factorDifferential n = changeChain (1, 0) (ClosureDatum.factorMatrices n D) := by
  refine Finsupp.lhom_ext' fun γ => LinearMap.ext_ring ?_
  refine (factorDifferential_single D n γ).trans (Eq.trans ?_ (changeChain_single _ _ _ _).symm)
  refine Finset.sum_congr rfl fun r _ => congrArg₂ (fun (a : ℤ) b => a • b) ?_ ?_
  · rw [passingSign, koszul, fst_sum_placeOrder]
    simp only [one_mul, zero_mul, add_zero]
  · simp only [mul_one]

/-- The differential of the complex changes one choice at a time. -/
theorem edgeDifferential_eq_changeChain :
    D.edgeDifferential n = changeChain (0, 1) (ClosureDatum.edgeMatrices n D) := by
  refine Finsupp.lhom_ext' fun γ => LinearMap.ext_ring ?_
  refine (edgeDifferential_single D n γ).trans (Eq.trans ?_ (changeChain_single _ _ _ _).symm)
  refine Finset.sum_congr rfl fun r _ => congrArg₂ (fun (a : ℤ) b => a • b) ?_ ?_
  · rw [passingSign, koszul, snd_sum_placeOrder, ← paritySign_intCast]
    simp only [one_mul, zero_mul, zero_add]
  · simp only [mul_one]

/-- The exchange of two basis elements of a factor changes one choice. -/
theorem replaceGen_eq_changeChain (r : D.Position) (x y : FactorGen n (D.kind r)) :
    D.replaceGen n r x y = changeChain (bidegree n (D.kind r) x + bidegree n (D.kind r) y)
      (unitMatrix (G := fun r : D.Position => FactorGen n (D.kind r)) r x y) := by
  refine Finsupp.lhom_ext' fun γ => LinearMap.ext_ring ?_
  refine Eq.trans ?_ (changeChain_single _ _ _ _).symm
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  rw [one_smul]
  refine Eq.trans ?_ (Finset.sum_eq_single r ?_ fun h => absurd (Finset.mem_univ r) h).symm
  · by_cases h : γ r = x
    · rw [if_pos h]
      refine Eq.trans ?_ (congrArg _ (Finset.sum_eq_single y ?_
        fun h => absurd (Finset.mem_univ y) h).symm)
      · refine congrArg₂ (fun (a : ℤ) b => a • b) ?_ ?_
        · rw [passingSign, koszul, fst_sum_placeOrder, snd_sum_placeOrder,
            KhovanovRozansky.DiscMatching.paritySign_add, ← paritySign_intCast]
          refine congrArg₂ (· * ·) rfl (congrArg paritySign ?_)
          have h₁ : ∀ x y : ZMod 2, x - y = y + x := by decide
          rw [Int.cast_mul, Int.cast_sub, h₁]
          rfl
        · rw [unitMatrix, Function.update_self, if_pos ⟨rfl, h⟩, mul_one]
      · intro z _ hz
        rw [unitMatrix, Function.update_self, if_neg fun e => hz e.1, zero_mul,
          Finsupp.single_zero]
    · rw [if_neg h]
      refine (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ => ?_)).symm
      rw [unitMatrix, Function.update_self, if_neg fun e => h e.2, zero_mul, Finsupp.single_zero]
  · intro s _ hs
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ => ?_)
    rw [unitMatrix, Function.update_of_ne hs]
    exact (congrArg _ (zero_mul _)).trans (Finsupp.single_zero _)

/-- The degrees of a chain are told by the choices and the monomials in it. -/
theorem hasTridegree_iff {n : ℕ} {D : MarkedCode ε} {p : ZMod 2} {i j : ℤ} {v : D.Chain n} :
    D.HasTridegree n p i j v ↔ ∀ γ, ∀ u ∈ (v γ).support,
      ∑ r, genParity n (D.kind r) (γ r) = p ∧ ∑ r, genHeight n (D.kind r) (γ r) = i ∧
        ∑ r, genDeg n (D.kind r) (γ r) + 2 * (u.degree : ℕ) = j := by
  refine forall_congr' fun γ => forall_congr' fun u => forall_congr' fun _ => ?_
  obtain ⟨h₁, h₂, h₃⟩ := degrees_indexEquiv D n γ
  rw [← h₁, ← h₂, ← h₃]
  rfl

end FurtherTheorems.TangleCobordism
