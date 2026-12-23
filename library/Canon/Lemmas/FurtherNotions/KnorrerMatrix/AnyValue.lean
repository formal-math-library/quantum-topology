import Canon.Lemmas.StatementNotions.OblomkovRozansky.MatrixStabilisation

/-!
# The values of the Knörrer functor on all Koszul matrices of the unit and of the crossings

The weights of the generators and the corrections of a factorization on the reduced space with the
rows of the unit or of a crossing do not matter: the Knörrer functor takes all of them to the same
object, up to homotopy.

## Main results

* `FurtherNotions.KnorrerMatrix.nonempty_unit_value_iso`: the unit.
* `FurtherNotions.KnorrerMatrix.nonempty_crossing_value_iso`: the crossings.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherNotions.KnorrerMatrix

/-- The weight of a generator is that of its equation. -/
theorem weight_eq_of_row {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {X : MixedFactorization S F} {ι : Type}
    [LinearOrder ι] {e : Module.Basis (Finset ι) ℂ X.carrier} {w₀ : StrongGroup G n ℓ → ℂˣ}
    {w : ι → StrongGroup G n ℓ → ℂˣ}
    (he : ∀ h A, X.rep h (e A) = ((w₀ (strongProj G n ℓ h) *
      ∏ k ∈ A, w k (strongProj G n ℓ h) : ℂˣ) : ℂ) • e A) {row col : ι → S.Point → ℂ}
    (hd : ∀ z A A', e.repr (X.diff ∅ z (e A)) A' = koszulCoeff row z A A' + koszulCoeff col z A' A)
    {k : ι} {θ : StrongGroup G n ℓ →* ℂˣ}
    (hθ : S.HasWeight (muCharacter G n ℓ * θ⁻¹) (row k)) {z : S.Point} (hz : row k z ≠ 0)
    (s : StrongGroup G n ℓ) : w k s = θ s := by
  have hrow : ∀ z, e.repr (X.diff ∅ z (e {k})) ∅ = row k z := fun z => by
    rw [hd]
    simp [koszulCoeff]
  have hρ : ∀ v, e.repr (X.rep (strongIncl G n ℓ s) v) ∅ = (w₀ s : ℂ) * e.repr v ∅ :=
    LinearMap.congr_fun (f := e.coord ∅ ∘ₗ X.rep (strongIncl G n ℓ s))
      (g := (w₀ s : ℂ) • e.coord ∅) (e.ext fun A => by
        rcases eq_or_ne A ∅ with rfl | hA
        · simp [he, strongProj_strongIncl]
        · simp [he, hA])
  have h := congrArg (fun v => e.repr v ∅) (X.homogeneous.equivariant s ∅ z (e {k}))
  simp only [he, strongProj_strongIncl, map_smul, Finsupp.smul_apply, smul_eq_mul, hρ, hrow,
    Finset.prod_singleton] at h
  rw [hθ, monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, one_mul, zpow_one,
    MonoidHom.mul_apply, muCharacter_apply, MonoidHom.inv_apply] at h
  refine eq_of_mul_inv_eq_one (Units.ext (mul_left_cancel₀ (mul_ne_zero
    (mul_ne_zero (w₀ s).ne_zero s.2.2.2.ne_zero) hz) ?_))
  push_cast at h ⊢
  linear_combination h

variable {n : ℕ} {K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
  {a b β : Root n 1 → (reducedSpace n).Point → ℂ} {w : Root n 1 → StrongGroup Unit n 2 → ℂˣ}

/-- The value of the Knörrer functor on a factorization presented by a Koszul matrix.  The rows in
`R` have their equation in the first column, and the equations are restrictions of functions on
`𝒳_2`. -/
theorem exists_value_of_presentation (P : KoszulPresentation a b (weightAction w) K)
    {R : Finset (Root n 1)} {row : Root n 2 → (configurationSpace n 2).Point → ℂ}
    {χ : Root n 2 → StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    (hR : ∀ k, (if k ∈ R then a k else b k) = onSlice (row (k.moveTo 1)))
    (hrow : ∀ a : Root n 1, row (a.moveTo 0) = unitRow (a.moveTo 0))
    (hext : ∀ (a : Root n 1) z, row (a.moveTo 1) (sliceZero (reducedPart z)) = row (a.moveTo 1) z)
    (hchar : ∀ a : Root n 1, χ (a.moveTo 0) = unitRowCharacter (a.moveTo 0))
    (hmem : ∀ a g, χ a (g, 1, 1) = 1) (hμ : ∀ a μ, χ a (scalingElement n 2 μ) = μ)
    (hweight : ∀ a, (configurationSpace n 2).HasWeight (muCharacter _ n 2 * (χ a)⁻¹) (row a))
    {z : (reducedSpace n).Point} (hz : ∀ a : Root n 1, onSlice (row (a.moveTo 1)) z ≠ 0) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty ((knorrerFunctor n).obj ((Quotient.functor _).obj K) ≅
        (Quotient.functor _).obj X) ∧
      IsKoszulStabilisation row (fun k s => χ k s) (fun s => (∏ k ∈ R, (χ (k.moveTo 1))⁻¹) s)
        R.card X := by
  obtain ⟨e, -, he, hs, hd, -⟩ := P.exists_basis R
  simp only [hR] at hd
  have hw : ∀ k s, (if k ∈ R then w k else (w k)⁻¹) s = χ (k.moveTo 1) (sliceStrong n s) :=
    fun k => weight_eq_of_row (X := K) (e := e) (w₀ := fun s => ∏ k ∈ R, (w k s)⁻¹)
      (w := fun k => if k ∈ R then w k else (w k)⁻¹) he hd
      (θ := (χ (k.moveTo 1)).comp (sliceStrong n)) (hasWeight_onSlice (hweight _)) (hz k)
  have hw₀ : ∀ s, ∏ k ∈ R, (w k s)⁻¹ = (∏ k ∈ R, (χ (k.moveTo 1))⁻¹) (sliceStrong n s) :=
    fun s => by
      rw [MonoidHom.finsetProd_apply]
      exact Finset.prod_congr rfl fun k hk => by rw [MonoidHom.inv_apply, ← hw, if_pos hk]
  obtain ⟨X, hX, b, hb, hbs, hbd, hbT⟩ := exists_value_of_basis (E := K) (e := e) (χ := χ)
    (χ₀ := ∏ k ∈ R, (χ (k.moveTo 1))⁻¹) (fun h A => by simp only [he, hw, hw₀]) hs hd hrow hext
    hchar hmem (fun g => by simp [MonoidHom.finsetProd_apply, hmem]) hμ
  exact ⟨X, hX, isKoszulStabilisation_of_basis (w := fun k s => χ k s)
    (w₀ := fun s => (∏ k ∈ R, (χ (k.moveTo 1))⁻¹) s) hb hbs hbd hbT⟩

/-- A point of the reduced space at which no equation of the unit or of a crossing is zero. -/
theorem exists_reducedPoint (n : ℕ) : ∃ z : ReducedPoint n, (∀ i j, i ≤ j → z.g.val j i = 1) ∧
    ∀ i j, z.X i j = if i < j then 1 else 0 := by
  let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j i => if i ≤ j then 1 else 0
  have hL : L.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular L fun j i (h : j < i) => if_neg h.not_ge]
    simp [L]
  exact ⟨.mk (Matrix.of fun i j => if i < j then 1 else 0) (.mkOfDetNeZero L hL) 0
    (fun i j h => if_neg (not_lt_of_gt h)) fun _ _ _ => rfl, fun i j h => if_pos h, fun _ _ => rfl⟩

/-- The Knörrer functor takes each factorization with the rows `[g_ji | β]` to the unit, shifted by
`q^(n(n-1))`. -/
theorem nonempty_unit_value_iso
    (P : KoszulPresentation (fun k (z : ReducedPoint n) => z.g.val k.col k.row) β
      (weightAction w) K) :
    Nonempty ((knorrerFunctor n).obj ((Quotient.functor _).obj K) ≅ (Quotient.functor _).obj
      ((characterTwist ((scaleCharacter _ n 2 ^ (n * (n - 1))).comp (strongProj _ n 2))
        (pow_mem scaleCharacter_mem _).2.1).obj (unitMatrixFactorization n))) := by
  obtain ⟨z, hz, -⟩ := exists_reducedPoint n
  obtain ⟨X, ⟨i⟩, hX⟩ := exists_value_of_presentation P (R := Finset.univ) (row := unitRow)
    (χ := unitRowCharacter) (fun k => (if_pos (Finset.mem_univ k)).trans
      (_root_.funext fun r => (onSlice_unitRow k r).symm))
    (fun _ => rfl) (fun a z => congrFun (congrFun (transition_reducedPart z) a.col) a.row)
    (fun _ => rfl) (fun a => (unitRowCharacter_mem a).1)
    (fun a μ => (congrFun (coe_unitRowCharacter a) _).trans (unitRowWeight_scalingElement a μ))
    hasWeight_unitRow (z := z)
    fun a => ((onSlice_unitRow a z).trans (hz _ _ a.row_lt_col.le)).trans_ne one_ne_zero
  have hχ : scaleCharacter (GL (Fin n) ℂ) n 2 ^ (n * (n - 1)) ∈
    regularCharacters (regularFunctions (Fin n) ℂ) n 2 := pow_mem scaleCharacter_mem _
  have hU : IsKoszulStabilisation unitRow unitRowWeight (fun s => unitBottomCharacter n s)
    (lowerCount n) (unitMatrixFactorization n) := by
    rw [coe_unitBottomCharacter]
    exact isUnitFactorization_unitMatrixFactorization n
  simp only [coe_unitRowCharacter, prod_unitRowCharacter_inv, Finset.card_univ, card_root_one] at hX
  obtain ⟨j⟩ := nonempty_iso_of_unitRow (mul_mem unitBottomCharacter_mem hχ).1
    (prod_mem fun a _ => diagonalCharacter_mem a.row :
      _ ∈ regularCharacters (regularFunctions (Fin n) ℂ) n 2).1
    (prod_mem fun a _ => diagonalCharacter_mem_unitLocus _)
    (isKoszulStabilisation_characterTwist hχ hU) hX
  exact ⟨i ≪≫ j⟩

/-- The Knörrer functor takes each factorization with the rows of a crossing, that of the two
strands being `[g_ji y_ij / Δ | g_ii (x_ii - x_jj) + g_ji x_ij]`, to the positive crossing, with a
shift. -/
theorem nonempty_crossing_value_iso (i : Fin (n - 1))
    (P : KoszulPresentation
      (fun k (z : ReducedPoint n) => if k.row = leftStrand i ∧ k.col = rightStrand i then
          z.g.val (rightStrand i) (leftStrand i) * z.Y (leftStrand i) (rightStrand i) *
            ((z.g⁻¹).val (leftStrand i) (leftStrand i) *
                (z.g⁻¹).val (rightStrand i) (rightStrand i) -
              (z.g⁻¹).val (leftStrand i) (rightStrand i) *
                (z.g⁻¹).val (rightStrand i) (leftStrand i))
        else z.g.val k.col k.row)
      (fun k (z : ReducedPoint n) => if k.row = leftStrand i ∧ k.col = rightStrand i then
          z.g.val (leftStrand i) (leftStrand i) *
              (z.X (leftStrand i) (leftStrand i) - z.X (rightStrand i) (rightStrand i)) +
            z.g.val (rightStrand i) (leftStrand i) * z.X (leftStrand i) (rightStrand i)
        else β k z) (weightAction w) K) :
    Nonempty ((knorrerFunctor n).obj ((Quotient.functor _).obj K) ≅ (Quotient.functor _).obj
      ((characterTwist ((scaleCharacter _ n 2 ^ (n * (n - 1) + 1) * muCharacter _ n 2).comp
        (strongProj _ n 2)) (mul_mem (pow_mem scaleCharacter_mem _) muCharacter_mem).2.1).obj
          (positiveCrossingFactorization i))) := by
  obtain ⟨z, hz, hz'⟩ := exists_reducedPoint n
  have hlt := leftStrand_lt_rightStrand i
  let c : Root n 1 := ⟨0, leftStrand i, rightStrand i, hlt⟩
  have hc : ∀ k : Root n 1, k.moveTo 1 = crossingRoot i ↔ k = c := fun k =>
    ⟨fun h => Root.ext' (Subsingleton.elim _ _) (moveTo_eq_crossingRoot.1 h).1
      (moveTo_eq_crossingRoot.1 h).2, fun h => h ▸ rfl⟩
  have h0 : ∀ a : Root n 1, a.moveTo 0 ≠ crossingRoot i := fun a e =>
    zero_ne_one (α := Fin 2) (congrArg Root.copy e)
  obtain ⟨X, ⟨j⟩, hX⟩ := exists_value_of_presentation P (R := Finset.univ.erase c)
    (row := crossingRow i) (χ := crossingRowCharacter i) (by
      intro k
      by_cases h : k.moveTo 1 = crossingRoot i
      · exact (if_neg fun e => Finset.ne_of_mem_erase e ((hc k).1 h)).trans (_root_.funext fun r =>
          (if_pos (moveTo_eq_crossingRoot.1 h)).trans ((onSlice_crossingRow i r).symm.trans
            (congrArg (fun b => onSlice (crossingRow i b) r) h.symm)))
      · exact (if_pos (Finset.mem_erase.2 ⟨mt (hc k).2 h, Finset.mem_univ k⟩)).trans
          (_root_.funext fun r => (if_neg (mt moveTo_eq_crossingRoot.2 h)).trans
            (onSlice_crossingRow_of_ne h r).symm))
    (fun a => crossingRow_of_ne i (h0 a)) (crossingRow_reducedPart i) (fun a => if_neg (h0 a))
    (fun a => (crossingRowCharacter_mem i a).1) (fun a μ =>
      (congrFun (coe_crossingRowCharacter i a) _).trans (crossingRowWeight_scalingElement i a μ))
    (hasWeight_crossingRow i) (z := z) (by
      intro a
      by_cases h : a.moveTo 1 = crossingRoot i
      · refine ((congrArg (fun b => onSlice (crossingRow i b) z) h).trans
          (onSlice_crossingRow i z)).trans_ne ?_
        simp [hz', hz _ _ hlt.le, hlt]
      · exact ((onSlice_crossingRow_of_ne h z).trans
          (hz _ _ a.row_lt_col.le)).trans_ne one_ne_zero)
  have hχ : scaleCharacter (GL (Fin n) ℂ) n 2 ^ (n * (n - 1) + 1) * muCharacter _ n 2 ∈
    regularCharacters (regularFunctions (Fin n) ℂ) n 2 :=
    mul_mem (pow_mem scaleCharacter_mem _) muCharacter_mem
  have hcard := Finset.card_erase_add_one (Finset.mem_univ c)
  rw [Finset.card_univ, card_root_one] at hcard
  have hN : IsKoszulStabilisation (crossingRow i) (crossingRowWeight i)
      (fun s => positiveBottomCharacter i s) (Finset.univ.erase c).card
      (positiveCrossingFactorization i) := by
    rw [coe_positiveBottomCharacter]
    obtain ⟨e, he, hs, h⟩ := isPositiveCrossing_positiveCrossingFactorization i
    refine ⟨e, he, fun A => ?_, h⟩
    rw [hs, ← hcard]
    ring_nf
  simp only [coe_crossingRowCharacter, prod_crossingRowCharacter_inv i hc] at hX
  obtain ⟨m⟩ := nonempty_iso_of_crossingRow (mul_mem positiveBottomCharacter_mem hχ).1
    (mul_mem (prod_mem fun a _ => diagonalCharacter_mem a.row) (inv_mem (mul_mem
      (pow_mem (diagonalCharacter_mem _) 2) (diagonalCharacter_mem _))) :
        _ ∈ regularCharacters (regularFunctions (Fin n) ℂ) n 2).1
    (prod_row_mem_crossingLocus i) (isKoszulStabilisation_characterTwist hχ hN) hX
  exact ⟨j ≪≫ m⟩

end FurtherNotions.KnorrerMatrix
