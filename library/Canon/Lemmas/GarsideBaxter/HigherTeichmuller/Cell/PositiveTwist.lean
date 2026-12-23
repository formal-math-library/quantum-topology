/-
A positive representation is conjugate to that of its coordinates.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.GapPoint
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.MarkedTuples
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.TwistSign

/-!
# A positive representation is that of its coordinates

In the developed polygon of the coordinates the image of the first letter exchanges the attracting
and repelling flags of the two monodromies, so it is a positive twist, and the representation is
conjugate to that of the point of the cell.

## Main statements

* `GarsideBaxter.HigherTeichmuller.IsPositiveMapOf.exists_conj_cellHom`: the statement.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ} {M : PolygonModel r} {σ : CellGroup r →* RealPGL m}
  {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}

/-- A translate of a positive tuple is positive. -/
theorem isPositiveTuple_translate {n : ℕ} {F : Fin n → RealFlag m} (hF : IsPositiveTuple F)
    (A : PGL(m, ℝ)) {F' : Fin n → RealFlag m} (he : ∀ i, F' i = A • F i) : IsPositiveTuple F' := by
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective A
  obtain rfl : F' = fun i => g • F i := funext he
  exact IsPositiveTuple.smul hF g

/-- **A positive representation is conjugate to that of its coordinates**, and its twist is
positive. -/
theorem IsPositiveMapOf.exists_conj_cellHom (h : IsPositiveMapOf M.hol σ Ψ) (hm : 0 < m)
    {C : Set SL(2, ℝ)} (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : CellGroup r) (N : SL(2, ℝ)),
      (N : PSL(2, ℝ)) = M.hol γ ∧ N⁻¹ * e ∈ C)
    (htf : ∀ γ : CellGroup r, IsOfFinOrder γ → γ = 1) :
    (∃ d, IsTriangularClass
      (projFrame ![Ψ (M.vertex 0), Ψ (M.vertex 1), Ψ (M.vertex 2)] *
        (pglHom σ (startLoop r))⁻¹ *
        (projFrame ![Ψ (M.vertex 0), Ψ (M.vertex 1), Ψ (M.vertex 2)])⁻¹) d ∧
      Function.Injective d) ∧
    (∃ d, IsTriangularClass
      (projFrame ![Ψ (M.vertex (halfTurn r)), Ψ (M.vertex (halfTurn r + 1)), Ψ (M.vertex 0)] *
        (pglHom σ (halfLoop r))⁻¹ *
        (projFrame
          ![Ψ (M.vertex (halfTurn r)), Ψ (M.vertex (halfTurn r + 1)), Ψ (M.vertex 0)])⁻¹) d ∧
      Function.Injective d) ∧
    (∃ s : ℕ → ℝ, (∀ a, 0 < a → a < m → 0 < s a) ∧
      twistElement (Ψ ∘ M.vertex) (pglHom σ) = crossClass s) ∧
    ∃ A : PGL(m, ℝ), ∀ γ, pglHom σ γ = A * pglHom (cellHom
      (⟨⟨_, h.isGapPoint_readCoord hm hC hcov htf⟩,
        twistCoord (Ψ ∘ M.vertex) (pglHom σ)⟩ : CellParam r m)) γ * A⁻¹ := by
  have hx := h.isGapPoint_readCoord hm hC hcov htf
  obtain ⟨A, hG, hA⟩ := h.exists_smul_vertexFlag hm
  set x : CellCoord r m := readCoord (Ψ ∘ M.vertex) (pglHom σ)
  change ∀ j, A • vertexFlag x j = _ at hG
  change ∀ j, A * vertexMove x j * A⁻¹ = _ at hA
  obtain ⟨e0, eN⟩ := conj_loops hA
  set B := pglHom σ (PresentedGroup.of 0)
  have hG' : ∀ j, vertexFlag x j = A⁻¹ • Ψ (M.vertex j) := fun j =>
    eq_inv_smul_iff.2 (hG j)
  obtain ⟨hs0, hs1⟩ := h.isGenericTriple_marked
  have p0 := h.isPositiveTuple_start
  have pN := h.isPositiveTuple_half
  have pB := h.isPositiveTuple_letter
  obtain ⟨hB0, hB1⟩ := h.letter_smul
  obtain ⟨⟨-, f0⟩, -, fN⟩ := h.loop_smul
  obtain ⟨s, hs, hT⟩ := exists_eq_twistClass hm
    (F := vertexFlag x 0) (H := vertexFlag x 1) (E := vertexFlag x 2)
    (G := A⁻¹ • Ψ M.endStart) (F' := vertexFlag x (halfTurn r))
    (H' := vertexFlag x (halfTurn r + 1)) (E' := vertexFlag x 0) (G' := A⁻¹ • Ψ M.endHalf)
    (X := cycleMove x 0) (X' := cycleMove x (halfTurn r)) (A := A⁻¹ * B * A)
    (by rw [← devFrame_polygonSide_zero x hm]; exact isTriangularClass_monodromy x hm 0)
    (hx.strictMono_cycleDiagonal (Nat.mod_lt _ two_pos)).injective
    (by
      rw [← inv_inv (cycleMove x 0), ← e0, inv_smul_eq_iff, mul_smul, smul_inv_smul, mul_smul, f0])
    (isPositiveTuple_translate p0 A⁻¹ fun i => by fin_cases i <;> simp [hG'])
    (by rw [← devFrame_polygonSide_halfTurn x hm]; exact isTriangularClass_monodromy x hm _)
    (hx.strictMono_cycleDiagonal (Nat.mod_lt _ two_pos)).injective
    (by
      rw [← inv_inv (cycleMove x (halfTurn r)), ← eN, inv_smul_eq_iff, mul_smul, smul_inv_smul,
        mul_smul, fN])
    (isPositiveTuple_translate pN A⁻¹ fun i => by fin_cases i <;> simp [hG'])
    (by rw [mul_smul, hG, mul_smul, hB0])
    (by rw [mul_smul, smul_inv_smul, mul_smul, hB1, hG'])
    (isPositiveTuple_translate pB A⁻¹ fun i => by fin_cases i <;> simp [hG', mul_smul, B])
  rw [← devFrame_polygonSide_zero x hm, ← devFrame_polygonSide_halfTurn x hm] at hT
  have t0 : (![(Ψ ∘ M.vertex) 0, (Ψ ∘ M.vertex) 1, (Ψ ∘ M.vertex) 2] : Fin 3 → RealFlag m) =
      fun i => A • ![vertexFlag x 0, vertexFlag x 1, vertexFlag x 2] i := by
    funext i
    fin_cases i <;> exact (hG _).symm
  have tN : (![(Ψ ∘ M.vertex) (halfTurn r), (Ψ ∘ M.vertex) (halfTurn r + 1),
      (Ψ ∘ M.vertex) 0] : Fin 3 → RealFlag m) = fun i => A •
        ![vertexFlag x (halfTurn r), vertexFlag x (halfTurn r + 1), vertexFlag x 0] i := by
    funext i
    fin_cases i <;> exact (hG _).symm
  have g0 : IsGenericTriple ![vertexFlag x 0, vertexFlag x 1, vertexFlag x 2] := by
    convert isGenericTriple_smul hs0 A⁻¹ using 1
    funext i
    fin_cases i <;> exact hG' _
  have gN : IsGenericTriple
      ![vertexFlag x (halfTurn r), vertexFlag x (halfTurn r + 1), vertexFlag x 0] := by
    convert isGenericTriple_smul hs1 A⁻¹ using 1
    funext i
    fin_cases i <;> exact hG' _
  have P0 : projFrame ![Ψ (M.vertex 0), Ψ (M.vertex 1), Ψ (M.vertex 2)] =
      devFrame x (polygonSide 0) * A⁻¹ := by
    rw [devFrame_polygonSide_zero x hm, ← projFrame_translate g0 A hm, ← t0]
    rfl
  have PN : projFrame ![Ψ (M.vertex (halfTurn r)), Ψ (M.vertex (halfTurn r + 1)),
      Ψ (M.vertex 0)] = devFrame x (polygonSide (halfTurn r)) * A⁻¹ := by
    rw [devFrame_polygonSide_halfTurn x hm, ← projFrame_translate gN A hm, ← tN]
    rfl
  have X0 : (pglHom σ (startLoop r))⁻¹ = A * cycleMove x 0 * A⁻¹ := by
    rw [← inv_inv (cycleMove x 0), ← e0]; group
  have XN : (pglHom σ (halfLoop r))⁻¹ = A * cycleMove x (halfTurn r) * A⁻¹ := by
    rw [← inv_inv (cycleMove x (halfTurn r)), ← eN]; group
  -- the twist element
  have key : twistElement (Ψ ∘ M.vertex) (pglHom σ) = crossClass s := by
    have e : twistElement (Ψ ∘ M.vertex) (pglHom σ) =
        eigenFrame (devFrame x (polygonSide (halfTurn r))) (cycleMove x (halfTurn r)) *
          (A⁻¹ * B * A) * (eigenFrame (devFrame x (polygonSide 0)) (cycleMove x 0))⁻¹ := by
      rw [twistElement]
      simp only [Function.comp_apply]
      rw [P0, PN, X0, XN, eigenFrame_translate, eigenFrame_translate]
      group
      rfl
    rw [e, hT, twistClass]
    group
  have htri : ∀ (P X : PGL(m, ℝ)) (d : Fin m → ℝ),
      IsTriangularClass (P * X * P⁻¹) d →
        IsTriangularClass (P * A⁻¹ * (A * X * A⁻¹) * (P * A⁻¹)⁻¹) d := fun P X d h' => by
    rwa [show P * A⁻¹ * (A * X * A⁻¹) * (P * A⁻¹)⁻¹ = P * X * P⁻¹ by group]
  refine ⟨⟨cycleDiagonal x (((0 : Fin (4 * r + 6)) : ℕ) % 2), ?_,
      (hx.strictMono_cycleDiagonal (Nat.mod_lt _ two_pos)).injective⟩,
    ⟨cycleDiagonal x ((halfTurn r : ℕ) % 2), ?_,
      (hx.strictMono_cycleDiagonal (Nat.mod_lt _ two_pos)).injective⟩, ⟨s, hs, key⟩, A,
    fun γ => ?_⟩
  · rw [P0, X0]
    exact htri _ _ _ (isTriangularClass_monodromy x hm 0)
  · rw [PN, XN]
    exact htri _ _ _ (isTriangularClass_monodromy x hm (halfTurn r))
  have hval : ∀ a, 0 < a → a < m →
      s a = twistValue (twistCoord (Ψ ∘ M.vertex) (pglHom σ)) a := fun a ha ham => by
    obtain ⟨k, rfl⟩ : ∃ k : Fin (m - 1), (k : ℕ) + 1 = a :=
      ⟨⟨a - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt ha) ham⟩, Nat.sub_add_cancel ha⟩
    rw [twistValue_succ, twistCoord, key,
      antiRatio_crossClass (fun b hb hbm => (hs b hb hbm).ne') ha ham, Real.exp_log (hs _ ha ham)]
  suffices e : pglHom σ = (MulAut.conj A).toMonoidHom.comp (pglHom (cellHom
      (⟨⟨x, hx⟩, twistCoord (Ψ ∘ M.vertex) (pglHom σ)⟩ : CellParam r m))) from
    DFunLike.congr_fun e γ
  refine PresentedGroup.ext fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Eq.trans ?_ (congrArg (fun z : PGL(m, ℝ) => A * z * A⁻¹) (cellHom_of _ _).symm)
    show B = A * cellTwist x (twistCoord (Ψ ∘ M.vertex) (pglHom σ)) * A⁻¹
    have e : cellTwist x (twistCoord (Ψ ∘ M.vertex) (pglHom σ)) = A⁻¹ * B * A := by
      rw [hT, cellTwist, twistClass, twistClass, crossClass_congr hval]
    rw [e]
    group
  · refine Eq.trans ?_ (congrArg (fun z : PGL(m, ℝ) => A * z * A⁻¹) (cellHom_of _ _).symm)
    show pglHom σ _ = A * cellLetter x (twistCoord (Ψ ∘ M.vertex) (pglHom σ)) i.succ * A⁻¹
    rw [cellLetter_succ, ← conj_of_succ hA]
    group

end GarsideBaxter.HigherTeichmuller
