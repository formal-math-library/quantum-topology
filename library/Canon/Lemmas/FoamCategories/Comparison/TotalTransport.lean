/-
Transport of the homology of the complex of a diagram.
-/
import Canon.FoamCategories.ColouredHomology
import Canon.Lemmas.FoamCategories.Comparison.GradedFree
import Canon.Lemmas.FoamCategories.Comparison.PieceHomology

/-!
# Transport of the homology of a tensor product of factors

A homogeneous map between the tensor products of two families of factors that commutes with both
differentials, is surjective, lifts cycles and reflects boundaries keeps the homology in every
parity and degree.

* `FoamCat.ColouredKR.IsTotalComplex`: the factorizations have potential `0` and are homogeneous,
  and `δ` keeps cycles.
* `FoamCat.ColouredKR.transfer_totalHomology`: the transport.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k σ τ : Type} [CommRing k] {m m' : ℕ} (F : Fin m → Factor k σ)

/-- The parity and the homological degree of a basis element of a tensor product. -/
def totalLabel (g : ∀ i, (F i).Gen) : ZMod 2 × ℤ :=
  (∑ l, (F l).parity (g l), ∑ l, (F l).homDegree (g l))

/-- The quantum degree of a basis element of a tensor product. -/
def totalDegree (g : ∀ i, (F i).Gen) : ℤ :=
  ∑ l, (F l).qDegree (g l)

/-- The pieces of a tensor product are those of a graded free module. -/
theorem totalPiece_eq (wt : σ → ℤ) (ε : ZMod 2) (i j : ℤ) :
    totalPiece F wt ε i j = gradedPiece wt (totalLabel F) (totalDegree F) (ε, i) j := by
  ext x
  exact forall_congr' fun g => and_congr_left' <| imp_congr_left
    (by simp only [totalLabel, ne_eq, Prod.ext_iff])

/-- The differential of the factorizations squares to zero and has degree `γ`, and that of the
complexes keeps its cycles. -/
structure IsTotalComplex (wt : σ → ℤ) (γ : ℤ) : Prop where
  /-- The potential is zero. -/
  sq : ∀ x, totalD F (totalD F x) = 0
  /-- `δ` keeps cycles. -/
  cycle : ∀ x, totalD F x = 0 → totalD F (totalDelta F x) = 0
  /-- The differential of the factorizations is homogeneous. -/
  piece : ∀ ε i j, ∀ x ∈ totalPiece F wt ε i j, totalD F x ∈ totalPiece F wt (ε + 1) i (j + γ)

variable {F} {F' : Fin m' → Factor k τ} {wt : σ → ℤ} {wt' : τ → ℤ} {γ : ℤ}

/-- **A homogeneous surjective map that commutes with both differentials, lifts cycles and
reflects boundaries keeps the homology.** -/
theorem transfer_totalHomology (h : IsTotalComplex F wt γ) (π : Total F →ₗ[k] Total F')
    (hd : ∀ x, π (totalD F x) = totalD F' (π x))
    (hδ : ∀ x, π (totalDelta F x) = totalDelta F' (π x))
    (hpiece : ∀ ε i j, ∀ x ∈ totalPiece F wt ε i j, π x ∈ totalPiece F' wt' ε i j)
    (hsurj : Function.Surjective π)
    (hlift : ∀ y, totalD F' y = 0 → ∃ x, totalD F x = 0 ∧ π x = y)
    (hreflect : ∀ x, totalD F x = 0 → π x ∈ LinearMap.range (totalD F') →
      x ∈ LinearMap.range (totalD F)) :
    IsTotalComplex F' wt' γ ∧
      ∀ ε i j, Nonempty (totalHomology F wt ε i j ≃ₗ[k] totalHomology F' wt' ε i j) := by
  classical
  let P : ZMod 2 × ℤ → ℤ → Total F →ₗ[k] Total F :=
    gradedProjection wt (totalLabel F) (totalDegree F)
  have hproj : ∀ ε i j x, π (P (ε, i) j x) =
      gradedProjection wt' (totalLabel F') (totalDegree F') (ε, i) j (π x) := fun ε i j x => by
    have e := gradedProjection_map (T := π) (f := id) (γ := 0) Function.injective_id
      (fun a j' y hy => by
        rw [add_zero, id, ← Prod.mk.eta (p := a), ← totalPiece_eq]
        exact hpiece a.1 a.2 j' y (by rwa [totalPiece_eq])) (ε, i) j x
    rwa [add_zero, id, eq_comm] at e
  have hdproj : ∀ ε i j x, totalD F x = 0 → totalD F (P (ε, i) j x) = 0 := fun ε i j x hx => by
    have e := gradedProjection_map (T := (totalD F).restrictScalars k)
      (f := fun a : ZMod 2 × ℤ => (a.1 + 1, a.2)) (γ := γ)
      (fun a b e => by simpa [Prod.ext_iff] using e)
      (fun a j' y hy => by
        rw [← totalPiece_eq]
        exact h.piece a.1 a.2 j' y (by rwa [totalPiece_eq])) (ε, i) j x
    rw [LinearMap.restrictScalars_apply, hx, map_zero] at e
    exact e.symm
  have hlift' : ∀ ε i j, ∀ y ∈ totalPiece F' wt' ε i j, totalD F' y = 0 →
      ∃ x ∈ totalPiece F wt ε i j, totalD F x = 0 ∧ π x = y := fun ε i j y hy hy0 => by
    obtain ⟨x, hx, rfl⟩ := hlift y hy0
    refine ⟨P (ε, i) j x, ?_, hdproj ε i j x hx, ?_⟩
    · rw [totalPiece_eq]
      exact gradedProjection_mem _ _ _
    · rw [hproj, gradedProjection_of_mem (a' := (ε, i)) (j' := j) (by rwa [← totalPiece_eq]),
        if_pos ⟨rfl, rfl⟩]
  refine ⟨⟨fun y => ?_, fun y hy => ?_, fun ε i j y hy => ?_⟩, fun ε i j => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    rw [← hd, ← hd, h.sq, map_zero]
  · obtain ⟨x, hx, rfl⟩ := hlift y hy
    rw [← hδ, ← hd, h.cycle x hx, map_zero]
  · obtain ⟨x, rfl⟩ := hsurj y
    have hfix : gradedProjection wt' (totalLabel F') (totalDegree F') (ε, i) j (π x) = π x := by
      rw [totalPiece_eq] at hy
      rw [gradedProjection_of_mem hy, if_pos ⟨rfl, rfl⟩]
    have e : π (P (ε, i) j x) = π x := (hproj ε i j x).trans hfix
    rw [← e, ← hd]
    refine hpiece _ _ _ _ (h.piece ε i j _ ?_)
    rw [totalPiece_eq]
    exact gradedProjection_mem _ _ _
  · exact nonempty_cycleHomologyEquiv π hd hδ (hpiece ε i j) (hpiece ε (i - 1) j) h.cycle
      (hlift' ε i j) (hlift' ε (i - 1) j) fun x hx hπ => hreflect x hx hπ

/-- A bijective homogeneous map that commutes with both differentials keeps the homology. -/
theorem transfer_totalHomology_bijective (h : IsTotalComplex F wt γ)
    (π : Total F →ₗ[k] Total F') (hd : ∀ x, π (totalD F x) = totalD F' (π x))
    (hδ : ∀ x, π (totalDelta F x) = totalDelta F' (π x))
    (hpiece : ∀ ε i j, ∀ x ∈ totalPiece F wt ε i j, π x ∈ totalPiece F' wt' ε i j)
    (hπ : Function.Bijective π) :
    IsTotalComplex F' wt' γ ∧
      ∀ ε i j, Nonempty (totalHomology F wt ε i j ≃ₗ[k] totalHomology F' wt' ε i j) := by
  refine transfer_totalHomology h π hd hδ hpiece hπ.surjective (fun y hy => ?_) fun x _ hx => ?_
  · obtain ⟨x, rfl⟩ := hπ.surjective y
    exact ⟨x, hπ.injective (by rw [hd, hy, map_zero]), rfl⟩
  · obtain ⟨z, hz⟩ := hx
    obtain ⟨u, rfl⟩ := hπ.surjective z
    exact ⟨u, hπ.injective (by rw [hd, hz])⟩

end FoamCat.ColouredKR
