/-
The signed operator algebra of a stabilization, for the counting operators of a stabilization next
to an `X`.
-/
import Canon.Lemmas.Grid.SignedStabilizationAlgebra
import Canon.Lemmas.Grid.SignedStabilizationBlock
import Canon.Lemmas.Grid.SignedStabilizationProjection
import Canon.Lemmas.Homology.MonomialDivision

/-!
# Stabilization next to an `X`: the operators with signs satisfy the operator algebra

Let `G'` arise from `G` by a stabilization next to an `X` (`Grid.Diagram.StabX`), with new column
`p`; let `S'` be signs of `G'` that can serve over the ring of coefficients
(`Grid.IsSignFunction`), and let the signs `S` of `G` be the restriction of the signs `S'`
along the insertion of the centre of the block (`Grid.IsSignRestriction`).  The signed
differentials of the two associated graded complexes, the signed operators of
`Canon.Lemmas.Grid.SignedColumnExpansion` for the column `p`, the variables of `p` and of the
column of the `O` of the split row, the generators through the centre of the block and the
others, the projection and the inclusion satisfy `Grid.SignedStabAlgebra`, and
`Grid.SignedStabOne` or `Grid.SignedStabTwo` according to the pattern of the block.
-/

namespace Grid

namespace Diagram

open MonomialGenerators

variable {n : ℕ} {k : Type*} [CommRing k] {G : Diagram n} {G' : Diagram (n + 1)}
  {j : Fin n} {p rO rX : Fin (n + 1)} {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}

/-- A chain on the states through the point that the projection kills is the difference of the
variable of the new column `p` and of the variable of the column `p.succAbove q`, applied to a
chain on the states through the point.  (On the states through the point, inclusion after
projection substitutes the variable of `p.succAbove q` for that of `p`, so this is the division
lemma `MonomialGenerators.exists_sub_substVar_eq`.) -/
theorem exists_eq_mulVar_sub_of_stabProj_eq_zero (p : Fin (n + 1)) (c j q : Fin n)
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k)
    (hz : z ∈ pointSubmodule k c.succ j.succ) (hE : stabProj k p c j q z = 0) :
    ∃ w ∈ pointSubmodule k c.succ j.succ,
      z = mulVar k (Equiv.Perm (Fin (n + 1))) p w -
        mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove q) w := by
  obtain ⟨u, hu, h⟩ := exists_sub_substVar_eq p (p.succAbove q)
    {x : Equiv.Perm (Fin (n + 1)) | x c.succ = j.succ} z hz
  rw [← stabEmbed_stabProj p c j q z hz, hE, map_zero, sub_zero] at h
  exact ⟨u, hu, h⟩

/-- The two columns, and the two rows, of the block are adjacent. -/
private theorem val_castSucc_add_one' (c : Fin n) : (c.castSucc : ℕ) + 1 = c.succ := by
  rw [Fin.val_castSucc, Fin.val_succ]

/-- The `X` and the `O` of the new column stand in the two rows of the block. -/
private theorem StabX.rows_new' (h : G.StabX G' j p rO rX) :
    (G'.X p = j.castSucc ∧ G'.O p = j.succ) ∨ (G'.X p = j.succ ∧ G'.O p = j.castSucc) := by
  rw [h.X_new, h.O_new]
  exact h.rows

/-- The `O` in the row of the `X` of the new column is the old `O` of the split row. -/
private theorem StabX.O_symm_X_new' (h : G.StabX G' j p rO rX) :
    G'.O.symm (G'.X p) = p.succAbove (G.O.symm j) := by
  rw [Equiv.symm_apply_eq, h.O_succAbove_symm, h.X_new]

/-- The part off the new lattice point of the signed rectangle count of `G'` on an included
chain: the rest is the included signed rectangle count of `G`. -/
theorem StabX.signedCountOp_stabEmbed_sub_mem (h : G.StabX G' j p rO rX)
    (hS : IsSignRestriction (G.X.symm j).succ j.succ S S')
    (u : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G'.signedCountOp k S' {p} 0 (stabEmbed k p (G.X.symm j) j u) -
        stabEmbed k p (G.X.symm j) j (G.signedCountOp k S ∅ 0 u) ∈
      pointComplement k (G.X.symm j).succ j.succ := by
  classical
  have hZ : ∀ i, p.succAbove i ∈ ({p} : Finset (Fin (n + 1))) ↔ i ∈ (∅ : Finset (Fin n)) := by
    intro i
    simp [Fin.succAbove_ne]
  rw [← filter_signedCountOp_stabEmbed h.rows (Equiv.apply_symm_apply G.X j) h.val_add_one_eq_or
    h.O_succAbove h.X_succAbove h.O_new h.X_new hS ∅ {p} hZ u]
  set w := G'.signedCountOp k S' {p} 0 (stabEmbed k p (G.X.symm j) j u) with hw
  have h1 : w - Finsupp.filter
      (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) =>
        g.1 (G.X.symm j).succ = j.succ) w =
      Finsupp.filter (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) =>
        ¬ g.1 (G.X.symm j).succ = j.succ) w := by
    rw [sub_eq_iff_eq_add']
    exact (Finsupp.filter_add_filter_not w _).symm
  rw [h1, pointComplement, Finsupp.mem_supported]
  intro g hg
  rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hg
  exact hg.2

/-- The common hypotheses of the signed operator algebra of a stabilization hold for a
stabilization next to an `X`, for signs of the stabilized diagram that can serve and their
restriction to the original diagram. -/
theorem StabX.signedStabAlgebra (h : G.StabX G' j p rO rX) (hS' : IsSignFunction k S')
    (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S') :
    SignedStabAlgebra (G.signedCountOp k S ∅ 0) (G'.signedCountOp k S' ∅ 0)
      (G'.signedCountOp k S' {p} 0) (G'.signedCountOpThrough k S' p 0)
      (G'.signedCountOp k S' {p} (Pi.single p 1))
      (G'.signedCountOpThrough k S' p (Pi.single p 1)) (mulVar k (Equiv.Perm (Fin (n + 1))) p)
      (mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove (G.O.symm j)))
      (pointSubmodule k (G.X.symm j).succ j.succ) (pointComplement k (G.X.symm j).succ j.succ)
      (stabProj k p (G.X.symm j) j (G.O.symm j)) (stabEmbed k p (G.X.symm j) j) where
  decomp := exists_add_of_point _ _
  disj := eq_zero_of_mem_point _ _
  d'_eq := fun z => LinearMap.congr_fun (G'.signedCountOp_empty_eq_add S' p 0) z
  d'_d' := fun z => by
    have h2 := LinearMap.congr_fun
      (G'.blockedBoundary_comp_blockedBoundary_of_isSignFunction k hS' ∅) z
    rwa [blockedBoundary_eq_signedCountOp] at h2
  H1_I := fun _ hi => signedCountOpThrough_single_eq_zero_of_supported_eq S'
    (val_castSucc_add_one' _) (val_castSucc_add_one' j) h.col h.rows_new' hi
  H1_N := fun n _ => signedCountOpThrough_single_mem_supported_ne S'
    (val_castSucc_add_one' _) (val_castSucc_add_one' j) h.col h.rows_new' n
  V1_I := mulVar_mem_pointSubmodule _ _ _
  V1_N := mulVar_mem_pointComplement _ _ _
  V2_I := mulVar_mem_pointSubmodule _ _ _
  V2_N := mulVar_mem_pointComplement _ _ _
  V1_D0 := fun z => LinearMap.congr_fun (G'.mulVar_comp_signedCountOp S' {p} 0 p) z
  V1_H0 := fun z => LinearMap.congr_fun (G'.mulVar_comp_signedCountOp S' {p} (Pi.single p 1) p) z
  V1_H1 := fun z =>
    LinearMap.congr_fun (G'.mulVar_comp_signedCountOpThrough S' p (Pi.single p 1) p) z
  V2_D0 := fun z => LinearMap.congr_fun (G'.mulVar_comp_signedCountOp S' {p} 0 _) z
  A3 := fun z => by
    have h3 := LinearMap.congr_fun (G'.signedCountOp_singleton_homotopy (k := k) hS' p) z
    rw [h.O_symm_X_new'] at h3
    exact h3
  A4 := fun z => LinearMap.congr_fun (G'.signedCountOpThrough_homotopy (k := k) hS' p) z
  E_N := stabProj_eq_zero_of_mem_pointComplement _ _ _ _
  s_I := stabEmbed_mem_pointSubmodule _ _ _
  E_s := stabProj_stabEmbed _ _ _ _
  E_V := fun z => by rw [stabProj_mulVar_new, stabProj_mulVar_succAbove]
  ker_E := exists_eq_mulVar_sub_of_stabProj_eq_zero _ _ _ _
  V_inj := fun z hz => by
    have hne : p ≠ p.succAbove (G.O.symm j) := (Fin.succAbove_ne p _).symm
    refine mulVar_sub_mulVar_injective (k := k) (σ := Equiv.Perm (Fin (n + 1))) hne ?_
    rw [LinearMap.sub_apply, hz, map_zero]
  E_D0 := h.stabProj_signedCountOp hSS'
  D0_s := h.signedCountOp_stabEmbed_sub_mem hSS'

/-- The hypotheses of the first pattern, with signs, hold when the block has the first
pattern. -/
theorem StabX.signedStabOne (h : G.StabX G' j p rO rX) (hB : G'.BlockOne p (G.X.symm j) j)
    (hS' : IsSignFunction k S') (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S') :
    SignedStabOne (G.signedCountOp k S ∅ 0) (G'.signedCountOp k S' ∅ 0)
      (G'.signedCountOp k S' {p} 0) (G'.signedCountOpThrough k S' p 0)
      (G'.signedCountOp k S' {p} (Pi.single p 1))
      (G'.signedCountOpThrough k S' p (Pi.single p 1)) (mulVar k (Equiv.Perm (Fin (n + 1))) p)
      (mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove (G.O.symm j)))
      (pointSubmodule k (G.X.symm j).succ j.succ) (pointComplement k (G.X.symm j).succ j.succ)
      (stabProj k p (G.X.symm j) j (G.O.symm j)) (stabEmbed k p (G.X.symm j) j) := by
  have hO : (p = (G.X.symm j).succ ∧ G'.O (G.X.symm j).succ = j.succ) ∨
      (p = (G.X.symm j).castSucc ∧ G'.O (G.X.symm j).castSucc = j.castSucc) := by
    obtain ⟨-, -, ⟨h1, h3⟩ | ⟨h1, h3⟩⟩ := hB
    · exact Or.inl ⟨h1, h1 ▸ h3⟩
    · exact Or.inr ⟨h1, h1 ▸ h3⟩
  exact
    { h.signedStabAlgebra hS' hSS' with
      D0_N := fun _ hn => signedCountOp_zero_mem_supported_ne S' (val_castSucc_add_one' _)
        (val_castSucc_add_one' j) hB.1 hB.2.1 hn
      D1_I := fun i _ => signedCountOpThrough_zero_mem_supported_ne S' (val_castSucc_add_one' _)
        (val_castSucc_add_one' j) hB.1 hB.2.1 hO i
      D1_N := fun _ hn => signedCountOpThrough_zero_eq_zero_of_supported_ne S'
        (val_castSucc_add_one' _) (val_castSucc_add_one' j) hB.1 hB.2.1 hO hn
      H0_I := fun _ hi => signedCountOp_single_eq_zero_of_supported_eq S' (val_castSucc_add_one' _)
        (val_castSucc_add_one' j) hB.1 hB.2.1 h.col hi
      A2 := fun z => LinearMap.congr_fun
        (G'.signedCountOp_comp_signedCountOpThrough_add (k := k) hS' p) z }

/-- The hypotheses of the second pattern, with signs, hold when the block has the second
pattern. -/
theorem StabX.signedStabTwo (h : G.StabX G' j p rO rX) (hB : G'.BlockTwo p (G.X.symm j) j)
    (hS' : IsSignFunction k S') (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S') :
    SignedStabTwo (G.signedCountOp k S ∅ 0) (G'.signedCountOp k S' ∅ 0)
      (G'.signedCountOp k S' {p} 0) (G'.signedCountOpThrough k S' p 0)
      (G'.signedCountOp k S' {p} (Pi.single p 1))
      (G'.signedCountOpThrough k S' p (Pi.single p 1)) (mulVar k (Equiv.Perm (Fin (n + 1))) p)
      (mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove (G.O.symm j)))
      (pointSubmodule k (G.X.symm j).succ j.succ) (pointComplement k (G.X.symm j).succ j.succ)
      (stabProj k p (G.X.symm j) j (G.O.symm j)) (stabEmbed k p (G.X.symm j) j) := by
  have hO : (p = (G.X.symm j).castSucc ∧ G'.O (G.X.symm j).castSucc = j.succ) ∨
      (p = (G.X.symm j).succ ∧ G'.O (G.X.symm j).succ = j.castSucc) := by
    obtain ⟨-, -, ⟨h1, h3⟩ | ⟨h1, h3⟩⟩ := hB
    · exact Or.inl ⟨h1, h1 ▸ h3⟩
    · exact Or.inr ⟨h1, h1 ▸ h3⟩
  exact
    { h.signedStabAlgebra hS' hSS' with
      D0_I := fun _ hi => signedCountOp_zero_mem_supported_eq S' (val_castSucc_add_one' _)
        (val_castSucc_add_one' j) hB.1 hB.2.1 hi
      D1_I := fun _ hi => signedCountOpThrough_zero_eq_zero_of_supported_eq S'
        (val_castSucc_add_one' _) (val_castSucc_add_one' j) hB.1 hB.2.1 hO hi
      D1_N := fun n _ => signedCountOpThrough_zero_mem_supported_eq S' (val_castSucc_add_one' _)
        (val_castSucc_add_one' j) hB.1 hB.2.1 hO n
      H0_N := fun z => signedCountOp_single_mem_supported_ne S' (val_castSucc_add_one' _)
        (val_castSucc_add_one' j) hB.1 hB.2.1 h.col z }

end Diagram

end Grid
