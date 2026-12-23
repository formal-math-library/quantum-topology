/-
Regular semisimple gluing moments are dense among glued points of two trinions of SL₃.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.DensityCriterion
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Density.Moves
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Density.RootPoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.LegAction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PairPoints
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Stability
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Two glued trinions: three distinct eigenvalues are dense

Where both points have a non-zero tensor or cotensor, they are given by two charts: forty-six
variables subject to ten equations, two for the inverted corners and eight for the gluing.  A
component thus has dimension at least thirty-six, and glued points with a multiple eigenvalue
have at most thirty-five.  The other points are limits of these along curves with the same glued
moment.  So a function vanishing at glued points with three distinct eigenvalues vanishes at all.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.Density.gluingDiscriminant`: the discriminant of the
  third moment.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.Density.productMap_eq_zero_of_discriminant`: the density.
-/

noncomputable section

open AlgebraicIndependent MvPolynomial Function Matrix TensorProduct Algebra.TensorProduct

namespace GarsideBaxter.MooreTachikawa.SlThree.Density

/-- The discriminant of the third moment, up to a factor. -/
def gluingDiscriminant : PantsFunctions :=
  (momentMatrix coord 2 * momentMatrix coord 2).trace ^ 3 -
    54 * (momentMatrix coord 2).det ^ 2

/-- The value of the discriminant. -/
theorem apply_gluingDiscriminant {T : Type} [CommRing T] [Algebra ℂ T]
    (φ : PantsFunctions →ₐ[ℂ] T) : φ gluingDiscriminant =
      (momentMatrix (φ ∘ coord) 2 * momentMatrix (φ ∘ coord) 2).trace ^ 3 -
        54 * (momentMatrix (φ ∘ coord) 2).det ^ 2 := by
  simp [gluingDiscriminant, momentMatrix, trace_fin_three, det_fin_three, Matrix.mul_apply,
    Fin.sum_univ_three, map_ofNat]

/-- Gluing follows from all entries but the last diagonal one, the moments being traceless. -/
theorem moment_eq_of_entries {K : Type} [CommRing K] [Algebra ℂ K]
    {φ ψ : PantsFunctions →ₐ[ℂ] K}
    (h : ∀ i j, (i, j) ≠ (2, 2) → φ (coord (.moment 2 i j)) = ψ (coord (.moment 0 j i))) :
    ∀ i j, φ (coord (.moment 2 i j)) = ψ (coord (.moment 0 j i)) := by
  intro i j
  by_cases hij : (i, j) = (2, 2)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
    have hx := ((relations_ofCoord φ).1.trace_moment 2)
    have hy := ((relations_ofCoord ψ).1.trace_moment 0)
    simp only [trace_fin_three, Triple.ofCoord, Matrix.of_apply, Function.comp_apply] at hx hy
    linear_combination hx - hy - h 0 0 (by decide) - h 1 1 (by decide)
  · exact h i j hij

variable {f : PantsFunctions ⊗[ℂ] PantsFunctions}
  (hf : ∀ φ ψ : PantsFunctions →ₐ[ℂ] ℂ, IsGluedPoint (φ ∘ coord) (ψ ∘ coord) →
    φ gluingDiscriminant ≠ 0 →
    productMap φ ψ f = 0)

/-- Glued points of large rank have a discriminant. -/
theorem rank_le_of_discriminant {L : Type} [Field L] [Algebra ℂ L]
    {φ ψ : PantsFunctions →ₐ[ℂ] L} {π ρ : PantsFunctions ≃ₐ[ℂ] PantsFunctions}
    (hπ : KeepsMoments π) (hρ : KeepsMoments ρ) (htφ : φ (π (coord (cellVar .t))) ≠ 0)
    (htψ : ψ (ρ (coord (cellVar .t))) ≠ 0)
    (hglue : ∀ i j, φ (coord (.moment 2 i j)) = ψ (coord (.moment 0 j i)))
    (hd : φ gluingDiscriminant = 0) :
    (matroid ℂ L).eRk ((Triple.ofCoord (φ ∘ coord)).coordSet ∪
      (Triple.ofCoord (ψ ∘ coord)).rotLast.coordSet) ≤ 35 := by
  obtain ⟨s, hs, hφ⟩ := exists_moved_params φ hπ htφ (l := 2) (Or.inr rfl)
  obtain ⟨s', hs', hψ⟩ := exists_moved_params ψ hρ htψ (l := 0) (Or.inl rfl)
  refine Triple.eRk_coordSet_union_le (relations_ofCoord φ).1 (relations_ofCoord ψ).2.1
    ⟨s, hs, Triple.coordSet_subset ⟨fun l i j ↦ hφ _, fun i j l ↦ hφ _, fun i j l ↦ hφ _⟩⟩
    ⟨s', hs', Triple.coordSet_subset ⟨fun l i j ↦ ?_, fun i j l ↦ hψ _, fun i j l ↦ hψ _⟩⟩
    (Matrix.ext fun i j ↦ (hglue j i).symm) ((apply_gluingDiscriminant φ).symm.trans hd)
  fin_cases l <;> exact hψ _

include hf

/-- **Density in two charts**: the function vanishes at glued points that are not zero there. -/
theorem productMap_eq_zero_of_charts {φ ψ : PantsFunctions →ₐ[ℂ] ℂ}
    {π ρ : PantsFunctions ≃ₐ[ℂ] PantsFunctions} (hπ : KeepsMoments π) (hρ : KeepsMoments ρ)
    (htφ : φ (π (coord (cellVar .t))) ≠ 0) (htψ : ψ (ρ (coord (cellVar .t))) ≠ 0)
    (hglue : IsGluedPoint (φ ∘ coord) (ψ ∘ coord)) : productMap φ ψ f = 0 := by
  classical
  choose q hq using exists_aeval_cellValues_eq
  let σ := Option CellVar ⊕ Option CellVar
  let qL : PantsFunctions → MvPolynomial σ ℂ := fun a ↦ rename Sum.inl (q (π.symm a))
  let qR : PantsFunctions → MvPolynomial σ ℂ := fun a ↦ rename Sum.inr (q (ρ.symm a))
  let S : Finset (MvPolynomial σ ℂ) :=
    {X (Sum.inl none) * X (Sum.inl (some .t)) - 1, X (Sum.inr none) * X (Sum.inr (some .t)) - 1} ∪
      (Finset.univ.erase (2, 2)).image fun p : Fin 3 × Fin 3 ↦
        qL (coord (.moment 2 p.1 p.2)) - qR (coord (.moment 0 p.2 p.1))
  have hS : S.card ≤ 10 :=
    (Finset.card_union_le _ _).trans
      (le_trans (add_le_add Finset.card_le_two Finset.card_image_le) (by simp))
  -- a zero of the equations in any field gives two glued points
  have hpts : ∀ (K : Type) [Field K] [Algebra ℂ K] (z : σ → K), (∀ g ∈ S, aeval z g = 0) →
      ∃ φ' ψ' : PantsFunctions →ₐ[ℂ] K,
        (∀ i j, φ' (coord (.moment 2 i j)) = ψ' (coord (.moment 0 j i))) ∧
        φ' (π (coord (cellVar .t))) ≠ 0 ∧ ψ' (ρ (coord (cellVar .t))) ≠ 0 ∧
        (∀ a, φ' a = aeval z (qL a)) ∧ (∀ a, ψ' a = aeval z (qR a)) ∧
        cellValues (φ'.comp π.toAlgHom) = z ∘ Sum.inl ∧
        cellValues (ψ'.comp ρ.toAlgHom) = z ∘ Sum.inr := by
    intro K _ _ z hz
    have hchart : ∀ w : Option CellVar → K, w none * w (some .t) = 1 →
        ∃ χ : PantsFunctions →ₐ[ℂ] K, χ (coord (cellVar .t)) ≠ 0 ∧ cellValues χ = w := by
      intro w hw
      have ht : w (some .t) ≠ 0 := right_ne_zero_of_mul_eq_one hw
      obtain ⟨χ, hχ, -⟩ := existsUnique_cellPoint pantsPoisson_coord (fun i ↦ w (some i)) ht.isUnit
      refine ⟨χ, by rwa [hχ], funext fun o ↦ ?_⟩
      cases o with
      | none =>
        show (χ (coord (cellVar .t)))⁻¹ = w none
        rw [hχ, eq_inv_of_mul_eq_one_left hw]
      | some i => exact hχ i
    have hl := hz _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have hr := hz _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    rw [map_sub, map_mul, map_one, aeval_X, aeval_X, sub_eq_zero] at hl hr
    obtain ⟨χ₁, h₁, hw₁⟩ := hchart (z ∘ Sum.inl) hl
    obtain ⟨χ₂, h₂, hw₂⟩ := hchart (z ∘ Sum.inr) hr
    have e₁ : ∀ a, χ₁ (π.symm a) = aeval z (qL a) := fun a ↦ by
      rw [hq _ χ₁ h₁, hw₁, aeval_rename]
    have e₂ : ∀ a, χ₂ (ρ.symm a) = aeval z (qR a) := fun a ↦ by
      rw [hq _ χ₂ h₂, hw₂, aeval_rename]
    refine ⟨χ₁.comp π.symm.toAlgHom, χ₂.comp ρ.symm.toAlgHom, moment_eq_of_entries fun i j hij ↦ ?_,
      by simpa using h₁, by simpa using h₂, e₁, e₂, ?_, ?_⟩
    · have := hz _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, j), by simp [hij], rfl⟩))
      rw [map_sub, sub_eq_zero] at this
      exact (e₁ _).trans (this.trans (e₂ _).symm)
    · rw [show (χ₁.comp π.symm.toAlgHom).comp π.toAlgHom = χ₁ from
        AlgHom.ext fun a ↦ congrArg χ₁ (π.symm_apply_apply a)]
      exact hw₁
    · rw [show (χ₂.comp ρ.symm.toAlgHom).comp ρ.toAlgHom = χ₂ from
        AlgHom.ext fun a ↦ congrArg χ₂ (ρ.symm_apply_apply a)]
      exact hw₂
  -- the function as a polynomial
  obtain ⟨F, hF⟩ : ∃ F : MvPolynomial σ ℂ, ∀ (φ' ψ' : PantsFunctions →ₐ[ℂ] ℂ) (z : σ → ℂ),
      (∀ a, φ' a = aeval z (qL a)) → (∀ a, ψ' a = aeval z (qR a)) →
        productMap φ' ψ' f = aeval z F := by
    clear hf
    induction f using TensorProduct.induction_on with
    | zero => exact ⟨0, fun φ' ψ' z _ _ ↦ (map_zero (productMap φ' ψ')).trans (map_zero _).symm⟩
    | tmul a b =>
      exact ⟨qL a * qR b, fun φ' ψ' z h h' ↦ by rw [productMap_apply_tmul, map_mul, h, h']⟩
    | add a b ha hb =>
      obtain ⟨A, hA⟩ := ha
      obtain ⟨B, hB⟩ := hb
      exact ⟨A + B, fun φ' ψ' z h h' ↦ by rw [map_add, map_add, hA φ' ψ' z h h', hB φ' ψ' z h h']⟩
  -- the given pair
  let z₀ : σ → ℂ := Sum.elim (cellValues (φ.comp π.toAlgHom)) (cellValues (ψ.comp ρ.toAlgHom))
  have eL : ∀ a, φ a = aeval z₀ (qL a) := fun a ↦ by
    rw [aeval_rename, show z₀ ∘ Sum.inl = cellValues (φ.comp π.toAlgHom) from rfl,
      ← hq _ (φ.comp π.toAlgHom) htφ]
    simp
  have eR : ∀ a, ψ a = aeval z₀ (qR a) := fun a ↦ by
    rw [aeval_rename, show z₀ ∘ Sum.inr = cellValues (ψ.comp ρ.toAlgHom) from rfl,
      ← hq _ (ψ.comp ρ.toAlgHom) htψ]
    simp
  have hz₀ : ∀ g ∈ S, aeval z₀ g = 0 := by
    intro g hg
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hg
    rcases hg with (rfl | rfl) | ⟨p, -, rfl⟩
    · simp [z₀, cellValues, inv_mul_cancel₀ htφ]
    · simp [z₀, cellValues, inv_mul_cancel₀ htψ]
    · rw [map_sub, ← eL, ← eR,
        show φ (coord (.moment 2 p.1 p.2)) = ψ (coord (.moment 0 p.2 p.1)) from hglue _ _, sub_self]
  rw [hF φ ψ z₀ eL eR]
  refine eval_eq_zero_of_rank_bound S F (qL gluingDiscriminant) (fun a ha hD ↦ ?_)
    (fun L _ _ z hz hD ↦ ?_) hz₀
  · obtain ⟨φ', ψ', hg, -, -, h₁, h₂, -, -⟩ := hpts ℂ a ha
    exact (hF φ' ψ' a h₁ h₂).symm.trans
      (hf φ' ψ' hg fun h0 ↦ hD ((h₁ gluingDiscriminant).symm.trans h0))
  obtain ⟨φ', ψ', hg, ht₁, ht₂, h₁, h₂, hc₁, hc₂⟩ := hpts L z hz
  have hrank := rank_le_of_discriminant hπ hρ ht₁ ht₂ hg ((h₁ _).trans hD)
  set T := (Triple.ofCoord (φ' ∘ coord)).coordSet ∪ (Triple.ofCoord (ψ' ∘ coord)).rotLast.coordSet
  have hm₁ : ∀ b, φ' b ∈ algebraicSpan ℂ T :=
    apply_mem_of_coord fun v ↦ subset_algebraicSpan _ (Or.inl (mem_coordSet_ofCoord φ' v))
  have hm₂ : ∀ b, ψ' b ∈ algebraicSpan ℂ T := by
    exact apply_mem_of_coord fun v ↦ subset_algebraicSpan _
      (Or.inr (Triple.coordSet_subset_rotLast _ (mem_coordSet_ofCoord ψ' v)))
  have hcell : ∀ χ : PantsFunctions →ₐ[ℂ] L, (∀ b, χ b ∈ algebraicSpan ℂ T) → ∀ o,
      cellValues χ o ∈ algebraicSpan ℂ T := fun χ hχ o ↦ by
    cases o with
    | none => exact inv_mem (hχ _)
    | some i => exact hχ _
  have hle : (matroid ℂ L).eRk (Set.range z) ≤ 35 := by
    refine le_trans ((eRk_le_add (s := T) (u := ∅) ?_).trans (by simp)) hrank
    rw [Set.union_empty]
    rintro _ ⟨o | o, rfl⟩
    · rw [show z (Sum.inl o) = cellValues _ o from (congrFun hc₁ o).symm]
      exact hcell (φ'.comp π.toAlgHom) (fun b ↦ hm₁ (π b)) o
    · rw [show z (Sum.inr o) = cellValues _ o from (congrFun hc₂ o).symm]
      exact hcell (ψ'.comp ρ.toAlgHom) (fun b ↦ hm₂ (ρ b)) o
  have hσ : Nat.card σ = 46 := by rw [Nat.card_eq_fintype_card]; rfl
  calc (matroid ℂ L).eRk (Set.range z) + (S.card : ℕ∞) ≤ 35 + (10 : ℕ∞) :=
        add_le_add hle (by exact_mod_cast hS)
    _ < _ := by rw [hσ]; norm_cast

/-- **Density**: the function vanishes at all glued points. -/
theorem productMap_eq_zero_of_discriminant {φ ψ : PantsFunctions →ₐ[ℂ] ℂ}
    (hglue : IsGluedPoint (φ ∘ coord) (ψ ∘ coord)) : productMap φ ψ f = 0 := by
  have hcurve : ∀ (χ : PantsFunctions →ₐ[ℂ] ℂ) (l : Fin 3),
      (∀ u, χ (coord (.tensor u)) = 0 ∧ χ (coord (.cotensor u)) = 0) →
      ∃ c : ℂ → PantsFunctions →ₐ[ℂ] ℂ, c 0 = χ ∧
        (∀ e i j, c e (coord (.moment l i j)) = χ (coord (.moment l i j))) ∧
        (∀ e, e ≠ 0 → ∃ u, c e (coord (.tensor u)) ≠ 0 ∨ c e (coord (.cotensor u)) ≠ 0) ∧
        ∀ a, ∃ G : Polynomial ℂ, ∀ e, c e a = G.eval e := by
    intro χ l h
    have hx : (χ ∘ coord : Var → ℂ) ∈ zeroLocus ℂ pantsIdeal := fun p hp ↦ by
      have e : aeval (χ ∘ coord) = χ.comp (Ideal.Quotient.mkₐ ℂ pantsIdeal) :=
        MvPolynomial.algHom_ext fun v ↦ by simp [coord]
      rw [e, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hp,
        map_zero]
    obtain ⟨c, hc, h0, hl, hne⟩ :=
      exists_tensor_curve pantsPoisson_coord hx (fun u ↦ (h u).1) (fun u ↦ (h u).2) l
    let χc : ℂ → PantsFunctions →ₐ[ℂ] ℂ := fun e ↦
      Ideal.Quotient.liftₐ pantsIdeal (aeval fun v ↦ (c v).eval e) (hc e)
    have hv : ∀ e v, χc e (coord v) = (c v).eval e := fun e v ↦ aeval_X _ v
    refine ⟨χc, ?_, fun e i j ↦ (hv e _).trans (hl e i j), fun e he ↦ ?_, fun a ↦ ?_⟩
    · refine AlgHom.ext_of_adjoin_eq_top adjoin_range_coord ?_
      rintro _ ⟨v, rfl⟩
      exact (hv 0 v).trans (h0 v)
    · obtain ⟨u, hu⟩ := hne e he
      exact ⟨u, Or.inl (by rwa [hv])⟩
    · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨aeval c p, fun e ↦ ?_⟩
      show aeval (fun v ↦ (c v).eval e) p = _
      rw [← Polynomial.coe_aeval_eq_eval, ← comp_aeval_apply]
  -- a polynomial family vanishing off `0` vanishes at `0`
  have hlim : ∀ (c : ℂ → PantsFunctions →ₐ[ℂ] ℂ) (d : ℂ → PantsFunctions →ₐ[ℂ] ℂ),
      (∀ a, ∃ G : Polynomial ℂ, ∀ e, c e a = G.eval e) →
      (∀ a, ∃ G : Polynomial ℂ, ∀ e, d e a = G.eval e) →
      (∀ e, e ≠ 0 → productMap (c e) (d e) f = 0) → productMap (c 0) (d 0) f = 0 := by
    intro c d hc hd h
    obtain ⟨G, hG⟩ : ∃ G : Polynomial ℂ, ∀ e, productMap (c e) (d e) f = G.eval e := by
      clear h hf
      induction f using TensorProduct.induction_on with
      | zero => exact ⟨0, fun e ↦ (map_zero (productMap (c e) (d e))).trans (by simp)⟩
      | tmul a b =>
        obtain ⟨A, hA⟩ := hc a
        obtain ⟨B, hB⟩ := hd b
        exact ⟨A * B, fun e ↦ by rw [productMap_apply_tmul, Polynomial.eval_mul, hA, hB]⟩
      | add a b ha hb =>
        obtain ⟨A, hA⟩ := ha
        obtain ⟨B, hB⟩ := hb
        exact ⟨A + B, fun e ↦ by rw [map_add, Polynomial.eval_add, hA, hB]⟩
    have hG0 : G = 0 := Polynomial.eq_zero_of_infinite_isRoot G
      ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun e he ↦ (hG e).symm.trans (h e he))
    rw [hG, hG0, Polynomial.eval_zero]
  -- first the second point, then the first
  have hstep : ∀ φ' ψ' : PantsFunctions →ₐ[ℂ] ℂ, IsGluedPoint (φ' ∘ coord) (ψ' ∘ coord) →
      (∃ u, φ' (coord (.tensor u)) ≠ 0 ∨ φ' (coord (.cotensor u)) ≠ 0) →
        productMap φ' ψ' f = 0 := by
    intro φ' ψ' hg hφ'
    obtain ⟨π, hπ, htφ⟩ := exists_move φ' hφ'
    by_cases hψ : ∃ u, ψ' (coord (.tensor u)) ≠ 0 ∨ ψ' (coord (.cotensor u)) ≠ 0
    · obtain ⟨ρ, hρ, htψ⟩ := exists_move ψ' hψ
      exact productMap_eq_zero_of_charts hf hπ hρ htφ htψ hg
    · push Not at hψ
      obtain ⟨d, hd0, hdl, hdne, hdpol⟩ := hcurve ψ' 0 hψ
      have := hlim (fun _ ↦ φ') d (fun a ↦ ⟨Polynomial.C (φ' a), fun e ↦ (Polynomial.eval_C).symm⟩)
        hdpol fun e he ↦ by
          obtain ⟨ρ, hρ, htψ⟩ := exists_move (d e) (hdne e he)
          exact productMap_eq_zero_of_charts hf hπ hρ htφ htψ
            fun i j ↦ (hg i j).trans (hdl e j i).symm
      rwa [hd0] at this
  by_cases hφ : ∃ u, φ (coord (.tensor u)) ≠ 0 ∨ φ (coord (.cotensor u)) ≠ 0
  · exact hstep φ ψ hglue hφ
  · push Not at hφ
    obtain ⟨c, hc0, hcl, hcne, hcpol⟩ := hcurve φ 2 hφ
    have := hlim c (fun _ ↦ ψ) hcpol
      (fun a ↦ ⟨Polynomial.C (ψ a), fun e ↦ (Polynomial.eval_C).symm⟩) fun e he ↦
        hstep (c e) ψ (fun i j ↦ (hcl e i j).trans (hglue i j)) (hcne e he)
    rwa [hc0] at this

end GarsideBaxter.MooreTachikawa.SlThree.Density
