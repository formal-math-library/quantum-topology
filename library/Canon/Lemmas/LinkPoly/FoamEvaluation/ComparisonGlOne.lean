/-
Foam link homology for one pigment.
-/
import Canon.Lemmas.KhovanovRozansky.ComplexFinite
import Canon.Lemmas.KhovanovRozansky.SlOneHomology
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainPartInternal
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecial
import Canon.Lemmas.LinkPoly.FoamEvaluation.ValueGlOne

/-!
# Foam link homology and Khovanov–Rozansky homology for `N = 1`

With one pigment only webs of thickness one have a colouring, and they have one.  Of the
resolutions of an uncoloured diagram only the oriented one is of this kind.  So the chains are
those of one resolution, in bidegree `(0, 0)`, as is the Khovanov–Rozansky homology.

* `GlFoam.DrawnDiagram.nonempty_specialHomology_one_linearEquiv`: the comparison.
-/

set_option maxSynthPendingDepth 3

namespace GlFoam

namespace PlaneWeb

variable (Γ : PlaneWeb)

/-- A web thicker than the number of pigments has the value zero. -/
theorem moyEvaluation_eq_zero_of_lt_thickness {N : ℕ} {e : Fin Γ.numEdges}
    (h : N < Γ.thickness e) : Γ.moyEvaluation N = 0 := by
  classical
  refine Finset.sum_eq_zero fun c hc => absurd ((Finset.mem_filter.1 hc).2.1 e) ?_
  have := (c e).card_le_univ
  rw [Fintype.card_fin] at this
  omega

end PlaneWeb

/-- Between zero maps the homology of a part is the part. -/
theorem nonempty_bigradedHomology_linearEquiv {k : Type} [CommRing k] {C : ℤ → Type}
    [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] (d : ∀ i i', C i →ₗ[k] C i')
    (hd : ∀ a b, a + 1 = b → d a b = 0) (P : ∀ i, ℤ → Submodule k (C i)) (i j : ℤ) :
    Nonempty (BigradedHomology d P i j ≃ₗ[k] P i j) := by
  refine ⟨(Submodule.quotEquivOfEqBot _ ?_) ≪≫ₗ LinearEquiv.ofEq _ _ ?_⟩
  · rw [hd (i - 1) i (sub_add_cancel i 1), Submodule.map_zero]
    exact (Submodule.comap_bot _).trans (Submodule.ker_subtype _)
  · rw [hd i (i + 1) rfl, LinearMap.ker_zero, inf_top_eq]

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- With one pigment the ranks of the chains of an uncoloured diagram: one in degree zero. -/
theorem chainRank_one (hD : D.IsUncoloured) (i : ℤ) :
    D.chainRank 1 i = if i = 0 then 1 else 0 := by
  classical
  have hl : ∀ c, D.leftColour c = 1 := fun c => hD _
  have hr : ∀ c, D.rightColour c = 1 := fun c => hD _
  let r₀ : D.State := fun _ => 0
  have h₀ : (D.resolution r₀).moyEvaluation 1 = 1 := by
    refine PlaneWeb.moyEvaluation_one_of_thickness_eq_one _ fun k => ?_
    have hne := D.pieceThickness_pieceAt r₀ k
    show D.pieceThickness r₀ (D.pieceAt r₀ k) = 1
    revert hne
    rcases D.pieceAt r₀ k with e | ⟨c, x⟩
    · simp only [pieceThickness, Sum.elim_inl]
      split_ifs <;> simp [hD e]
    · simp only [pieceThickness, Sum.elim_inr, rung, hl, hr, r₀, Fin.val_zero]
      revert x
      decide
  have h₁ : ∀ r : D.State, r ≠ r₀ → (D.resolution r).moyEvaluation 1 = 0 := by
    intro r hne
    obtain ⟨c, hc⟩ : ∃ c, r c ≠ 0 := Function.ne_iff.1 hne
    have hrung : D.rung r c = 1 := by
      have hlt := (r c).2
      have hpos : (r c : ℕ) ≠ 0 := fun h => hc (Fin.ext h)
      simp only [hl, hr] at hlt
      simp only [rung, hl, hr]
      omega
    have hth : D.pieceThickness r (.inr (c, 2)) = 2 := by
      simp only [pieceThickness, Sum.elim_inr, hl, hr, hrung]
      rfl
    have hmem : D.pieceNumber (.inr (c, 2)) ∈ D.present r := by simp [present, hth]
    rw [← SetLike.mem_coe, ← (D.present r).range_orderEmbOfFin rfl] at hmem
    obtain ⟨k, hk⟩ := hmem
    refine PlaneWeb.moyEvaluation_eq_zero_of_lt_thickness _ (e := k) ?_
    show 1 < D.pieceThickness r (D.pieceAt r k)
    rw [pieceAt, hk, Equiv.symm_apply_apply, hth]
    norm_num
  have hdeg : D.stateDegree r₀ = 0 := by simp [stateDegree, r₀]
  have hshift : D.stateShift 1 r₀ = 0 := by simp [stateShift, baseShift, hl, hr, r₀]
  unfold chainRank
  split_ifs with hi
  · subst hi
    rw [Finset.sum_eq_single (⟨r₀, hdeg⟩ : {r : D.State // D.stateDegree r = 0})]
    · simp [h₀, hshift]
    · intro r _ hr'
      rw [h₁ r.1 fun h => hr' (Subtype.ext h), mul_zero]
    · simp
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [h₁ r.1 fun h => hi (by rw [← r.2, h, hdeg]), mul_zero]

/-- Where the differential vanishes, so does its value at zero. -/
theorem specialDifferential_eq_zero (N : ℕ) (k L : Type) [CommRing k] [CommRing L] [Algebra k L]
    {a b : ℤ} (h : D.differential N k a b = 0) : D.specialDifferential N k L a b = 0 := by
  have hred : D.reducedDifferential N k a b = 0 := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    simp [reducedDifferential, h]
  rw [specialDifferential, hred, LinearMap.restrictScalars_zero, LinearMap.baseChange_zero]

/-- With one pigment the differentials of an uncoloured diagram vanish. -/
theorem differential_one_eq_zero (hD : D.IsUncoloured)
    (hfam : ∀ r : D.State, HasHomogeneousBasis 1 (D.resolution r)) (a b : ℤ) (hab : a + 1 = b) :
    D.differential 1 ℚ a b = 0 := by
  have key : ∀ i : ℤ, i ≠ 0 → Subsingleton (D.Chain 1 ℚ i) := by
    intro i hi
    obtain ⟨n, bas, deg, -, -, hrank⟩ := D.exists_chain_homogeneousBasis 1 hfam i
    rw [D.chainRank_one hD, if_neg hi] at hrank
    have hn := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hrank
    simp [LaurentPolynomial.eval₂_T] at hn
    have : IsEmpty (Fin n) := by
      rw [show n = 0 by exact_mod_cast hn.symm]
      infer_instance
    exact bas.repr.toEquiv.subsingleton
  rcases eq_or_ne a 0 with rfl | ha
  · have := key b (by omega)
    exact LinearMap.ext fun x => Subsingleton.elim _ _
  · have := key a ha
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]

set_option synthInstance.maxHeartbeats 100000 in
/-- **The comparison for one pigment.**  The chains of an uncoloured diagram form a complex, and
its homology at zero is the Khovanov–Rozansky homology of any code with the potential `x ^ 2`. -/
theorem nonempty_specialHomology_one_linearEquiv (hD : D.IsUncoloured)
    (hfam : ∀ r : D.State, HasHomogeneousBasis 1 (D.resolution r))
    (P : Diagram.PD) (o : P.Orientation) :
    IsGradedComplex (D.differential 1 ℚ)
        (D.chainPart 1 ℚ) ∧ ∀ i j : ℤ, Nonempty (D.specialHomology 1 ℚ ℚ i j ≃ₗ[ℚ]
      KhovanovRozansky.linkHomology 1 P o i j) := by
  classical
  have hd := D.differential_one_eq_zero hD hfam
  refine ⟨D.isComplex 1 ℚ, fun i j => ?_⟩
  have hs : ∀ a b, a + 1 = b → D.specialDifferential 1 ℚ ℚ a b = 0 := fun a b hab =>
    D.specialDifferential_eq_zero 1 ℚ ℚ (hd a b hab)
  obtain ⟨n, deg, hrank, hpart⟩ := D.finrank_specialPart 1 hfam i
  obtain ⟨hfin, hdim⟩ := hpart j
  have hcard : (Finset.univ.filter fun a => deg a = j).card = if i = 0 ∧ j = 0 then 1 else 0 := by
    rw [D.chainRank_one hD] at hrank
    have h := congrArg (fun p : LaurentPolynomial ℤ => p.coeff j) hrank
    simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
      LaurentPolynomial.T_apply, Finset.sum_boole] at h
    refine Nat.cast_injective (R := ℤ) (h.symm.trans ?_)
    by_cases hi : i = 0 <;> simp [hi, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply,
      eq_comm]
  obtain ⟨ε₀, hε⟩ := KhovanovRozansky.exists_finrank_homology_linkComplex_one P o
  have := fun e => KhovanovRozansky.finite_homology_linkComplex (n := 1) (D := P) (o := o) e i j
  let A := ((KhovanovRozansky.linkComplex 1 P o 0 j).homology i)
  let B := ((KhovanovRozansky.linkComplex 1 P o 1 j).homology i)
  have hKR : Module.finrank ℚ (A × B) = if i = 0 ∧ j = 0 then 1 else 0 := by
    rw [Module.finrank_prod, hε, hε]
    by_cases h : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      fin_cases ε₀ <;> simp +decide
    · simp [h]
  let P' := D.specialPart 1 ℚ ℚ i j
  obtain ⟨e⟩ := nonempty_bigradedHomology_linearEquiv (D.specialDifferential 1 ℚ ℚ) hs
    (D.specialPart 1 ℚ ℚ) i j
  have : Module.Finite ℚ (A × B) := inferInstance
  have : Module.Free ℚ (A × B) := Module.Free.of_divisionRing ℚ (A × B)
  obtain ⟨e'⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := ℚ)
    (hdim.trans (hcard.trans hKR.symm) :
      Module.finrank ℚ P' = Module.finrank ℚ (A × B))
  exact ⟨e ≪≫ₗ e'⟩

end DrawnDiagram

end GlFoam
