/-
The meridian and the core determine the basis of the skein of the solid torus.
-/
import Canon.Lemmas.FurtherNotions.AnnulusBasis.Basis
import Canon.Lemmas.SkeinStructure.LowerCover
import Canon.Lemmas.SkeinStructure.Meridian.Eigen
import Canon.Lemmas.SkeinStructure.SolidTorus.IdempotentUnique

/-!
# Uniqueness of the basis `Q_(μ,ν)`

The diagrams with one cell more than a given one belong to different eigenvalues of the meridian.
So the formulas for the meridian and for the core fix a family indexed by pairs of diagrams as soon
as its first member is given.

## Main results

* `FurtherNotions.AnnulusBasis.eq_zero_of_apply`: a family with these formulas and first member zero is
  zero.
* `FurtherNotions.AnnulusBasis.existsUnique_coreAction`: the family `Q_(μ,ν)` is the only one that
  begins with the empty link.
-/

noncomputable section

open Homfly Homfly.FramedAnnulus Homfly.TorusAlgebra MvPolynomial YoungDiagram

namespace FurtherNotions.AnnulusBasis

section Linear

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {v s : Kˣ}

/-- Diagrams with one cell more than a given one are told apart by the sums of the powers. -/
theorem injOn_sum_zpow_content (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {e : ℤ} (he : e ≠ 0)
    (μ : YoungDiagram) :
    Set.InjOn (fun α : YoungDiagram => ∑ a ∈ α.cells, ((s ^ (e * ((a.2 : ℤ) - a.1)) : Kˣ) : K))
      μ.upperCovers := by
  intro α hα β hβ h
  obtain ⟨hle, hc⟩ := mem_upperCovers.1 hα
  obtain ⟨hle', hc'⟩ := mem_upperCovers.1 hβ
  obtain ⟨a, ha, hins, -, -⟩ := exists_cell_of_le_of_card hle hc
  obtain ⟨b, hb, hins', -, -⟩ := exists_cell_of_le_of_card hle' hc'
  have ha' : a ∉ μ.cells := by simpa using ha
  have hb' : b ∉ μ.cells := by simpa using hb
  simp only [hins, hins', Finset.sum_insert ha', Finset.sum_insert hb', add_left_inj] at h
  have hab : (a.2 : ℤ) - a.1 = b.2 - b.1 := by
    by_contra hne
    refine hs (e * ((a.2 : ℤ) - a.1) - e * (b.2 - b.1)) ?_ ?_
    · rw [← mul_sub]
      exact mul_ne_zero he (sub_ne_zero.2 hne)
    · rw [zpow_sub, Units.ext h, mul_inv_cancel]
  refine (SkeinStructure.Meridian.content_eq_iff_of_upperCovers hα hβ).1 ?_
  rw [contentSum, contentSum, hins, hins', Finset.sum_insert ha', Finset.sum_insert hb', hab]

/-- Eigenvectors of different eigenvalues with the sum zero are zero. -/
theorem eq_zero_of_sum_eq_zero {ι : Type*} {a : Module.End K W} {S : Finset ι} {x : ι → W}
    {k : ι → K} (hk : Set.InjOn k S) (hx : ∀ i, a (x i) = k i • x i) (h : ∑ i ∈ S, x i = 0)
    {i : ι} (hi : i ∈ S) : x i = 0 :=
  have hinj : Function.Injective fun i : S => k i := fun i j h => Subtype.ext (hk i.2 j.2 h)
  iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _ |>.1 (a.eigenspaces_iSupIndep.comp hinj)
    Finset.univ (fun i => x i) (fun i _ => Module.End.mem_eigenspace_iff.2 (hx i))
    ((Finset.sum_coe_sort S x).trans h) ⟨i, hi⟩ (Finset.mem_univ _)

/-- A family with the formulas for the meridian and the core whose first member is zero is zero. -/
theorem eq_zero_of_apply (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {a c d : Module.End K W}
    {Q : YoungDiagram × YoungDiagram → W} (h0 : Q (⊥, ⊥) = 0)
    (ha : ∀ μ ν, a (Q (μ, ν)) = meridianEigenvalue v s μ ν • Q (μ, ν))
    (hc : ∀ μ ν, c (Q (μ, ν)) = ∑ α ∈ μ.upperCovers, Q (α, ν) + ∑ β ∈ ν.lowerCovers, Q (μ, β))
    (hd : ∀ μ ν, d (Q (μ, ν)) = ∑ β ∈ μ.lowerCovers, Q (β, ν) + ∑ α ∈ ν.upperCovers, Q (μ, α))
    (μ ν : YoungDiagram) : Q (μ, ν) = 0 := by
  have hq : (s : K) - (s : K)⁻¹ ≠ 0 := fun h => hs 2 two_ne_zero (Units.ext (by
    rw [zpow_ofNat, pow_two, Units.val_mul, Units.val_one]
    nth_rewrite 2 [sub_eq_zero.1 h]
    exact mul_inv_cancel₀ s.ne_zero))
  induction hn : μ.card + ν.card using Nat.strong_induction_on generalizing μ ν with
  | _ n ih =>
    by_cases hμ : μ.card = 0
    · by_cases hν : ν.card = 0
      · rw [eq_bot_of_card_eq_zero hμ, eq_bot_of_card_eq_zero hν, h0]
      · obtain ⟨κ, hκ, hcard⟩ := SkeinStructure.exists_mem_upperCovers hν
        have h := hd μ κ
        rw [ih _ (by omega) μ κ rfl, map_zero, Finset.sum_eq_zero fun β hβ => ih _ (by
          have := (mem_lowerCovers.1 hβ).2
          omega) β κ rfl, zero_add] at h
        refine eq_zero_of_sum_eq_zero (a := a) (k := fun α => meridianEigenvalue v s μ α)
          (x := fun α => Q (μ, α)) (fun α hα β hβ he => ?_) (ha μ) h.symm hκ
        refine injOn_sum_zpow_content (e := -2) hs (by simp) κ hα hβ ?_
        simpa [meridianEigenvalue, hq] using he
    · obtain ⟨κ, hκ, hcard⟩ := SkeinStructure.exists_mem_upperCovers hμ
      have h := hc κ ν
      rw [ih _ (by omega) κ ν rfl, map_zero, Finset.sum_eq_zero (s := ν.lowerCovers)
        fun β hβ => ih _ (by
          have := (mem_lowerCovers.1 hβ).2
          omega) κ β rfl, add_zero] at h
      refine eq_zero_of_sum_eq_zero (a := a) (k := fun α => meridianEigenvalue v s α ν)
        (x := fun α => Q (α, ν)) (fun α hα β hβ he => ?_) (fun α => ha α ν) h.symm hκ
      refine injOn_sum_zpow_content (e := 2) hs (by simp) κ hα hβ ?_
      simpa [meridianEigenvalue, hq] using he

end Linear

/-- **The family `Q_(μ,ν)` is unique**: the formulas for the meridian `(1, 0)` and the core
`(0, 1)`, both run either way, and the empty link as first member determine it. -/
theorem existsUnique_coreAction {K : Type} [Field K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] {s v : Kˣ}
    (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1)) :
    ∃! Q : YoungDiagram × YoungDiagram → AnnulusAlgebra v s, Q (⊥, ⊥) = 1 ∧
      ∀ {A B C D : TorusAlgebra v s}, IsSlopePowerSum v s (1, 0) A → IsSlopePowerSum v s (-1, 0) B →
        IsSlopePowerSum v s (0, 1) C → IsSlopePowerSum v s (0, -1) D → ∀ μ ν,
          coreAction v s A (Q (μ, ν)) = meridianEigenvalue v s μ ν • Q (μ, ν) ∧
            coreAction v s B (Q (μ, ν)) = meridianEigenvalue v s ν μ • Q (μ, ν) ∧
            coreAction v s C (Q (μ, ν)) =
              ∑ α ∈ μ.upperCovers, Q (α, ν) + ∑ β ∈ ν.lowerCovers, Q (μ, β) ∧
            coreAction v s D (Q (μ, ν)) =
              ∑ β ∈ μ.lowerCovers, Q (β, ν) + ∑ α ∈ ν.upperCovers, Q (μ, α) := by
  have hgen : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => SkeinStructure.zpow_parameter_ne_one hs hn
  obtain ⟨P, -, hP⟩ := exists_slopeFamily (v := v) hgen
  obtain ⟨Q, hQ, h⟩ := exists_basis_coreAction hs hv
  obtain ⟨τ, hτ, -, -⟩ := SkeinStructure.AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨ι, -, -, hι⟩ := SkeinStructure.exists_schurEmbedding_parameters s v hs hv
  have h1 : Q (⊥, ⊥) = 1 := by
    refine SkeinStructure.isIdempotentClosure_unique (τ _) (hτ _) (hQ ⊥) ?_
    simpa [SymmetricFunction.SmallDiagrams.schur_bot] using hι ⊥
  refine ⟨Q, ⟨h1, h⟩, fun R hR => funext fun x => sub_eq_zero.1 ?_⟩
  have e := fun μ ν => h (hP (1, 0) (by simp)) (hP (-1, 0) (by simp)) (hP (0, 1) (by simp))
    (hP (0, -1) (by simp)) μ ν
  have e' := fun μ ν => hR.2 (hP (1, 0) (by simp)) (hP (-1, 0) (by simp)) (hP (0, 1) (by simp))
    (hP (0, -1) (by simp)) μ ν
  refine eq_zero_of_apply (v := v) (Q := fun x => R x - Q x) hgen (a := coreAction v s (P (1, 0)))
    (c := coreAction v s (P (0, 1))) (d := coreAction v s (P (0, -1))) (by rw [hR.1, h1, sub_self])
    (fun μ ν => ?_) (fun μ ν => ?_) (fun μ ν => ?_) x.1 x.2
  · rw [map_sub, (e μ ν).1, (e' μ ν).1, smul_sub]
  · rw [map_sub, (e μ ν).2.2.1, (e' μ ν).2.2.1, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    abel
  · rw [map_sub, (e μ ν).2.2.2, (e' μ ν).2.2.2, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    abel

end FurtherNotions.AnnulusBasis
