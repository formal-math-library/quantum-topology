/-
The determinants that compare two frames of the nested Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartCover
import Canon.FurtherNotions.HilbertAction.Correspondence

/-!
# Ratios of frames

Let `J` be an ideal in a chart of the Hilbert scheme.  The larger ideals `I` for which the monomials
of a frame are a basis are a chart of the fibre over `J`.  The determinants of the monomials of the
other frames in this basis are the ratios of the coordinates of a projective embedding of the fibre:
they generate the functions on the chart over those on the base, and the chart of several frames is
the locus where their ratios are invertible.

## Main definitions and results

* `Supplements.HilbertKTheory.ratio M j k`: the ratio of the frame `k` to the frame `j`.
* `Supplements.HilbertKTheory.exists_dvd_pow`: functions that are invertible where several frames
  are bases divide a power of the ratios.
* `Supplements.HilbertKTheory.eq_top_of_ratio_mem`: the ratios generate the functions.
-/

noncomputable section

open Matrix

namespace Supplements.HilbertKTheory

open Functions

variable {n : ℕ} {M M' : Finset (Finset (ℕ × ℕ))} {j k l : Frame n}

/-- The monomials of a frame in some order. -/
def enum (k : Frame n) : Fin n ≃ k.1 :=
  (k.1.equivFinOfCardEq (Finset.mem_powersetCard.1 k.2).2).symm

/-- The determinant of the monomials of the frame `k` in the basis `j`. -/
def ratio (M : Finset (Finset (ℕ × ℕ))) (j k : Frame n) : Functions M :=
  if h : j.1 ∈ M then (Matrix.of fun a b => coeff ⟨j.1, h⟩ (enum k a) (enum j b)).det else 1

theorem ratio_eq (h : j.1 ∈ M) (k : Frame n) :
    ratio M j k = (Matrix.of fun a b => coeff ⟨j.1, h⟩ (enum k a) (enum j b)).det :=
  dif_pos h

theorem ratio_self (h : j.1 ∈ M) : ratio M j j = 1 := by
  refine (ratio_eq h j).trans ((congrArg det ?_).trans det_one)
  ext a b
  rw [of_apply, coeff_basis ⟨j.1, h⟩, one_apply]
  exact if_congr (enum j).injective.eq_iff rfl rfl

theorem ratio_mul (hj : j.1 ∈ M) (hl : l.1 ∈ M) (k : Frame n) :
    ratio M j l * ratio M l k = ratio M j k := by
  rw [ratio_eq hj, ratio_eq hl, ratio_eq hj, mul_comm, ← det_mul]
  congr 1
  ext a b
  have hcard : j.1.card ≤ l.1.card := by
    rw [(Finset.mem_powersetCard.1 j.2).2, (Finset.mem_powersetCard.1 l.2).2]
  rw [of_apply, coeff_eq_sum ⟨l.1, hl⟩ ⟨j.1, hj⟩ hcard, ← Equiv.sum_comp (enum l)]
  rfl

theorem res_ratio (h : M ⊆ M') (hj : j.1 ∈ M) (k : Frame n) :
    res h (ratio M j k) = ratio M' j k := by
  rw [ratio_eq hj, ratio_eq (h hj), AlgHom.map_det]
  congr 1
  ext a b
  exact res_coeff h ⟨j.1, hj⟩ _ _

/-- A ratio as the determinant of a transition. -/
theorem ratio_eq_det_transition (h : j.1 ∈ M) (k : Frame n) :
    ratio M j k = (transition ⟨j.1, h⟩ ((enum k).symm.trans (enum j))).det := by
  rw [ratio_eq h, ← det_submatrix_equiv_self (enum k)]
  congr 1
  ext a b
  simp [transition]

/-- A function that is invertible where the frames of `S` are bases divides a power of their
ratios. -/
theorem exists_dvd_pow (h : M ⊆ M') (hj : j.1 ∈ M) {S : Finset (Frame n)}
    (hS : M' ⊆ S.image Subtype.val ∪ M) {u : Functions M} (hu : IsUnit (res h u)) :
    ∃ r : ℕ, u ∣ (∏ l ∈ S, ratio M j l) ^ r := by
  set Δ := ∏ l ∈ S, ratio M j l
  let ι : Functions M →ₐ[ℂ] Localization.Away Δ := IsScalarTower.toAlgHom ℂ (Functions M) _
  have hunit : IsUnit (ι Δ) := IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨I, hI, hle, hmem⟩ := exists_ideals_of_algHom ι
  obtain ⟨g, hg⟩ := exists_extension h hI hle hmem fun B => by
    rcases Finset.mem_union.1 (hS B.2) with hB | hB
    · obtain ⟨l, hl, hlB⟩ := Finset.mem_image.1 hB
      refine ⟨⟨j.1, hj⟩, ?_, ?_⟩
      · rw [← hlB, (Finset.mem_powersetCard.1 j.2).2, (Finset.mem_powersetCard.1 l.2).2]
      · rw [← hlB]
        refine hasMonomialBasis_of_isUnit_det ((enum l).symm.trans (enum j)) (hI ⟨j.1, hj⟩)
          (hmem ⟨j.1, hj⟩) ?_
        have h1 := (AlgHom.map_det ι
          (transition ⟨j.1, hj⟩ ((enum l).symm.trans (enum j)))).symm
        rw [← ratio_eq_det_transition] at h1
        exact (congrArg IsUnit h1).mpr
          (isUnit_of_dvd_unit (map_dvd ι (Finset.dvd_prod_of_mem _ hl)) hunit)
    · exact ⟨⟨B, hB⟩, rfl, hI ⟨B, hB⟩⟩
  refine (IsLocalization.Away.algebraMap_isUnit_iff (S := Localization.Away Δ) Δ).1 ?_
  have h1 := hu.map g
  rw [← AlgHom.comp_apply, hg] at h1
  exact h1

/-- The monomials of a Young diagram lie in a square. -/
theorem cells_subset_Iic {μ : YoungDiagram} (hμ : μ.card ≤ n + 1) :
    μ.cells ⊆ Finset.Iic (n, n) := fun m hm => by
  have h1 := YoungDiagram.mem_iff_lt_colLen.1 ((μ.mem_cells m).1 hm)
  have h2 := YoungDiagram.mem_iff_lt_rowLen.1 ((μ.mem_cells m).1 hm)
  rw [YoungDiagram.colLen_eq_card] at h1
  rw [YoungDiagram.rowLen_eq_card] at h2
  exact Finset.mem_Iic.2 ⟨Nat.lt_succ_iff.1 (h1.trans_le ((Finset.card_filter_le _ _).trans hμ)),
    Nat.lt_succ_iff.1 (h2.trans_le ((Finset.card_filter_le _ _).trans hμ))⟩

/-- The monomials of the square generate the quotients by the ideals of colength `n + 1`. -/
theorem span_coeff_eq_top (C : M) (hC : C.1.card = n + 1) :
    Submodule.span (Functions M) (coeff C '' (Finset.Iic (n, n) : Finset (ℕ × ℕ))) = ⊤ := by
  have he : ∀ μ : YoungDiagram, μ.card = n + 1 → μ.cells.card = C.1.card := fun μ hμ =>
    hμ.trans hC.symm
  let u : YoungDiagram → Functions M := fun μ =>
    if h : μ.card = n + 1 then (transition C (Finset.equivOfCardEq (he μ h))).det else 0
  have hu : ∀ μ : YoungDiagram, μ.card = n + 1 →
      IsUnit (res (Finset.subset_insert μ.cells M) (u μ)) := fun μ hμ => by
    have h1 := congrArg Matrix.det (map_transition_mul (Finset.subset_insert μ.cells M) C
      ⟨μ.cells, Finset.mem_insert_self _ _⟩ (Finset.equivOfCardEq (he μ hμ)))
    rw [det_mul, det_one, ← AlgHom.map_det] at h1
    have h2 : u μ = _ := dif_pos hμ
    rw [h2]
    exact IsUnit.of_mul_eq_one _ h1
  refine eq_top_iff.2 fun v _ => Submodule.mem_of_span_top_of_smul_mem _ _
    (span_eq_top_of_isUnit_res (hC ▸ Finset.mem_image_of_mem _ C.2) hu) v ?_
  rintro ⟨_, μ, hμ, rfl⟩
  have h2 : u μ = _ := dif_pos hμ
  set e := Finset.equivOfCardEq (he μ hμ)
  have h3 : u μ • v = ∑ b, ((v ∘ e) ᵥ* (transition C e).adjugate) b • coeff C (b : ℕ × ℕ) := by
    ext c
    obtain ⟨b, rfl⟩ := e.surjective c
    have h4 := congrFun (vecMul_vecMul (v ∘ e) (transition C e).adjugate (transition C e)) b
    rw [adjugate_mul, vecMul_smul, vecMul_one] at h4
    rw [h2, Finset.sum_apply]
    exact h4.symm
  show u μ • v ∈ _
  rw [h3]
  exact sum_mem fun b _ => Submodule.smul_mem _ _ <| Submodule.subset_span
    ⟨b, cells_subset_Iic (le_of_eq hμ) b.2, rfl⟩

/-- The coefficients of the monomials of the square are determinants of frames. -/
theorem coeff_mem_of_ratio_mem {T : Subalgebra ℂ (Functions M)} (hj : j.1 ∈ M)
    (hT : ∀ k, ratio M j k ∈ T) {m : ℕ × ℕ} (hm : m ∈ Finset.Iic (n, n)) (b : j.1) :
    coeff ⟨j.1, hj⟩ m b ∈ T := by
  by_cases hmj : m ∈ j.1
  · have h := coeff_basis ⟨j.1, hj⟩ ⟨m, hmj⟩ b
    rw [h]
    split_ifs
    · exact one_mem T
    · exact zero_mem T
  · obtain ⟨hj1, hj2⟩ := Finset.mem_powersetCard.1 j.2
    let k : Frame n := ⟨insert m (j.1.erase b), Finset.mem_powersetCard.2
      ⟨Finset.insert_subset hm ((Finset.erase_subset _ _).trans hj1), by
        rw [Finset.card_insert_of_notMem fun h => hmj (Finset.mem_of_mem_erase h),
          Finset.card_erase_add_one b.2, hj2]⟩⟩
    let i := (enum j).symm b
    have hg : ∀ a, (if a = i then m else (enum j a : ℕ × ℕ)) ∈ k.1 := fun a => by
      split_ifs with ha
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => ha ?_, (enum j a).2⟩)
        exact (enum j).injective (Subtype.ext (by simpa [i] using h))
    let σ : Fin n → Fin n := fun a => (enum k).symm ⟨_, hg a⟩
    let P : Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix σ (Equiv.refl _)
    have h1 : (1 : Matrix (Fin n) (Fin n) (Functions M)).updateRow i
        (fun a => coeff ⟨j.1, hj⟩ m (enum j a)) = (Int.castRingHom (Functions M)).mapMatrix P *
          Matrix.of fun a b => coeff ⟨j.1, hj⟩ (enum k a) (enum j b) := by
      have h2 : (Int.castRingHom (Functions M)).mapMatrix P =
          (1 : Matrix (Fin n) (Fin n) (Functions M)).submatrix σ (Equiv.refl _) := by
        ext a b
        simp only [P, RingHom.mapMatrix_apply, map_apply, submatrix_apply, one_apply]
        split_ifs <;> simp
      rw [h2, one_submatrix_mul]
      ext a b
      simp only [submatrix_apply, of_apply, updateRow_apply, Function.comp_apply, id, σ,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.apply_symm_apply]
      split_ifs
      · rfl
      · rw [coeff_basis ⟨j.1, hj⟩, one_apply]
        exact if_congr (enum j).injective.eq_iff.symm rfl rfl
    have h2 := congrArg det h1
    rw [← cramer_transpose_apply, transpose_one, cramer_one, det_mul, ← RingHom.map_det,
      ← ratio_eq hj] at h2
    have h3 : coeff ⟨j.1, hj⟩ m b = Int.castRingHom (Functions M) P.det * ratio M j k := by
      rw [← h2]
      exact congrArg (coeff ⟨j.1, hj⟩ m) ((enum j).apply_symm_apply b).symm
    rw [h3]
    exact mul_mem (intCast_mem T _) (hT k)

/-- **The ratios generate the functions** on the chart of one frame over those on the base. -/
theorem eq_top_of_ratio_mem {N : Finset (Finset (ℕ × ℕ))} (h : M ⊆ N) (hj : j.1 ∈ N)
    (hN : ∀ B ∈ N, B = j.1 ∨ B ∈ M) (hM : n + 1 ∈ M.image Finset.card)
    {T : Subalgebra ℂ (Functions N)} (hres : ∀ f, res h f ∈ T) (hT : ∀ k, ratio N j k ∈ T) :
    T = ⊤ := by
  obtain ⟨C, hC, hcard⟩ := Finset.mem_image.1 hM
  have hcard' : j.1.card ≤ C.card := by
    rw [hcard, (Finset.mem_powersetCard.1 j.2).2]
    exact n.le_succ
  -- the coefficients in the basis `j`
  have hcoeff : ∀ m (b : j.1), coeff ⟨j.1, hj⟩ m b ∈ T := fun m b => by
    have h1 : ∀ m, coeff ⟨j.1, hj⟩ m b =
        ∑ c, res h (coeff ⟨C, hC⟩ m c) * coeff ⟨j.1, hj⟩ c b := fun m => by
      rw [coeff_eq_sum ⟨C, h hC⟩ ⟨j.1, hj⟩ hcard']
      exact Finset.sum_congr rfl fun c _ => congrArg (· * _) (res_coeff h ⟨C, hC⟩ m c).symm
    let p : Submodule (Functions M) (C → Functions M) :=
      { carrier := {v | ∑ c, res h (v c) * coeff ⟨j.1, hj⟩ c b ∈ T}
        zero_mem' := by simp
        add_mem' := fun {v w} hv hw => by
          simpa [add_mul, Finset.sum_add_distrib] using add_mem hv hw
        smul_mem' := fun f v hv => by
          simpa [mul_assoc, Finset.mul_sum] using mul_mem (hres f) hv }
    have hp : p = ⊤ := by
      rw [eq_top_iff, ← span_coeff_eq_top ⟨C, hC⟩ hcard]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨m, hm, rfl⟩
      show _ ∈ T
      rw [← h1]
      exact coeff_mem_of_ratio_mem hj hT hm b
    rw [h1]
    exact (hp ▸ Submodule.mem_top : coeff ⟨C, hC⟩ m ∈ p)
  refine eq_top_of_coeff_mem T fun ⟨B, hB⟩ m b => ?_
  rcases hN B hB with rfl | hB'
  · exact hcoeff m b
  · rw [← res_coeff h ⟨B, hB'⟩ m b]
    exact hres _

end Supplements.HilbertKTheory

end
