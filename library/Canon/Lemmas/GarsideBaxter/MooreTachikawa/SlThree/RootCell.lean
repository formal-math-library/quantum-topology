/-
The root cell of the trinion of SL₃.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Chart
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CoordRelations
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.RootBracket
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.RootGenerators
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The functions on the root cell of the trinion of `SL₃`

Where the entry `t` of the third moment at `(0, 2)` is invertible the twenty-two functions of the
root cell are coordinates.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.rootFunction`: the functions of the root cell.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.mem_adjoin_root`: with the inverse of `t` they give every
  coordinate.
* `GarsideBaxter.MooreTachikawa.SlThree.exists_rootPolynomial`: every function is a polynomial in
  them after multiplication by a power of `t`.
* `GarsideBaxter.MooreTachikawa.SlThree.existsUnique_rootPoint`: a point with `t` invertible is
  an assignment of values to them.
-/

noncomputable section

open MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- A coordinate of the root cell as a function on the trinion. -/
def rootFunction (k : RootVar) : PantsFunctions :=
  Ideal.Quotient.mk pantsIdeal (rootCoord k)

/-- A function of the root cell through the coordinates. -/
theorem rootFunction_eq (k : RootVar) : rootFunction k =
    coord (rootTerm k).1 + (rootTerm k).2.2 • coord (rootTerm k).2.1 := by
  rw [rootFunction, rootCoord, map_add]
  exact congrArg _ (map_smul (Ideal.Quotient.mkₐ ℂ pantsIdeal) _ _)

/-- The function `t`. -/
theorem rootFunction_t : rootFunction .t = coord (.moment 2 0 2) := by
  simp [rootFunction_eq, rootTerm]

/-- Where `t` is a unit the coordinates are polynomials in the functions of the root cell and the
inverse of `t`. -/
theorem mem_adjoin_root {B : Type} [CommRing B] [Algebra ℂ B] (Φ : PantsFunctions →ₐ[ℂ] B) {r : B}
    (hr : r * Φ (rootFunction .t) = 1) (x : Var) :
    Φ (coord x) ∈ Algebra.adjoin ℂ (insert r (Set.range fun k ↦ Φ (rootFunction k))) := by
  set S := Algebra.adjoin ℂ (insert r (Set.range fun k ↦ Φ (rootFunction k)))
  set X₀ := Triple.ofCoord (Φ ∘ coord)
  obtain ⟨hx, -, hx''⟩ := relations_ofCoord Φ
  have hk : ∀ k, Φ (rootFunction k) ∈ S := fun k ↦
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  rw [rootFunction_t] at hr
  have hd : Triple.IsRootData S X₀ :=
    ⟨by simpa [rootFunction_eq, rootTerm, X₀, Triple.ofCoord] using hk .t,
      by simpa [rootFunction_eq, rootTerm, X₀, Triple.ofCoord] using hk .m,
      by simpa [rootFunction_eq, rootTerm, X₀, Triple.ofCoord] using hk .n,
      by simpa [rootFunction_eq, rootTerm, X₀, Triple.ofCoord, sub_eq_add_neg] using hk .h,
      fun i j ↦ by simpa [rootFunction_eq, rootTerm, X₀, Triple.ofCoord] using hk (.a i j),
      fun i j ↦ by simpa [rootFunction_eq, rootTerm, X₀, Triple.ofCoord] using hk (.b i j)⟩
  obtain ⟨hm, hQ, hP⟩ := Triple.IsRootData.mem (x := X₀) hr
    (Algebra.subset_adjoin (Set.mem_insert _ _)) hx hx'' hd
  have hu : ∀ u : Fin 3 → Fin 3, ![u 0, u 1, u 2] = u := fun u ↦ by
    funext l
    fin_cases l <;> rfl
  cases x with
  | moment l i j => exact hm l i j
  | tensor u => exact hu u ▸ hQ (u 0) (u 1) (u 2)
  | cotensor u => exact hu u ▸ hP (u 0) (u 1) (u 2)

/-- Every function is a polynomial in the functions of the root cell after multiplication by a
power of `t`. -/
theorem exists_rootPolynomial (f : PantsFunctions) :
    ∃ (P : MvPolynomial RootVar ℂ) (N : ℕ),
      coord (.moment 2 0 2) ^ N * f = aeval rootFunction P := by
  rw [← rootFunction_t]
  set t := rootFunction .t
  let L := Localization.Away t
  let ι : PantsFunctions →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ PantsFunctions L
  let r : L := IsLocalization.Away.invSelf t
  have hr : r * ι t = 1 := (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf t)
  have hf : ι f ∈ Algebra.adjoin ℂ (insert r (Set.range fun k ↦ ι (rootFunction k))) := by
    have h : Algebra.adjoin ℂ (Set.range coord) ≤
        (Algebra.adjoin ℂ (insert r (Set.range fun k ↦ ι (rootFunction k)))).comap ι :=
      Algebra.adjoin_le <| Set.range_subset_iff.2 fun x ↦ mem_adjoin_root ι hr x
    exact h (adjoin_range_coord ▸ Algebra.mem_top)
  have key : ∀ b ∈ Algebra.adjoin ℂ (insert r (Set.range fun k ↦ ι (rootFunction k))),
      ∃ (P : MvPolynomial RootVar ℂ) (N : ℕ), ι (t ^ N) * b = ι (aeval rootFunction P) := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      rcases Set.mem_insert_iff.1 hb with rfl | ⟨k, rfl⟩
      · exact ⟨1, 1, by rw [map_one, map_one, pow_one, mul_comm, hr]⟩
      · exact ⟨X k, 0, by simp⟩
    | algebraMap c =>
      exact ⟨C c, 0, by rw [pow_zero, map_one, one_mul, aeval_C, AlgHom.commutes]⟩
    | add b b' _ _ h h' =>
      obtain ⟨P, N, h⟩ := h
      obtain ⟨P', N', h'⟩ := h'
      refine ⟨X .t ^ N' * P + X .t ^ N * P', N + N', ?_⟩
      simp only [map_add, map_mul, map_pow, aeval_X, ← h, ← h'] at h h' ⊢
      ring
    | mul b b' _ _ h h' =>
      obtain ⟨P, N, h⟩ := h
      obtain ⟨P', N', h'⟩ := h'
      refine ⟨P * P', N + N', ?_⟩
      simp only [map_mul, map_pow, ← h, ← h'] at h h' ⊢
      ring
  obtain ⟨P, N, h⟩ := key _ hf
  rw [← map_mul] at h
  obtain ⟨⟨_, M, rfl⟩, hM⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers t) h
  refine ⟨X .t ^ M * P, M + N, ?_⟩
  rw [map_mul, map_pow, aeval_X, pow_add, mul_assoc]
  exact hM

/-- The function `t` is not nilpotent. -/
theorem not_isNilpotent_rootFunction_t : ¬IsNilpotent (rootFunction .t) := by
  rintro ⟨n, hn⟩
  let g : SpecialLinearGroup (Fin 3) ℂ :=
    ⟨!![1, 0, 1; 0, 1, 0; 0, 0, 1], by simp [det_fin_three]⟩
  have h := congrArg (orbitEval (fun _ ↦ g) ![1, 0, -1] (by simp [Fin.sum_univ_three])) hn
  rw [map_pow, map_zero, rootFunction_t, orbitEval_coord] at h
  have e : orbitPoint (fun _ ↦ g) ![1, 0, -1] (.moment 2 0 2) = -2 := by
    simp only [orbitPoint, SpecialLinearGroup.coe_inv]
    simp [g, Fin.sum_univ_three, adjugate_fin_three]
    norm_num
  rw [e] at h
  exact two_ne_zero (neg_eq_zero.1 (eq_zero_of_pow_eq_zero h))

/-- **The points of the root cell**: every assignment of values to its functions with `t` a unit is
that of one point. -/
theorem existsUnique_rootPoint {P : PoissonAlgebra ℂ PantsFunctions}
    (hP : ∀ x y, P.bracket (coord x) (coord y) = Ideal.Quotient.mk pantsIdeal (bracketTable x y))
    {K : Type} [CommRing K] [Algebra ℂ K] (e : RootVar → K) (ht : IsUnit (e .t)) :
    ∃! χ : PantsFunctions →ₐ[ℂ] K, ∀ k, χ (rootFunction k) = e k := by
  let ι : PantsFunctions →ₐ[ℂ] Localization.Away (rootFunction .t) :=
    IsScalarTower.toAlgHom ℂ PantsFunctions (Localization.Away (rootFunction .t))
  let ψ := ι.comp (Ideal.Quotient.mkₐ ℂ pantsIdeal)
  have hψ : ∀ k k', ψ (rootBracket k k') =
      ι (P.bracket (rootFunction k) (rootFunction k')) := fun k k' ↦ by
    simp [ψ, rootBracket, rootFunction_eq, hP, map_add, LinearMap.add_apply, smul_add, smul_smul,
      Ideal.Quotient.mkₐ_eq_mk]
    module
  refine existsUnique_chartPoint P rootFunction (fun d hd ↦ ?_) (q := X .t) (aeval_X _ _) ?_
    not_isNilpotent_rootFunction_t e (by rwa [aeval_X])
  · refine eq_zero_of_sum_mul_rootBracket ψ ?_ fun k ↦ ?_
    · show IsUnit (ι (coord (.moment 2 0 2)))
      rw [← rootFunction_t]
      exact IsLocalization.Away.algebraMap_isUnit _
    · simp only [hψ]
      exact hd k
  · set L := Localization.Away (rootFunction .t)
    set r : L := IsLocalization.Away.invSelf (rootFunction .t)
    set S := Algebra.adjoin ℂ (insert r (Set.range fun k ↦ ι (rootFunction k)))
    have hr : r * ι (rootFunction .t) = 1 :=
      (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf _)
    have hf : ∀ f, ι f ∈ S := fun f ↦ by
      have h : Algebra.adjoin ℂ (Set.range coord) ≤ S.comap ι :=
        Algebra.adjoin_le <| Set.range_subset_iff.2 fun x ↦ mem_adjoin_root ι hr x
      exact h (adjoin_range_coord ▸ Algebra.mem_top)
    refine eq_top_iff.2 fun z _ ↦ ?_
    obtain ⟨⟨f, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (rootFunction .t)) z
    have e : z = ι f * r ^ n := by
      rw [show ι f = algebraMap _ L f from rfl, ← h]
      show z = z * ι (rootFunction .t ^ n) * r ^ n
      rw [map_pow, mul_assoc, ← mul_pow, mul_comm (ι _) r, hr, one_pow, mul_one]
    exact e ▸ mul_mem (hf f) (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) n)

end GarsideBaxter.MooreTachikawa.SlThree
