import Canon.Lemmas.Kontsevich.Bracketed.BottomMeridians
import Canon.Lemmas.Kontsevich.Bracketed.GapTerms

/-!
# The series of the gaps in the group of a string link

The series of the gaps of a bracketed word in letters of degree one are homogeneous in every degree.
So the group of a string link has homomorphisms to series that carry the labels of the gaps on the
top line to the inverses of the series of the gaps.

## Main results

* `FurtherNotions.BracketedIntegral.gap_mem`
* `FurtherNotions.BracketedIntegral.exists_hom_gap`
-/

open Associator PowerSeries Kontsevich Kontsevich.Bracketed

namespace FurtherNotions.BracketedIntegral

variable {K : Type*} [CommRing K] {A : Type*} [Ring A] [Algebra K A]
  {𝒜 : ℕ → Submodule K A} [SetLike.GradedMonoid 𝒜]
  {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}

theorem eval_mem {x y : A} (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) : eval φ x y ∈ GradedCompletion 𝒜 :=
  fun d => by
    rw [coeff_eval]
    exact FreeAlgebra.lift_mem_of_mem_gradedPart (Fin.forall_fin_two.2 ⟨hx, hy⟩) d _
      (GradedCompletion.component_mem d φ)

omit [SetLike.GradedMonoid 𝒜] in
theorem letterSum_mem {a : ℕ → A} (ha : ∀ p, a p ∈ 𝒜 1) (s n : ℕ) : letterSum a s n ∈ 𝒜 1 :=
  Submodule.sum_mem _ fun p _ => ha (s + p)

theorem pow_mem_degree {x : A} (hx : x ∈ 𝒜 1) (n : ℕ) : x ^ n ∈ 𝒜 n := by
  simpa using SetLike.pow_mem_graded n hx

variable [Algebra ℚ K]

theorem treeGap_mem {a : ℕ → A} (ha : ∀ p, a p ∈ 𝒜 1) :
    ∀ (t : FreeMagma Unit) (s i : ℕ), treeGap φ a t s i ∈ GradedCompletion 𝒜
  | .of _, s, i => by
    rw [treeGap]
    split_ifs
    · exact one_mem _
    · intro d
      rw [expSeries, coeff_mk]
      exact Submodule.smul_mem _ _ (pow_mem_degree (ha s) d)
  | .mul u v, s, i => by
    have hx := letterSum_mem ha s u.length
    have hy := letterSum_mem ha (s + u.length) v.length
    have hz := Submodule.sub_mem _ (Submodule.neg_mem _ hx) hy
    have hh : halfExp K (letterSum a s u.length) ∈ GradedCompletion 𝒜 := fun d => by
      rw [coeff_halfExp]
      exact Submodule.smul_mem _ _ (pow_mem_degree hx d)
    simp only [treeGap]
    split_ifs
    · exact mul_mem (mul_mem (eval_mem hx hz) (treeGap_mem ha u s i)) (eval_mem hz hx)
    · exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (eval_mem hx hz) hh)
        (eval_mem hy hx)) (treeGap_mem ha v _ _)) (eval_mem hx hy)) hh) (eval_mem hz hx)

/-- The series of the gaps are homogeneous in every degree when the letters have degree one. -/
theorem gap_mem {a : ℕ → A} (ha : ∀ p, a p ∈ 𝒜 1) (w : NonAssocWord Unit) (i : ℕ) :
    gap φ a w i ∈ GradedCompletion 𝒜 := by
  cases w using WithOne.recOneCoe with
  | one => exact one_mem _
  | coe t => exact treeGap_mem ha t 0 i

/-- The series of the gaps are units of the completion. -/
theorem exists_units_gap (hφ : IsDrinfeldAssociator (1 : K) φ) {a : ℕ → A} (ha : ∀ p, a p ∈ 𝒜 1)
    (w : NonAssocWord Unit) (i : ℕ) :
    ∃ G : (GradedCompletion 𝒜)ˣ, (G.val : PowerSeries A) = gap φ a w i := by
  obtain ⟨G, hG⟩ := GradedCompletion.isUnit_of_component_zero_eq_one
    (⟨gap φ a w i, gap_mem ha w i⟩ : GradedCompletion 𝒜)
    ((coeff_zero_eq_constantCoeff_apply _).trans (constantCoeff_gap hφ a w i))
  exact ⟨G, congrArg _ hG⟩

/-- The lassos are units of the completion. -/
theorem exists_units_lasso (hφ : IsDrinfeldAssociator (1 : K) φ) {a : ℕ → A} (ha : ∀ p, a p ∈ 𝒜 1)
    (w : NonAssocWord Unit) (i : ℕ) :
    ∃ u : (GradedCompletion 𝒜)ˣ, (u.val : PowerSeries A) = lasso φ a w i := by
  obtain ⟨G, hG⟩ := exists_units_gap hφ ha w i
  obtain ⟨H, hH⟩ := exists_units_gap hφ ha w (i + 1)
  refine ⟨G⁻¹ * H, ?_⟩
  rw [Units.val_mul, Subalgebra.coe_mul, hH, ← gap_mul_lasso hφ, ← hG, ← mul_assoc,
    ← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one, one_mul]

/-- **The labels on the top line as series.** For every string link there is a homomorphism of its
group to series with the constant term `1` that carries the meridians of the top face to the lassos,
hence the labels of the gaps on the top line to the inverses of the series of the gaps. -/
theorem exists_hom_gap {m : ℕ} {p : Fin m → ℝ} {T : TangleB m 0} (hT : T.IsStringLink p)
    (hφ : IsDrinfeldAssociator (1 : K) φ) {a : ℕ → A} {w : NonAssocWord Unit}
    {r : Equiv.Perm (Fin m)} {u : Fin m → (GradedCompletion 𝒜)ˣ}
    (hu : ∀ x, ((u x).val : PowerSeries A) = lasso φ a w (r x))
    {c : ℕ → (FundamentalGroup ↥T.complement T.basePoint)ᵐᵒᵖ} (h0 : c 0 = 1)
    (hc : ∀ x, c (r x) * (c (r x + 1))⁻¹ = hT.meridianHom (.of x)) :
    ∃ ρ : (FundamentalGroup ↥T.complement T.basePoint)ᵐᵒᵖ →* (GradedCompletion 𝒜)ˣ,
      (∀ g, GradedCompletion.component 𝒜 0 (ρ g : GradedCompletion 𝒜) = 1) ∧
        ρ.comp hT.meridianHom = FreeGroup.lift u ∧
          ∀ i ≤ m, ((ρ (c i))⁻¹.val : PowerSeries A) = gap φ a w i := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_hom_meridian hT (u := u) fun x =>
    (congrArg (coeff 0) (hu x)).trans ((coeff_zero_eq_constantCoeff_apply _).trans
      (constantCoeff_lasso hφ a w _))
  refine ⟨ρ, hρ0, hρ, fun i hi => ?_⟩
  induction i with
  | zero => rw [h0, map_one, inv_one, gap_zero hφ]; rfl
  | succ i ih =>
    obtain ⟨x, hx⟩ := r.surjective ⟨i, hi⟩
    have h1 : ρ (c i) * (ρ (c (i + 1)))⁻¹ = u x := by
      have h2 := congrArg ρ (hc x)
      rw [hx, map_mul, map_inv] at h2
      exact h2.trans ((DFunLike.congr_fun hρ _).trans FreeGroup.lift_apply_of)
    rw [← gap_mul_lasso hφ, ← ih (by omega), show i = (r x : ℕ) by rw [hx], ← hu,
      ← Subalgebra.coe_mul, ← Units.val_mul, ← h1, hx, inv_mul_cancel_left]

end FurtherNotions.BracketedIntegral
