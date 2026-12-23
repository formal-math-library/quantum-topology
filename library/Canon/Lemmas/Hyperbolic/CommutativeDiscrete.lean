/-
Commutative discrete subgroups of SL(2, ℂ).
-/
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Kleinian.SubgroupTranslates.Inherit
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.GroupTheory.Finiteness

/-!
# Commutative discrete groups of matrices are finitely generated

The centraliser of a matrix of `SL(2, ℂ)` other than `±1` consists, in suitable coordinates, of
diagonal matrices or of signed translations.  A discrete group inside it maps to `ℂ` by the
logarithm of the first entry's modulus or by the translation, with finitely many elements over
every bounded set, so it is finitely generated.

## Main results

* `Hyperbolic.group_fg_of_finite_preimage`: groups with such a map to a real space.
* `Hyperbolic.fg_of_commute`: commutative discrete subgroups of `SL(2, ℂ)`.
-/

open Set Filter Topology Matrix
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

open Jorgensen

/-- A group with a homomorphism to a finite-dimensional real space under which the preimages of
bounded sets are finite is finitely generated. -/
theorem group_fg_of_finite_preimage {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ψ : G →* Multiplicative E)
    (h : ∀ r : ℝ, {g | ‖(ψ g).toAdd‖ ≤ r}.Finite) : Group.FG G := by
  let L : Submodule ℤ E := AddSubgroup.toIntSubmodule ψ.range.toAddSubgroup'
  have : DiscreteTopology L := by
    refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
    refine isOpen_singleton_of_finite_mem_nhds x (Metric.closedBall_mem_nhds x one_pos) ?_
    refine Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine (((h (‖(x : E)‖ + 1)).image fun g => (ψ g).toAdd).subset ?_)
    rintro _ ⟨⟨y, g, hg⟩, hy, rfl⟩
    have hgy : (ψ g).toAdd = y := by rw [hg]; rfl
    refine ⟨g, ?_, hgy⟩
    have : dist y (x : E) ≤ 1 := hy
    show ‖(ψ g).toAdd‖ ≤ _
    rw [hgy]
    linarith [norm_le_norm_add_norm_sub' y (x : E), dist_eq_norm y (x : E)]
  obtain ⟨T, hT⟩ := (Module.Finite.iff_fg.1 (instModuleFinite_of_discrete_submodule L) :)
  obtain ⟨S, hS⟩ : ∃ S : Finset G, ∀ t ∈ T, ∃ g ∈ S, (ψ g).toAdd = t := by
    classical
    have hmem : ∀ t ∈ T, ∃ g : G, (ψ g).toAdd = t := fun t ht => by
      obtain ⟨g, hg⟩ : t ∈ L := hT ▸ Submodule.subset_span ht
      exact ⟨g, by rw [hg]; rfl⟩
    choose! f hf using hmem
    exact ⟨T.image f, fun t ht => ⟨f t, Finset.mem_image_of_mem f ht, hf t ht⟩⟩
  refine Group.fg_iff.2 ⟨(S : Set G) ∪ ψ.ker, ?_, S.finite_toSet.union ?_⟩
  · refine top_unique fun g _ => ?_
    have hle : Submodule.span ℤ (T : Set E) ≤ AddSubgroup.toIntSubmodule
        ((Subgroup.closure (S : Set G)).map ψ).toAddSubgroup' := by
      refine Submodule.span_le.2 fun t ht => ?_
      obtain ⟨s, hs, rfl⟩ := hS t ht
      exact ⟨s, Subgroup.subset_closure hs, rfl⟩
    obtain ⟨c, hc, hcg⟩ := hle (show (ψ g).toAdd ∈ _ by rw [hT]; exact ⟨g, rfl⟩)
    have hk : c⁻¹ * g ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, show ψ c = ψ g from hcg, inv_mul_cancel]
    simpa using mul_mem (Subgroup.closure_mono subset_union_left hc)
      (Subgroup.subset_closure (Or.inr hk : c⁻¹ * g ∈ (S : Set G) ∪ ψ.ker))
  · exact (h 0).subset fun g hg => by simp [MonoidHom.mem_ker.1 hg]

/-- A commutative discrete subgroup of `SL(2, ℂ)` is finitely generated. -/
theorem fg_of_commute {H : Subgroup SL(2, ℂ)} [DiscreteTopology H]
    (hH : ∀ A ∈ H, ∀ B ∈ H, Commute A B) : H.FG := by
  by_cases htriv : ∀ A ∈ H, A = 1 ∨ A = -1
  · exact (Subgroup.fg_iff _).2 ⟨H, Subgroup.closure_eq H,
      ((finite_singleton (-1 : SL(2, ℂ))).insert 1).subset fun A hA => by simpa using htriv A hA⟩
  simp only [not_forall, not_or] at htriv
  obtain ⟨A, hA, h1, h2⟩ := htriv
  obtain ⟨P, hP⟩ := exists_conj_normalForm h1 h2
  let H' := H.map (MulAut.conj P).toMonoidHom
  have : DiscreteTopology H' := discreteTopology_map_conj H P
  have hcomm : ∀ B ∈ H', Commute (P * A * P⁻¹) B := by
    rintro _ ⟨B, hB, rfl⟩
    exact (hH A hA B hB).map (MulAut.conj P)
  suffices h : Group.FG H' by
    refine (Group.fg_iff_subgroup_fg H).1 (Group.fg_of_surjective
      (f := (H.equivMapOfInjective (MulAut.conj P).toMonoidHom
        (MulAut.conj P).injective).symm.toMonoidHom) (MulEquiv.surjective _))
  rcases hP with ⟨u, hu, e⟩ | ⟨s, hs, e⟩
  · obtain ⟨d00, d01, d10, d11⟩ := diagHom_apply u
    have hne : (u : ℂ) - (u : ℂ)⁻¹ ≠ 0 := fun hv => hu (by
      field_simp at hv
      linear_combination hv)
    have key : ∀ Z ∈ H', Z 0 1 = 0 ∧ Z 1 0 = 0 ∧ Z 0 0 * Z 1 1 = 1 := by
      intro Z hZ
      have hc := (hcomm Z hZ).eq
      rw [e] at hc
      have a1 := congrArg (fun g : SL(2, ℂ) => g 0 1) hc
      have a2 := congrArg (fun g : SL(2, ℂ) => g 1 0) hc
      simp only [mul_apply_two, d00, d01, d10, d11] at a1 a2
      have z01 : Z 0 1 = 0 := (mul_eq_zero.1 (by linear_combination a1)).resolve_left hne
      refine ⟨z01, (mul_eq_zero.1 (by linear_combination -a2)).resolve_left hne, ?_⟩
      linear_combination det_eq Z + Z 1 0 * z01
    have hz : ∀ Z ∈ H', Z 0 0 ≠ 0 := fun Z hZ h0 => by simpa [h0] using (key Z hZ).2.2
    let ψ : H' →* Multiplicative ℝ :=
      MonoidHom.mk' (fun Z => .ofAdd (Real.log ‖(Z : SL(2, ℂ)) 0 0‖)) fun Z W => by
        rw [← ofAdd_add, ← Real.log_mul (norm_ne_zero_iff.2 (hz _ Z.2))
          (norm_ne_zero_iff.2 (hz _ W.2)), ← norm_mul, Subgroup.coe_mul, mul_apply_two,
          (key _ Z.2).1, zero_mul, add_zero]
    refine group_fg_of_finite_preimage ψ fun r => ?_
    refine Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine Kleinian.SubgroupTranslates.finite_of_bounded (G := H') (C := Real.exp r) ?_ ?_
    · rintro _ ⟨Z, -, rfl⟩
      exact Z.2
    · rintro _ ⟨Z, hZ, rfl⟩ i j
      obtain ⟨h01, h10, hdet⟩ := key _ Z.2
      have hr : |Real.log ‖(Z : SL(2, ℂ)) 0 0‖| ≤ r := hZ
      have hpos : 0 < ‖(Z : SL(2, ℂ)) 0 0‖ := norm_pos_iff.2 (hz _ Z.2)
      have h00 : ‖(Z : SL(2, ℂ)) 0 0‖ ≤ Real.exp r :=
        (Real.exp_log hpos).symm.le.trans (Real.exp_le_exp.2 (abs_le.1 hr).2)
      have h11 : ‖(Z : SL(2, ℂ)) 1 1‖ ≤ Real.exp r := by
        rw [eq_inv_of_mul_eq_one_right hdet, norm_inv, ← Real.exp_log hpos, ← Real.exp_neg]
        exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hr).1])
      fin_cases i <;> fin_cases j
      exacts [h00, by simp [h01, (Real.exp_pos r).le], by simp [h10, (Real.exp_pos r).le], h11]
  · obtain ⟨d00, d01, d10, d11⟩ := jordanBlock_apply s hs
    have key : ∀ Z ∈ H', Z 1 0 = 0 ∧ Z 1 1 = Z 0 0 ∧ Z 0 0 * Z 0 0 = 1 := by
      intro Z hZ
      have hc := (hcomm Z hZ).eq
      rw [e] at hc
      have a1 := congrArg (fun g : SL(2, ℂ) => g 0 0) hc
      have a2 := congrArg (fun g : SL(2, ℂ) => g 0 1) hc
      simp only [mul_apply_two, d00, d01, d10, d11] at a1 a2
      have z10 : Z 1 0 = 0 := by linear_combination a1
      have z11 : Z 1 1 = Z 0 0 := by linear_combination a2
      exact ⟨z10, z11, by linear_combination det_eq Z + Z 0 1 * z10 - Z 0 0 * z11⟩
    let ψ : H' →* Multiplicative ℂ :=
      MonoidHom.mk' (fun Z => .ofAdd ((Z : SL(2, ℂ)) 0 0 * (Z : SL(2, ℂ)) 0 1)) fun Z W => by
        obtain ⟨z10, z11, zsq⟩ := key _ Z.2
        obtain ⟨w10, w11, wsq⟩ := key _ W.2
        rw [← ofAdd_add, Subgroup.coe_mul, mul_apply_two, mul_apply_two, w10, w11]
        congr 1
        linear_combination (W : SL(2, ℂ)) 0 0 * (W : SL(2, ℂ)) 0 1 * zsq +
          (Z : SL(2, ℂ)) 0 0 * (Z : SL(2, ℂ)) 0 1 * wsq
    refine group_fg_of_finite_preimage ψ fun r => ?_
    refine Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine Kleinian.SubgroupTranslates.finite_of_bounded (G := H') (C := max 1 r) ?_ ?_
    · rintro _ ⟨Z, -, rfl⟩
      exact Z.2
    · rintro _ ⟨Z, hZ, rfl⟩ i j
      obtain ⟨z10, z11, zsq⟩ := key _ Z.2
      have hn : ‖(Z : SL(2, ℂ)) 0 0‖ = 1 := by
        have := congrArg norm zsq
        rw [norm_mul, norm_one] at this
        nlinarith [norm_nonneg ((Z : SL(2, ℂ)) 0 0)]
      have hr : ‖(Z : SL(2, ℂ)) 0 0 * (Z : SL(2, ℂ)) 0 1‖ ≤ r := hZ
      rw [norm_mul, hn, one_mul] at hr
      fin_cases i <;> fin_cases j
      exacts [hn.le.trans (le_max_left _ _), hr.trans (le_max_right _ _), by simp [z10],
        by simpa [z11] using hn.le.trans (le_max_left _ r)]

end Hyperbolic
