import Canon.Lemmas.GarsideBaxter.Artin.Affine.Basic
import Canon.Lemmas.GarsideBaxter.NonCrossing.Parabolic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Root classes of an irreducible affine matrix

Modulo `δ` there are only finitely many roots, and the group acts on `V / ℝ δ` through a finite
group. The roots vanishing at a form with a positive value at `δ` are carried by one element into
a proper standard subsystem, so two roots take only finitely many angles.

* `GarsideBaxter.finite_setOf_isRoot_supported`: the roots of a proper subsystem.
* `GarsideBaxter.exists_dotProduct_eq_zero`: forms vanishing on independent vectors.
* `GarsideBaxter.exists_supported_of_dotProduct_eq_zero`: roots vanishing at a common form.
* `GarsideBaxter.finite_image_mkQ_isRoot`: the finitely many classes.
* `GarsideBaxter.exists_pow_sub_mem`: a power of each element is a translation.
-/

open Matrix Module

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- A root that vanishes at a non-negative form is supported where the form vanishes. -/
theorem IsRoot.apply_eq_zero_of_dotProduct {α z : B → ℝ} (h : IsRoot M α) (hz : 0 ≤ z)
    (hαz : z ⬝ᵥ α = 0) {r : B} (hr : z r ≠ 0) : α r = 0 := by
  rcases h.nonneg_or_nonpos with hα | hα
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (hz s) (hα s)).1 hαz r
      (Finset.mem_univ r)
    exact (mul_eq_zero.1 this).resolve_left hr
  · have := (Finset.sum_eq_zero_iff_of_nonpos fun s _ =>
      mul_nonpos_of_nonneg_of_nonpos (hz s) (hα s)).1 hαz r (Finset.mem_univ r)
    exact (mul_eq_zero.1 this).resolve_left hr

/-- A proper standard subsystem has finitely many roots. -/
theorem finite_setOf_isRoot_supported (hM : M.IsIrreducibleAffine) {T : Set B}
    (hT : T ≠ Set.univ) : {α | IsRoot M α ∧ ∀ r ∉ T, α r = 0}.Finite := by
  have := finite_parabolicSubgroup hM hT
  refine Set.Finite.of_finite_fibers (reflectionOf M) ?_ fun g hg => ?_
  · refine (Set.toFinite (M.toCoxeterSystem.parabolicSubgroup T : Set M.Group)).subset ?_
    rintro _ ⟨α, hα, rfl⟩
    exact hα.1.reflectionOf_mem_parabolic hα.2
  · obtain ⟨α, hα, rfl⟩ := hg
    refine ((Set.finite_singleton (-α)).insert α).subset ?_
    rintro β ⟨hβ, hβg⟩
    rcases (reflectionOf_eq_iff hα.1 hβ.1).1 (Set.mem_singleton_iff.1 hβg).symm with rfl | rfl <;>
      simp

/-- Finitely many vectors that are independent modulo `δ` vanish together at a form whose value
at `δ` is `1`. -/
theorem exists_dotProduct_eq_zero (hM : M.IsIrreducibleAffine) {ι : Type*} [Fintype ι]
    (v : ι → B → ℝ)
    (hv : ∀ c : ι → ℝ, cartanForm M (∑ i, c i • v i) (∑ i, c i • v i) = 0 → c = 0) :
    ∃ f : B → ℝ, f ⬝ᵥ nullVector M = 1 ∧ ∀ i, f ⬝ᵥ v i = 0 := by
  obtain ⟨s⟩ := hM.1.nonempty
  set g : B → ℝ := Pi.single s (nullVector M s)⁻¹
  let G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun c j => cartanForm M (v j) (∑ i, c i • v i)
      map_add' := fun c d => funext fun j => by
        simp [add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun a c => funext fun j => by
        simp [← smul_smul, ← Finset.smul_sum, map_smul] }
  have hG : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    refine hv c ?_
    rw [map_sum (cartanForm M (∑ i, c i • v i))]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, cartanForm_comm, show cartanForm M (v j) (∑ i, c i • v i) = 0 from
      congrFun hc j, smul_zero]
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hG fun j => -(g ⬝ᵥ v j)
  refine ⟨g + M.geometricCartanMatrix *ᵥ ∑ i, c i • v i, ?_, fun j => ?_⟩
  · rw [add_dotProduct, single_dotProduct, inv_mul_cancel₀ (nullVector_pos hM s).ne',
      dotProduct_comm, dotProduct_mulVec_comm hM.2.1.1, mulVec_nullVector, dotProduct_zero,
      add_zero]
  · rw [add_dotProduct, dotProduct_comm (M.geometricCartanMatrix *ᵥ _), ← cartanForm_eq_dotProduct,
      show cartanForm M (v j) (∑ i, c i • v i) = -(g ⬝ᵥ v j) from congrFun hc j, add_neg_cancel]

/-- One element carries all the roots vanishing at a form with a positive value at `δ` into a
proper standard subsystem. -/
theorem exists_supported_of_dotProduct_eq_zero (hM : M.IsIrreducibleAffine) {f : B → ℝ}
    (hf : 0 < f ⬝ᵥ nullVector M) : ∃ (w : M.Group) (T : Set B), T ≠ Set.univ ∧
      ∀ α, IsRoot M α → f ⬝ᵥ α = 0 → ∀ r ∉ T, M.titsRepresentation w α r = 0 := by
  obtain ⟨w, hw⟩ := exists_dualTitsRepresentation_nonneg hM hf
  refine ⟨w, CoxeterMatrix.zeroSet (M.dualTitsRepresentation w f), fun hu => hf.ne' ?_,
    fun α hα hαf r hr => (hα.apply w).apply_eq_zero_of_dotProduct hw ?_ hr⟩
  · rw [← dualTitsRepresentation_dotProduct_nullVector w f]
    exact Finset.sum_eq_zero fun s _ => by
      rw [show M.dualTitsRepresentation w f s = 0 from Set.eq_univ_iff_forall.1 hu s, zero_mul]
  · rw [dualTitsRepresentation_dotProduct, Representation.inv_self_apply, hαf]

/-- Two vectors of square length `2` with form of absolute value less than `2` have a positive
definite span. -/
theorem eq_zero_of_cartanForm_pair_eq_zero {α β : B → ℝ} (hα : cartanForm M α α = 2)
    (hβ : cartanForm M β β = 2) (hk : |cartanForm M α β| < 2) {a b : ℝ}
    (h : cartanForm M (a • α + b • β) (a • α + b • β) = 0) : a = 0 ∧ b = 0 := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hα, hβ,
    cartanForm_comm M β α] at h
  set k := cartanForm M α β
  obtain ⟨h1, h2⟩ := abs_lt.1 hk
  have hb : b = 0 := by
    refine mul_self_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left (?_ : 4 - k * k ≠ 0))
    · nlinarith [sq_nonneg (2 * a + k * b), mul_nonneg (show 0 ≤ 4 - k * k by nlinarith)
        (mul_self_nonneg b)]
    · nlinarith
  subst hb
  exact ⟨mul_self_eq_zero.1 (by linarith), rfl⟩

/-- Two roots take only finitely many values of the form of absolute value less than `2`. -/
theorem finite_setOf_cartanForm_eq (hM : M.IsIrreducibleAffine) :
    {k : ℝ | |k| < 2 ∧ ∃ α β, IsRoot M α ∧ IsRoot M β ∧ cartanForm M α β = k}.Finite := by
  classical
  let R : Set (B → ℝ) := ⋃ T ∈ {T : Set B | T ≠ Set.univ}, {α | IsRoot M α ∧ ∀ r ∉ T, α r = 0}
  have hR : R.Finite :=
    (Set.toFinite _).biUnion fun T hT => finite_setOf_isRoot_supported hM hT
  refine (hR.image2 (fun a b => cartanForm M a b) hR).subset ?_
  rintro k ⟨hk, α, β, hα, hβ, rfl⟩
  obtain ⟨f, hf, hv⟩ := exists_dotProduct_eq_zero hM ![α, β] fun c hc => by
    rw [Fin.sum_univ_two] at hc
    obtain ⟨h0, h1⟩ := eq_zero_of_cartanForm_pair_eq_zero hα.cartanForm_self hβ.cartanForm_self
      hk hc
    exact funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  obtain ⟨w, T, hT, hsupp⟩ := exists_supported_of_dotProduct_eq_zero hM (hf ▸ one_pos)
  exact ⟨_, Set.mem_biUnion hT ⟨hα.apply w, hsupp α hα (hv 0)⟩, _,
    Set.mem_biUnion hT ⟨hβ.apply w, hsupp β hβ (hv 1)⟩, cartanForm_titsRepresentation M w α β⟩

/-- **There are finitely many roots modulo `δ`.** -/
theorem finite_image_mkQ_isRoot (hM : M.IsIrreducibleAffine) :
    ((ℝ ∙ nullVector M).mkQ '' {α | IsRoot M α}).Finite := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : Finset ℝ, ∀ k, k ∈ K ↔
      k = -2 ∨ |k| < 2 ∧ ∃ α β, IsRoot M α ∧ IsRoot M β ∧ cartanForm M α β = k :=
    ⟨insert (-2) (finite_setOf_cartanForm_eq hM).toFinset, fun k => by simp⟩
  have hne : K.Nonempty := ⟨-2, (hK _).2 (.inl rfl)⟩
  set ε := (K.image fun k => 4 - 2 * k).min' (hne.image _)
  have hε : 0 < ε := by
    refine (Finset.lt_min'_iff _ _).2 fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    rcases (hK k).1 hk with rfl | ⟨h, -⟩
    · norm_num
    · linarith [(abs_lt.1 h).2]
  refine Set.finite_coe_iff.1 (finite_of_bounded_of_separated_mod hM
    (fun c : (ℝ ∙ nullVector M).mkQ '' {α | IsRoot M α} => c.2.choose) hε (C := 2)
    (fun c => le_of_eq c.2.choose_spec.1.cartanForm_self) fun a b hab => Subtype.ext ?_)
  have ha : IsRoot M _ := a.2.choose_spec.1
  have hb : IsRoot M _ := b.2.choose_spec.1
  rw [← a.2.choose_spec.2, ← b.2.choose_spec.2, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, Submodule.mem_span_singleton]
  set α := a.2.choose
  set β := b.2.choose
  have hq : cartanForm M (α - β) (α - β) = 4 - 2 * cartanForm M α β := by
    simp only [map_sub, LinearMap.sub_apply, ha.cartanForm_self, hb.cartanForm_self,
      cartanForm_comm M β α]
    ring
  have hle : |cartanForm M α β| ≤ 2 := by
    refine abs_le_of_sq_le_sq ?_ zero_le_two
    have := sq_dotProduct_mulVec_le hM.2.1 α β
    rw [← cartanForm_eq_dotProduct, ← cartanForm_eq_dotProduct, ← cartanForm_eq_dotProduct,
      ha.cartanForm_self, hb.cartanForm_self] at this
    linarith
  rcases lt_or_eq_of_le hle with h | h
  · exact absurd hab (not_lt.2 (hq.symm ▸ Finset.min'_le _ _
      (Finset.mem_image_of_mem _ ((hK _).2 (.inr ⟨h, α, β, ha, hb, rfl⟩)))))
  rcases (abs_eq zero_le_two).1 h with h | h
  · obtain ⟨c, hc⟩ := (cartanForm_self_eq_zero_iff hM).1 (hq.trans (by rw [h]; norm_num))
    exact ⟨c, hc.symm⟩
  · exact absurd hab (not_lt.2 (hq.symm ▸ Finset.min'_le _ _
      (Finset.mem_image_of_mem _ ((hK _).2 (.inl h)))))

/-- The group acts on the vectors modulo `δ` through a finite set of maps: some power of each
element moves every vector by a multiple of `δ`. -/
theorem exists_pow_sub_mem (hM : M.IsIrreducibleAffine) (w : M.Group) :
    ∃ h, 0 < h ∧ ∀ x : B → ℝ,
      M.titsRepresentation (w ^ h) x - x ∈ ℝ ∙ nullVector M := by
  classical
  have := (finite_image_mkQ_isRoot hM).to_subtype
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite fun (n : ℕ) (s : B) =>
    (⟨(ℝ ∙ nullVector M).mkQ (M.titsRepresentation (w ^ n) (Pi.single s 1)),
      Set.mem_image_of_mem _ ((isRoot_single M s).apply _)⟩ :
      (ℝ ∙ nullVector M).mkQ '' {α | IsRoot M α})
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (by omega)
  have hs : ∀ s, M.titsRepresentation (w ^ j) (Pi.single s 1) -
      M.titsRepresentation (w ^ i) (Pi.single s 1) ∈ ℝ ∙ nullVector M := fun s =>
    (Submodule.Quotient.eq _).1 (congrArg Subtype.val (congrFun h s)).symm
  have hx : ∀ x : B → ℝ, M.titsRepresentation (w ^ j) x - M.titsRepresentation (w ^ i) x ∈
      ℝ ∙ nullVector M := fun x => by
    rw [pi_eq_sum_univ' x, map_sum, map_sum, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun s _ => by
      rw [map_smul, map_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ (hs s)
  refine ⟨j - i, by omega, fun x => ?_⟩
  have := hx (M.titsRepresentation (w ^ i)⁻¹ x)
  rw [Representation.self_inv_apply, ← End.mul_apply, ← map_mul] at this
  rwa [pow_sub w hlt.le]

end GarsideBaxter
