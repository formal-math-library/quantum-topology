/-
The component of the double of an odd root of non-zero length of a root datum.
-/
import Canon.Lemmas.LieSuper.Kac.NoIsotropic
import Canon.Lemmas.LieSuper.Kac.RootComponentForm
import Canon.Lemmas.LieSuper.Kac.RootDatumMixed

/-!
# The component of the double of an odd root of non-zero length

Let `d` be an odd root of non-zero length of a root datum of a Lie superalgebra.  The component
of the even root `2 d`, with the odd roots of non-zero length whose doubles lie in it, satisfies
the laws of a root datum without isotropic odd roots.  Hence these odd roots are the vectors
`±δ j` of an orthogonal frame of one length through `d`, and the component of `2 d` consists of
the vectors `±δ j ± δ l` and `±2 δ j`.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.laws_component`: the laws, for the component of an even
  root.
* `LieSuperalgebraB.SuperRootDatum.exists_frameC_of_form_ne_zero`: the frame through `d`.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The component of an even root `e`, with the odd roots of non-zero length whose doubles lie
in it, satisfies the laws of a root datum without isotropic odd roots. -/
theorem laws_component (D : SuperRootDatum K V) (e : V) :
    NoIsotropic.Laws D.form (D.component e)
      {c | c ∈ D.odd ∧ D.form c c ≠ 0 ∧ (2 : K) • c ∈ D.component e} where
  symm := D.form_symm
  finite := (D.finite_even.union D.finite_odd).subset
    (Set.union_subset_union (D.component_subset e) fun _ hc => hc.1)
  int := by
    rintro g hg b (hb | hb)
    · obtain ⟨n, hn, -⟩ := D.exists_int_even hg.1 hb.1
      exact ⟨n, hn⟩
    · obtain ⟨n, hn, -⟩ := D.exists_int_odd hg.1 hb.1
      exact ⟨n, hn⟩
  refl_even := by
    intro g hg b hb n hn
    have h1 := D.reflect_mem_component hb hg
    rwa [reflect_apply, D.cartan_eq_of_two_mul_form_eq (D.form_self_ne_zero g hg.1) hn,
      Int.cast_smul_eq_zsmul] at h1
  refl_odd := by
    intro g hg b hb n hn
    have hg0 := D.form_self_ne_zero g hg.1
    have h1 : D.reflect g b = b - n • g := by
      rw [reflect_apply, D.cartan_eq_of_two_mul_form_eq hg0 hn, Int.cast_smul_eq_zsmul]
    rw [← h1]
    refine ⟨D.reflect_mem_odd hg.1 hb.1, ?_, ?_⟩
    · rw [D.form_reflect_reflect hg0]
      exact hb.2.1
    · rw [← D.reflect_smul]
      exact D.reflect_mem_component hb.2.2 hg
  mul := fun g hg c hc => D.smul_mem_even g hg.1 c hc.1
  even := fun g hg => D.form_self_ne_zero g hg.1
  odd := fun c hc => ⟨hc.2.1, by
    rw [← two_smul K]
    exact hc.2.2⟩
  irr := by
    intro S hS hSne horth
    -- a member of the component in `S`
    obtain ⟨g, hgS, hg⟩ : ∃ g ∈ S, g ∈ D.component e := by
      obtain ⟨a, ha⟩ := hSne
      rcases hS ha with ha' | ha'
      · exact ⟨a, ha, ha'⟩
      · refine ⟨(2 : K) • a, ?_, ha'.2.2⟩
        by_contra h2
        have h3 := horth a ha _ (Or.inl ha'.2.2) h2
        rw [map_smul, smul_eq_mul, mul_eq_zero, or_iff_right two_ne_zero] at h3
        exact ha'.2.1 h3
    -- the component lies in `S`
    have hE : ∀ b ∈ D.component e, b ∈ S := by
      intro b hb
      rw [← D.component_eq_of_mem hg] at hb
      obtain ⟨-, hl⟩ := hb
      induction hl with
      | refl => exact hgS
      | @tail u b hl' huv ih =>
        by_contra hbS
        refine huv.2.2 (horth u ih b (Or.inl ?_) hbS)
        rw [← D.component_eq_of_mem hg]
        exact ⟨huv.2.1, hl'.tail huv⟩
    refine Set.Subset.antisymm hS ?_
    rintro b (hb | hb)
    · exact hE b hb
    · by_contra hbS
      have h3 := horth _ (hE _ hb.2.2) b (Or.inr hb) hbS
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero,
        or_iff_right two_ne_zero] at h3
      exact hb.2.1 h3

/-- **The frame of an odd root of non-zero length.**  An odd root `d` of non-zero length lies
in an orthogonal frame `δ` of odd roots of the length of `d` such that the component of the even
root `2 d` consists of the vectors `±δ j ± δ l` with `j ≠ l` and `±2 δ j`. -/
theorem exists_frameC_of_form_ne_zero (D : SuperRootDatum K V) {d : V} (hd : d ∈ D.odd)
    (hdd : D.form d d ≠ 0) :
    ∃ (n : ℕ) (δ : Fin n → V) (j₀ : Fin n), δ j₀ = d ∧
      (∀ j l, D.form (δ j) (δ l) = if j = l then D.form d d else 0) ∧
      (∀ j, δ j ∈ D.odd) ∧ ∀ v, v ∈ D.component ((2 : K) • d) ↔ IsFrameRootC K δ v := by
  have he : (2 : K) • d ∈ D.even := D.two_smul_mem_even d hd hdd
  have hL := D.laws_component ((2 : K) • d)
  obtain ⟨n, δ, j₀, hj₀, hmem, horth, hcover⟩ :=
    hL.exists_frame ⟨hd, hdd, D.self_mem_component he⟩
  have hf : NoIsotropic.IsFrame D.form _ _ δ := ⟨hL, hmem, horth, hcover⟩
  refine ⟨n, δ, j₀, hj₀, fun j l => ?_, fun j => (hmem j).1, hf.mem_even_iff j₀.pos⟩
  rw [hf.apply_eq, hf.norm_eq j j₀, hj₀]

end SuperRootDatum

end LieSuperalgebraB
