/-
Least levels of classes of a transposed complex.
-/
import Canon.Lemmas.Homology.CokernelLevels
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Levels of a transposed complex

Let two complexes over a field have bases indexed by one finite type, let the differential of the
second be the transpose of that of the first, and let the second have at each index the weight
`c - w` for the weight `w` of the first.  The transpose of the cycles is the quotient by the
boundaries, so the second has a class below `c - s` exactly if the classes of the first are not all
below a level less than `s`.

## Main results

* `Homology.exists_class_iff_not_spanned`: a subspace and its annihilator.
* `Homology.hasClassBelowLevel_transpose_iff`: the levels.
-/

open Module

namespace Homology

variable {K ι A B : Type*} [Field K] [Finite ι] [AddCommGroup A] [Module K A] [AddCommGroup B]
  [Module K B]

/-- A cycle of the transposed complex in the annihilator of `T` that is no boundary exists exactly
if not every class has a cycle in `T`. -/
theorem exists_class_iff_not_spanned [FiniteDimensional K A] (e : B ≃ₗ[K] Dual K A)
    {dA : A →ₗ[K] A} {dB : B →ₗ[K] B} (hd : ∀ v, e (dB v) = dA.dualMap (e v))
    (hdd : ∀ v, dA (dA v) = 0) (T : Submodule K A) :
    (∃ z, e z ∈ T.dualAnnihilator ∧ dB z = 0 ∧ z ∉ LinearMap.range dB) ↔
      ¬ ∀ z, dA z = 0 → ∃ v ∈ T, dA v = 0 ∧ z - v ∈ LinearMap.range dA := by
  have hker : ∀ z, dB z = 0 ↔ e z ∈ (LinearMap.range dA).dualAnnihilator := fun z => by
    rw [← LinearMap.ker_dualMap_eq_dualAnnihilator_range, LinearMap.mem_ker, ← hd,
      LinearEquiv.map_eq_zero_iff]
  have hrange : ∀ z, z ∈ LinearMap.range dB ↔ e z ∈ (LinearMap.ker dA).dualAnnihilator :=
      fun z => by
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    refine ⟨fun ⟨v, hv⟩ => ⟨e v, by rw [← hd, hv]⟩, fun ⟨φ, hφ⟩ => ⟨e.symm φ, e.injective ?_⟩⟩
    rw [hd, e.apply_symm_apply, hφ]
  have key : (∀ z, dA z = 0 → ∃ v ∈ T, dA v = 0 ∧ z - v ∈ LinearMap.range dA) ↔
      LinearMap.ker dA ≤ T ⊔ LinearMap.range dA := by
    refine forall_congr' fun z => imp_congr_right fun hz => ?_
    rw [Submodule.mem_sup]
    refine ⟨fun ⟨v, hv, _, hr⟩ => ⟨v, hv, z - v, hr, by abel⟩,
      fun ⟨v, hv, _, ⟨u, rfl⟩, h⟩ => ⟨v, hv, ?_, u, by rw [← h]; abel⟩⟩
    rw [← hz, ← h, map_add, hdd, add_zero]
  rw [key, ← Subspace.dualAnnihilator_le_dualAnnihilator_iff, Submodule.dualAnnihilator_sup_eq,
    SetLike.not_le_iff_exists]
  refine ⟨fun ⟨z, h1, h2, h3⟩ => ⟨e z, ⟨h1, (hker z).1 h2⟩, fun h => h3 ((hrange z).2 h)⟩,
    fun ⟨φ, ⟨h1, h2⟩, h3⟩ => ⟨e.symm φ, by simpa using h1, (hker _).2 (by simpa using h2),
      fun h => h3 (by simpa using (hrange _).1 h)⟩⟩

/-- **Levels of the transposed complex.**  A class below `c - s` for the weight `c - w` exists
exactly if the classes are below no level less than `s` for the weight `w`. -/
theorem hasClassBelowLevel_transpose_iff (b : Basis ι K A) (b' : Basis ι K B) {dA : A →ₗ[K] A}
    {dB : B →ₗ[K] B} (hd : ∀ x y, b'.repr (dB (b' y)) x = b.repr (dA (b x)) y)
    (hdd : ∀ v, dA (dA v) = 0) {w : ι → ℝ} {c : ℝ} {LA : ℝ → Submodule K A}
    {LB : ℝ → Submodule K B} (hA : ∀ s v, v ∈ LA s ↔ ∀ x, b.repr v x ≠ 0 → w x ≤ s)
    (hB : ∀ s v, v ∈ LB s ↔ ∀ x, b'.repr v x ≠ 0 → c - w x ≤ s) (s : ℝ) :
    HasClassBelowLevel dB LB (c - s) ↔ ∀ s', s' < s → ¬ SpannedBelowLevel dA LA s' := by
  classical
  cases nonempty_fintype ι
  have : FiniteDimensional K A := b.finiteDimensional_of_finite
  set e : B ≃ₗ[K] Dual K A := b'.equiv b.dualBasis (Equiv.refl ι)
  have he : ∀ v x, e v (b x) = b'.repr v x := fun v x => by
    conv_lhs => rw [← b'.sum_repr v]
    simp only [e, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Basis.equiv_apply, Equiv.refl_apply, Basis.dualBasis_apply_self]
    simp
  have hde : ∀ v, e (dB v) = dA.dualMap (e v) := by
    refine LinearMap.congr_fun (f := e.toLinearMap ∘ₗ dB) (g := dA.dualMap ∘ₗ e.toLinearMap) ?_
    refine b'.ext fun y => b.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he, hd,
      LinearMap.dualMap_apply, Basis.equiv_apply, Equiv.refl_apply, Basis.dualBasis_apply]
  -- the chains strictly below `s`, and the annihilator of these
  set T : Submodule K A := Submodule.span K (b '' {x | w x < s}) with hT
  have hmem : ∀ v, v ∈ T ↔ ∀ x, b.repr v x ≠ 0 → w x < s := fun v => by
    rw [hT, b.mem_span_image]
    exact ⟨fun h x hx => h (Finsupp.mem_support_iff.2 hx),
      fun h x hx => h x (Finsupp.mem_support_iff.1 hx)⟩
  have hann : ∀ z, e z ∈ T.dualAnnihilator ↔ z ∈ LB (c - s) := fun z => by
    rw [Submodule.mem_dualAnnihilator, hB]
    refine ⟨fun h x hx => ?_, fun h v hv => ?_⟩
    · by_contra hlt
      exact hx (he z x ▸ h (b x) (Submodule.subset_span ⟨x, by
        simp only [Set.mem_ofPred_eq]; linarith, rfl⟩))
    · rw [← b.sum_repr v, map_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [map_smul, he]
      by_cases hx : b.repr v x = 0
      · rw [hx, zero_smul]
      · rw [show b'.repr z x = 0 by
          by_contra hz; linarith [h x hz, (hmem v).1 hv x hx], smul_zero]
  refine ((exists_congr fun z => and_congr_left' (hann z).symm).trans
    (exists_class_iff_not_spanned e hde hdd T)).trans ?_
  refine ⟨fun h s' hs' hsp => h fun z hz => (hsp z hz).imp fun v hv =>
    ⟨(hmem v).2 fun x hx => ((hA s' v).1 hv.1 x hx).trans_lt hs', hv.2⟩, fun h hsp => ?_⟩
  -- finitely many weights below `s` lie below some smaller number
  obtain ⟨s', hs', hle⟩ : ∃ s' < s, ∀ x, w x < s → w x ≤ s' := by
    refine ⟨(insert (s - 1) ((Finset.univ.filter fun x => w x < s).image w)).max'
      (Finset.insert_nonempty _ _), ?_, fun x hx => Finset.le_max' _ _
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
        rfl⟩))⟩
    simp [Finset.max'_lt_iff]
  exact h s' hs' fun z hz => (hsp z hz).imp fun v hv =>
    ⟨(hA s' v).2 fun x hx => hle x ((hmem v).1 hv.1 x hx), hv.2⟩

end Homology
