/-
Vectors of a vertex chart with bounded branch points.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerMap
import Canon.Lemmas.GromovWitten.Orbibundle.Extension
import Canon.Lemmas.GromovWitten.VirtualClass.VertexChart

/-!
# Vectors with bounded branch points

The vectors of a vertex chart that belong to functions with branch points in a disc form a compact
set: the moduli space of curves is compact, and only the zero vectors have all branch points at `0`.

## Main results

* `GromovWitten.Orbibundle.isCompact_of_homogeneous`: the vectors at which a homogeneous function
  is bounded.
* `GromovWitten.VertexChart.exists_isCompact`: bounded branch points.
-/

open Set Topology StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten

/-- The vectors of a closed invariant set at which a homogeneous function is bounded form a compact
set, if the function is positive off the zero section. -/
theorem Orbibundle.isCompact_of_homogeneous {D v : ℕ} {B : Type u} [TopologicalSpace B]
    [CompactSpace B] [T2Space B] {chart : B → OrbifoldChart D B} {w : Fin v → ℕ}
    (E : Orbibundle chart w) {Z : Set E.Total} (hZ : IsClosed Z) {k : ℕ} (hk : k ≠ 0)
    {φ : E.Total → ℝ} (hφ : ContinuousOn φ Z)
    (hs : ∀ x ∈ Z, ∀ t, E.scale t x ∈ Z ∧ φ (E.scale t x) = ‖t‖ ^ k * φ x)
    (h0 : ∀ x ∈ Z, x ∉ range E.zero → 0 < φ x) (R : ℝ) : IsCompact {x ∈ Z | φ x ≤ R} := by
  obtain ⟨g, hgc, hg0, -, hg⟩ := E.exists_bump
  have hS : IsCompact (tsupport g ∩ Z) := hgc.isCompact.inter_right hZ
  obtain ⟨δ, hδ, hδS⟩ := hS.exists_forall_le' (hφ.mono inter_subset_right)
    fun x hx => h0 x hx.2 (disjoint_left.1 hg0 hx.1)
  set T := max 1 (R / δ)
  refine ((isCompact_range E.zero.continuous).union
    (((isCompact_closedBall (0 : ℂ) T).prod hS).image E.continuous_scale)).of_isClosed_subset
      (hφ.preimage_isClosed_of_isClosed hZ isClosed_Iic) fun x ⟨hx, hxR⟩ => ?_
  by_cases hx0 : x ∈ range E.zero
  · exact Or.inl hx0
  obtain ⟨t, ht⟩ := hg x hx0
  have hR : 0 < R := (h0 x hx hx0).trans_le hxR
  have h1 := hδS _ ⟨subset_tsupport _ ht.ne', (hs x hx t).1⟩
  rw [(hs x hx t).2] at h1
  refine Or.inr ⟨((t⁻¹ : ℂˣ), E.scale t x), ⟨mem_closedBall_zero_iff.2 ?_,
    subset_tsupport _ ht.ne', (hs x hx t).1⟩, ?_⟩
  · have h2 : ‖((t⁻¹ : ℂˣ) : ℂ)‖ ^ k ≤ R / δ := by
      rw [Units.val_inv_eq_inv_val, norm_inv, inv_pow, le_div_iff₀ hδ, inv_mul_le_iff₀
        (pow_pos (norm_pos_iff.2 t.ne_zero) k)]
      exact h1.trans (mul_le_mul_of_nonneg_left hxR (by positivity))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hk).1
      (h2.trans ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hk)))
  · change E.scale ((t⁻¹ : ℂˣ) : ℂ) (E.scale t x) = x
    rw [← E.mul_scale, ← Units.val_mul, inv_mul_cancel, Units.val_one, E.one_scale]

/-- The same for the total space of a curve bundle. -/
theorem CurveBundle.isCompact_of_homogeneous {g n : ℕ} {ι : Type} [Finite ι] {w : ι → ℕ}
    (V : CurveBundle g n w) (hw : ∀ i, 0 < w i) {Z : Set V.Total} (hZ : IsClosed Z) {k : ℕ}
    (hk : k ≠ 0) {φ : V.Total → ℝ} (hφ : ContinuousOn φ Z)
    (hs : ∀ x ∈ Z, ∀ t : ℂ, t • x ∈ Z ∧ φ (t • x) = ‖t‖ ^ k * φ x)
    (h0 : ∀ x ∈ Z, x ∉ range V.zeroSection → 0 < φ x) (R : ℝ) : IsCompact {x ∈ Z | φ x ≤ R} := by
  by_cases hg : 2 < 2 * g + n
  · let E := (V.reindex (Finite.equivFin ι).symm).smallOrbibundle (fun _ => hw _) hg
    obtain ⟨i, -, hi, hi0⟩ := V.exists_homeomorph_small (Finite.equivFin ι).symm hw hg
    have h := E.isCompact_of_homogeneous (Z := i.symm ⁻¹' Z) (hZ.preimage i.symm.continuous) hk
      (φ := φ ∘ i.symm) (hφ.comp i.symm.continuous.continuousOn fun _ h => h) (fun x hx t => by
        have h1 : i.symm (E.scale t x) = t • i.symm x := by
          rw [← i.apply_symm_apply x, hi, i.symm_apply_apply, i.symm_apply_apply]
        simpa only [mem_preimage, Function.comp_apply, h1] using hs _ hx t)
      (fun x hx hx0 => h0 _ hx fun h1 => hx0 (by simpa using (hi0 _).2 h1)) R
    convert i.isCompact_preimage.2 h using 1
    ext x
    change _ ↔ i.symm (i x) ∈ Z ∧ φ (i.symm (i x)) ≤ R
    rw [i.symm_apply_apply]
    rfl
  · have : IsEmpty V.Total := ⟨fun x => (isEmpty_moduli_of_le_two (not_lt.1 hg)).false x.proj⟩
    exact (Set.eq_empty_of_isEmpty {x ∈ Z | φ x ≤ R}) ▸ isCompact_empty

/-- The zero section is closed. -/
theorem CurveBundle.isClosed_range_zeroSection {g n : ℕ} {ι : Type} [Finite ι] {w : ι → ℕ}
    (V : CurveBundle g n w) (hw : ∀ i, 0 < w i) : IsClosed (range V.zeroSection) := by
  by_cases hg : 2 < 2 * g + n
  · obtain ⟨i, -, -, hi⟩ := V.exists_homeomorph_small (Finite.equivFin ι).symm hw hg
    convert (Orbibundle.isClosed_range_zero _).preimage i.continuous using 1
    exact Set.ext fun x => (hi x).symm
  · have : IsEmpty V.Total := ⟨fun x => (isEmpty_moduli_of_le_two (not_lt.1 hg)).false x.proj⟩
    exact (Set.eq_empty_of_isEmpty (range V.zeroSection)) ▸ isClosed_empty

/-- Multiples of zero vectors are zero. -/
theorem CurveBundle.smul_mem_range_zeroSection {g n : ℕ} {ι : Type} {w : ι → ℕ}
    {V : CurveBundle g n w} {x : V.Total} (hx : x ∈ range V.zeroSection) (t : ℂ) :
    t • x ∈ range V.zeroSection := by
  obtain ⟨C, v, rfl⟩ := Total.exists_mk x
  rw [Total.smul_mk, Total.mk_mem_range_zeroSection, Total.mk_mem_range_zeroSection.1 hx, map_zero]

namespace VertexChart

variable {g n m r : ℕ} (X : VertexChart g n m r)

/-- The vectors that belong to functions are a closed set. -/
theorem isClosed_zeros (hm : 0 < m) : IsClosed X.zeros :=
  (CurveBundle.isClosed_range_zeroSection _ fun _ => Nat.mul_pos hm one_pos).preimage
    X.residue.continuous

variable {X} in
/-- Multiples of vectors that belong to functions do so. -/
theorem smul_mem_zeros {x : X.bundle.Total} (hx : x ∈ X.zeros) (t : ℂ) : t • x ∈ X.zeros :=
  (congrArg (· ∈ range _) (X.residue_smul t x)).mpr (CurveBundle.smul_mem_range_zeroSection hx t)

/-- **Vectors with bounded branch points** lie in a compact set. -/
theorem exists_isCompact (hm : 0 < m) (R : ℝ) : ∃ K ⊆ X.zeros, IsCompact K ∧
    ∀ x ∈ X.zeros, (∀ b ∈ X.branch x, ‖b‖ ≤ R) → x ∈ K := by
  let φ : X.bundle.Total → ℝ := fun x =>
    ∑ l ∈ Finset.Icc 1 r, ‖powerSum l (X.branch x)‖ ^ (r.factorial / l)
  have hl : ∀ l ∈ Finset.Icc 1 r, l * (r.factorial / l) = r.factorial := fun l hl =>
    Nat.mul_div_cancel' (Nat.dvd_factorial (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2)
  refine ⟨_, fun x hx => hx.1, X.bundle.isCompact_of_homogeneous X.weight_pos (X.isClosed_zeros hm)
    (k := m * r.factorial) (mul_ne_zero hm.ne' r.factorial_ne_zero) (φ := φ)
    (continuousOn_finsetSum _ fun l _ => ((X.continuousOn_powerSum l).norm.pow _))
    (fun x hx t => ⟨smul_mem_zeros hx t, ?_⟩) (fun x hx hx0 => ?_)
    (∑ l ∈ Finset.Icc 1 r, (r * |R| ^ l) ^ (r.factorial / l)), fun x hx h => ⟨hx, ?_⟩⟩
  · simp only [φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl' => ?_
    have h1 : powerSum l (X.branch (t • x)) = (t ^ m) ^ l * powerSum l (X.branch x) := by
      simp [X.branch_smul x hx t, powerSum_apply, mul_pow, Multiset.sum_map_mul_left]
    rw [h1, norm_mul, mul_pow, norm_pow, norm_pow, ← pow_mul, ← pow_mul, hl l hl']
  · by_contra hle
    have h0 : ∀ l ∈ Finset.Icc 1 r, ‖powerSum l (X.branch x)‖ ^ (r.factorial / l) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => by positivity).1
        (le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun l _ => by positivity))
    refine hx0 (X.eq_zero_of_branch x hx (eq_of_powerSum_eq (by simp [X.card_branch x hx])
      fun l h1 h2 => ?_))
    rw [X.card_branch x hx] at h2
    rw [norm_eq_zero.1 (pow_eq_zero_iff'.1 (h0 l (Finset.mem_Icc.2 ⟨h1, h2⟩))).1,
      powerSum_replicate, zero_pow (by omega), mul_zero]
  · refine Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [powerSum_apply]
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ (|R| ^ l) fun y hy => ?_).trans ?_
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hy
      rw [Function.comp_apply, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((h b hb).trans (le_abs_self R)) l
    · rw [Multiset.card_map, X.card_branch x hx, nsmul_eq_mul]

end VertexChart

end GromovWitten

end
