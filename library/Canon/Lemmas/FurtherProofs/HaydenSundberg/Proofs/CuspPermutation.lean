import Canon.Lemmas.Hyperbolic.CuspCommute
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.FillingKernel

/-!
# The action of a symmetry on the cusps

An automorphism of the group of a hyperbolic 3-manifold with rank two cusps permutes the groups of
the cusps, up to conjugation, and acts on each by an automorphism of the lattice of slopes. If it
preserves the kernel of a filling map, it permutes the filled cusps with their slopes.

## Main results

* `FurtherProofs.HaydenSundberg.exists_cuspMap`: the permutation of the cusps.
* `FurtherProofs.HaydenSundberg.mem_iff_and_map_slope`: the slopes of a filling.
-/

noncomputable section

open Matrix Set Hyperbolic

namespace FurtherProofs.HaydenSundberg

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- The element `m i ^ x * l i ^ y` of the group of the `i`-th cusp. -/
abbrev cuspElement (B : S.CuspBasis k) (i : Fin k) (d : ℤ × ℤ) : S.Γ :=
  B.meridian i ^ d.1 * B.longitude i ^ d.2

theorem cuspElement_zsmul_add (B : S.CuspBasis k) (i : Fin k) (d e c : ℤ × ℤ) :
    cuspElement B i (c.1 • d + c.2 • e) = cuspElement B i d ^ c.1 * cuspElement B i e ^ c.2 := by
  rw [cuspElement, B.zpow_mul_zpow_add, B.zpow_mul_zpow_zsmul, B.zpow_mul_zpow_zsmul]

theorem commute_cuspElement (B : S.CuspBasis k) (i : Fin k) (d e : ℤ × ℤ) :
    Commute (cuspElement B i d) (cuspElement B i e) := by
  change _ * _ = _ * _
  rw [← B.zpow_mul_zpow_add, ← B.zpow_mul_zpow_add, add_comm]

/-- **A symmetry permutes the cusps**: an automorphism of the group carries the group of each cusp
onto a conjugate of the group of a cusp. -/
theorem exists_cuspMap (B : S.CuspBasis k)
    (hπ : Function.Surjective (moebius.subgroupComap S.Γ)) (ψ : S.Γ ≃* S.Γ) (i : Fin k) :
    ∃ (j : Fin k) (γ : S.Γ) (A : (ℤ × ℤ) ≃+ (ℤ × ℤ)), ∀ d,
      γ * ψ (cuspElement B i d) * γ⁻¹ = cuspElement B j (A d) := by
  have hxy : ψ (B.meridian i) * ψ (B.longitude i) = ψ (B.longitude i) * ψ (B.meridian i) := by
    rw [← map_mul, B.meridian_mul_longitude, map_mul]
  obtain ⟨j, γ, d, e, hd, he⟩ := B.exists_conj_eq_of_commute hπ hxy fun m n h => by
    rw [← map_zpow, ← map_zpow, ← map_mul, map_eq_one_iff _ ψ.injective] at h
    have := B.zpow_mul_zpow_injective i (a₁ := (m, n)) (a₂ := 0) (by simpa using h)
    simpa using this
  let f : ℤ × ℤ →+ ℤ × ℤ :=
    { toFun := fun c => c.1 • d + c.2 • e
      map_zero' := by simp
      map_add' := fun c c' => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel }
  have hf : ∀ c, γ * ψ (cuspElement B i c) * γ⁻¹ = cuspElement B j (f c) := fun c => by
    change _ = cuspElement B j (c.1 • d + c.2 • e)
    rw [cuspElement_zsmul_add]
    change _ = (B.meridian j ^ d.1 * B.longitude j ^ d.2) ^ c.1 *
      (B.meridian j ^ e.1 * B.longitude j ^ e.2) ^ c.2
    rw [← hd, ← he, conj_zpow, conj_zpow, map_mul, map_zpow, map_zpow]
    group
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun c hc => by
    have h := hf c
    rw [hc, show cuspElement B j 0 = 1 by simp [cuspElement], conj_eq_one_iff] at h
    have h1 : ψ (cuspElement B i c) = 1 := h
    exact B.zpow_mul_zpow_injective i (a₂ := 0)
      (by simpa using (map_eq_one_iff _ ψ.injective).1 h1)
  refine ⟨j, γ, AddEquiv.ofBijective f ⟨hinj, fun z => ?_⟩, hf⟩
  have hψ := ψ.apply_symm_apply (γ⁻¹ * cuspElement B j z * γ)
  set w := ψ.symm (γ⁻¹ * cuspElement B j z * γ)
  obtain ⟨c, hc⟩ := B.exists_eq_of_conj_eq i hπ (γ := w) (d := (1, 0)) (d' := (1, 0)) (by simp) (by
    refine ψ.injective ?_
    have h1 : ψ (B.meridian i) = γ⁻¹ * cuspElement B j d * γ := by
      change _ = γ⁻¹ * (B.meridian j ^ d.1 * B.longitude j ^ d.2) * γ
      rw [← hd]
      group
    have h2 := commute_cuspElement B j z d
    simp only [zpow_one, zpow_zero, mul_one, map_mul, map_inv, hψ, h1]
    calc γ⁻¹ * cuspElement B j z * γ * (γ⁻¹ * cuspElement B j d * γ) *
          (γ⁻¹ * cuspElement B j z * γ)⁻¹ =
          γ⁻¹ * (cuspElement B j z * cuspElement B j d) * (cuspElement B j z)⁻¹ * γ := by group
      _ = _ := by rw [h2.eq]; group)
  refine ⟨c, B.zpow_mul_zpow_injective j ?_⟩
  change cuspElement B j (f c) = cuspElement B j z
  rw [← hf, cuspElement, ← hc, hψ]
  group

/-- An automorphism that preserves the kernel of a filling map permutes the filled cusps and
carries slopes to slopes. -/
theorem mem_iff_and_map_slope {B : S.CuspBasis k} {G : Type*} [Group G] {J : Set (Fin k)}
    {s : Fin k → ℤ × ℤ} {ρ : S.Γ →* G} (hρ : IsFillingMap B.meridian B.longitude J s ρ)
    (hs : ∀ i ∈ J, s i ≠ 0) {ψ : S.Γ ≃* S.Γ} (hψ : ∀ g, ρ (ψ g) = 1 ↔ ρ g = 1) {i j : Fin k}
    {γ : S.Γ} {A : (ℤ × ℤ) ≃+ (ℤ × ℤ)}
    (hA : ∀ d, γ * ψ (cuspElement B i d) * γ⁻¹ = cuspElement B j (A d)) :
    (i ∈ J ↔ j ∈ J) ∧ (i ∈ J → A (s i) = s j ∨ A (s i) = -s j) := by
  have key : ∀ d, ρ (cuspElement B j (A d)) = 1 ↔ ρ (cuspElement B i d) = 1 := fun d => by
    rw [← hA, map_mul, map_mul, map_inv, conj_eq_one_iff, hψ]
  have hmem : ∀ i ∈ J, ∀ d, ρ (cuspElement B i d) = 1 ↔ ∃ n : ℤ, d = n • s i := fun i hi d => by
    rw [hρ.eq_one_iff_of_mem i hi]
    exact exists_congr fun n =>
      ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨by rw [h]; rfl, by rw [h]; rfl⟩⟩
  have hnot : ∀ i ∉ J, ∀ d, ρ (cuspElement B i d) = 1 ↔ d = 0 := fun i hi d => by
    rw [hρ.eq_one_iff_of_notMem i hi]
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => by simp [h]⟩
  have hij : i ∈ J ↔ j ∈ J := by
    constructor
    · intro hi
      by_contra hj
      have h := (key (s i)).2 ((hmem i hi _).2 ⟨1, (one_smul _ _).symm⟩)
      rw [hnot j hj, map_eq_zero_iff _ A.injective] at h
      exact hs i hi h
    · intro hj
      by_contra hi
      have h := (key (A.symm (s j))).1 (by
        rw [A.apply_symm_apply]; exact (hmem j hj _).2 ⟨1, (one_smul _ _).symm⟩)
      rw [hnot i hi, map_eq_zero_iff _ A.symm.injective] at h
      exact hs j hj h
  refine ⟨hij, fun hi => ?_⟩
  obtain ⟨t, ht⟩ := (hmem j (hij.1 hi) _).1
    ((key (s i)).2 ((hmem i hi _).2 ⟨1, (one_smul _ _).symm⟩))
  obtain ⟨u, hu⟩ := (hmem i hi _).1 ((key (A.symm (s j))).1 (by
    rw [A.apply_symm_apply]; exact (hmem j (hij.1 hi) _).2 ⟨1, (one_smul _ _).symm⟩))
  have h1 : (t * u) • s i = (1 : ℤ) • s i := by
    rw [mul_smul, ← hu, ← map_zsmul, ← ht, A.symm_apply_apply, one_smul]
  have h2 : t * u = 1 := smul_left_injective ℤ (hs i hi) h1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with rfl | rfl
  · exact Or.inl (by rw [ht, one_smul])
  · exact Or.inr (by rw [ht, neg_smul, one_smul])

end FurtherProofs.HaydenSundberg

end
