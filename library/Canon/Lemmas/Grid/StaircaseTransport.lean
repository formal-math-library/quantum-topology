/-
Staircase cycles through a roof of filtered quasi-isomorphisms.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.Homology.StaircaseGrading

/-!
# Staircase cycles through a roof

Over `k[U]`, with `U` of weight one, a filtered quasi-isomorphism from a filtered complex lifts
homogeneous staircase cycles of constant levels whose total is not killed in homology by a power of
`U`, and carries them forwards.  So a roof of two quasi-isomorphisms carries them both ways.

## Main results

* `Grid.IsFilteredQuasiIso.exists_isStaircaseCycle`: lifting.
* `Grid.IsFilteredQuasiIso.isStaircaseCycle_map`: the forward direction.
* `Grid.FilteredQuasiIsomorphic.exists_isStaircaseCycle`: through a roof.
-/

universe u v w

open GridConcordance Homology

namespace Grid

variable {k : Type u} [CommRing k] {ι : Type w} {A B C : Type v}
  [AddCommGroup A] [Module (MvPolynomial (Fin 1) k) A]
  [AddCommGroup B] [Module (MvPolynomial (Fin 1) k) B]
  [AddCommGroup C] [Module (MvPolynomial (Fin 1) k) C]
  {g : Fin 1 → ι → ℚ} {gA : ℤ → AddSubgroup A} {lA : (ι → ℚ) → Submodule (MvPolynomial (Fin 1) k) A}
  {dA : A →ₗ[MvPolynomial (Fin 1) k] A} {gB : ℤ → AddSubgroup B}
  {lB : (ι → ℚ) → Submodule (MvPolynomial (Fin 1) k) B} {dB : B →ₗ[MvPolynomial (Fin 1) k] B}
  {gC : ℤ → AddSubgroup C} {lC : (ι → ℚ) → Submodule (MvPolynomial (Fin 1) k) C}
  {dC : C →ₗ[MvPolynomial (Fin 1) k] C} {σ : ℕ → ℚ} {n : ℕ} {D : ℤ}

/-- An element of degree `D` that bounds modulo the other degrees bounds. -/
theorem mem_range_of_add_mem_range (hind : iSupIndep gB) (htop : iSup gB = ⊤)
    (hd : ∀ e, ∀ b ∈ gB e, dB b ∈ gB (e - 1)) {z w : B} (hz : z ∈ gB D)
    (hw : w ∈ otherDegrees gB D) (h : z + w ∈ LinearMap.range dB) :
    z ∈ LinearMap.range dB := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b₁, -, hb₁, hb₂⟩ := exists_mem_sub_mem_otherDegrees (g := gB) (L := ⊤)
    (by simp only [top_inf_eq, htop, le_refl]) (D + 1) (AddSubgroup.mem_top b)
  refine ⟨b₁, sub_eq_zero.1 (eq_zero_of_mem_otherDegrees hind (e := D)
    (sub_mem (by simpa using hd _ _ hb₁) hz) ?_)⟩
  have h1 := map_mem_otherDegrees dB.toAddMonoidHom (-1) hd hb₂
  rw [LinearMap.toAddMonoidHom_coe, map_sub, hb, add_neg_cancel_right] at h1
  convert sub_mem hw h1 using 1
  abel

variable (hg : g 0 = fun _ => 1) {ψ : C →ₗ[MvPolynomial (Fin 1) k] B}
  (hC : IsFilteredComplex g gC lC dC) (hψ : IsFilteredQuasiIso gC lC dC gB lB dB ψ)

include hg hC hψ in
/-- **Lifting a staircase cycle.** -/
theorem IsFilteredQuasiIso.exists_isStaircaseCycle (hσ : ∀ j, σ j + 1 ≤ σ (j + 1))
    (hmono : ∀ s s', s ≤ s' → lB s ≤ lB s')
    (hX : ∀ s, ∀ b ∈ lB s, (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • b ∈ lB (s - g 0))
    (hind : iSupIndep gB) (htop : iSup gB = ⊤) (hd : ∀ e, ∀ b ∈ gB e, dB b ∈ gB (e - 1))
    (hu : ∀ e, ∀ b ∈ gB e, (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • b ∈ gB (e - 2))
    {y' x' : ℕ → B}
    (h : IsStaircaseCycle dB (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)
      (fun j => lB fun _ => σ j) (fun j => lB fun _ => σ j + 1) n y' x')
    (hD : staircaseTotal (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) n y' ∈ gB D)
    (hne : ∀ j : ℕ, (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ j •
      staircaseTotal (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) n y' ∉ LinearMap.range dB) :
    ∃ y x : ℕ → C, IsStaircaseCycle dC (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)
        (fun j => lC fun _ => σ j) (fun j => lC fun _ => σ j + 1) (n + 1) y x ∧
      (∀ j : ℕ, y j ∈ gC (D + 2 * j)) ∧ (∀ j : ℕ, x j ∈ gC (D + 2 * j + 1)) ∧
      ∀ j : ℕ, (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ j •
        staircaseTotal (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) (n + 1) y ∉
          LinearMap.range dC := by
  obtain ⟨hψg, hψl, hψd, hψq⟩ := hψ
  have hsub : ∀ r : ℚ, (fun _ : ι => r + 1) - g 0 = fun _ => r := fun r => by
    rw [hg]; funext i; simp
  obtain ⟨y, x, hyx, b, hb⟩ := h.exists_lift (f := ψ)
    (L := fun j => lC fun _ => σ j) (L' := fun j => lC fun _ => σ j + 1) hψd
    (fun j => hψl _) (fun j => hC.level_mono _ _ fun _ => hσ j) (fun j => hmono _ _ fun _ => hσ j)
    (fun j a ha => hsub (σ j) ▸ hC.X_smul_mem_level 0 _ a ha)
    (fun j a ha => hsub (σ j) ▸ hX _ a ha)
    (fun j => (hψq _).1) (fun j => (hψq _).2) (fun j => (hψq _).2)
  obtain ⟨y₀, x₀, h₀, hy₀, hx₀, hrest⟩ := hyx.exists_homogeneous
    hC.grade_isInternal.addSubgroup_iSupIndep (fun j => hC.level_le_iSup_inf_grade _)
    (fun j => hC.level_le_iSup_inf_grade _) hC.d_mem_grade (hC.X_smul_mem_grade 0) D
  refine ⟨y₀, x₀, h₀, hy₀, hx₀, fun j hj => hne j ?_⟩
  obtain ⟨c, hc⟩ := hj
  set T := staircaseTotal (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) (n + 1) y
  set T₀ := staircaseTotal (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) (n + 1) y₀
  set u := (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ j
  refine mem_range_of_add_mem_range hind htop hd (D := D + -(2 * (j : ℤ)))
    (by convert pow_smul_mem hu j D hD using 2; ring) (w := -ψ (u • (T - T₀))) (neg_mem ?_)
    ⟨ψ c - u • b, ?_⟩
  · have h1 := map_mem_otherDegrees (DistribSMul.toAddMonoidHom C u) (-(2 * (j : ℤ)))
      (fun e a ha => pow_smul_mem (hC.X_smul_mem_grade 0) j e ha) hrest
    have h2 := map_mem_otherDegrees ψ.toAddMonoidHom 0
      (fun e a ha => (add_zero e).symm ▸ hψg e a ha) h1
    rw [add_zero] at h2
    exact h2
  · rw [map_sub dB, ← hψd, hc, map_smul, map_smul, hb, map_smul, map_sub ψ, smul_sub, smul_sub]
    abel

include hψ in
/-- **Pushing a staircase cycle forwards.** -/
theorem IsFilteredQuasiIso.isStaircaseCycle_map (hC : IsFilteredComplex g gC lC dC)
    (hall : ∀ b, ∃ s₀, ∀ s, s₀ ≤ s → b ∈ lB s) {y x : ℕ → C}
    (h : IsStaircaseCycle dC (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)
      (fun j => lC fun _ => σ j) (fun j => lC fun _ => σ j + 1) n y x)
    (hy : ∀ j : ℕ, y j ∈ gC (D + 2 * j)) (hx : ∀ j : ℕ, x j ∈ gC (D + 2 * j + 1))
    (hne : ∀ j : ℕ, (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ j •
      staircaseTotal (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) n y ∉ LinearMap.range dC) :
    IsStaircaseCycle dB (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)
        (fun j => lB fun _ => σ j) (fun j => lB fun _ => σ j + 1) n (fun j => ψ (y j))
        (fun j => ψ (x j)) ∧
      (∀ j : ℕ, ψ (y j) ∈ gB (D + 2 * j)) ∧ (∀ j : ℕ, ψ (x j) ∈ gB (D + 2 * j + 1)) ∧
      ∀ j : ℕ, (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ j •
        staircaseTotal (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) n (fun j => ψ (y j)) ∉
          LinearMap.range dB := by
  obtain ⟨hψg, hψl, hψd, hψq⟩ := hψ
  have htot := IsStaircaseCycle.map_total ψ
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) n y
  simp only [RingHom.id_apply] at htot
  refine ⟨?_, fun j => hψg _ _ (hy j), fun j => hψg _ _ (hx j), ?_⟩
  · simpa using h.map (f := ψ) (K := fun j => lB fun _ => σ j)
      (K' := fun j => lB fun _ => σ j + 1) hψd (fun j => hψl _) (fun j => hψl _)
  · rintro j ⟨b, hb⟩
    rw [← htot, ← map_smul] at hb
    obtain ⟨s₀, hs₀⟩ := hC.exists_level_eq_top
    obtain ⟨s₁, hs₁⟩ := hall b
    obtain ⟨a, -, ha⟩ := (hψq (s₀ ⊔ s₁)).1
      ((MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ j •
        staircaseTotal (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) n y)
      (by rw [hs₀ _ le_sup_left]; trivial) (by rw [map_smul, h.differential_total, smul_zero])
      ⟨b, hs₁ _ le_sup_right, hb⟩
    exact hne j ⟨a, ha⟩

include hg in
/-- **Staircase cycles through a roof**, in either direction as the roof can be turned round. -/
theorem FilteredQuasiIsomorphic.exists_isStaircaseCycle
    (h : FilteredQuasiIsomorphic g gA lA dA gB lB dB) (hσ : ∀ j, σ j + 1 ≤ σ (j + 1))
    (hmono : ∀ s s', s ≤ s' → lA s ≤ lA s')
    (hX : ∀ s, ∀ a ∈ lA s, (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • a ∈ lA (s - g 0))
    (hind : iSupIndep gA) (htop : iSup gA = ⊤) (hd : ∀ e, ∀ a ∈ gA e, dA a ∈ gA (e - 1))
    (hu : ∀ e, ∀ a ∈ gA e, (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • a ∈ gA (e - 2))
    (hall : ∀ b, ∃ s₀, ∀ s, s₀ ≤ s → b ∈ lB s) {y x : ℕ → A}
    (hyx : IsStaircaseCycle dA (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)
      (fun j => lA fun _ => σ j) (fun j => lA fun _ => σ j + 1) n y x)
    (hD : staircaseTotal (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) n y ∈ gA D)
    (hne : ∀ j : ℕ, (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ j •
      staircaseTotal (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) n y ∉ LinearMap.range dA) :
    ∃ y₁ x₁ : ℕ → B, IsStaircaseCycle dB (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)
        (fun j => lB fun _ => σ j) (fun j => lB fun _ => σ j + 1) (n + 1) y₁ x₁ ∧
      (∀ j : ℕ, y₁ j ∈ gB (D + 2 * j)) ∧ (∀ j : ℕ, x₁ j ∈ gB (D + 2 * j + 1)) ∧
      ∀ j : ℕ, (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ j •
        staircaseTotal (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) (n + 1) y₁ ∉
          LinearMap.range dB := by
  obtain ⟨C, _, _, gC, lC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h
  obtain ⟨y', x', h', hy', hx', hne'⟩ :=
    hφ.exists_isStaircaseCycle hg hC hσ hmono hX hind htop hd hu hyx hD hne
  exact ⟨_, _, hψ.isStaircaseCycle_map hC hall h' hy' hx' hne'⟩

end Grid
