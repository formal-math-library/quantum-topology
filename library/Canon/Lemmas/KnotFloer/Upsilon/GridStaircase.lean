/-
Classes below a level of Υ are the classes of a weight level of a quasi-isomorphic grid complex.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws
import Canon.Lemmas.Grid.Concordance.TopClass
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Canon.Lemmas.Grid.StaircaseTransport
import Canon.Lemmas.Grid.WeightClass
import Canon.Lemmas.KnotFloer.Upsilon.ClassStaircase
import Canon.Lemmas.KnotFloer.Upsilon.StaircaseLevel

/-!
# Υ of `CF⁻` on a quasi-isomorphic grid complex

If the grid complex of a knot, the variable acting as that of a marked column, is filtered
quasi-isomorphic over `F₂[U]` to a complex `CF⁻`, then `CFK^∞` has a class of grading zero below
the level `s` of `t` exactly if the grid complex has a class of weight at most `s`: the staircase
cycles of Alexander levels go through the roof.  The square of the differential of `CF⁻` only has
to vanish at the generators that occur in cycles.

## Main results

* `KnotFloer.IsUpsilon.hasClassBelow_iff_hasWeightClass`.
-/

open HeegaardFloer MvPolynomial Homology

namespace KnotFloer.IsUpsilon

variable {G : Type}
  {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2))} {M : G → ℤ} {A : G → Fin 1 → ℚ} {n : ℕ}

/-- The offsets from the degree of the values of the two filtrations. -/
private noncomputable def levelOffsets [Fintype G] (M : G → ℤ) (A : G → Fin 1 → ℚ)
    (H : Grid.Diagram n) (D : ℤ) : Finset ℚ :=
  Finset.univ.image (fun x => A x 0 - (((M x - D) / 2 : ℤ) : ℚ)) ∪
    (Finset.univ.image (fun z => ((H.totalAlexander z - (H.maslov z - D) / 2 : ℤ) : ℚ)) ∪
      Finset.univ.image fun z => ((H.totalAlexander z - (H.maslov z - D - 1) / 2 - 1 : ℤ) : ℚ))

variable {σ : ℕ → ℚ} {t lam : ℝ} {D : ℤ}

/-- The value of a monomial of `CF⁻` of grading `D + 2 j`. -/
private theorem cfk_value [Fintype G] (H : Grid.Diagram n)
    (hσ : ∀ r ∈ levelOffsets M A H D, ∀ j : ℕ, r + j ≤ σ j ↔ t / 2 * ((r : ℝ) + j) - j ≤ lam)
    {x : G} {j m : ℕ} (h : M x - 2 * (m : ℤ) = D + 2 * j) :
    A x 0 - m ≤ σ j ↔ t / 2 * ((A x 0 : ℝ) - m) - j ≤ lam := by
  have h1 : (M x - D) / 2 = (m : ℤ) + j := by omega
  have h2 := hσ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))) j
  rw [h1] at h2
  push_cast at h2
  rw [show A x 0 - ((m : ℚ) + j) + j = A x 0 - m by ring,
    show (A x 0 : ℝ) - ((m : ℝ) + j) + j = (A x 0 : ℝ) - m by ring] at h2
  exact h2

/-- The value of a monomial of the grid complex of grading `D + 2 j`. -/
private theorem grid_value [Fintype G] (H : Grid.Diagram n)
    (hσ : ∀ r ∈ levelOffsets M A H D, ∀ j : ℕ, r + j ≤ σ j ↔ t / 2 * ((r : ℝ) + j) - j ≤ lam)
    {z : Equiv.Perm (Fin n)} {j : ℕ} {S : ℤ} (h : H.maslov z - 2 * S = D + 2 * j) :
    ((H.totalAlexander z - S : ℤ) : ℚ) ≤ σ j ↔
      t / 2 * ((H.totalAlexander z - S : ℤ) : ℝ) - j ≤ lam := by
  have h1 : (H.maslov z - D) / 2 = S + j := by omega
  have h2 := hσ _ (Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ z)))) j
  rw [h1] at h2
  push_cast at h2 ⊢
  rw [show (H.totalAlexander z : ℚ) - ((S : ℚ) + j) + j = H.totalAlexander z - S by ring,
    show (H.totalAlexander z : ℝ) - ((S : ℝ) + j) + j = H.totalAlexander z - S by ring] at h2
  exact h2

/-- The value of a monomial of the grid complex of grading `D + 2 j + 1`, one step down. -/
private theorem grid_value' [Fintype G] (H : Grid.Diagram n)
    (hσ : ∀ r ∈ levelOffsets M A H D, ∀ j : ℕ, r + j ≤ σ j ↔ t / 2 * ((r : ℝ) + j) - j ≤ lam)
    {z : Equiv.Perm (Fin n)} {j : ℕ} {S : ℤ} (h : H.maslov z - 2 * S = D + 2 * j + 1) :
    ((H.totalAlexander z - S : ℤ) : ℚ) ≤ σ j + 1 ↔
      t / 2 * ((H.totalAlexander z - S - 1 : ℤ) : ℝ) - j ≤ lam := by
  have h1 : (H.maslov z - D - 1) / 2 = S + j := by omega
  have h2 := hσ _ (Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ z)))) j
  rw [h1] at h2
  push_cast at h2 ⊢
  rw [show (H.totalAlexander z : ℚ) - ((S : ℚ) + j) - 1 + j = H.totalAlexander z - S - 1 by ring,
    show (H.totalAlexander z : ℝ) - ((S : ℝ) + j) - 1 + j = H.totalAlexander z - S - 1 by ring,
    sub_le_iff_le_add] at h2
  exact h2

/-- A level of constant value of the filtration of the grid complex of a knot. -/
private theorem mem_constLevel_iff (H : Grid.Diagram n) [Subsingleton H.Component] (i : Fin n)
    {r : ℚ} {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} :
    c ∈ H.alexanderFiltration (ZMod 2) (fun _ => r) ↔
      ∀ z, ∀ a ∈ (c z).support, ((H.totalAlexander z - ∑ k, (a k : ℤ) : ℤ) : ℚ) ≤ r := by
  rw [H.mem_alexanderFiltration_iff]
  have hcols : ∀ comp : H.Component, H.columns comp = Finset.univ := fun comp => by
    ext k
    simp [Grid.Diagram.columns, Subsingleton.elim (H.comp k) comp]
  have hA : ∀ z comp, H.alexander z comp = ((H.totalAlexander z : ℤ) : ℚ) := fun z comp =>
    H.alexander_eq_totalAlexander (fun _ _ => Subsingleton.elim _ _) z comp
  simp only [hcols, hA, Int.cast_sub, Int.cast_sum, Int.cast_natCast]
  exact ⟨fun h z a ha => h z a ha (H.comp i), fun h z a ha _ => h z a ha⟩

/-- **`Υ` on a quasi-isomorphic grid complex.** -/
theorem hasClassBelow_iff_hasWeightClass [Finite G] (H : Grid.Diagram n) (i : Fin n)
    [Subsingleton H.Component]
    (hL : ∀ s, ∀ c ∈ alexanderLevel id A s, δ c ∈ alexanderLevel id A s)
    (hM : ∀ e, ∀ c ∈ maslovPiece M e, δ c ∈ maslovPiece M (e - 1))
    (hdd : ∀ c, δ c = 0 → ∀ x, c x ≠ 0 → δ (δ (Finsupp.single x 1)) = 0)
    (hH : H.differential (ZMod 2) (fun _ => 1) ∘ₗ H.differential (ZMod 2) (fun _ => 1) = 0)
    (hroof : letI := (MvPolynomial.rename fun _ : Fin 1 => i :
        MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2]
          MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
      Grid.FilteredQuasiIsomorphic (fun _ : Fin 1 => Pi.single (H.comp i) (1 : ℚ))
        (fun d => (H.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s => (H.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin 1) (ZMod 2)))
        ((H.differential (ZMod 2) fun _ => 1).restrictScalars (MvPolynomial (Fin 1) (ZMod 2)))
        (maslovPiece M) (fun s => alexanderLevel id A fun _ => s (H.comp i)) δ)
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    IsUpsilon.HasClassBelow δ M A t s ↔ H.HasWeightClass i t s := by
  let := (MvPolynomial.rename fun _ : Fin 1 => i :
    MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
  cases nonempty_fintype G
  -- the laws of the free complex that do not concern `δ`
  have hCF := FloerAnalysis.MinusLaws.isFilteredComplex M (id : Fin 1 → Fin 1) A
    (0 : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))) (by simp) (by simp) (LinearMap.comp_zero _)
  have hg : (fun _ : Fin 1 => (Pi.single (H.comp i) (1 : ℚ) : H.Component → ℚ)) 0 = fun _ => 1 := by
    funext c
    simp [Subsingleton.elim c (H.comp i)]
  have hF := H.isFilteredComplex_of_comp_eq_zero (ZMod 2) (fun _ => 1) hH
  -- the variable on the grid complex
  have hX : ∀ v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2),
      (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • v = (X i : MvPolynomial (Fin n) (ZMod 2)) • v :=
    fun v => by
      rw [← algebraMap_smul (MvPolynomial (Fin n) (ZMod 2)), RingHom.algebraMap_toAlgebra]
      simp
  have hXp : ∀ (k : ℕ) (v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)),
      (X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ k • v =
        (X i : MvPolynomial (Fin n) (ZMod 2)) ^ k • v := fun k v => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, hX, ← mul_smul, ← pow_succ']
  have htot : ∀ (c : ℕ) (y : ℕ → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)),
      staircaseTotal (X 0 : MvPolynomial (Fin 1) (ZMod 2)) c y =
        staircaseTotal (X i : MvPolynomial (Fin n) (ZMod 2)) c y := fun c y =>
    Finset.sum_congr rfl fun k _ => hXp k (y k)
  constructor
  · intro h
    obtain ⟨N, hN⟩ := exists_isStaircaseCycle_of_hasClassBelow hL hdd h
    obtain ⟨σ, hσ, hS⟩ := exists_staircaseLevels (levelOffsets M A H (-2 * N)) ht (s - N)
    obtain ⟨c, y, x, hyx, hD, hne⟩ := hN σ hσ fun z j h1 h2 => by
      simpa using (cfk_value H hS (m := 0) (j := j) (x := z) (by omega)).2 (by
        have : ((M z - 2 * (j : ℤ) : ℤ)) = -2 * N := h1
        push_cast
        simpa using h2)
    obtain ⟨y', x', h', hy', hx', hne'⟩ := hroof.symm.exists_isStaircaseCycle hg hσ
      (fun a b hab => hCF.level_mono _ _ fun _ => hab _)
      (fun a b hb => by
        have h1 := hCF.X_smul_mem_level 0 _ b hb
        convert h1 using 2
        funext j
        simp [Subsingleton.elim j 0])
      hCF.grade_isInternal.addSubgroup_iSupIndep ((GradedModule.isInternal_addSubgroup_iff _).1 hCF.grade_isInternal).2
      hM (hCF.X_smul_mem_grade 0)
      (fun b => by
        obtain ⟨s₀, hs₀⟩ := hF.exists_level_eq_top
        exact ⟨s₀, fun a ha => by rw [hs₀ a ha]; exact Submodule.mem_top⟩)
      hyx hD hne
    refine ⟨N, c + 1, y', x', ⟨fun _ => trivial, fun _ => trivial, h'.cycle, ?_, fun k => ?_,
      h'.y_eq_zero, h'.x_eq_zero⟩, hy', hx', fun j z a ha => ?_, fun j z a ha => ?_,
      fun k hk => hne' k ?_⟩
    · rw [← hX]; exact h'.zero
    · rw [← hX]; exact h'.succ k
    · exact (grid_value H hS (H.mem_maslovPiece_iff.1 (hy' j) z a ha)).1
        ((mem_constLevel_iff H i).1 (h'.mem j) z a ha)
    · exact (grid_value' H hS (H.mem_maslovPiece_iff.1 (hx' j) z a ha)).1
        ((mem_constLevel_iff H i).1 (h'.mem' j) z a ha)
    · rw [hXp, htot]; exact hk
  · rintro ⟨N, c, y, x, h, hy, hx, hyw, hxw, hne⟩
    obtain ⟨σ, hσ, hS⟩ := exists_staircaseLevels (levelOffsets M A H (-2 * N)) ht (s - N)
    have h' : IsStaircaseCycle
        ((H.differential (ZMod 2) fun _ => 1).restrictScalars (MvPolynomial (Fin 1) (ZMod 2)))
        (X 0 : MvPolynomial (Fin 1) (ZMod 2))
        (fun j => (H.alexanderFiltration (ZMod 2) fun _ => σ j).restrictScalars _)
        (fun j => (H.alexanderFiltration (ZMod 2) fun _ => σ j + 1).restrictScalars _) c y x :=
      { mem := fun j => (mem_constLevel_iff H i).2 fun z a ha =>
          (grid_value H hS (H.mem_maslovPiece_iff.1 (hy j) z a ha)).2 (hyw j z a ha)
        mem' := fun j => (mem_constLevel_iff H i).2 fun z a ha =>
          (grid_value' H hS (H.mem_maslovPiece_iff.1 (hx j) z a ha)).2 (hxw j z a ha)
        cycle := h.cycle
        zero := by rw [hX]; exact h.zero
        succ := fun k => by rw [hX]; exact h.succ k
        y_eq_zero := h.y_eq_zero
        x_eq_zero := h.x_eq_zero }
    have hD : staircaseTotal (X 0 : MvPolynomial (Fin 1) (ZMod 2)) c y ∈
        (H.maslovPiece (ZMod 2) (-2 * N)).toAddSubgroup :=
      sum_mem fun k _ => by
        simpa using Homology.pow_smul_mem (g := fun e => (H.maslovPiece (ZMod 2) e).toAddSubgroup)
          (u := (X 0 : MvPolynomial (Fin 1) (ZMod 2)))
          (fun e a ha => by rw [hX]; exact hF.X_smul_mem_grade i e a ha) k _ (hy k)
    obtain ⟨y', x', h1, hy', hx', hne'⟩ := hroof.exists_isStaircaseCycle hg hσ
      (fun a b hab => hF.level_mono a b hab)
      (fun a b hb => by
        show (X 0 : MvPolynomial (Fin 1) (ZMod 2)) • b ∈ H.alexanderFiltration (ZMod 2) _
        rw [hX]
        exact hF.X_smul_mem_level i a b hb)
      hF.grade_isInternal.addSubgroup_iSupIndep ((GradedModule.isInternal_addSubgroup_iff _).1 hF.grade_isInternal).2
      hF.d_mem_grade (fun e a ha => by rw [hX]; exact hF.X_smul_mem_grade i e a ha)
      (fun b => by
        obtain ⟨s₀, hs₀⟩ := hCF.exists_level_eq_top
        exact ⟨fun _ => s₀ 0, fun a ha => by
          rw [hs₀ _ fun j => by rw [Subsingleton.elim j 0]; exact ha _]
          exact Submodule.mem_top⟩)
      h' hD (fun k hk => hne k (by rw [← hXp, ← htot]; exact hk))
    exact hasClassBelow_of_isStaircaseCycle (fun z j m h2 h3 => by
      have h4 := (cfk_value H hS h2).1 h3
      have h5 : t / 2 * (m : ℝ) ≤ m := mul_le_of_le_one_left (Nat.cast_nonneg m) (by linarith [ht.2])
      linarith) h1 hy' (staircaseTotal_mem (hCF.X_smul_mem_grade 0) hy') hne'

end KnotFloer.IsUpsilon
