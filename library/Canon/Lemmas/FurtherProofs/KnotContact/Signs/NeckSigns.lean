/-
The signs of discs near a building and the directions of their necks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.BlockDeterminant
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NeckGluing

/-!
# The signs of discs with a neck

A disc near a building has a neck whose length can vary.  The equations of the discs of the building
are read on the symmetries of the disc and on the velocity of a family of discs in which the neck
gets longer.  Their determinant has a sign that depends on the signs of the discs of the building
alone, and so has the velocity.

## Main results

* `KnotContact.IsSignedStar.eventually_pos_covered`: a disc with two more discs or none at all its
  punctures, which has one symmetry more than they have.
* `KnotContact.IsSignedStar.eventually_pos_hanging`: a disc with one disc at a puncture.

Role: lemma.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {ν : Type*} {k K m n : ℕ} {k' n' : Fin m → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : Fin m → Fin k} {j : Fin K ≃ StarIndex p k'}
  {c : ν} {e : Fin k → ν} {e' : ∀ i, Fin (k' i) → ν} {𝒯 : Set Target} {L : Set Phase} {R δ : ℝ}
  {V : Cylinders ν} {N : Phase → Phase} {T : ℝ → Target} {F G : FramedTarget}
  {G' : Fin m → FramedTarget} {T₀ : Target} {x : ℕ → Fin K → ℝ} {u : ℕ → ℂ → Phase} {σ s : ℕ → ℝ}
  {q t w : ℕ → Fin k → ℝ} {r : Vec} {r' : Fin k → Vec} {C₀ : EndOperator} {C : Fin k → EndOperator}
  {C' : ∀ i, Fin (k' i) → EndOperator} {σD : ℤˣ} {σE : Fin m → ℤˣ} {v : ℕ → ℂ → Vec}
  {v' : ℕ → Fin m → ℂ → Vec}

/-- The equations of the discs of a signed star tell their symmetries apart. -/
theorem IsSignedStar.det_ne_zero
    (h : IsSignedStar 𝒯 L R V N δ D E p c e e' T G G' r r' C₀ C C' σD σE) :
    (Matrix.of fun i j => D.read G i (G.symmetries D.point D.map n j)).det ≠ 0 ∧
      ∀ a, (Matrix.of fun i j => (E a).read (G' a) i
        ((G' a).symmetries (E a).point (E a).map (n' a) j)).det ≠ 0 := by
  obtain ⟨α, hα⟩ := h.isSetting.exists_isConicMap h.exists_exponent
  have hκ (i : ν) : α i ≠ 0 ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map i (a * z) = scaleFibre (a ^ α i) (V.map i z) :=
    ⟨left_ne_zero_of_mul (hα i).1.ne', (hα i).2.map_mul⟩
  choose s hs using h.isCap.2.2
  exact ⟨(h.isSigned.2.exists_cutProblem (zero_lt_one.trans h.isSigned.1) h.isSetting h.isTame.1
    h.isTame.2 h.isEndDisc.1 h.isSpread.2 h.isEndDisc.2 (κ := fun o => α (o.elim c e))
    (fun i => hκ (e i)) h.isCap.1 h.isCap.2.1).1, fun a => ((h.isSigned_lower a).2.exists_cutProblem
      (zero_lt_one.trans (h.isSigned_lower a).1) h.isSetting (h.isTame_lower a).1
      (h.isTame_lower a).2 (h.isEndDisc_lower a).1 (h.isSpread_lower a).2 (h.isEndDisc_lower a).2
      (κ := fun o => α (o.elim (e (p a)) (e' a))) (fun l => hκ (e' a l)) (h.isCap.2.1 (p a))
      (hs a)).1⟩

/-- Near a building the equations of its discs tell the symmetries apart as on these discs. -/
theorem IsSignedStar.tendsto_det
    (h : IsSignedStar 𝒯 L R V N δ D E p c e e' T G G' r r' C₀ C C' σD σE) (hF : F.IsComplex)
    (hu : IsNearStar T₀ L R V D E j c e e' F G G' x u σ s q t w)
    (hv : ∀ z ∈ D.readPoints, Tendsto (fun l => v l z) atTop (𝓝 0))
    (hv' : ∀ i, ∀ z ∈ (E i).readPoints, Tendsto (fun l => v' l i z) atTop (𝓝 0)) :
    Tendsto (fun l => (Matrix.of fun i j => D.levelForm N G (v l) (u l) 1 0 (σ l) i
        (F.levelSymmetries (x l) (u l) 1 0 n j)).det) atTop
          (𝓝 (Matrix.of fun i j => D.read G i (G.symmetries D.point D.map n j)).det) ∧
      ∀ a, Tendsto (fun l => (Matrix.of fun i j => (E a).levelForm N (G' a) (v' l a) (u l)
        (t l (p a)) (q l (p a)) (Real.exp (s l) * σ l) i
          (F.levelSymmetries (x l) (u l) (t l (p a)) (q l (p a)) (n' a) j)).det) atTop
            (𝓝 (Matrix.of fun i j => (E a).read (G' a) i
              ((G' a).symmetries (E a).point (E a).map (n' a) j)).det) := by
  have him {k n : ℕ} {D : MarkedDisc k n} (hD : D.IsSpread) {z} (hz : z ∈ D.readPoints) :
      0 < z.im := by
    obtain ⟨j, hj⟩ := MarkedDisc.mem_readPoints.1 hz
    exact (hD.form_mem j z hj).1
  refine ⟨hu.top.tendsto_det hF h.isTame.1 h.isSetting h.isRetraction hu.acs_eq hu.strictMono
    hu.isEndDisc h.isSpread.1 h.isSpread.2 h.isEndDisc.1 h.isSigned.2.acs_eq h.isEndDisc.2
    (fun z hz => ?_) hv, fun a => (hu.lower a).tendsto_det hF (h.isTame_lower a).1 h.isSetting
      h.isRetraction hu.acs_eq hu.strictMono hu.isEndDisc (h.isSpread_lower a).1
      (h.isSpread_lower a).2 (h.isEndDisc_lower a).1 (h.isSigned_lower a).2.acs_eq
      (h.isEndDisc_lower a).2 (fun z hz => ?_) (hv' a)⟩
  · filter_upwards [eventually_all.2 fun i =>
      (hu.tendstoStar.tendsto_radius_zero i).eventually_le_const (him h.isSpread.1 hz)]
      with l hl i _
    exact (hl i).trans (by simpa using Complex.im_le_norm (z - q l i))
  · filter_upwards [(hu.tendstoStar.tendsto_radius _ ⟨a, rfl⟩).2.eventually_ge_atTop ‖z‖] with l hl
    exact (mul_comm _ _).trans_le ((le_div_iff₀ (hu.tendstoStar.pos l _ ⟨a, rfl⟩).1).1 hl)

section Covered

variable {D : MarkedDisc k 3} {E : ∀ i, MarkedDisc (k' i) 2}

/-- **The neck of a disc near a building with discs at all punctures.** -/
theorem IsSignedStar.eventually_pos_covered
    (h : IsSignedStar 𝒯 L R V N δ D E p c e e' T G G' r r' C₀ C C' σD σE)
    (hF : F.IsTame L ∧ F.SpansVelocities L) (hT₀ : T₀ ∈ 𝒯)
    (hu : IsNearStar T₀ L R V D E j c e e' F G G' x u σ s q t w)
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    (hv : ∀ z ∈ D.readPoints, Tendsto (fun l => v l z) atTop (𝓝 0))
    (hv' : ∀ i, ∀ z ∈ (E i).readPoints, Tendsto (fun l => v' l i z) atTop (𝓝 0)) :
    ∀ᶠ l in atTop, ∀ (ξ : ℂ → Vec) (τ : ℤˣ) (a b ρ : ℝ),
      (∀ i, D.levelForm N G (v l) (u l) 1 0 (σ l) i (ξ + a • F.scalingField (x l) (u l) +
        b • F.translationField (x l) (u l) - ρ • F.radialField (x l) (u l)) = 0) →
      let C₁ a := Sum.elim (fun i : {i // i ∉ range p} => C i) (fun y => C' y.1 y.2) (j a)
      F.HasSign (x l) (u l) r (Fin.snoc (α := fun _ => ℂ → Vec) (F.symmetries (x l) (u l) 2) ξ)
        C₀ C₁ τ → (F.problem (x l) (u l) r).HasIndex 3 → (F.problem (x l) (u l) r).HasEnds C₀ C₁ →
        (∀ i, F.IsSolution (x l) (u l) r (F.symmetries (x l) (u l) 2 i)) →
        F.IsSolution (x l) (u l) r ξ → 0 < (((-(σD * (∏ i, σE i) * τ) : ℤˣ) : ℤ) : ℝ) * ρ := by
  obtain ⟨h1, h2⟩ := h.tendsto_det hF.1.toIsComplex hu hv hv'
  obtain ⟨τD, hτD⟩ := exists_units_mul_pos h.det_ne_zero.1
  choose τE hτE using fun a => exists_units_mul_pos (h.det_ne_zero.2 a)
  filter_upwards [h.exists_sign_eq hF hT₀ hu hj hv hv' hτD hτE,
    (h1.const_mul _).eventually_const_lt hτD,
    eventually_all.2 fun a => ((h2 a).const_mul _).eventually_const_lt (hτE a)]
    with l hl hD hE ξ τ a b ρ hξ C₁ hsgn hind hends hsym hsol
  obtain ⟨Θ, hΘ, hΘ', hκ, hmain⟩ := hl
  obtain ⟨h3, h4⟩ := hmain 3 (Fin.snoc (α := fun _ => ℂ → Vec) (F.symmetries (x l) (u l) 2) ξ) τ
    (by simp) hsgn hind hends (Fin.lastCases (n := 2) (by rwa [Fin.snoc_last]) fun i => by
      rw [Fin.snoc_castSucc]
      exact hsym i) (hsym 0)
  rw [det_covered _ _ _ _ (fun i b ε => hΘ b ε i) (fun b b' hb i ε => hΘ' b ε b' hb i)] at h3 h4
  have h5 : (Matrix.of fun i j => D.levelForm N G (v l) (u l) 1 0 (σ l) i
      (Fin.snoc (α := fun _ => ℂ → Vec) (F.symmetries (x l) (u l) 2) ξ j)).det = -ρ *
        (Matrix.of fun i j => D.levelForm N G (v l) (u l) 1 0 (σ l) i
          (F.levelSymmetries (x l) (u l) 1 0 3 j)).det := by
    rw [F.levelSymmetries_one_zero, F.snoc_symmetries_two, det_eq_neg_mul _ hξ]
    rfl
  have h6 (a) : ∃ κ > 0, (Matrix.of fun i ε => (E a).levelForm N (G' a) (v' l a) (u l) (t l (p a))
      (q l (p a)) (Real.exp (s l) * σ l) i (Θ a ε)).det = κ *
        (Matrix.of fun i j => (E a).levelForm N (G' a) (v' l a) (u l) (t l (p a)) (q l (p a))
          (Real.exp (s l) * σ l) i
            (F.levelSymmetries (x l) (u l) (t l (p a)) (q l (p a)) 2 j)).det := by
    obtain ⟨κ, hκ, h7⟩ := hκ a
    have ht := (hu.tendstoStar.pos l _ ⟨a, rfl⟩).1
    refine ⟨κ / t l (p a), div_pos hκ ht, ?_⟩
    simp only [Matrix.det_fin_two, Matrix.of_apply, FramedTarget.levelSymmetries, h7]
    simp
    field_simp
  choose κ hκ₀ h6 using h6
  rw [h5, Finset.prod_congr rfl fun a _ => h6 a] at h3 h4
  obtain ⟨τρ, hτρ⟩ := exists_units_mul_pos (a := ρ) fun h0 => h3 (by rw [h0, neg_zero, zero_mul,
    zero_mul])
  have h7 := h4 (-τρ * τD * ∏ a, τE a) <| by
    have h8 := mul_pos (mul_pos hτρ hD)
      (Finset.prod_pos (s := Finset.univ) fun a _ => mul_pos (hκ₀ a) (hE a))
    refine h8.trans_eq ?_
    push_cast
    simp only [Finset.prod_mul_distrib]
    ring
  have h8 : σD * ∏ i, σE i = -(τ * τρ) := by
    refine mul_right_cancel (b := τD * ∏ a, τE a) ?_
    rw [mul_mul_mul_comm]
    simpa only [pow_mul, even_two.neg_one_pow, one_pow, Finset.prod_const_one, one_mul,
      Finset.prod_mul_distrib, mul_neg, neg_mul, mul_assoc] using h7
  rwa [h8, neg_mul, neg_neg, mul_right_comm, Int.units_mul_self, one_mul]

end Covered

section Hanging

variable {k' : Fin 1 → ℕ} {E : ∀ i, MarkedDisc (k' i) 3} {p : Fin 1 → Fin k}
  {j : Fin K ≃ StarIndex p k'} {e' : ∀ i, Fin (k' i) → ν} {G' : Fin 1 → FramedTarget}
  {C' : ∀ i, Fin (k' i) → EndOperator} {σE : Fin 1 → ℤˣ} {v' : ℕ → Fin 1 → ℂ → Vec}

/-- **The neck of a disc near a building with one disc hanging.** -/
theorem IsSignedStar.eventually_pos_hanging (hn : n = 2 ∨ n = 3)
    (h : IsSignedStar 𝒯 L R V N δ D E p c e e' T G G' r r' C₀ C C' σD σE)
    (hF : F.IsTame L ∧ F.SpansVelocities L) (hT₀ : T₀ ∈ 𝒯)
    (hu : IsNearStar T₀ L R V D E j c e e' F G G' x u σ s q t w)
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    (hv : ∀ z ∈ D.readPoints, Tendsto (fun l => v l z) atTop (𝓝 0))
    (hv' : ∀ i, ∀ z ∈ (E i).readPoints, Tendsto (fun l => v' l i z) atTop (𝓝 0)) :
    ∀ᶠ l in atTop, ∀ (ξ : ℂ → Vec) (τ : ℤˣ) (a b a' b' χ ρ : ℝ), (n = 2 → χ = 0) →
      (∀ i, D.levelForm N G (v l) (u l) 1 0 (σ l) i (ξ + a • F.scalingField (x l) (u l) +
        b • F.translationField (x l) (u l) + χ • F.radialField (x l) (u l)) = 0) →
      (∀ i, (E 0).levelForm N (G' 0) (v' l 0) (u l) (t l (p 0)) (q l (p 0))
        (Real.exp (s l) * σ l) i (ξ + a' • F.scalingField (x l) (u l) +
          b' • F.translationField (x l) (u l) + (χ + ρ) • F.radialField (x l) (u l)) = 0) →
      let C₁ a := Sum.elim (fun i : {i // i ∉ range p} => C i) (fun y => C' y.1 y.2) (j a)
      F.HasSign (x l) (u l) r (Fin.snoc (α := fun _ => ℂ → Vec) (F.symmetries (x l) (u l) n) ξ)
        C₀ C₁ τ → (F.problem (x l) (u l) r).HasIndex (n + 1) →
        (F.problem (x l) (u l) r).HasEnds C₀ C₁ →
        (∀ i, F.IsSolution (x l) (u l) r (F.symmetries (x l) (u l) n i)) →
        F.IsSolution (x l) (u l) r ξ →
        0 < (((-1) ^ (∑ a with source p k' (j a) < p 0, (C₁ a).index) * (σD * σE 0 * τ) : ℤˣ) : ℝ) *
          ρ := by
  obtain ⟨h1, h2⟩ := h.tendsto_det hF.1.toIsComplex hu hv hv'
  obtain ⟨τD, hτD⟩ := exists_units_mul_pos h.det_ne_zero.1
  choose τE hτE using fun a => exists_units_mul_pos (h.det_ne_zero.2 a)
  filter_upwards [h.exists_sign_eq hF hT₀ hu hj hv hv' hτD hτE,
    (h1.const_mul _).eventually_const_lt hτD, ((h2 0).const_mul _).eventually_const_lt (hτE 0)]
    with l hl hD hE ξ τ a b a' b' χ ρ hχ hξ hξ' C₁ hsgn hind hends hsym hsol
  obtain ⟨Θ, hΘ, -, hκ, hmain⟩ := hl
  obtain ⟨κ, hκ₀, hκ⟩ := hκ 0
  have hscal : F.IsSolution (x l) (u l) r (F.scalingField (x l) (u l)) := by
    obtain rfl | rfl := hn
    exacts [hsym 0, hsym 1]
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, ∑ i, y i • F.symmetries (x l) (u l) n i =
      a • F.scalingField (x l) (u l) + b • F.translationField (x l) (u l) +
        χ • F.radialField (x l) (u l) := by
    obtain rfl | rfl := hn
    · exact ⟨![a, b], by simp [hχ rfl, FramedTarget.symmetries]⟩
    · refine ⟨![b, a, χ], ?_⟩
      simp [Fin.sum_univ_three, FramedTarget.symmetries]
      abel
  obtain ⟨h3, h4⟩ := hmain (n + 1) (Fin.snoc (α := fun _ => ℂ → Vec)
    (F.symmetries (x l) (u l) n) ξ) τ (by simp [add_assoc]) hsgn hind hends
      (Fin.lastCases (by rwa [Fin.snoc_last]) fun i => by
        rw [Fin.snoc_castSucc]
        exact hsym i) hscal
  rw [det_hanging _ (fun i => (E i).levelForm N (G' i) (v' l i) (u l) (t l (p i)) (q l (p i))
    (Real.exp (s l) * σ l)) _ ξ Θ y (fun i => by rw [hy, ← add_assoc, ← add_assoc]; exact hξ i)
      (fun i ε => hΘ 0 ε i)] at h3 h4
  have ht := (hu.tendstoStar.pos l _ ⟨0, rfl⟩).1
  have h5 : (Matrix.of fun i j => (E 0).levelForm N (G' 0) (v' l 0) (u l) (t l (p 0)) (q l (p 0))
      (Real.exp (s l) * σ l) i
        (![ξ + ∑ i, y i • F.symmetries (x l) (u l) n i, Θ 0 0, Θ 0 1] j)).det =
        ρ * (κ / t l (p 0)) * (Matrix.of fun i j => (E 0).levelForm N (G' 0) (v' l 0) (u l)
          (t l (p 0)) (q l (p 0)) (Real.exp (s l) * σ l) i
            (F.levelSymmetries (x l) (u l) (t l (p 0)) (q l (p 0)) 3 j)).det := by
    rw [det_eq_mul _ (U := F.radialField (x l) (u l)) (ρ := ρ) (a := a' - a)
      (b := b' - b + (a' - a) * q l (p 0)) (fun i => ?_) hκ]
    · have h6 : F.levelSymmetries (x l) (u l) (t l (p 0)) (q l (p 0)) 3 =
          ![t l (p 0) • F.translationField (x l) (u l),
            F.motionField (x l) (u l) fun y => y - q l (p 0), F.radialField (x l) (u l)] := by
        funext i
        fin_cases i <;> rfl
      rw [h6]
      simp [Matrix.det_fin_three]
      field_simp
    · rw [← hξ' i, hy, F.motionField_sub]
      congr 1
      module
  rw [h5] at h3 h4
  obtain ⟨τρ, hτρ⟩ := exists_units_mul_pos (a := ρ) fun h0 => h3 (by simp [h0])
  have h7 := h4 (τρ * (τD * τE 0)) <| by
    refine (mul_pos (mul_pos hτρ hD) (mul_pos (div_pos hκ₀ ht) hE)).trans_eq ?_
    rw [F.levelSymmetries_one_zero]
    push_cast
    ring
  have h8 : (-1) ^ (∑ a with source p k' (j a) < p 0, (C₁ a).index) * (σD * σE 0) = τ * τρ := by
    refine mul_right_cancel (b := τD * τE 0) ?_
    rw [mul_assoc, mul_mul_mul_comm σD, mul_assoc τ, ← h7]
    simp [pow_mul, C₁, Odd.neg_one_pow (show Odd 3 by decide)]
  rwa [← mul_assoc, h8, mul_right_comm, Int.units_mul_self, one_mul]

end Hanging

end KnotContact

end
