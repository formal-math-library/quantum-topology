/-
The sign of the cylinder over the end of an operator.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndCylinder
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.GluedSign
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearSign

/-!
# The sign of cylinders

The cylinder over the end of an operator has no kernel and no cokernel, and two such cylinders glued
to each other are again this cylinder.  So its sign is its own square, that is, one.  The problems
near the cylinder have the same sign.

## Main results

* `KnotContact.EndOperator.IsCap.hasSign_cylinder`: the sign of the cylinder.
* `KnotContact.EndOperator.IsCap.exists_eq_one_of_isClose_cylinder`: the signs of problems near it.
-/

open Set

noncomputable section

namespace KnotContact

/-- A problem is near itself. -/
theorem DiscProblem.isNearOn_self (P : DiscProblem) (X : Finset ℂ) (O : Set ℂ) (t : ℝ) {η : ℝ}
    (hη : 0 ≤ η) : P.IsNearOn X O t η P.puncture P.frame P.potential where
  abs_sub_le i := by simpa
  away := ⟨fun s _ => by simpa, fun s _ => by simpa, fun z _ => by simpa⟩
  near i := ⟨fun s _ => by simpa, fun s _ => by simpa, fun z _ => by simpa⟩

/-- Framed problems are regular. -/
theorem DiscProblem.IsFramedBy.isRegular {P : DiscProblem} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}
    (h : P.IsFramedBy Q) : P.IsRegular := fun f hf => by
  obtain ⟨x, ⟨hx, hx'⟩, -⟩ := h.2.2.2.2 f hf 0
  exact ⟨x.1, hx, x.2, congrArg Prod.fst hx'⟩

namespace EndOperator

variable {C : EndOperator} {R : ℝ} {r : Vec}

/-- The cylinder over an end does not change when the half plane is scaled. -/
private theorem cylinder_scale {t : ℝ} (ht : 0 < t) :
    (∀ s : ℝ, (C.cylinder R r).frame (t * s) = (C.cylinder R r).frame s) ∧
      ∀ z : ℂ, t • (C.cylinder R r).potential (t * z) = (C.cylinder R r).potential z := by
  refine ⟨fun s => by simp only [mul_nonneg_iff_of_pos_left ht], fun z => ?_⟩
  have h1 : R / (t * ‖z‖) * t = R / ‖z‖ := by
    rw [div_mul_eq_mul_div, mul_comm R, mul_div_mul_left _ _ ht.ne']
  have h2 : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  simp only [h2]
  rw [smul_smul, mul_comm t, h1, ← mul_assoc, ← Complex.ofReal_mul, h1]

/-- **The cylinder over an end has the sign one**: glued to itself it is itself. -/
theorem IsCap.hasSign_cylinder (h : C.IsCap r) (hR : C.IsStatic R)
    (Q : Fin 0 → (ℂ → Vec) → ℝ) : (C.cylinder R r).HasSign C (fun _ => C) Q 1 := by
  let P (m : ℕ) (φ : Fin m → ℂ → Vec) : DiscProblem :=
    { C.cylinder R r with
      unknowns := m
      image := φ }
  have hP {m : ℕ} (hm : m = 0) (φ : Fin m → ℂ → Vec) : (P m φ).HasIndex 0 ∧
      (P m φ).HasEnds C (fun _ => C) ∧ (∀ {n : ℕ} (_ : n = 0) (Q : Fin n → (ℂ → Vec) → ℝ),
        (P m φ).IsFramedBy Q) ∧ ∀ {n : ℕ} (_ : n = 0) (Q' : Fin n → (ℂ → Vec) → ℝ) (τ : ℤˣ),
          (P m φ).HasSign C (fun _ => C) Q' τ ↔ (C.cylinder R r).HasSign C (fun _ => C) Q τ := by
    subst hm
    obtain rfl : φ = Fin.elim0 := Subsingleton.elim _ _
    refine ⟨h.hasIndex_cylinder hR, hR.hasEnds_cylinder h.isFramed.2.1, fun hn Q => ?_,
      fun hn Q' τ => ?_⟩
    · subst hn
      exact h.isFramedBy_cylinder hR Q
    · subst hn
      rw [Subsingleton.elim Q Q']
  obtain ⟨h1, h2, h3, h4⟩ := hP rfl Fin.elim0
  obtain ⟨X, hX⟩ := (C.cylinder R r).exists_isMarkedBy
  obtain ⟨σ, hσ, hσ'⟩ :=
    DiscProblem.existsUnique_hasSign h1 h (fun _ => h) h2 (h3 rfl Q) (by simp [P])
  let G : DiscProblem.Gluing (C.cylinder R r) 1 :=
    { lower := fun _ => C.cylinder R r
      place := fun _ => (0 : Fin 1)
      arity := 1
      source := fun _ => (0 : Fin 1)
      index := fun _ => id
      place_strictMono := Subsingleton.strictMono _
      source_monotone := fun _ _ _ => le_rfl
      existsUnique := fun j hj => absurd ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩ hj
      index_strictMono := fun _ => strictMono_id
      range_index := fun _ => by simp }
  obtain ⟨t₁, ht₁, key⟩ := G.exists_hasSign h1 h (fun _ => h) h2 (f := Fin.elim0)
    (fun j => j.elim0) (h3 rfl _) ((h4 rfl _ _).2 hσ) hX (C := fun _ => C) (fun _ => ⟨r, h⟩)
    (fun _ _ => rfl) (n' := fun _ => 0) (f' := fun _ => Fin.elim0) (fun _ j => j.elim0)
    (τ := fun _ => σ) (Y := fun _ => X)
    fun _ => ⟨⟨_, h1⟩, rfl, h2, h3 rfl _, Even.zero, (h4 rfl _ _).2 hσ, hX⟩
  obtain ⟨η, hη, key⟩ := key (t₁ / 2) ⟨half_pos ht₁, half_lt_self ht₁⟩
  obtain ⟨h5, h6⟩ := cylinder_scale (C := C) (R := R) (r := r) (mul_pos hη hη)
  have h7 := key (fun _ => 0) (fun _ => η * η) (fun _ => η) (fun _ => 0) (C.cylinder R r).frame
    (C.cylinder R r).potential Fin.elim0 (fun _ => Fin.elim0) ⟨Subsingleton.strictMono _,
      fun _ => mul_pos hη hη, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl,
      DiscProblem.isNearOn_self _ _ _ _ hη.le, fun _ => ?_, fun j => j.elim0, fun _ j => j.elim0⟩
  · obtain ⟨h8, h9, h10, h11⟩ := hP (m := 0 + ∑ _ : Fin 1, 0) (by simp)
      (Fin.append Fin.elim0 fun j => (Fin.elim0 : Fin 0 → ℂ → Vec) (finSigmaFinEquiv.symm j).2)
    obtain ⟨-, h12⟩ := h7 ⟨_, h8⟩ h9 (h10 rfl Fin.elim0).isRegular Fin.elim0 (fun _ => Fin.elim0)
      (fun j => j.elim0) fun _ j => j.elim0
    have h13 := hσ' _ ((h11 (by simp) _ _).1 h12)
    simp only [zero_mul, pow_zero, Finset.prod_const_one, one_mul, Finset.univ_unique,
      Finset.prod_singleton, mul_eq_left] at h13
    rwa [h13] at hσ
  · convert (C.cylinder R r).isNearOn_self X {z | η * η * ‖z‖ ≤ η} (t₁ / 2) hη.le using 1
    · funext l
      simp
    · funext s
      rw [zero_add, h5]
    · funext z
      rw [Complex.ofReal_zero, zero_add, h6]

/-- **Regular problems near the cylinder over an end** have the sign one. -/
theorem IsCap.exists_eq_one_of_isClose_cylinder (h : C.IsCap r) (hR : C.IsStatic R) :
    ∃ ε > 0, ∀ (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec),
      IsClose {0} univ ε (C.cylinder R r).frame F (C.cylinder R r).potential B →
        let P : DiscProblem := ⟨1, fun _ => 0, F, B, r, 0, Fin.elim0⟩
        P.HasIndex 0 → P.HasEnds C (fun _ => C) → P.IsRegular →
          ∀ (Q : Fin 0 → (ℂ → Vec) → ℝ) (σ : ℤˣ), P.HasSign C (fun _ => C) Q σ → σ = 1 := by
  have hX : (C.cylinder R r).IsMarkedBy {((0 : ℝ) : ℂ)} :=
    ⟨ScaledHalfPlane.isMarking_singleton (by simp), fun a => by simp⟩
  obtain ⟨t₁, ht₁, key⟩ := DiscProblem.exists_hasSign_of_isNearOn (h.hasIndex_cylinder hR) h
    (fun _ => h) (hR.hasEnds_cylinder h.isFramed.2.1) (f := Fin.elim0) (h.isFramedBy_cylinder hR _)
    (h.hasSign_cylinder hR _) hX
  obtain ⟨ε, hε, key⟩ := key (t₁ / 2) ⟨half_pos ht₁, half_lt_self ht₁⟩
  refine ⟨ε, hε, fun F B hFB => ?_⟩
  intro P hP hP' hreg Q σ hσ
  have h0 : (C.cylinder R r).IsNearOn {((0 : ℝ) : ℂ)} univ (t₁ / 2) ε (fun _ => 0) F B :=
    ⟨fun i => by simpa using hε.le, by simpa using hFB.mono (subset_univ _) le_rfl,
      fun i => by simpa using hFB.mono (subset_univ _) le_rfl⟩
  obtain ⟨h1, h2⟩ := key _ F B Fin.elim0 h0 (fun j => j.elim0) hreg ⟨0, hP⟩ hP' fun j => j.elim0
  rw [Subsingleton.elim Q] at hσ
  exact (DiscProblem.existsUnique_hasSign hP h (fun _ => h) hP' h1 (by simp [P])).unique hσ h2

end EndOperator

end KnotContact

end
