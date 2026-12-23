/-
The irreducible homomorphisms of the binary icosahedral group to `SU(2)`.
-/
import Canon.Lemmas.Gauge.QuaternionMatrix
import Canon.Lemmas.Quaternion.BinaryIcosahedral
import Canon.Lemmas.SU2Rep.Coordinates
import Canon.Lemmas.SU2Rep.Invariant

/-!
# The binary icosahedral group in `SU(2)`

Up to conjugation there are two homomorphisms of the binary icosahedral group to `SU(2)` whose
image is not abelian: the inclusion in the unit quaternions and its composition with the
automorphism which changes the sign of `√5`.  They differ in the trace of the generator of order
ten, and the traces of the two generators and of their product determine such a homomorphism.

## Main results

* `FurtherNotions.PoincareClasses.exists_two_homs`: the two classes.
-/

open Quaternion Metric BinaryIcosahedral
open Matrix (specialUnitaryGroup)

noncomputable section

namespace FurtherNotions.PoincareClasses

/-- The conjugation of `√5` on integer coordinates. -/
def flip : Coords → Coords
  | ((a0, b0), (a1, b1), (a2, b2), (a3, b3)) => ((a0, -b0), (a1, -b1), (a2, -b2), (a3, -b3))

theorem qmul_flip (X Y : Coords) : qmul (flip X) (flip Y) = flip (qmul X Y) := by
  simp only [qmul, flip, zr, zi, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem toQuat_scale4 (X : Coords) : toQuat (scale4 X) = (4 : ℝ) • toQuat X := by
  ext <;> [rw [Quaternion.re_smul]; rw [Quaternion.imI_smul]; rw [Quaternion.imJ_smul];
    rw [Quaternion.imK_smul]] <;> simp only [toQuat, scale4, smul_eq_mul] <;> push_cast <;> ring

/-- The product of the recorded quaternions determines the integer product. -/
theorem qmul_eq_of_mul_eq {X Y Z : Coords} (h : toQuat X * toQuat Y = toQuat Z) :
    qmul X Y = scale4 Z := by
  refine toQuat_injective ?_
  have h1 : qmul (scale4 X) Y = scale4 (qmul X Y) := by
    simp only [qmul, scale4, zr, zi, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  rw [← toQuat_mul h1, toQuat_scale4, toQuat_scale4, smul_mul_assoc, h]

theorem toQuat_flip_mul {X Y Z : Coords} (h : toQuat X * toQuat Y = toQuat Z) :
    toQuat (flip X) * toQuat (flip Y) = toQuat (flip Z) :=
  toQuat_mul (by rw [qmul_flip, qmul_eq_of_mul_eq h]; simp [flip, scale4])

/-- The integer coordinates of an element of the binary icosahedral group. -/
def coords (g : binaryIcosahedral) : Coords :=
  (exists_mem_elems_of_mem_binaryIcosahedral g.2).choose

theorem toQuat_coords (g : binaryIcosahedral) : toQuat (coords g) = (g : sphere (0 : ℍ[ℝ]) 1) :=
  (exists_mem_elems_of_mem_binaryIcosahedral g.2).choose_spec.2.symm

/-- The binary icosahedral group with the other sign of `√5`. -/
def flipHom : binaryIcosahedral →* ℍ[ℝ] where
  toFun g := toQuat (flip (coords g))
  map_one' := by
    have h : coords 1 = oneC := toQuat_injective (by rw [toQuat_coords, toQuat_oneC]; rfl)
    rw [h, ← toQuat_oneC]
    rfl
  map_mul' g h := (toQuat_flip_mul (by simp [toQuat_coords])).symm

variable {G : Type*} [Group G] [Finite G]

theorem norm_map (f : G →* ℍ[ℝ]) (g : G) : ‖f g‖ = 1 := by
  have h : ‖f g‖ ^ Nat.card G = 1 := by
    rw [← norm_pow, ← map_pow, pow_card_eq_one', map_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Nat.card_pos.ne').1 h

/-- The homomorphism to `SU(2)` of a homomorphism to the quaternions. -/
def unitary (f : G →* ℍ[ℝ]) : G →* specialUnitaryGroup (Fin 2) ℂ where
  toFun g := ⟨toMatrix (f g), toMatrix_mem_specialUnitaryGroup (norm_map f g)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp)

theorem re_unitary (f : G →* ℍ[ℝ]) (g : G) : ((unitary f g).1 0 0).re = (f g).re := by
  change (toMatrix (f g) 0 0).re = _
  rw [toMatrix_apply]
  simp

section Trace

variable {A B : specialUnitaryGroup (Fin 2) ℂ}

/-- An element of `SU(2)` is a root of its characteristic polynomial. -/
theorem mul_self_eq (A : specialUnitaryGroup (Fin 2) ℂ) :
    A.1 * A.1 = (2 * (A.1 0 0).re) • A.1 - 1 := by
  obtain ⟨h11, h10, hn⟩ := (SU2Rep.mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  rw [← Complex.mul_conj, ← Complex.mul_conj] at hn
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    ← Complex.add_conj]
  fin_cases i <;> fin_cases j <;> simp [h11, h10] <;> first | ring1 | linear_combination -hn

/-- An element which does not commute with another one is no scalar. -/
theorem coeff_eq_zero (h : A * B ≠ B * A) {x y : ℝ}
    (hA : x • A.1 = y • (1 : Matrix (Fin 2) (Fin 2) ℂ)) : x = 0 ∧ y = 0 := by
  have hx : x = 0 := by
    by_contra hx
    refine h (Subtype.ext ?_)
    have h1 : A.1 = (x⁻¹ * y) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [mul_smul, ← hA, smul_smul, inv_mul_cancel₀ hx, one_smul]
    change A.1 * B.1 = B.1 * A.1
    rw [h1, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  refine ⟨hx, ?_⟩
  rw [hx, zero_smul] at hA
  exact (smul_eq_zero.1 hA.symm).resolve_right one_ne_zero

theorem two_mul_re_eq_one (h : A * B ≠ B * A) (hA : A.1 * A.1 * A.1 = -1) :
    2 * (A.1 0 0).re = 1 := by
  set x := (A.1 0 0).re with hx
  have h2 : A.1 * A.1 = (2 * x) • A.1 - 1 := mul_self_eq A
  have h1 : (4 * x ^ 2 - 1) • A.1 = (2 * x - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [h2, sub_mul, smul_mul_assoc, h2, one_mul, ← sub_eq_zero] at hA
    rw [← sub_eq_zero, ← hA]
    module
  linarith [(coeff_eq_zero h h1).2]

theorem re_of_pow_five (h : A * B ≠ B * A) (hA : A.1 * A.1 * A.1 * A.1 * A.1 = -1) :
    4 * (A.1 0 0).re ^ 2 - 2 * (A.1 0 0).re - 1 = 0 := by
  set x := (A.1 0 0).re with hx
  have h2 : A.1 * A.1 = (2 * x) • A.1 - 1 := mul_self_eq A
  have h1 : (16 * x ^ 4 - 12 * x ^ 2 + 1) • A.1 =
      (8 * x ^ 3 - 4 * x - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [h2, sub_mul, smul_mul_assoc, one_mul, smul_sub] at hA
    rw [← sub_eq_zero] at hA
    rw [← sub_eq_zero, ← hA]
    module
  obtain ⟨h3, h4⟩ := coeff_eq_zero h h1
  have h5 : (4 * x ^ 2 - 2 * x - 1) * (4 * x ^ 2 + 2 * x - 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact h6
  · exact absurd h4 fun h4 => by nlinarith

end Trace

/-- The generator of order six. -/
def sG : binaryIcosahedral := ⟨BinaryIcosahedral.s, s_mem_binaryIcosahedral⟩

/-- The generator of order ten. -/
def tG : binaryIcosahedral := ⟨BinaryIcosahedral.t, t_mem_binaryIcosahedral⟩

theorem closure_eq_top : Subgroup.closure ({sG, tG} : Set binaryIcosahedral) = ⊤ := by
  refine Eq.trans (congrArg Subgroup.closure (Set.ext fun g => ?_))
    (Subgroup.closure_closure_coe_preimage (k := {BinaryIcosahedral.s, BinaryIcosahedral.t}))
  exact or_congr Subtype.ext_iff Subtype.ext_iff

/-- Homomorphisms that agree up to conjugation on the generators are conjugate. -/
theorem conj_of_generators {ρ σ : binaryIcosahedral →* specialUnitaryGroup (Fin 2) ℂ}
    {c : specialUnitaryGroup (Fin 2) ℂ} (hs : c * ρ sG * c⁻¹ = σ sG) (ht : c * ρ tG * c⁻¹ = σ tG)
    (g : binaryIcosahedral) : c * ρ g * c⁻¹ = σ g := by
  have h : (MulAut.conj c).toMonoidHom.comp ρ = σ :=
    MonoidHom.eq_of_eqOn_dense closure_eq_top fun x hx => by
      rcases hx with rfl | rfl
      exacts [hs, ht]
  exact DFunLike.congr_fun h g

/-- A homomorphism with an image which is not abelian is not abelian on the generators. -/
theorem not_commute_generators {ρ : binaryIcosahedral →* specialUnitaryGroup (Fin 2) ℂ}
    {g h : binaryIcosahedral} (hρ : ¬Commute (ρ g) (ρ h)) : ρ sG * ρ tG ≠ ρ tG * ρ sG := by
  intro hc
  have key : ∀ K : Subgroup (specialUnitaryGroup (Fin 2) ℂ), ρ sG ∈ K → ρ tG ∈ K → ∀ g, ρ g ∈ K :=
    fun K hs ht g => by
      have h : Subgroup.closure {sG, tG} ≤ K.comap ρ := (Subgroup.closure_le _).2 fun x hx => by
        rcases hx with rfl | rfl
        exacts [hs, ht]
      exact h (closure_eq_top ▸ Subgroup.mem_top g)
  have h1 : ∀ g, ρ g ∈ Subgroup.centralizer {ρ sG, ρ tG} := key _
    (Subgroup.mem_centralizer_iff.2 fun x hx => by rcases hx with rfl | rfl; exacts [rfl, hc.symm])
    (Subgroup.mem_centralizer_iff.2 fun x hx => by rcases hx with rfl | rfl; exacts [hc, rfl])
  have h2 : ∀ g, ρ g ∈ Subgroup.centralizer (Set.range ρ) := key _
    (Subgroup.mem_centralizer_iff.2 fun x ⟨g, hg⟩ =>
      hg ▸ ((Subgroup.mem_centralizer_iff.1 (h1 g)) _ (.inl rfl)).symm)
    (Subgroup.mem_centralizer_iff.2 fun x ⟨g, hg⟩ =>
      hg ▸ ((Subgroup.mem_centralizer_iff.1 (h1 g)) _ (.inr rfl)).symm)
  exact hρ (Subgroup.mem_centralizer_iff.1 (h2 h) _ ⟨g, rfl⟩)

/-- The half traces of the generators under a homomorphism which is not abelian. -/
theorem re_generators {ρ : binaryIcosahedral →* specialUnitaryGroup (Fin 2) ℂ}
    (h : ρ sG * ρ tG ≠ ρ tG * ρ sG) :
    2 * ((ρ sG).1 0 0).re = 1 ∧ ((ρ sG * ρ tG).1 0 0).re = 0 ∧
      4 * ((ρ tG).1 0 0).re ^ 2 - 2 * ((ρ tG).1 0 0).re - 1 = 0 := by
  have h1 : (sG ^ 3) * (sG ^ 3) = 1 := Subtype.ext (Subtype.ext (by
    change (BinaryIcosahedral.s : ℍ[ℝ]) ^ 3 * (BinaryIcosahedral.s : ℍ[ℝ]) ^ 3 = 1
    rw [coe_s, toQuat_sC_pow_three, neg_mul_neg, one_mul]))
  have h2 : sG ^ 3 = tG ^ 5 := Subtype.ext binaryIcosahedral_s_pow_three
  have h3 : (sG * tG) ^ 2 = sG ^ 3 := Subtype.ext binaryIcosahedral_s_mul_t_pow_two
  set S := ρ sG
  set T := ρ tG
  have k1 : (S ^ 3) * (S ^ 3) = 1 := by rw [← map_pow, ← map_mul, h1, map_one]
  have k2 : S ^ 3 = T ^ 5 := by rw [← map_pow, h2, map_pow]
  have k3 : (S * T) * (S * T) = S ^ 3 := by rw [← map_mul, ← pow_two, ← map_pow, h3, map_pow]
  have hc : ∀ u : specialUnitaryGroup (Fin 2) ℂ, S * T = u → (u : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
      (u : Matrix (Fin 2) (Fin 2) ℂ) = -1 → False := fun u hu hu1 => by
    have h4 : ∀ v : specialUnitaryGroup (Fin 2) ℂ, u * v = v * u := fun v => Subtype.ext (by
      rcases hu1 with h | h <;> simp [h])
    have h5 : T * S = S⁻¹ * (S * T) * S := by group
    rw [h5, hu, mul_assoc, h4, inv_mul_cancel_left] at h
    exact h rfl
  have hZ : (S ^ 3).1 = -1 := by
    rcases SU2Rep.eq_one_or_eq_neg_one_of_mul_self_eq_one _ k1 with h4 | h4
    · exact (hc _ rfl (SU2Rep.eq_one_or_eq_neg_one_of_mul_self_eq_one _
        (k3.trans (Subtype.ext h4)))).elim
    · exact h4
  refine ⟨two_mul_re_eq_one h ?_, ?_, re_of_pow_five (Ne.symm h) ?_⟩
  · rw [← hZ, pow_succ, pow_two]
    rfl
  · have h4 : (S * T).1 * (S * T).1 = -1 := (congrArg Subtype.val k3).trans hZ
    rw [mul_self_eq, sub_eq_neg_self, smul_eq_zero] at h4
    rcases h4 with h4 | h4
    · linarith
    · simp [h4]
  · rw [← hZ, k2, pow_succ, pow_succ, pow_succ, pow_two]
    rfl

/-- The inclusion of the binary icosahedral group in the quaternions. -/
def inclusion : binaryIcosahedral →* ℍ[ℝ] where
  toFun g := (g : sphere (0 : ℍ[ℝ]) 1)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem sG_mul_tG_ne : sG * tG ≠ tG * sG := fun h => by
  have h1 : toQuat sC * toQuat tC = toQuat tC * toQuat sC := by
    rw [← coe_s, ← coe_t]
    exact congrArg (fun g : binaryIcosahedral => ((g : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ])) h
  have h2 : toQuat sC * toQuat tC = toQuat (c8 0 0 (-1) 1 1 1 2 0) := toQuat_mul (by decide)
  exact absurd (qmul_eq_of_mul_eq (h1.symm.trans h2)) (by decide)

theorem unitary_ne {f : binaryIcosahedral →* ℍ[ℝ]} (hf : Function.Injective f) :
    unitary f sG * unitary f tG ≠ unitary f tG * unitary f sG := fun h => by
  rw [← map_mul, ← map_mul] at h
  exact sG_mul_tG_ne (hf (toMatrix_injective (congrArg Subtype.val h)))

theorem injective_inclusion : Function.Injective inclusion := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

theorem injective_flipHom : Function.Injective flipHom := fun g h hgh => by
  have h1 : flip (coords g) = flip (coords h) := toQuat_injective hgh
  have h2 : ∀ X, flip (flip X) = X := fun X => by simp [flip]
  have h3 : coords g = coords h := by rw [← h2 (coords g), h1, h2]
  exact Subtype.ext (Subtype.ext (by rw [← toQuat_coords, h3, toQuat_coords]))

theorem re_inclusion : ((unitary inclusion tG).1 0 0).re = (1 + √5) / 4 := by
  rw [re_unitary]
  change (BinaryIcosahedral.t : ℍ[ℝ]).re = _
  rw [coe_t]
  simp [toQuat, tC, c8]

theorem re_flipHom : ((unitary flipHom tG).1 0 0).re = (1 - √5) / 4 := by
  have h : coords tG = tC := toQuat_injective ((toQuat_coords tG).trans coe_t)
  rw [re_unitary]
  change (toQuat (flip (coords tG))).re = _
  rw [h]
  simp [toQuat, flip, tC, c8]
  ring

/-- **The irreducible homomorphisms to `SU(2)`**: there are two of them up to conjugation. -/
theorem exists_two_homs : ∃ ρ σ : binaryIcosahedral →* specialUnitaryGroup (Fin 2) ℂ,
    (∃ g h, ¬Commute (ρ g) (ρ h)) ∧ (∃ g h, ¬Commute (σ g) (σ h)) ∧
    (¬∃ c, ∀ g, σ g = c⁻¹ * ρ g * c) ∧
    ∀ τ : binaryIcosahedral →* specialUnitaryGroup (Fin 2) ℂ, (∃ g h, ¬Commute (τ g) (τ h)) →
      (∃ c, ∀ g, τ g = c⁻¹ * ρ g * c) ∨ ∃ c, ∀ g, τ g = c⁻¹ * σ g * c := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5' : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
  have key : ∀ {ρ τ : binaryIcosahedral →* specialUnitaryGroup (Fin 2) ℂ},
      ρ sG * ρ tG ≠ ρ tG * ρ sG → τ sG * τ tG ≠ τ tG * τ sG →
      ((ρ tG).1 0 0).re = ((τ tG).1 0 0).re → ∃ c, ∀ g, τ g = c⁻¹ * ρ g * c := fun hρ hτ h => by
    obtain ⟨hs, hst, -⟩ := re_generators hρ
    obtain ⟨hs', hst', -⟩ := re_generators hτ
    obtain ⟨c, hc, hc'⟩ := SU2Rep.exists_conj_pair_of_re_eq hρ
      (by linarith : _ = ((_ : specialUnitaryGroup (Fin 2) ℂ).1 0 0).re) h (hst.trans hst'.symm)
    exact ⟨c⁻¹, fun g => by rw [inv_inv, conj_of_generators hc hc' g]⟩
  refine ⟨unitary inclusion, unitary flipHom, ⟨sG, tG, unitary_ne injective_inclusion⟩,
    ⟨sG, tG, unitary_ne injective_flipHom⟩, fun ⟨c, hc⟩ => ?_, fun τ ⟨g, h, hτ⟩ => ?_⟩
  · have h := congrArg (fun u : specialUnitaryGroup (Fin 2) ℂ => (u.1 0 0).re) (hc tG)
    have h1 := SU2Rep.re_apply_zero_zero_conj c⁻¹ (unitary inclusion tG)
    rw [inv_inv] at h1
    simp only [h1, re_inclusion, re_flipHom] at h
    linarith
  · have hτ' := not_commute_generators hτ
    have h1 : (4 * ((τ tG).1 0 0).re - (1 + √5)) * (4 * ((τ tG).1 0 0).re - (1 - √5)) = 0 := by
      linear_combination 4 * (re_generators hτ').2.2 - h5
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact .inl (key (unitary_ne injective_inclusion) hτ' (by rw [re_inclusion]; linarith))
    · exact .inr (key (unitary_ne injective_flipHom) hτ' (by rw [re_flipHom]; linarith))

end FurtherNotions.PoincareClasses

end
