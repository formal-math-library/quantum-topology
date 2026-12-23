/-
Power quotients of Kleinian groups along free abelian subgroups of rank two.
-/
import Canon.Lemmas.GroupTheory.CongruenceGluing.Cusp
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Hyperbolic.Rigidity.Parabolic

/-!
# Power quotients of Kleinian groups along free abelian subgroups of rank two

In a group of orientation preserving isometries of hyperbolic 3-space that acts freely and
properly discontinuously, a free abelian subgroup of rank two consists of translations at one
point at infinity, by a lattice.  So the elements commuting with one of its non-trivial elements
are the translations at that point: if the subgroup is a maximal abelian one, the group has power
quotients for it.  If the covolume is finite, the subgroup has infinite index.

* `Hyperbolic.exists_translation_coordinates`: the point at infinity and the lattice.
* `Hyperbolic.hasPowerQuotients_of_maximal_abelian`: the power quotients.
* `Hyperbolic.not_finiteIndex_range_of_volume_lt_top`: the index.
-/

open Matrix ComplexConjugate Metric
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- In `PSL(2, ℂ)` what commutes with a translation other than the identity is a translation. -/
theorem exists_eq_coe_translationMatrix_of_commute
    {A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {w : ℂ} (hw : w ≠ 0)
    (h : Commute A (translationMatrix w : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) :
    ∃ v, A = (translationMatrix v : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  obtain ⟨K, rfl⟩ := QuotientGroup.mk_surjective A
  have h' : moebius K * translation w = translation w * moebius K := by
    rw [← moebius_translationMatrix]
    exact h.map pslIsometry
  obtain ⟨v, hv⟩ := exists_eq_translation_of_commute_translation hw h'
  exact ⟨v, pslIsometry_injective_of_moebius (hv.trans (moebius_translationMatrix v).symm)⟩

/-- The isometry of a translation in `PSL(2, ℂ)`. -/
theorem pslIsometry_translationMatrix (w : ℂ) :
    pslIsometry (translationMatrix w : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      translation w :=
  moebius_translationMatrix w

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- Commuting independent elements of a group acting freely and properly discontinuously are
translations at one point at infinity by vectors independent over the real numbers. -/
theorem exists_translation_coordinates
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (ha : pslIsometry a ∈ Γ)
    (hb : pslIsometry b ∈ Γ) (hab : Commute a b)
    (hind : ∀ m n : ℤ, a ^ m * b ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ (P : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (u v : ℂ),
      P⁻¹ * a * P = (translationMatrix u : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∧
      P⁻¹ * b * P = (translationMatrix v : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∧
      u ≠ 0 ∧ (u * conj v).im ≠ 0 := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective b
  have hinj := pslIsometry_injective_of_moebius
  have hind' : ∀ m n : ℤ, moebius A ^ m * moebius B ^ n = 1 → m = 0 ∧ n = 0 := fun m n h =>
    hind m n (hinj (by rw [map_mul, map_zpow, map_zpow, map_one]; exact h))
  obtain ⟨P, hP⟩ := exists_moebius_eq_conj_translation_of_commute hfree hpd ha hb
    (hab.map pslIsometry) hind'
  set P' : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
    (P : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  have hA : P'⁻¹ * (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) * P' =
      (translationMatrix 1 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := hinj <| by
    rw [map_mul, map_mul, map_inv, pslIsometry_translationMatrix]
    change (moebius P)⁻¹ * moebius A * moebius P = _
    rw [hP]
    group
  obtain ⟨v, hB⟩ := exists_eq_coe_translationMatrix_of_commute one_ne_zero
    (A := P'⁻¹ * (B : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) * P') (hA ▸ by
      simpa using (hab.symm.map (MulAut.conj P'⁻¹).toMonoidHom))
  refine ⟨P', 1, v, hA, hB, one_ne_zero, fun him => ?_⟩
  have hmem : ∀ (C : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (w : ℂ),
      P'⁻¹ * C * P' = (translationMatrix w : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) →
      pslIsometry C = moebius P * translation w * (moebius P)⁻¹ := fun C w hC => by
    rw [show C = P' * (translationMatrix w : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) * P'⁻¹
      by rw [← hC]; group, map_mul, map_mul, map_inv, pslIsometry_translationMatrix]
    rfl
  obtain ⟨m, n, hn, hmn⟩ := exists_zsmul_add_zsmul_eq_zero_of_conj_translation_mem hpd
    (moebius P) one_ne_zero (hmem _ _ hA ▸ ha) (hmem _ _ hB ▸ hb) him
  refine hn (hind' m n ?_).2
  have hA' := hmem _ _ hA
  have hB' := hmem _ _ hB
  change moebius A = _ at hA'
  change moebius B = _ at hB'
  rw [hA', hB', conj_zpow, conj_zpow, translation_zpow, translation_zpow]
  calc moebius P * translation (m * 1) * (moebius P)⁻¹ *
      (moebius P * translation (n * v) * (moebius P)⁻¹)
      = moebius P * (translation (m * 1) * translation (n * v)) * (moebius P)⁻¹ := by group
    _ = 1 := by rw [← translation_add, hmn, translation_zero, mul_one, mul_inv_cancel]

/-- The translations at a point of `PSL(2, ℂ)` form a homomorphism. -/
theorem coe_translationMatrix_add (u v : ℂ) :
    ((translationMatrix (u + v) : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      (translationMatrix u : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) *
        (translationMatrix v : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
  pslIsometry_injective_of_moebius <| by
    rw [map_mul, pslIsometry_translationMatrix, pslIsometry_translationMatrix,
      pslIsometry_translationMatrix, translation_add]

/-- Integral powers of translations in `PSL(2, ℂ)`. -/
theorem coe_translationMatrix_zpow (u : ℂ) (m : ℤ) :
    (translationMatrix u : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ^ m =
      (translationMatrix (m * u) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
  pslIsometry_injective_of_moebius <| by
    rw [map_zpow, pslIsometry_translationMatrix, pslIsometry_translationMatrix, translation_zpow]

variable {H : Type*} [Group H] {r : H →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- The coordinates of a free abelian subgroup of rank two of a faithful free and properly
discontinuous representation. -/
theorem exists_translation_coordinates_hom
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (hr : Function.Injective r) (hΓ : ∀ h, pslIsometry (r h) ∈ Γ)
    {e : Multiplicative (Fin 2 → ℤ) →* H} (he : Function.Injective e) :
    ∃ (P : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (ω : Fin 2 → ℂ),
      (ω 0 * conj (ω 1)).im ≠ 0 ∧ ∀ a, P⁻¹ * r (e a) * P =
        (translationMatrix ((Multiplicative.toAdd a 0 : ℂ) * ω 0 +
          (Multiplicative.toAdd a 1 : ℂ) * ω 1) :
            Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  set g : Fin 2 → Multiplicative (Fin 2 → ℤ) := fun i => Multiplicative.ofAdd (Pi.single i 1)
  have hsplit : ∀ a : Multiplicative (Fin 2 → ℤ),
      a = g 0 ^ (Multiplicative.toAdd a 0) * g 1 ^ (Multiplicative.toAdd a 1) := fun a => by
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i <;> simp [g, toAdd_zpow]
  obtain ⟨P, u, v, hu, hv, -, him⟩ := exists_translation_coordinates hfree hpd (hΓ (e (g 0)))
    (hΓ (e (g 1))) (((Commute.all _ _).map e).map r) fun m n h => by
      have h' : (r.comp e) (g 0 ^ m * g 1 ^ n) = (r.comp e) 1 := by
        rw [map_mul, map_zpow, map_zpow, map_one]
        exact h
      replace h := (hr.comp he) h'
      have h0 := congrArg (fun a : Multiplicative (Fin 2 → ℤ) => Multiplicative.toAdd a 0) h
      have h1 := congrArg (fun a : Multiplicative (Fin 2 → ℤ) => Multiplicative.toAdd a 1) h
      simp [g, toAdd_zpow] at h0 h1
      exact ⟨h0, h1⟩
  refine ⟨P, ![u, v], by simpa using him, fun a => ?_⟩
  have hconj : ∀ x y, P⁻¹ * (x * y) * P = (P⁻¹ * x * P) * (P⁻¹ * y * P) := fun x y => by group
  have hpow : ∀ x (m : ℤ), P⁻¹ * x ^ m * P = (P⁻¹ * x * P) ^ m := fun x m => by
    simpa using (conj_zpow (a := P⁻¹) (b := x) (i := m)).symm
  conv_lhs => rw [hsplit a]
  rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, hconj, hpow, hpow, hu, hv,
    coe_translationMatrix_zpow, coe_translationMatrix_zpow, ← coe_translationMatrix_add]
  simp

/-- **Power quotients of Kleinian groups.**  A finitely generated group with a faithful
representation by orientation preserving isometries of hyperbolic 3-space, acting freely and
properly discontinuously, has power quotients for finitely many maximal abelian subgroups of
rank two. -/
theorem hasPowerQuotients_of_maximal_abelian [Group.FG H]
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (hr : Function.Injective r) (hΓ : ∀ h, pslIsometry (r h) ∈ Γ) {J : Type*} [Finite J]
    (e : J → Multiplicative (Fin 2 → ℤ) →* H) (he : ∀ j, Function.Injective (e j))
    (hmax : ∀ j h, (∀ x ∈ (e j).range, Commute h x) → h ∈ (e j).range) :
    Group.HasPowerQuotients fun j => (e j).range := by
  choose P ω hω hP using fun j => exists_translation_coordinates_hom hfree hpd hr hΓ (he j)
  refine hasPowerQuotients_of_cusps r hr P ω hω e
    (fun j a => ⟨translationMatrix _, (hP j a).symm, rfl, rfl, rfl⟩)
    fun j h M hM h00 h10 => hmax j h fun x hx => ?_
  obtain ⟨a, rfl⟩ := hx
  have h11 : M 1 1 = 1 := by
    have h := M.2
    rw [Matrix.det_fin_two] at h
    linear_combination h + M 0 1 * h10 - M 1 1 * h00
  have hM' : M = translationMatrix (M 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [translationMatrix, h00, h10, h11]
  rw [hM'] at hM
  refine hr ?_
  rw [map_mul, map_mul]
  refine (commute_map_iff (MulAut.conj (P j)⁻¹).injective).1 ?_
  simp only [MulAut.conj_apply, inv_inv, ← hM, hP j a, Commute, SemiconjBy,
    ← coe_translationMatrix_add, add_comm]

/-- In a group of finite covolume a free abelian subgroup of rank two has infinite index. -/
theorem not_finiteIndex_range_of_volume_lt_top {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) (hS : S.Γ ≤ orientationPreserving) (hvol : S.volume < ⊤)
    (hr : Function.Injective r) (hΓ : ∀ h, pslIsometry (r h) ∈ S.Γ)
    (hsurj : ∀ g ∈ S.Γ, ∃ h, pslIsometry (r h) = g)
    {e : Multiplicative (Fin 2 → ℤ) →* H} (he : Function.Injective e) :
    ¬ e.range.FiniteIndex := by
  intro hfi
  obtain ⟨P, ω, hω, hP⟩ := exists_translation_coordinates_hom S.free S.properlyDiscontinuous
    hr hΓ he
  set a₀ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd (Pi.single 0 1)
  refine hvol.ne (S.volume_eq_top_of_central (pslIsometry (r (e a₀))) (hΓ _) (fun h => ?_)
    fun g hg => ?_)
  · have h1 := he ((hr (pslIsometry_injective_of_moebius
      (h.trans (by rw [map_one, map_one, map_one])))))
    have h2 := congrArg (fun a : Multiplicative (Fin 2 → ℤ) => Multiplicative.toAdd a 0) h1
    simp [a₀] at h2
  obtain ⟨x, rfl⟩ := hsurj g hg
  rw [← map_mul pslIsometry, ← map_mul pslIsometry]
  congr 1
  show r x * r (e a₀) = r (e a₀) * r x
  obtain ⟨n, hn, -, b, hb⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfi.index_ne_zero x
  rcases eq_or_ne x 1 with rfl | hx
  · simp
  -- some power of `x` is a translation other than the identity
  set w : ℂ := (Multiplicative.toAdd b 0 : ℂ) * ω 0 + (Multiplicative.toAdd b 1 : ℂ) * ω 1
  have hw : w ≠ 0 := fun hw => hx <| hr <| pslIsometry_injective_of_moebius <| by
    have h1 : r (x ^ n) = 1 := by
      have h := hP b
      rw [show (e b : H) = x ^ n from hb, show ((Multiplicative.toAdd b 0 : ℂ) * ω 0 +
        (Multiplicative.toAdd b 1 : ℂ) * ω 1) = w from rfl, hw] at h
      have h0 : (translationMatrix (0 : ℂ) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = 1 :=
        pslIsometry_injective_of_moebius (by
          rw [pslIsometry_translationMatrix, translation_zero, map_one])
      rw [h0] at h
      simpa [mul_assoc] using congrArg (fun y => P * y * P⁻¹) h
    rw [map_one, map_one]
    refine eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hS S.free (hΓ x)
      (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩)
    rw [← map_pow, ← map_pow, h1, map_one]
  obtain ⟨v, hv⟩ := exists_eq_coe_translationMatrix_of_commute (A := P⁻¹ * r x * P) hw (by
    rw [← hP b, hb]
    simpa using (((Commute.self_pow x n).map r).map (MulAut.conj P⁻¹).toMonoidHom))
  refine (MulAut.conj P⁻¹).injective ?_
  simp only [map_mul, MulAut.conj_apply, inv_inv, hv, hP a₀, ← coe_translationMatrix_add,
    add_comm]

end Hyperbolic

end
