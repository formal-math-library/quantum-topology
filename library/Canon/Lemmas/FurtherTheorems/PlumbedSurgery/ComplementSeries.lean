import Canon.Lemmas.Plumbing.VertexCoeff
import Canon.FurtherTheorems.PlumbedSurgery

/-!
# The series of a plumbed knot complement as a lattice sum

At the self-conjugate relative spinᶜ structure the vectors `ℓ` of the series are the images of the
integer vectors `y` with entry `0` at the distinguished vertex, as soon as the graph of the other
vertices has an odd determinant.

## Main definitions

* `FurtherTheorems.PlumbedSurgery.latticeCoeff`: the lattice sum over these vectors `y`.

## Main results

* `FurtherTheorems.PlumbedSurgery.complementCoeff_eq_latticeCoeff`: it gives the coefficients of the
  series.
* `FurtherTheorems.PlumbedSurgery.knotSeries_eq_dite`: the series `F_K` from the lattice sum.
-/

open Matrix Plumbing

namespace FurtherTheorems.PlumbedSurgery

variable {s : ℕ} {Γ : Graph s} {v₀ : Fin s}

/-- The exponent `(3σ - ∑ m_v - (y, M y)) / 4` of `q` at the integer vector `y`. -/
noncomputable def latticeExponent (Γ : Graph s) (y : Fin s → ℤ) : ℚ :=
  (3 * ((Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature : ℚ) - ∑ v, (Γ.weight v : ℚ) -
    (y ⬝ᵥ Γ.linkingMatrix *ᵥ y : ℤ)) / 4

/-- The sum over the integer vectors `y` with entry `0` at `v₀` whose images under the linking
matrix are labels. -/
noncomputable def latticeCoeff (Γ : Graph s) (v₀ : Fin s) (k : ℤ) (e : ℚ) : ℚ :=
  (-1) ^ (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
    ∑ᶠ y ∈ {y : Fin s → ℤ | y v₀ = 0 ∧ Γ.IsSpinCLabel (Γ.linkingMatrix *ᵥ y) ∧
        latticeExponent Γ y = e},
      vertexCoeff (Γ.degree v₀ + 1) (k - (Γ.linkingMatrix *ᵥ y) v₀) *
        ∏ v ∈ Finset.univ.erase v₀, vertexCoeff (Γ.degree v) (-(Γ.linkingMatrix *ᵥ y) v)

/-- A vector has at most one exponent. -/
theorem IsExponent.unique {l : Fin s → ℤ} {e e' : ℚ} (h : IsExponent Γ l e)
    (h' : IsExponent Γ l e') : e = e' := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', hy', rfl⟩ := h'
  have hT : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))ᵀ = Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) := by
    rw [← transpose_map, (Γ.linkingMatrix_isSymm).eq]
  have h0 : y ⬝ᵥ (fun v => (l v : ℚ)) = y' ⬝ᵥ fun v => (l v : ℚ) := by
    rw [← hy', dotProduct_mulVec, ← mulVec_transpose, hT, hy, dotProduct_comm, hy']
  rw [h0]

/-- The exponent at the image of an integer vector. -/
theorem isExponent_mulVec (y : Fin s → ℤ) (e : ℚ) :
    IsExponent Γ (Γ.linkingMatrix *ᵥ y) e ↔ latticeExponent Γ y = e := by
  have h : IsExponent Γ (Γ.linkingMatrix *ᵥ y) (latticeExponent Γ y) := by
    refine ⟨fun v => (y v : ℚ), ?_, ?_⟩
    · funext v
      simp [mulVec, dotProduct]
    · rw [latticeExponent]
      simp [dotProduct]
  exact ⟨fun h' => h.unique h', fun h' => h' ▸ h⟩

/-- The condition on the other vertices makes the linking matrix injective on the vectors with entry
`0` at `v₀`. -/
theorem eq_zero_of_mulVec_eq_zero
    (hodd : ∀ w : Fin s → ℤ, w v₀ = 0 → (∀ v, 2 ∣ (Γ.linkingMatrix *ᵥ w) v) → ∀ v, 2 ∣ w v)
    {w : Fin s → ℤ} (h0 : w v₀ = 0) (hw : Γ.linkingMatrix *ᵥ w = 0) : w = 0 := by
  have h : ∀ (n : ℕ) (w : Fin s → ℤ), w v₀ = 0 → Γ.linkingMatrix *ᵥ w = 0 → ∀ v, 2 ^ n ∣ w v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro w h0 hw v
      choose u hu using hodd w h0 fun v => by rw [hw]; exact dvd_zero 2
      have hwu : w = 2 • u := funext fun v => by rw [hu v]; simp
      have h1 : Γ.linkingMatrix *ᵥ u = 0 := by
        rw [hwu, mulVec_smul] at hw
        exact (smul_eq_zero.1 hw).resolve_left two_ne_zero
      have h2 : u v₀ = 0 := by
        have := hu v₀
        omega
      rw [hu v, pow_succ, mul_comm]
      exact mul_dvd_mul_left 2 (ih u h2 h1 v)
  funext v
  by_contra hv
  have h1 := Int.le_of_dvd (abs_pos.2 hv) ((dvd_abs _ _).2 (h (w v).natAbs w h0 hw v))
  have h2 : ((w v).natAbs : ℤ) < 2 ^ (w v).natAbs := by exact_mod_cast Nat.lt_two_pow_self
  rw [Int.natCast_natAbs] at h2
  exact absurd h1 (not_le.2 h2)

/-- **The coefficients at the self-conjugate structure** are a lattice sum. -/
theorem complementCoeff_eq_latticeCoeff
    (hodd : ∀ w : Fin s → ℤ, w v₀ = 0 → (∀ v, 2 ∣ (Γ.linkingMatrix *ᵥ w) v) → ∀ v, 2 ∣ w v)
    {a : Fin s → ℤ} (ha : Γ.IsSpinCLabel a) (hconj : SameRelativeLabel Γ v₀ a (-a)) (k : ℤ)
    (e : ℚ) : complementCoeff Γ v₀ a 0 k e = latticeCoeff Γ v₀ k e := by
  obtain ⟨b, hb, hab⟩ := hconj
  have ha' : a = -(Γ.linkingMatrix *ᵥ b) := by
    funext v
    have := congrFun hab v
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at this ⊢
    omega
  rw [complementCoeff, latticeCoeff]
  congr 1
  symm
  refine finsum_mem_eq_of_bijOn (fun y => Γ.linkingMatrix *ᵥ y) ⟨?_, ?_, ?_⟩ fun _ _ => rfl
  · rintro y ⟨h0, h1, h2⟩
    refine ⟨?_, (isExponent_mulVec y e).2 h2⟩
    choose w hw using hodd (y + b) (by rw [Pi.add_apply, h0, hb, add_zero]) fun v => by
      have h3 : (Γ.linkingMatrix *ᵥ b) v = -a v := by rw [ha', Pi.neg_apply, neg_neg]
      rw [mulVec_add, Pi.add_apply, h3, ← sub_eq_add_neg]
      exact Int.ModEq.dvd ((ha v).trans (h1 v).symm)
    refine ⟨w, ?_, ?_⟩
    · have := hw v₀
      rw [Pi.add_apply, h0, hb] at this
      omega
    · rw [ha', ← mulVec_smul, neg_add_eq_sub, ← mulVec_sub]
      congr 1
      funext v
      have := hw v
      rw [Pi.add_apply] at this
      rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      omega
  · intro y hy y' hy' h
    refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hodd ?_ ?_)
    · rw [Pi.sub_apply, hy.1, hy'.1, sub_zero]
    · rw [mulVec_sub]
      exact sub_eq_zero.2 h
  · rintro _ ⟨⟨w, hw, rfl⟩, h2⟩
    have h3 : a + 2 • Γ.linkingMatrix *ᵥ w = Γ.linkingMatrix *ᵥ (2 • w - b) := by
      rw [mulVec_sub, mulVec_smul, ha', neg_add_eq_sub]
    refine ⟨2 • w - b, ⟨?_, ?_, ?_⟩, h3.symm⟩
    · rw [Pi.sub_apply, Pi.smul_apply, hw, hb]
      simp
    · rw [← h3]
      intro v
      refine Int.ModEq.trans ?_ (ha v)
      simp [Int.ModEq]
    · rwa [h3, isExponent_mulVec] at h2

open Classical in
/-- **The series `F_K` from the lattice sum.** -/
theorem knotSeries_eq_dite
    (hodd : ∀ w : Fin s → ℤ, w v₀ = 0 → (∀ v, 2 ∣ (Γ.linkingMatrix *ᵥ w) v) → ∀ v, 2 ∣ w v)
    (k : ℤ) : knotSeries Γ v₀ k = if h : (Function.support (latticeCoeff Γ v₀ k)).IsPWO then
      ⟨latticeCoeff Γ v₀ k, h⟩ else 0 := by
  rw [knotSeries]
  split_ifs with h1 h2 h2
  · have h3 := funext (complementCoeff_eq_latticeCoeff hodd h1.choose_spec.1 h1.choose_spec.2 k)
    rw [complementSeries, dif_pos (h3 ▸ h2)]
    exact HahnSeries.ext h3
  · have h3 := funext (complementCoeff_eq_latticeCoeff hodd h1.choose_spec.1 h1.choose_spec.2 k)
    rw [complementSeries, dif_neg (h3 ▸ h2)]
  · refine HahnSeries.ext (funext fun e => ?_)
    refine (mul_eq_zero_of_right _ (finsum_mem_eq_zero_of_forall_eq_zero fun y hy => ?_)).symm
    refine absurd ⟨Γ.linkingMatrix *ᵥ y, hy.2.1, -y, ?_, ?_⟩ h1
    · rw [Pi.neg_apply, hy.1, neg_zero]
    · rw [mulVec_neg, smul_neg, two_smul, neg_add, sub_eq_add_neg]
  · rfl

end FurtherTheorems.PlumbedSurgery
