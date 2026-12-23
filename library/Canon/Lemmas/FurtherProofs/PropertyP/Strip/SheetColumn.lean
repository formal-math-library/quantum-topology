/-
Columns of tori in the sheets of coverings of the product of a circle and a surface of genus two.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Coordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.QuietPart
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Column

/-!
# The column in a sheet

The strip of a sheet between two rows of holes is the product of a line and the plane of the
translations by the units of time and in the direction of the strip.  If the quaternions of these
translations anticommute, they generate the group of the covering, and the strip is a column of
tori.

## Main result

* `FurtherProofs.PropertyP.IsSheet.exists_torusColumn`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- Two changes of signs whose quaternions anticommute generate the group. -/
theorem exists_eq_pow_of_pairTwist {a b : Fin 2 → ℤˣ}
    (h : pairTwist a * pairTwist b = -(pairTwist b * pairTwist a)) (g : Fin 2 → ℤˣ) :
    ∃ m n : ℕ, g = a ^ m * b ^ n := by
  have h0 (h1 : pairTwist b * pairTwist a = pairTwist a * pairTwist b) : False := by
    have h2 : ‖pairTwist a * pairTwist b‖ = 1 := by simp [norm_pairTwist]
    rw [h1, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
    simp [(smul_eq_zero.1 h).resolve_left two_ne_zero] at h2
  have h1 : pairTwist 1 = 1 := by simp [pairTwist]
  have ha : a ≠ 1 := fun ha => h0 (by rw [ha, h1, mul_one, one_mul])
  have hb : b ≠ 1 := fun hb => h0 (by rw [hb, h1, mul_one, one_mul])
  have hab : a ≠ b := fun hab => h0 (by rw [hab])
  have key : ∀ a b g : Fin 2 → ℤˣ, a ≠ 1 → b ≠ 1 → a ≠ b →
      ∃ m n : Fin 2, g = a ^ (m : ℕ) * b ^ (n : ℕ) := by decide
  obtain ⟨m, n, hmn⟩ := key a b g ha hb hab
  exact ⟨m, n, hmn⟩

/-- The strip of a sheet between the holes, with a line across it. -/
def columnCoord (x : Fin 3 → ℝ) : ℝ × ℂ :=
  (x 1, ⟨1 / 2 + Real.arctan (x 0) / (2 * Real.pi), x 2⟩)

/-- The coordinates are in the strip. -/
theorem columnCoord_mem (x : Fin 3 → ℝ) : columnCoord x ∈ quietStrip := by
  have h1 := Real.neg_pi_div_two_lt_arctan (x 0)
  have h2 := Real.arctan_lt_pi_div_two (x 0)
  have h3 := Real.pi_pos
  constructor
  · show 1 / 4 < 1 / 2 + Real.arctan (x 0) / (2 * Real.pi)
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
    linarith
  · show 1 / 2 + Real.arctan (x 0) / (2 * Real.pi) < 3 / 4
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    linarith

/-- The coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_columnCoord :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ columnCoord := by
  intro x
  set L : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.proj 1).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      (((2 * Real.pi)⁻¹ • (1 / (1 + x 0 ^ 2)) • ContinuousLinearMap.proj 0).prod
        (ContinuousLinearMap.proj 2)))
  have h0 : columnCoord = fun x : Fin 3 → ℝ => (x 1, Complex.equivRealProdCLM.symm
    (1 / 2 + (2 * Real.pi)⁻¹ * Real.arctan (x 0), x 2)) :=
    funext fun x => Prod.ext rfl (Complex.ext (by simp [columnCoord, div_eq_inv_mul]) (by
      simp [columnCoord]))
  have h1 : ContDiff ℝ ∞ columnCoord := by
    rw [h0]
    exact (contDiff_apply ℝ ℝ 1).prodMk (Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp
        (contDiff_apply ℝ ℝ 0)))).prodMk (contDiff_apply ℝ ℝ 2)))
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective (f' := L)
    (.of_forall fun y => h1.contDiffAt) ?_ ?_
  · have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt
      (x := x) |>.arctan
    rw [h0]
    exact (hasFDerivAt_apply 1 x).prodMk (Complex.equivRealProdCLM.symm.hasFDerivAt.comp x
      (((h2.const_mul (2 * Real.pi)⁻¹).const_add (1 / 2)).prodMk (hasFDerivAt_apply 2 x)))
  · have h2 : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
      have h3 : v 1 = 0 := congrArg Prod.fst hv
      have h4 := congrArg (fun z : ℝ × ℂ => z.2.re) hv
      have h5 := congrArg (fun z : ℝ × ℂ => z.2.im) hv
      have h6 : 1 + x 0 ^ 2 ≠ 0 := by positivity
      ext k
      fin_cases k
      · simpa [L, Real.pi_ne_zero, h6] using h4
      · exact h3
      · simpa [L] using h5
    exact ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by simp)).1 h2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [MulAction (Fin 2 → ℤˣ) N]

/-- The column in the strip of a sheet between the holes. -/
theorem IsSheet.exists_torusColumn {d : Fin 3 → Fin 2 → ℤˣ} {p : ℝ × ℂ → N} (hp : IsSheet I d p)
    (hd : pairTwist (d 0) * pairTwist (d 2) = -(pairTwist (d 2) * pairTwist (d 0))) :
    ∃ Ψ : TorusColumn I N (Fin 2 → ℤˣ), Ψ.first = d 0 ∧ Ψ.second = d 2 ∧
      ∀ x, Ψ.coord x = p (columnCoord x) := by
  have hs (x : Fin 3 → ℝ) : columnCoord x ∈ sheet := (quiet_subset (.inl (columnCoord_mem x))).1
  refine ⟨{
    coord := fun x => p (columnCoord x)
    first := d 0
    second := d 2
    isLocalDiffeomorph := fun x => IsLocalDiffeomorphAt.comp
      (hf := isLocalDiffeomorph_columnCoord x) (hg := hp.isLocalDiffeomorphAt _ (hs x))
    coord_add_first := fun x => ?_
    coord_add_second := fun x => ?_
    exists_eq_pow := exists_eq_pow_of_pairTwist hd
    exists_eq_add := fun {x y} hxy => ?_ }, rfl, rfl, fun _ => rfl⟩
  · rw [← hp.add_time _ (hs x)]
    exact congrArg p (by simp [columnCoord])
  · rw [← hp.add_I _ (hs x)]
    exact congrArg p (by simp [columnCoord, Complex.ext_iff])
  · obtain ⟨m, n, k, h⟩ := hp.exists_eq_add 1 _ _ (hs x) (hs y) ((one_smul _ _).trans hxy.symm)
    have h1 : (columnCoord y).2.re = (columnCoord x).2.re + n :=
      congrArg (fun z : ℝ × ℂ => z.2.re) h
    have h2 : (n : ℝ) < 1 := by linarith [(columnCoord_mem x).1, (columnCoord_mem y).2]
    have h3 : (-1 : ℝ) < n := by linarith [(columnCoord_mem x).2, (columnCoord_mem y).1]
    obtain rfl : n = 0 := by
      have h4 : n < 1 := by exact_mod_cast h2
      have h5 : -1 < n := by exact_mod_cast h3
      omega
    have h4 : y 0 = x 0 := Real.arctan_injective ((div_left_inj' Real.two_pi_pos.ne').1 (by
      simpa [columnCoord] using h1))
    have h5 : y 1 = x 1 + m := congrArg Prod.fst h
    have h6 : y 2 = x 2 + k := congrArg (fun z : ℝ × ℂ => z.2.im) h
    refine ⟨m, k, funext fun i => ?_⟩
    fin_cases i <;> simp [h4, h5, h6]

end FurtherProofs.PropertyP
