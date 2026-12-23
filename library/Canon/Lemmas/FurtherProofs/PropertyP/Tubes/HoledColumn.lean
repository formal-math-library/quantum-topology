/-
Tubes have odd tori which can be removed.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LineColumn
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledTube

/-!
# Holes in tubes

If the slices of a tube contain a column of tori, then an odd torus is removed from the slice at the
time zero.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsTube.exists_isHoledTube`: tubes with a hole.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Column

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The group preserves the tori of a column. -/
theorem TorusColumn.smul_mem_image {G : Type*} [Group G] [MulAction G N] (C : TorusColumn J N G)
    {ε : ℝ} (g : G) {y : N} (hy : y ∈ C.coord '' {x | |x 0| ≤ ε}) :
    g • y ∈ C.coord '' {x | |x 0| ≤ ε} := by
  let T : Submonoid G :=
    { carrier := {g | ∀ y ∈ C.coord '' {x | |x 0| ≤ ε}, g • y ∈ C.coord '' {x | |x 0| ≤ ε}}
      one_mem' := fun y hy => by rwa [one_smul]
      mul_mem' := fun {a b} ha hb y hy => by rw [mul_smul]; exact ha _ (hb y hy) }
  have h1 : C.first ∈ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, by simpa using hx, C.coord_add_first x⟩
  have h2 : C.second ∈ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, by simpa using hx, C.coord_add_second x⟩
  obtain ⟨m, n, rfl⟩ := C.exists_eq_pow g
  exact T.mul_mem (T.pow_mem h1 m) (T.pow_mem h2 n) y hy

/-- The tori of a column over a compact interval are a closed set. -/
theorem TorusColumn.isClosed_image [T2Space N] [MulAction (Fin 2 → ℤˣ) N]
    (C : TorusColumn J N (Fin 2 → ℤˣ)) (ε : ℝ) : IsClosed (C.coord '' {x | |x 0| ≤ ε}) := by
  have h0 : ∀ g : Fin 2 → ℤˣ, g * g = 1 := fun g => funext fun i => Int.units_mul_self (g i)
  have h1 : ∀ t b, Function.Periodic (fun a => C.coord ![t, a, b]) 2 := fun t b a => by
    have h2 : ![t, a + 2, b] = ![t, a, b] + Pi.single 1 1 + Pi.single 1 1 := by
      ext k
      simp only [Pi.add_apply]
      fin_cases k <;> simp [add_assoc, one_add_one_eq_two]
    beta_reduce
    rw [h2, C.coord_add_first, C.coord_add_first, smul_smul, h0, one_smul]
  have h2 : ∀ t a, Function.Periodic (fun b => C.coord ![t, a, b]) 2 := fun t a b => by
    have h2 : ![t, a, b + 2] = ![t, a, b] + Pi.single 2 1 + Pi.single 2 1 := by
      ext k
      simp only [Pi.add_apply]
      fin_cases k <;> simp [add_assoc, one_add_one_eq_two]
    beta_reduce
    rw [h2, C.coord_add_second, C.coord_add_second, smul_smul, h0, one_smul]
  have h3 : Continuous fun p : ℝ × ℝ × ℝ => C.coord ![p.1, p.2.1, p.2.2] :=
    C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  convert ((isCompact_Icc (a := -ε) (b := ε)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 2)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2)))).image h3 |>.isClosed using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, h4⟩ := (h1 (x 0) (x 2)).exists_mem_Ico₀ two_pos (x 1)
    obtain ⟨b, hb, h5⟩ := (h2 (x 0) a).exists_mem_Ico₀ two_pos (x 2)
    refine ⟨(x 0, a, b), ⟨abs_le.1 hx, Ico_subset_Icc_self ha, Ico_subset_Icc_self hb⟩,
      (h5.symm.trans h4.symm).trans (congrArg C.coord ?_)⟩
    ext k
    fin_cases k <;> rfl
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, abs_le.2 hp.1, rfl⟩

end Column

variable {N M E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace M]
  [ChartedSpace H' M] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) M] [Nonempty N] [T2Space M]
  {g : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {f : Fin 3 → (y : M) → TangentSpace J y} {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece}

/-- **Holes in tubes**, if the complex structure does not depend on one coordinate of the tori. -/
theorem TwistedHalf.IsTube.exists_isHoledTube (h : R.IsTube f A c φ τ j)
    (C : TorusColumn J M (Fin 2 → ℤˣ)) {k : Fin 3} (hk : k ≠ 0)
    (hc : ∀ x r, c (C.coord (x + Pi.single k r)) = c (C.coord x)) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 2) : ∃ (H : TwistedHalf g B b) (i : H.toPiece → R.toPiece),
      IsHoledTube f A c φ τ j (C.coord '' {x | |x 0| ≤ ε}) ε H i := by
  have h0 := h.isProductPart
  obtain ⟨m, χ, hχ, hχc, hχx, hχ0⟩ := C.exists_isPart_torusHalf
    ⟨R.contMDiff_complexField, R.complexField_mul_self, R.complexField_smul⟩
    (fun p => isLocalDiffeomorphAt_of_symm_contMDiffOn j h0.contMDiffOn h0.contMDiffOn_symm
      (h0.mem_source (mem_univ p.1)))
    (fun p q hpq => j.injOn (h0.mem_source (mem_univ p.1)) (h0.mem_source (mem_univ q.1)) hpq)
    (fun a t y => (h0.smul a t y (mem_univ _)).symm) h.complexField_eq hk hc hε
  have h1 : ∀ x, |τ (χ x)| ≤ ε ∧ (j.symm (χ x)).2 ∈ C.coord '' {x | |x 0| ≤ ε} := fun x => by
    obtain ⟨t, y, ht, hy, hx⟩ := hχx x
    rw [hx, h0.height _ (mem_univ _), h0.symm_apply_line]
    exact ⟨ht, y, hy, rfl⟩
  obtain ⟨H, i, ψ, hH⟩ := exists_isHoled (R := R.later 0) h.card_eq .punctured hχ hχc fun x => by
    refine lateTime_of_nonpos ?_
    rw [NNReal.coe_zero, sub_zero, h.neckTime_eq]
    exact not_lt.1 fun h2 => (lineEndTime_pos_iff.1 h2).not_ge ((h1 x).1.trans hε')
  refine ⟨H, i, h, C.isClosed_image ε, fun g y => C.smul_mem_image g, ⟨m, χ, ψ, hχ, hχc, hH, h1⟩, C,
    fun p => ?_⟩
  have h2 : ∀ ζ q, sheetCoordinates m ζ q ∈ range (torusFill .punctured m) ↔ q.2 ≠ 0 := fun ζ q =>
    ((exists_isPart_torusHalf_whole .punctured m).choose_spec.2.2.2.2.1 ζ q).trans (by simp)
  rw [← hχ0, hH.range_eq, notMem_compl_iff]
  constructor
  · rintro ⟨w, hw, hwp⟩
    obtain ⟨ζ, q, rfl⟩ := (isTorusAtlas_sheetCoordinates (k := 1) m).exists_eq w
    obtain ⟨s, z⟩ := q
    obtain rfl : z = 0 := not_not.1 fun hz => hw ((h2 _ _).2 hz)
    exact ⟨ζ, s, hwp⟩
  · rintro ⟨ζ, s, hs⟩
    exact ⟨_, fun hw => (h2 _ _).1 hw rfl, hs⟩

end FurtherProofs.PropertyP
