import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus

/-!
# The coroots of `GL₂`

The coroots of the two roots of `GL₂` are `(a, b) ↦ a - b` and its negative, as the differential of
a coroot has trace zero.
-/

noncomputable section

namespace HopfAlgebra.GLTwoBorelTorus

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- A coroot of `GL₂` takes opposite values at the two diagonal characters. -/
theorem isCoroot_trace {α : ℤ × ℤ} {l : ℤ × ℤ →+ ℤ} (h : (glTwo k).IsCoroot α l) :
    l (1, 0) + l (0, 1) = 0 := by
  obtain ⟨-, -, hspan⟩ := h
  have hsum : entry 0 0 ((glTwo k).cocharacterDerivation l) +
      entry 1 1 ((glTwo k).cocharacterDerivation l) = 0 := by
    generalize (glTwo k).cocharacterDerivation l = ζ at hspan ⊢
    induction hspan using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, -, z, -, rfl⟩ := hx
      simp only [entry_lie, Fin.sum_univ_two]
      ring
    | zero => simp [entry]
    | add x y _ _ hx hy =>
      simp only [entry, map_add, LinearMap.add_apply] at hx hy ⊢
      linear_combination hx + hy
    | smul c x _ hx =>
      simp only [entry, map_smul, LinearMap.smul_apply, smul_eq_mul] at hx ⊢
      linear_combination c * hx
  simp only [entry_cocharacterDerivation, reduceIte] at hsum
  simpa [e] using (show l (e 0) + l (e 1) = 0 by exact_mod_cast hsum)

/-- The cocharacter `(a, b) ↦ a - b`. -/
abbrev upperCoroot : ℤ × ℤ →+ ℤ :=
  AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ

/-- A cocharacter of `GL₂` with opposite values at the diagonal characters. -/
theorem apply_of_trace {l : ℤ × ℤ →+ ℤ} (h : l (1, 0) + l (0, 1) = 0) (p : ℤ × ℤ) :
    l p = (p.1 - p.2) * l (1, 0) := by
  have hp : p = p.1 • ((1, 0) : ℤ × ℤ) + p.2 • ((0, 1) : ℤ × ℤ) := by ext <;> simp
  conv_lhs => rw [hp, map_add, map_zsmul, map_zsmul]
  simp only [smul_eq_mul]
  linear_combination p.2 * h

/-- The coroot of the upper root is unique. -/
theorem isCoroot_upper_iff {l : ℤ × ℤ →+ ℤ} :
    (glTwo k).IsCoroot (1, -1) l ↔ l = upperCoroot := by
  refine ⟨fun h => AddMonoidHom.ext fun p => ?_, fun h => h ▸ isCoroot_upper⟩
  have h2 : l (1, -1) = 2 := h.2.1
  rw [apply_of_trace (isCoroot_trace h)] at h2 ⊢
  have : l (1, 0) = 1 := by omega
  simp [this]

/-- The coroot of the lower root is unique. -/
theorem isCoroot_lower_iff {l : ℤ × ℤ →+ ℤ} :
    (glTwo k).IsCoroot (-1, 1) l ↔ l = -upperCoroot := by
  refine ⟨fun h => AddMonoidHom.ext fun p => ?_, fun h => h ▸ isCoroot_lower⟩
  have h2 : l (-1, 1) = 2 := h.2.1
  rw [apply_of_trace (isCoroot_trace h)] at h2 ⊢
  have : l (1, 0) = -1 := by omega
  simp [this]

/-- The positive coroot of `GL₂`. -/
theorem positiveCoroots_eq : (glTwo k).positiveCoroots = {upperCoroot} := by
  ext l
  simp [BorelTorus.positiveCoroots, positiveRoots_eq, isCoroot_upper_iff]

/-- The sum of all coroots of `GL₂` vanishes. -/
theorem finsum_coroots_eq_zero (χ : ℤ × ℤ) :
    (∑ᶠ l ∈ {l | ∃ α ∈ (glTwo k).roots, (glTwo k).IsCoroot α l}, l χ) = 0 := by
  have h : {l | ∃ α ∈ (glTwo k).roots, (glTwo k).IsCoroot α l} = {upperCoroot, -upperCoroot} := by
    ext l
    simp [roots_eq, isCoroot_upper_iff, isCoroot_lower_iff]
  have hne : upperCoroot ≠ -upperCoroot := fun h => by
    have := DFunLike.congr_fun h ((1, 0) : ℤ × ℤ)
    simp at this
  rw [h, finsum_mem_pair hne]
  simp

end HopfAlgebra.GLTwoBorelTorus

end
