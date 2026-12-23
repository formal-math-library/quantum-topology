import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Prod

/-!
# Frames, their spans and the orientations they give

A linearly independent frame `v` of `j` vectors is a basis of its span `W`, and so gives an
orientation of `W`; the sign `-1` turns it into the opposite orientation.

## Main statements

* `LinearIndependent.finSnoc_inl`, `Submodule.span_range_finSnoc_inl`: a linearly independent
  frame of `E`, moved to `E × ℝ` and followed by `(0, 1)`, is linearly independent, and spans
  the product of the span of the frame with `ℝ`.
* `linearIndependent_zero_one`, `linearIndependent_inl_zero_one`,
  `Complex.linearIndependent_one_I_zero_one`: the frames `((0, 1))` and, for `u ≠ 0`,
  `((u, 0), (0, 1))` of `E × ℝ`, and the frame `((1, 0), (i, 0), (0, 1))` of `ℂ × ℝ`, are
  linearly independent.
* `Module.Ray.neg_one_intUnits_smul`, `Module.Ray.intUnits_smul_left_inj`: the sign `-1` sends
  a ray to its negative, and two signs that send a ray to the same ray are equal.
* `Module.Basis.exists_orientation_eq_intUnits_smul_span_iff`: the orientation `σ • o` of the
  span, where `o` is the orientation given by the frame, makes the frame a positive basis
  exactly when `σ = 1`.
* `Module.Basis.exists_update_neg_orientation_eq_intUnits_smul_span_iff`: it makes the frame
  with one vector reversed a positive basis exactly when `σ = -1`.
-/

open Set

/-- A linearly independent frame of `E`, moved to `E × ℝ` by `x ↦ (x, 0)` and followed by the
vector `(0, 1)`, is linearly independent. -/
theorem LinearIndependent.finSnoc_inl {E : Type*} [AddCommGroup E] [Module ℝ E] {j : ℕ}
    {v : Fin j → E} (h : LinearIndependent ℝ v) :
    LinearIndependent ℝ
      (Fin.snoc (fun i => (v i, (0 : ℝ))) ((0 : E), (1 : ℝ)) : Fin (j + 1) → E × ℝ) := by
  refine linearIndependent_finSnoc.2
    ⟨h.map' (LinearMap.inl ℝ E ℝ) (LinearMap.ker_eq_bot.2 LinearMap.inl_injective), fun hmem => ?_⟩
  have hle : Submodule.span ℝ (range fun i => (v i, (0 : ℝ))) ≤
      LinearMap.ker (LinearMap.snd ℝ E ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rfl
  exact one_ne_zero (hle hmem)

/-- The frame of `E × ℝ` made of a frame of `E`, moved by `x ↦ (x, 0)`, followed by `(0, 1)`
spans the product of the span of the frame with `ℝ`. -/
theorem Submodule.span_range_finSnoc_inl {E : Type*} [AddCommGroup E] [Module ℝ E] {j : ℕ}
    (v : Fin j → E) :
    Submodule.span ℝ (range (Fin.snoc (fun i => (v i, (0 : ℝ))) ((0 : E), (1 : ℝ)) :
        Fin (j + 1) → E × ℝ)) = (Submodule.span ℝ (range v)).prod ⊤ := by
  rw [Fin.range_snoc]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact ⟨Submodule.zero_mem _, trivial⟩
    · exact ⟨Submodule.subset_span ⟨i, rfl⟩, trivial⟩
  · rintro ⟨x, t⟩ ⟨hx, -⟩
    have h1 : ((x, 0) : E × ℝ) ∈
        Submodule.span ℝ (insert ((0 : E), (1 : ℝ)) (range fun i => (v i, (0 : ℝ)))) := by
      have hx' : x ∈ Submodule.span ℝ (range v) := hx
      have : LinearMap.inl ℝ E ℝ x ∈ (Submodule.span ℝ (range v)).map (LinearMap.inl ℝ E ℝ) :=
        Submodule.mem_map_of_mem hx'
      rw [Submodule.map_span, ← range_comp] at this
      exact Submodule.span_mono (subset_insert _ _) this
    have h2 : ((0, t) : E × ℝ) ∈
        Submodule.span ℝ (insert ((0 : E), (1 : ℝ)) (range fun i => (v i, (0 : ℝ)))) := by
      have := Submodule.smul_mem _ t
        (Submodule.subset_span (mem_insert ((0 : E), (1 : ℝ)) (range fun i => (v i, (0 : ℝ)))))
      simpa using this
    simpa using Submodule.add_mem _ h1 h2

/-- The frame `((0, 1))` of `E × ℝ` is linearly independent. -/
theorem linearIndependent_zero_one (E : Type*) [AddCommGroup E] [Module ℝ E] :
    LinearIndependent ℝ ![((0 : E), (1 : ℝ))] := by
  have h := (linearIndependent_empty_type (R := ℝ) (v := (![] : Fin 0 → E))).finSnoc_inl
  have he : (Fin.snoc (fun i => ((![] : Fin 0 → E) i, (0 : ℝ))) ((0 : E), (1 : ℝ)) :
      Fin 1 → E × ℝ) = ![((0 : E), (1 : ℝ))] := by
    funext i
    fin_cases i
    rfl
  rwa [he] at h

/-- For `u ≠ 0` the frame `((u, 0), (0, 1))` of `E × ℝ` is linearly independent. -/
theorem linearIndependent_inl_zero_one {E : Type*} [AddCommGroup E] [Module ℝ E] {u : E}
    (hu : u ≠ 0) : LinearIndependent ℝ ![(u, (0 : ℝ)), ((0 : E), (1 : ℝ))] := by
  have h := (linearIndependent_unique_iff (R := ℝ) (v := ![u])).2 hu |>.finSnoc_inl
  have he : (Fin.snoc (fun i => ((![u] : Fin 1 → E) i, (0 : ℝ))) ((0 : E), (1 : ℝ)) :
      Fin 2 → E × ℝ) = ![(u, (0 : ℝ)), ((0 : E), (1 : ℝ))] := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at h

/-- The frame `(1, i)` of `ℂ` is linearly independent over `ℝ`. -/
theorem Complex.linearIndependent_real_one_I : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
  have h := Complex.basisOneI.linearIndependent
  rwa [Complex.coe_basisOneI] at h

/-- The frame `((1, 0), (i, 0), (0, 1))` of `ℂ × ℝ` is linearly independent. -/
theorem Complex.linearIndependent_one_I_zero_one :
    LinearIndependent ℝ ![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] := by
  have h := Complex.linearIndependent_real_one_I.finSnoc_inl
  have he : (Fin.snoc (fun i => ((![1, Complex.I] : Fin 2 → ℂ) i, (0 : ℝ))) ((0 : ℂ), (1 : ℝ)) :
      Fin 3 → ℂ × ℝ) = ![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at h

namespace Module.Ray

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The sign `-1` sends a ray to its negative. -/
theorem neg_one_intUnits_smul (o : Module.Ray ℝ M) : (-1 : ℤˣ) • o = -o := by
  induction o using Module.Ray.ind with
  | h v hv =>
    simp only [smul_rayOfNeZero, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul,
      neg_rayOfNeZero]

/-- Two signs that send a ray to the same ray are equal. -/
theorem intUnits_smul_left_inj (o : Module.Ray ℝ M) {σ τ : ℤˣ} : σ • o = τ • o ↔ σ = τ := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl
  · rfl
  · rw [one_smul, neg_one_intUnits_smul] at h
    exact absurd h o.ne_neg_self
  · rw [one_smul, neg_one_intUnits_smul] at h
    exact absurd h.symm o.ne_neg_self
  · rfl

end Module.Ray

namespace Module.Basis

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {j : ℕ} {v : Fin j → V}

/-- A basis of the span of a linearly independent frame whose vectors are those of the frame is
the basis given by the frame. -/
theorem eq_span_of_coe_apply_eq (h : LinearIndependent ℝ v)
    (b : Module.Basis (Fin j) ℝ (Submodule.span ℝ (range v))) (hb : ∀ i, (b i : V) = v i) :
    b = Module.Basis.span h :=
  Module.Basis.eq_of_apply_eq fun i => Subtype.ext (by rw [hb, Module.Basis.span_apply])

/-- For a linearly independent frame `v` with span `W` and a sign `σ`: the orientation `σ • o` of
`W`, where `o` is the orientation given by the frame, makes the frame a positive basis exactly
when `σ = 1`. -/
theorem exists_orientation_eq_intUnits_smul_span_iff (h : LinearIndependent ℝ v) (σ : ℤˣ) :
    (∃ b : Module.Basis (Fin j) ℝ (Submodule.span ℝ (range v)), (∀ i, (b i : V) = v i) ∧
      b.orientation = σ • (Module.Basis.span h).orientation) ↔ σ = 1 := by
  constructor
  · rintro ⟨b, hb, ho⟩
    rw [eq_span_of_coe_apply_eq h b hb] at ho
    exact ((Module.Ray.intUnits_smul_left_inj _).1 ((one_smul _ _).trans ho)).symm
  · rintro rfl
    exact ⟨Module.Basis.span h, fun i => by rw [Module.Basis.span_apply], (one_smul _ _).symm⟩

/-- For a linearly independent frame `v` with span `W` and a sign `σ`: the orientation `σ • o` of
`W`, where `o` is the orientation given by the frame, makes the frame with its `i`-th vector
replaced by the opposite vector a positive basis exactly when `σ = -1`. -/
theorem exists_update_neg_orientation_eq_intUnits_smul_span_iff (h : LinearIndependent ℝ v)
    (σ : ℤˣ) (i : Fin j) :
    (∃ b : Module.Basis (Fin j) ℝ (Submodule.span ℝ (range v)),
      (∀ k, (b k : V) = Function.update v i (-v i) k) ∧
        b.orientation = σ • (Module.Basis.span h).orientation) ↔ σ = -1 := by
  have key : ∀ k, (((Module.Basis.span h).unitsSMul (Function.update 1 i (-1)) k :
      Submodule.span ℝ (range v)) : V) = Function.update v i (-v i) k := by
    intro k
    rw [Module.Basis.unitsSMul_apply]
    by_cases hk : k = i
    · subst hk
      simp [Module.Basis.span_apply]
    · simp [Function.update_of_ne hk, Module.Basis.span_apply]
  constructor
  · rintro ⟨b, hb, ho⟩
    have hbe : b = (Module.Basis.span h).unitsSMul (Function.update 1 i (-1)) :=
      Module.Basis.eq_of_apply_eq fun k => Subtype.ext (by rw [hb, key])
    rw [hbe, Module.Basis.orientation_neg_single, ← Module.Ray.neg_one_intUnits_smul] at ho
    exact ((Module.Ray.intUnits_smul_left_inj _).1 ho).symm
  · rintro rfl
    exact ⟨(Module.Basis.span h).unitsSMul (Function.update 1 i (-1)), key, by
      rw [Module.Basis.orientation_neg_single, Module.Ray.neg_one_intUnits_smul]⟩

end Module.Basis
