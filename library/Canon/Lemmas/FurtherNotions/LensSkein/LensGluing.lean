/-
Two solid tori glued to a closed three-manifold.
-/
import Canon.Lemmas.FurtherNotions.LensSkein.GlueAlong
import Canon.Lemmas.FurtherNotions.LensSkein.TwoTori

/-!
# Two solid tori glued along the thickened torus

Two copies of the open solid torus are glued along the complements of their cores: the point
`shell w` of the first copy to the point `shell (torusFlip a b c d w)` of the second, for the
points `w` of the thickened torus and an integer matrix `(a b; c d)` of determinant `-1`.  The
distance to the core is inverted, so the cores stay apart.  The glued space is a compact Hausdorff
oriented manifold: it is a lens space.

## Main results

* `FurtherNotions.t2Space_torusGluing`, `FurtherNotions.compactSpace_torusGluing`,
  `FurtherNotions.isManifold_torusGluing`.
* `FurtherNotions.existsUnique_orientation_torusGluing`: the orientation.
* `FurtherNotions.isTorusGluing_torusGluing`: the two solid tori.
-/

open Set Function Topology TopologicalSpace Skein Skein.Lens
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-- The inner solid torus: the points of the solid torus `(Circle × ℝ) × ℝ` at distance less than
`1` from the core `Circle × 0`. -/
def innerTorus : Set ((Circle × ℝ) × ℝ) := {x | x.1.2 ^ 2 + x.2 ^ 2 < 1}

/-- Membership in the inner solid torus. -/
theorem mem_innerTorus {x : (Circle × ℝ) × ℝ} : x ∈ innerTorus ↔ x.1.2 ^ 2 + x.2 ^ 2 < 1 := Iff.rfl

/-- The inner solid torus is open. -/
theorem isOpen_innerTorus : IsOpen innerTorus := isOpen_lt (by fun_prop) continuous_const

/-- A point of the shell lies in the inner solid torus exactly if its height is negative. -/
theorem shell_mem_innerTorus {w : (Circle × Circle) × ℝ} : shell w ∈ innerTorus ↔ w.2 < 0 := by
  rw [mem_innerTorus, sq_add_sq_shell, sq_lt_one_iff₀ (Real.exp_pos _).le, Real.exp_lt_one_iff]

variable {a b c d : ℤ}

/-- The shell is an open embedding. -/
theorem isOpenEmbedding_shell : IsOpenEmbedding shell := isCollarOfEnd_shell.isOpenEmbedding

/-- The shell after the gluing map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_shell_torusFlip (h : a * d - c * b = -1) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (shell ∘ torusFlip a b c d) := fun x =>
  IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_torusFlip h x) (isCollarOfEnd_shell.1 _)

/-- The shell after the gluing map is an open embedding. -/
theorem isOpenEmbedding_shell_torusFlip (h : a * d - c * b = -1) :
    IsOpenEmbedding (shell ∘ torusFlip a b c d) :=
  (isLocalDiffeomorph_shell_torusFlip h).isLocalHomeomorph.isOpenEmbedding_of_injective
    (injective_shell.comp (injective_torusFlip h))

/-- The range of the shell after the gluing map is the range of the shell. -/
theorem range_shell_torusFlip (h : a * d - c * b = -1) :
    range (shell ∘ torusFlip a b c d) = range shell :=
  (torusFlipDiffeomorph h).surjective.range_comp shell

/-- The gluing of two solid tori along the thickened torus: the point `shell w` of the first solid
torus is glued to the point `shell (torusFlip a b c d w)` of the second. -/
def torusGluing (h : a * d - c * b = -1) :
    Manifold.OpenGluing ((Circle × ℝ) × ℝ) ((Circle × ℝ) × ℝ) :=
  glueAlong shell (shell ∘ torusFlip a b c d) isOpenEmbedding_shell
    (isOpenEmbedding_shell_torusFlip h)

/-- The gluing map of the two solid tori. -/
theorem torusGluing_σ (h : a * d - c * b = -1) (w : (Circle × Circle) × ℝ) :
    (torusGluing h).σ (shell w) = shell (torusFlip a b c d w) :=
  glueAlong_σ _ _ w

/-- The inverse gluing map of the two solid tori. -/
theorem torusGluing_τ (h : a * d - c * b = -1) (w : (Circle × Circle) × ℝ) :
    (torusGluing h).τ (shell (torusFlip a b c d w)) = shell w :=
  glueAlong_τ isOpenEmbedding_shell (isOpenEmbedding_shell_torusFlip h) w

/-- The points of the two solid tori that are glued. -/
theorem inl_eq_inr_torusGluing_iff (h : a * d - c * b = -1) {x y : (Circle × ℝ) × ℝ} :
    (torusGluing h).inl x = (torusGluing h).inr y ↔
      ∃ w, shell w = x ∧ shell (torusFlip a b c d w) = y :=
  inl_eq_inr_glueAlong_iff _ _

/-- The thickened torus in the first solid torus is glued to the thickened torus in the second. -/
theorem inl_torusGluing_shell (h : a * d - c * b = -1) (w : (Circle × Circle) × ℝ) :
    (torusGluing h).inl (shell w) = (torusGluing h).inr (shell (torusFlip a b c d w)) :=
  (inl_eq_inr_torusGluing_iff h).2 ⟨w, rfl, rfl⟩

/-- The gluing is smooth. -/
theorem isSmooth_torusGluing (h : a * d - c * b = -1) :
    (torusGluing h).IsSmooth (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ :=
  isSmooth_glueAlong _ _ isCollarOfEnd_shell.1 (isLocalDiffeomorph_shell_torusFlip h)

/-- The glued space is a smooth manifold. -/
instance isManifold_torusGluing (h : a * d - c * b = -1) :
    IsManifold (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (torusGluing h).Space :=
  Manifold.OpenGluing.isManifold (isSmooth_torusGluing h)

/-- Glued points are not both inside the inner solid tori. -/
theorem notMem_innerTorus_of_glued (h : a * d - c * b = -1) {x y : (Circle × ℝ) × ℝ}
    (hxy : (torusGluing h).inl x = (torusGluing h).inr y) (hx : x ∈ innerTorus) :
    y ∉ innerTorus := by
  obtain ⟨w, rfl, rfl⟩ := (inl_eq_inr_torusGluing_iff h).1 hxy
  rw [shell_mem_innerTorus] at hx
  rw [shell_mem_innerTorus]
  change ¬ -w.2 < 0
  linarith

/-- The points off the range of the shell form the core. -/
theorem notMem_range_shell {x : (Circle × ℝ) × ℝ} :
    x ∉ range shell ↔ x.1.2 = 0 ∧ x.2 = 0 := by
  rw [range_shell]
  simp

/-- The core lies in the inner solid torus. -/
theorem mem_innerTorus_of_notMem_range {x : (Circle × ℝ) × ℝ} (hx : x ∉ range shell) :
    x ∈ innerTorus := by
  obtain ⟨h1, h2⟩ := notMem_range_shell.1 hx
  rw [mem_innerTorus, h1, h2]
  norm_num

/-- The glued space is Hausdorff: the inner solid tori separate the two cores. -/
theorem t2Space_torusGluing (h : a * d - c * b = -1) : T2Space (torusGluing h).Space := by
  refine Manifold.OpenGluing.t2Space _ fun x y hx hy =>
    ⟨innerTorus, innerTorus, isOpen_innerTorus, isOpen_innerTorus,
      mem_innerTorus_of_notMem_range hx, mem_innerTorus_of_notMem_range ?_, fun x' hx' hU => ?_⟩
  · rw [← range_shell_torusFlip h]
    exact hy
  · exact notMem_innerTorus_of_glued h ((torusGluing h).inr_σ hU).symm hx'

/-- The closed solid torus of radius `1` is compact. -/
theorem isCompact_closedTorus : IsCompact {x : (Circle × ℝ) × ℝ | x.1.2 ^ 2 + x.2 ^ 2 ≤ 1} := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    (isClosed_le (by fun_prop) continuous_const) fun x hx => ?_
  have hx' : x.1.2 ^ 2 + x.2 ^ 2 ≤ 1 := hx
  refine ⟨⟨mem_univ _, abs_le.1 ?_⟩, abs_le.1 ?_⟩
  · rw [← sq_le_one_iff_abs_le_one]
    linarith [sq_nonneg x.2]
  · rw [← sq_le_one_iff_abs_le_one]
    linarith [sq_nonneg x.1.2]

/-- A point of the shell lies in the closed solid torus of radius `1` exactly if its height is not
positive. -/
theorem shell_mem_closedTorus {w : (Circle × Circle) × ℝ} :
    (shell w).1.2 ^ 2 + (shell w).2 ^ 2 ≤ 1 ↔ w.2 ≤ 0 := by
  rw [sq_add_sq_shell, sq_le_one_iff₀ (Real.exp_pos _).le, Real.exp_le_one_iff]

/-- The glued space is compact: two closed solid tori cover it. -/
theorem compactSpace_torusGluing (h : a * d - c * b = -1) : CompactSpace (torusGluing h).Space := by
  have hrange : ∀ x : (Circle × ℝ) × ℝ, ¬ x.1.2 ^ 2 + x.2 ^ 2 ≤ 1 → x ∈ range shell := fun x hx =>
    not_not.1 fun h0 => hx (mem_innerTorus.1 (mem_innerTorus_of_notMem_range h0)).le
  refine Manifold.OpenGluing.compactSpace _ isCompact_closedTorus isCompact_closedTorus
    (fun x => or_iff_not_imp_left.2 fun hx => ?_) fun y => or_iff_not_imp_left.2 fun hy => ?_
  · obtain ⟨w, rfl⟩ := hrange x hx
    refine ⟨mem_range_self w, ?_⟩
    rw [torusGluing_σ]
    refine shell_mem_closedTorus.2 ?_
    have h1 := not_le.1 (mt shell_mem_closedTorus.2 hx)
    change -w.2 ≤ 0
    linarith
  · have hy' := hrange y hy
    rw [← range_shell_torusFlip h] at hy'
    obtain ⟨w, rfl⟩ := hy'
    refine ⟨mem_range_self w, ?_⟩
    rw [comp_apply, torusGluing_τ]
    refine shell_mem_closedTorus.2 ?_
    have h1 : 0 < -w.2 :=
      not_le.1 (mt (shell_mem_closedTorus (w := torusFlip a b c d w)).2 hy)
    linarith

/-- **The orientation of the glued space.**  The glued space has exactly one orientation for which
the inclusions of the two solid tori preserve orientation. -/
theorem existsUnique_orientation_torusGluing (h : a * d - c * b = -1) :
    ∃! o : Manifold.Orientation (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (torusGluing h).Space,
      (thickenedOrientation annulusOrientation).Preserves o (torusGluing h).inl ∧
        (thickenedOrientation annulusOrientation).Preserves o (torusGluing h).inr :=
  have : IsManifold (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 1
      (glueAlong shell (shell ∘ torusFlip a b c d) isOpenEmbedding_shell
        (isOpenEmbedding_shell_torusFlip h)).Space :=
    inferInstanceAs (IsManifold _ 1 (torusGluing h).Space)
  existsUnique_orientation_glueAlong _ _ (n := ∞) (by simp) isCollarOfEnd_shell.1
    (isLocalDiffeomorph_shell_torusFlip h) preserves_shell (preserves_shell_torusFlip h)

/-- The points outside the first solid torus are the points of the core of the second. -/
theorem range_inl_torusGluing (h : a * d - c * b = -1) :
    range (torusGluing h).inl = ((torusGluing h).inr '' {x | x.1.2 = 0 ∧ x.2 = 0})ᶜ := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨w, -, rfl⟩ := (inl_eq_inr_torusGluing_iff h).1 hxy.symm
    exact notMem_range_shell.2 hy (mem_range_self _)
  · intro hz
    obtain ⟨x | y, rfl⟩ := (torusGluing h).surjective_proj z
    · exact mem_range_self x
    · have hy : y ∈ range shell := not_not.1 fun hy => hz ⟨y, notMem_range_shell.1 hy, rfl⟩
      rw [← range_shell_torusFlip h] at hy
      obtain ⟨w, rfl⟩ := hy
      exact ⟨shell w, inl_torusGluing_shell h w⟩

/-- The points outside the second solid torus are the points of the core of the first. -/
theorem range_inr_torusGluing (h : a * d - c * b = -1) :
    range (torusGluing h).inr = ((torusGluing h).inl '' {x | x.1.2 = 0 ∧ x.2 = 0})ᶜ := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩ ⟨x, hx, hxy⟩
    obtain ⟨w, rfl, -⟩ := (inl_eq_inr_torusGluing_iff h).1 hxy
    exact notMem_range_shell.2 hx (mem_range_self _)
  · intro hz
    obtain ⟨x | y, rfl⟩ := (torusGluing h).surjective_proj z
    · obtain ⟨w, rfl⟩ : x ∈ range shell :=
        not_not.1 fun hx => hz ⟨x, notMem_range_shell.1 hx, rfl⟩
      exact ⟨_, (inl_torusGluing_shell h w).symm⟩
    · exact mem_range_self y

/-- **The glued space is the union of two solid tori.** -/
theorem isTorusGluing_torusGluing {p q : ℤ} (h : a * q - b * p = -1)
    {o : Manifold.Orientation (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (torusGluing h).Space}
    (h₁ : (thickenedOrientation annulusOrientation).Preserves o (torusGluing h).inl)
    (h₂ : (thickenedOrientation annulusOrientation).Preserves o (torusGluing h).inr) :
    IsTorusGluing o (torusGluing h).inl (torusGluing h).inr a b p q where
  det := h
  contMDiff₁ := Manifold.OpenGluing.contMDiff_inl (isSmooth_torusGluing h)
  injective₁ := (torusGluing h).inl_injective
  preserves₁ := h₁
  contMDiff₂ := Manifold.OpenGluing.contMDiff_inr (isSmooth_torusGluing h)
  injective₂ := (torusGluing h).inr_injective
  preserves₂ := h₂
  glue := inl_torusGluing_shell h
  range₁ := range_inl_torusGluing h
  range₂ := range_inr_torusGluing h

end FurtherNotions
