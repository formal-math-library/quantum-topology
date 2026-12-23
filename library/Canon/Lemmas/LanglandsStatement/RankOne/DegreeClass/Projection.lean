import Canon.Lemmas.RingTheory.RankOneIdempotent
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Projections onto the kernel line of a rational function

Let a scheme be covered by two opens `W₁` and `W₂` with functions `a` and `b` on them, inverse on
the intersection: a map to the projective line.  A projection of trace one onto the pulled back
tautological line is a two by two matrix whose columns satisfy the equation of the line on both
opens.  Two such absorb each other, they pull back, and one exists on an affine noetherian scheme.

## Main definitions

* `AlgebraicGeometry.IsLineProjection`

## Main results

* `AlgebraicGeometry.IsLineProjection.det_eq_zero`, `AlgebraicGeometry.IsLineProjection.mul_eq`
* `AlgebraicGeometry.exists_isLineProjection`
-/

universe u

open CategoryTheory Opposite

noncomputable section

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {W₁ W₂ : S.Opens} (a : Γ(S, W₁)) (b : Γ(S, W₂))

/-- The restriction of a global function to an open. -/
abbrev restrictGlobal (W : S.Opens) : Γ(S, ⊤) →+* Γ(S, W) :=
  (S.presheaf.map (homOfLE le_top).op).hom

/-- A matrix of global functions of trace one whose rows lie on the line `(1 : a) = (b : 1)`. -/
def IsLineProjection (e : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)) : Prop :=
  e.trace = 1 ∧ ∀ i, restrictGlobal W₁ (e i 1) = restrictGlobal W₁ (e i 0) * a ∧
    restrictGlobal W₂ (e i 0) = restrictGlobal W₂ (e i 1) * b

variable {a b}

/-- Global functions on a scheme covered by two opens agree when they do on both. -/
theorem eq_of_restrictGlobal_eq (hW : W₁ ⊔ W₂ = ⊤) {x y : Γ(S, ⊤)}
    (h₁ : restrictGlobal W₁ x = restrictGlobal W₁ y)
    (h₂ : restrictGlobal W₂ x = restrictGlobal W₂ y) : x = y :=
  TopCat.Sheaf.eq_of_locally_eq₂ S.sheaf (homOfLE le_top) (homOfLE le_top) (hW ▸ le_rfl) x y h₁ h₂

/-- A line projection has determinant zero. -/
theorem IsLineProjection.det_eq_zero (hW : W₁ ⊔ W₂ = ⊤) {e : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)}
    (he : IsLineProjection a b e) : e.det = 0 := by
  rw [Matrix.det_fin_two]
  refine eq_of_restrictGlobal_eq hW ?_ ?_
  · rw [map_sub, map_mul, map_mul, (he.2 0).1, (he.2 1).1, map_zero]
    ring
  · rw [map_sub, map_mul, map_mul, (he.2 0).2, (he.2 1).2, map_zero]
    ring

/-- **Line projections absorb each other.** -/
theorem IsLineProjection.mul_eq (hW : W₁ ⊔ W₂ = ⊤) {e e' : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)}
    (he : IsLineProjection a b e) (he' : IsLineProjection a b e') : e' * e = e' := by
  have ht := he.1
  rw [Matrix.trace_fin_two] at ht
  ext i j
  refine eq_of_restrictGlobal_eq hW ?_ ?_
  · have ht₁ : restrictGlobal W₁ (e 0 0) + restrictGlobal W₁ (e 1 0) * a = 1 := by
      rw [← (he.2 1).1, ← map_add, ht, map_one]
    fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, Fin.zero_eta, Fin.mk_one,
        (he'.2 i).1, (he.2 0).1, (he.2 1).1, Fin.isValue]
    · linear_combination restrictGlobal W₁ (e' i 0) * ht₁
    · linear_combination restrictGlobal W₁ (e' i 0) * a * ht₁
  · have ht₂ : restrictGlobal W₂ (e 0 1) * b + restrictGlobal W₂ (e 1 1) = 1 := by
      rw [← (he.2 0).2, ← map_add, ht, map_one]
    fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, Fin.zero_eta, Fin.mk_one,
        (he'.2 i).2, (he.2 0).2, (he.2 1).2, Fin.isValue]
    · linear_combination restrictGlobal W₂ (e' i 1) * b * ht₂
    · linear_combination restrictGlobal W₂ (e' i 1) * ht₂

/-- **Line projections pull back.** -/
theorem IsLineProjection.map {T : Scheme.{u}} (f : T ⟶ S) {e : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)}
    (he : IsLineProjection a b e) :
    IsLineProjection ((f.app W₁).hom a) ((f.app W₂).hom b) (e.map f.appTop.hom) := by
  refine ⟨(AddMonoidHom.map_trace f.appTop.hom.toAddMonoidHom e).symm.trans
    ((congrArg f.appTop.hom he.1).trans (map_one _)), fun i => ?_⟩
  have hnat : ∀ (W : S.Opens) (x : Γ(S, ⊤)),
      restrictGlobal (f ⁻¹ᵁ W) (f.appTop.hom x) = (f.app W).hom (restrictGlobal W x) := fun W x =>
    (ConcreteCategory.congr_hom (f.naturality (homOfLE (le_top : W ≤ ⊤)).op) x).symm
  simp only [Matrix.map_apply, hnat, ← map_mul]
  exact ⟨congrArg (f.app W₁).hom (he.2 i).1, congrArg (f.app W₂).hom (he.2 i).2⟩

/-- A function vanishing on the part of an open in a basic open is killed there by a power. -/
theorem exists_pow_mul_eq_zero [IsNoetherian S] {W : S.Opens} (g : Γ(S, ⊤)) (s : Γ(S, W))
    {V : S.Opens} (hV : V ≤ W) (hgV : W ⊓ S.basicOpen g ≤ V)
    (h : (S.presheaf.map (homOfLE hV).op).hom s = 0) :
    ∃ n : ℕ, restrictGlobal W g ^ n * s = 0 := by
  refine exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact S
    (TopologicalSpace.NoetherianSpace.isCompact (W : Set S)) s (restrictGlobal W g) ?_
  have hle : S.basicOpen (restrictGlobal W g) ≤ V := by
    rw [restrictGlobal, Scheme.basicOpen_res]
    exact hgV
  refine Eq.trans ?_ ((congrArg (S.presheaf.map (homOfLE hle).op).hom h).trans (map_zero _))
  exact ConcreteCategory.congr_hom
    ((congrArg S.presheaf.map (Subsingleton.elim _ ((homOfLE hV).op ≫ (homOfLE hle).op))).trans
      (S.presheaf.map_comp _ _)) s

/-- One side of the construction of a line projection: near a point of the first open. -/
theorem exists_power_line [IsNoetherian S] [IsAffine S] {g : Γ(S, ⊤)}
    (hg : S.basicOpen g ≤ W₁)
    (hab : (S.presheaf.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op).hom a *
      (S.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op).hom b = 1) :
    ∃ (n : ℕ) (c : Γ(S, ⊤)), restrictGlobal W₁ c = restrictGlobal W₁ (g ^ n) * a ∧
      restrictGlobal W₂ (g ^ n) = restrictGlobal W₂ c * b := by
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers g)
    ((S.presheaf.map (homOfLE hg).op).hom a)
  have hx₁ : (S.presheaf.map (homOfLE hg).op).hom (restrictGlobal W₁ x -
      restrictGlobal W₁ (g ^ n) * a) = 0 := by
    have hr : ∀ y : Γ(S, ⊤), (S.presheaf.map (homOfLE hg).op).hom (restrictGlobal W₁ y) =
        algebraMap Γ(S, ⊤) Γ(S, S.basicOpen g) y := fun y =>
      (ConcreteCategory.congr_hom ((congrArg S.presheaf.map (Subsingleton.elim _ _)).trans
        (S.presheaf.map_comp _ _)) y).symm
    rw [map_sub, map_mul, hr, hr, mul_comm, sub_eq_zero]
    exact hx.symm
  obtain ⟨m, hm⟩ := exists_pow_mul_eq_zero g _ hg inf_le_right hx₁
  let c := g ^ m * x
  have hc : restrictGlobal W₁ c = restrictGlobal W₁ (g ^ (m + n)) * a := by
    rw [map_pow, map_mul, map_pow, pow_add]
    rw [mul_sub, sub_eq_zero, map_pow] at hm
    rw [hm, mul_assoc]
  let V := (W₁ ⊓ W₂ : S.Opens)
  let r₁ := (S.presheaf.map (homOfLE (inf_le_left : V ≤ W₁)).op).hom
  let r₂ := (S.presheaf.map (homOfLE (inf_le_right : V ≤ W₂)).op).hom
  have hres : ∀ y : Γ(S, ⊤), r₂ (restrictGlobal W₂ y) = r₁ (restrictGlobal W₁ y) := fun y =>
    ConcreteCategory.congr_hom (((S.presheaf.map_comp _ _).symm.trans
      (congrArg S.presheaf.map (Subsingleton.elim _ _))).trans (S.presheaf.map_comp _ _)) y
  obtain ⟨l, hl⟩ := exists_pow_mul_eq_zero g
    (restrictGlobal W₂ (g ^ (m + n)) - restrictGlobal W₂ c * b) (inf_le_right : V ≤ W₂)
    (le_inf (inf_le_right.trans hg) inf_le_left) (by
      change r₂ _ = 0
      rw [map_sub, map_mul, hres, hres, hc, map_mul, mul_assoc, hab, mul_one, sub_self])
  refine ⟨l + (m + n), g ^ l * c, ?_, ?_⟩
  · simp only [pow_add, map_mul, map_pow] at hc ⊢
    rw [hc]
    ring
  · rw [mul_sub, sub_eq_zero] at hl
    rw [pow_add, map_mul, map_mul, map_pow, hl, mul_assoc]

/-- **A line projection exists on an affine noetherian scheme.** -/
theorem exists_isLineProjection [IsNoetherian S] [IsAffine S] (hW : W₁ ⊔ W₂ = ⊤)
    (hab : (S.presheaf.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op).hom a *
      (S.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op).hom b = 1) :
    ∃ e, IsLineProjection a b e := by
  let I : Ideal Γ(S, ⊤) :=
    { carrier := {t | ∃ e : Matrix (Fin 2) (Fin 2) Γ(S, ⊤), e.trace = t ∧
        ∀ i, restrictGlobal W₁ (e i 1) = restrictGlobal W₁ (e i 0) * a ∧
          restrictGlobal W₂ (e i 0) = restrictGlobal W₂ (e i 1) * b}
      zero_mem' := ⟨0, Matrix.trace_zero _ _, fun i => by simp⟩
      add_mem' := by
        rintro _ _ ⟨e, rfl, he⟩ ⟨e', rfl, he'⟩
        exact ⟨e + e', Matrix.trace_add _ _, fun i => by
          simp only [Matrix.add_apply, map_add, add_mul]
          exact ⟨congrArg₂ (· + ·) (he i).1 (he' i).1, congrArg₂ (· + ·) (he i).2 (he' i).2⟩⟩
      smul_mem' := by
        rintro r _ ⟨e, rfl, he⟩
        exact ⟨r • e, Matrix.trace_smul _ _, fun i => by
          simp only [Matrix.smul_apply, smul_eq_mul, map_mul, mul_assoc]
          exact ⟨congrArg (_ * ·) (he i).1, congrArg (_ * ·) (he i).2⟩⟩ }
  suffices I = ⊤ by
    obtain ⟨e, he, he'⟩ := (Ideal.eq_top_iff_one I).1 this
    exact ⟨e, he, he'⟩
  have mem : ∀ g : Γ(S, ⊤), S.basicOpen g ≤ W₁ ∨ S.basicOpen g ≤ W₂ → ∃ n : ℕ, g ^ n ∈ I := by
    rintro g (hg | hg)
    · obtain ⟨n, c, h₁, h₂⟩ := exists_power_line hg hab
      refine ⟨n, !![g ^ n, c; 0, 0], by simp [Matrix.trace_fin_two], ?_⟩
      rw [Fin.forall_fin_two]
      simp [h₁, h₂]
    · have hba : (S.presheaf.map (homOfLE (inf_le_left : W₂ ⊓ W₁ ≤ W₂)).op).hom b *
          (S.presheaf.map (homOfLE (inf_le_right : W₂ ⊓ W₁ ≤ W₁)).op).hom a = 1 := by
        have h := congrArg (S.presheaf.map (homOfLE (inf_comm W₂ W₁).le).op).hom hab
        rw [map_mul, map_one, mul_comm] at h
        refine Eq.trans ?_ h
        congr 1 <;> exact ConcreteCategory.congr_hom ((congrArg S.presheaf.map
          (Subsingleton.elim _ _)).trans (S.presheaf.map_comp _ _)) _
      obtain ⟨n, c, h₁, h₂⟩ := exists_power_line hg hba
      refine ⟨n, !![0, 0; c, g ^ n], by simp [Matrix.trace_fin_two], ?_⟩
      rw [Fin.forall_fin_two]
      simp [h₁, h₂]
  have hcov : ∀ x : S, ∃ g, x ∈ S.basicOpen g ∧ (S.basicOpen g ≤ W₁ ∨ S.basicOpen g ≤ W₂) :=
    fun x => by
      have hx : x ∈ W₁ ⊔ W₂ := hW ▸ TopologicalSpace.Opens.mem_top x
      rcases hx with hx | hx
      · obtain ⟨g, hg, hxg⟩ := (isAffineOpen_top S).exists_basicOpen_le ⟨x, hx⟩ trivial
        exact ⟨g, hxg, Or.inl hg⟩
      · obtain ⟨g, hg, hxg⟩ := (isAffineOpen_top S).exists_basicOpen_le ⟨x, hx⟩ trivial
        exact ⟨g, hxg, Or.inr hg⟩
  choose g hxg hg using hcov
  have hspan : Ideal.span (Set.range g) = ⊤ := by
    rw [← (isAffineOpen_top S).iSup_basicOpen_eq_self_iff, eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨g x, x, rfl⟩, hxg x⟩
  refine Ideal.radical_eq_top.1 (top_le_iff.1 (hspan ▸ Ideal.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  exact mem (g x) (hg x)

end AlgebraicGeometry

end
