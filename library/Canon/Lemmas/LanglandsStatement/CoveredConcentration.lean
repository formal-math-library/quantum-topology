import Canon.Lemmas.LanglandsStatement.ExtDegeneration
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Ext through a functor whose generators are concentrated in one degree

Let a class of objects be covered, with kernels in the class, by generators `F` with
`Ext^q(Ψ F, O) = 0` for `q ≠ c`, where `Ψ` is exact, and let `θ : Ext^c(Ψ M, O) → Hom(Γ M, N)` be
natural and bijective on generators, whose images under `Γ` have no higher `Ext` into `N`. Then
`Ext^{c+i}(Ψ M, O)` is `Ext^i(Γ M, N)` and the groups below `c` vanish.

For `Ψ` the extension by zero from a closed subset of an affine open `U` and `Γ` the sections over
`U`, this computes extensions with supports by modules over the differential operators of `U`.

## Main results

* `LanglandsStatement.CoveredConcentration.subsingleton_lt`, `bijective_theta`,
  `nonempty_linearEquiv`.
-/

noncomputable section

open CategoryTheory Abelian Limits

universe t w w' v v' v'' u u' u''

namespace LanglandsStatement

variable {k : Type t} [Field k]

/-- Surjections whose kernels correspond have isomorphic targets. -/
theorem nonempty_linearEquiv_of_ker {V V' W W' : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    {δ : V →ₗ[k] W} {δ' : V' →ₗ[k] W'} (hδ : Function.Surjective δ) (hδ' : Function.Surjective δ')
    (e : V ≃ₗ[k] V') (h : ∀ x, δ x = 0 ↔ δ' (e x) = 0) : Nonempty (W ≃ₗ[k] W') :=
  ⟨(δ.quotKerEquivOfSurjective hδ).symm ≪≫ₗ Submodule.Quotient.equiv _ _ e
    (by ext y; simp [Submodule.mem_map_equiv, h]) ≪≫ₗ δ'.quotKerEquivOfSurjective hδ'⟩

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞]
  {𝒟 : Type u'} [Category.{v'} 𝒟] [Abelian 𝒟] [Linear k 𝒟] [HasExt.{w} 𝒟]
  {𝒜 : Type u''} [Category.{v''} 𝒜] [Abelian 𝒜] [Linear k 𝒜] [HasExt.{w'} 𝒜]
  (Ψ : 𝒞 ⥤ 𝒟) [Ψ.PreservesZeroMorphisms] (Γ : 𝒞 ⥤ 𝒜) [Γ.PreservesZeroMorphisms]
  (O : 𝒟) (N : 𝒜) (c : ℕ)

/-- A class covered by generators concentrated in degree `c`, with a comparison in that degree. -/
structure CoveredConcentration where
  /-- The class. -/
  class' : ObjectProperty 𝒞
  /-- The generators. -/
  generator : ObjectProperty 𝒞
  /-- The comparison in degree `c`. -/
  theta : ∀ M, Ext (Ψ.obj M) O c →ₗ[k] (Γ.obj M ⟶ N)
  theta_natural : ∀ {M M' : 𝒞} (f : M ⟶ M') (x : Ext (Ψ.obj M') O c),
    theta M ((Ext.mk₀ (Ψ.map f)).comp x (zero_add c)) = Γ.map f ≫ theta M' x
  bijective_theta_generator : ∀ F, generator F → Function.Bijective (theta F)
  subsingleton_generator : ∀ F, generator F → ∀ q, q ≠ c → Subsingleton (Ext (Ψ.obj F) O q)
  subsingleton_ext_sections : ∀ F, generator F → ∀ i, Subsingleton (Ext (Γ.obj F) N (i + 1))
  cover : ∀ M, class' M → ∃ (K F : 𝒞) (ι : K ⟶ F) (p : F ⟶ M) (w : ι ≫ p = 0),
    generator F ∧ class' K ∧ ((ShortComplex.mk ι p w).map Ψ).ShortExact ∧
      ((ShortComplex.mk ι p w).map Γ).ShortExact

namespace CoveredConcentration

variable {Ψ Γ O N c} (D : CoveredConcentration (k := k) Ψ Γ O N c)

/-- The groups below the degree of concentration vanish. -/
theorem subsingleton_lt : ∀ q, q < c → ∀ M, D.class' M → Subsingleton (Ext (Ψ.obj M) O q) := by
  intro q
  induction q with
  | zero =>
    intro hq M hM
    obtain ⟨K, F, ι, p, w, hF, -, hΨ, -⟩ := D.cover M hM
    have := D.subsingleton_generator F hF 0 (by omega)
    have : Epi (Ψ.map p) := hΨ.epi_g
    exact (Ext.precomp_mk₀_injective_of_epi O (Ψ.map p)).subsingleton
  | succ q ih =>
    intro hq M hM
    obtain ⟨K, F, ι, p, w, hF, hK, hΨ, -⟩ := D.cover M hM
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hΨ O x
      ((D.subsingleton_generator F hF (q + 1) (by omega)).elim _ _) (add_comm 1 q)
    obtain rfl : z = 0 := (ih (by omega) K hK).elim _ _
    exact Ext.comp_zero _ _ _ _ _

/-- The comparison is injective on the class. -/
theorem injective_theta {M : 𝒞} (hM : D.class' M) : Function.Injective (D.theta M) := by
  obtain ⟨K, F, ι, p, w, hF, hK, hΨ, -⟩ := D.cover M hM
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hy : (Ext.mk₀ (Ψ.map p)).comp x (zero_add c) = 0 :=
    (D.bijective_theta_generator F hF).1 (by rw [D.theta_natural, hx, comp_zero, map_zero])
  cases c with
  | zero =>
    have : Epi (Ψ.map p) := hΨ.epi_g
    exact Ext.precomp_mk₀_injective_of_epi O (Ψ.map p)
      (hy.trans (Ext.comp_zero _ _ _ _ (zero_add 0)).symm)
  | succ q =>
    obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hΨ O x hy (add_comm 1 q)
    obtain rfl : z = 0 := (D.subsingleton_lt q (by omega) K hK).elim _ _
    exact Ext.comp_zero _ _ _ _ _

/-- In the degree of concentration the comparison is bijective. -/
theorem bijective_theta {M : 𝒞} (hM : D.class' M) : Function.Bijective (D.theta M) := by
  refine ⟨D.injective_theta hM, fun h => ?_⟩
  obtain ⟨K, F, ι, p, w, hF, hK, hΨ, hΓ⟩ := D.cover M hM
  obtain ⟨y, hy⟩ := (D.bijective_theta_generator F hF).2 (Γ.map p ≫ h)
  have h0 : (Ext.mk₀ (Ψ.map ι)).comp y (zero_add c) = 0 := D.injective_theta hK (by
    rw [D.theta_natural, hy, ← Category.assoc, ← Γ.map_comp, w, Γ.map_zero, zero_comp, map_zero])
  obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₂ hΨ O y h0
  have : Epi (Γ.map p) := hΓ.epi_g
  exact ⟨x, (cancel_epi (Γ.map p)).1 ((D.theta_natural p x).symm.trans hy)⟩

/-- Above the degree of concentration the groups are those of the sections. -/
theorem nonempty_linearEquiv : ∀ (i : ℕ) (M : 𝒞), D.class' M →
    Nonempty (Ext (Ψ.obj M) O (c + i) ≃ₗ[k] Ext (Γ.obj M) N i) := by
  intro i
  induction i with
  | zero =>
    exact fun M hM => ⟨LinearEquiv.ofBijective _ (D.bijective_theta hM) ≪≫ₗ
      Ext.linearEquiv₀.symm⟩
  | succ i ih =>
    intro M hM
    obtain ⟨K, F, ι, p, w, hF, hK, hΨ, hΓ⟩ := D.cover M hM
    let S := ShortComplex.mk ι p w
    let δ : Ext (Ψ.obj K) O (c + i) →ₗ[k] Ext (Ψ.obj M) O (c + (i + 1)) :=
      extConnecting (k := k) hΨ.extClass O (c + i)
    let δ' : Ext (Γ.obj K) N i →ₗ[k] Ext (Γ.obj M) N (i + 1) :=
      extConnecting (k := k) hΓ.extClass N i
    have hδ : Function.Surjective δ := fun x => by
      exact Ext.contravariant_sequence_exact₃ hΨ O x
        ((D.subsingleton_generator F hF (c + (i + 1)) (by omega)).elim _ _) (add_comm 1 (c + i))
    have hδ' : Function.Surjective δ' := fun x => by
      exact Ext.contravariant_sequence_exact₃ hΓ N x
        ((D.subsingleton_ext_sections F hF i).elim _ _) (add_comm 1 i)
    have hker : ∀ z, δ z = 0 ↔ ∃ y, (Ext.mk₀ (Ψ.map ι)).comp y (zero_add (c + i)) = z := fun z =>
      ⟨fun hz => Ext.contravariant_sequence_exact₁ hΨ O z (add_comm 1 (c + i)) hz,
        fun ⟨y, hy⟩ => hy ▸ hΨ.extClass_comp_assoc y (h := add_comm 1 (c + i))⟩
    have hker' : ∀ z, δ' z = 0 ↔ ∃ y, (Ext.mk₀ (Γ.map ι)).comp y (zero_add i) = z := fun z =>
      ⟨fun hz => Ext.contravariant_sequence_exact₁ hΓ N z (add_comm 1 i) hz,
        fun ⟨y, hy⟩ => hy ▸ hΓ.extClass_comp_assoc y (h := add_comm 1 i)⟩
    obtain rfl | hi := Nat.eq_zero_or_pos i
    · let e : Ext (Ψ.obj K) O (c + 0) ≃ₗ[k] Ext (Γ.obj K) N 0 :=
        LinearEquiv.ofBijective _ (D.bijective_theta hK) ≪≫ₗ Ext.linearEquiv₀.symm
      refine nonempty_linearEquiv_of_ker hδ hδ' e fun z =>
        (hker z).trans (Iff.trans ?_ (hker' _).symm)
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨Ext.mk₀ (D.theta F y), by simp [e, D.theta_natural]⟩
      · rintro ⟨y, hy⟩
        obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
        obtain ⟨g, rfl⟩ := (D.bijective_theta_generator F hF).2 f
        refine ⟨g, D.injective_theta hK ?_⟩
        rw [Ext.mk₀_comp_mk₀, ← D.theta_natural] at hy
        exact (Ext.mk₀_bijective _ _).1 hy
    · obtain ⟨e⟩ := ih K hK
      have := D.subsingleton_generator F hF (c + i) (by omega)
      have : Subsingleton (Ext (Γ.obj F) N i) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.pos_iff_ne_zero.1 hi)
        exact D.subsingleton_ext_sections F hF m
      refine nonempty_linearEquiv_of_ker hδ hδ' e fun z =>
        (hker z).trans (Iff.trans ?_ (hker' _).symm)
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨0, by rw [Subsingleton.elim y 0, Ext.comp_zero, Ext.comp_zero, map_zero]⟩
      · rintro ⟨y, hy⟩
        exact ⟨0, by rw [Subsingleton.elim y 0, Ext.comp_zero] at hy
                     rw [Ext.comp_zero, e.injective (hy.symm.trans (map_zero e).symm)]⟩

end CoveredConcentration

end LanglandsStatement
