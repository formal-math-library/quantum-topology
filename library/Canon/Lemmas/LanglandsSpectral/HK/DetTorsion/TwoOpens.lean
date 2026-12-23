import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Sections on the overlap of two affine opens with affine union

On two affine opens whose union is affine every section of a quasi-coherent module on the overlap
is a difference of sections on the two; for multiples by an ideal sheaf the two may be taken so.

## Main results

* `LanglandsSpectral.exists_res_sub_res`
* `LanglandsSpectral.exists_res_sub_res_smul`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

namespace LanglandsSpectral

variable {Z : Scheme.{u}} (M : Z.Modules) {W W₀ W₁ W₀₁ : Z.Opens}

/-- Functions with basic open inside an open form an ideal. -/
def insideIdeal (W W' : Z.Opens) : Ideal Γ(Z, W) where
  carrier := {g | Z.basicOpen g ≤ W'}
  add_mem' {g h} hg hh := (Z.basicOpen_add_le g h).trans (sup_le hg hh)
  zero_mem' := (Z.basicOpen_zero W).le.trans bot_le
  smul_mem' c g hg := (Z.basicOpen_mul c g).le.trans (inf_le_right.trans hg)

/-- For two opens covering an affine open there are functions supported in each with sum one. -/
theorem exists_add_eq_one (hW : IsAffineOpen W) (hcov : W ≤ W₀ ⊔ W₁) :
    ∃ a ∈ insideIdeal W W₀, ∃ b ∈ insideIdeal W W₁, a + b = 1 := by
  have h : insideIdeal W W₀ ⊔ insideIdeal W W₁ = ⊤ := by
    by_contra hne
    obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_le_maximal _ hne
    let x := hW.fromSpec ⟨𝔭, h𝔭.isPrime⟩
    have hxW : x ∈ W := hW.range_fromSpec.le ⟨_, rfl⟩
    have key : ∀ g : Γ(Z, W), x ∈ Z.basicOpen g → g ∉ 𝔭 := fun g hg => by
      have : (⟨𝔭, h𝔭.isPrime⟩ : PrimeSpectrum Γ(Z, W)) ∈ hW.fromSpec ⁻¹ᵁ Z.basicOpen g := hg
      rw [hW.fromSpec_preimage_basicOpen] at this
      exact this
    rcases hcov hxW with hx | hx
    · obtain ⟨g, hg, hxg⟩ := hW.exists_basicOpen_le (V := W₀) ⟨x, hx⟩ hxW
      exact key g hxg (hle (Ideal.mem_sup_left (show g ∈ insideIdeal W W₀ from hg)))
    · obtain ⟨g, hg, hxg⟩ := hW.exists_basicOpen_le (V := W₁) ⟨x, hx⟩ hxW
      exact key g hxg (hle (Ideal.mem_sup_right (show g ∈ insideIdeal W W₁ from hg)))
  exact Submodule.mem_sup.1 (h.ge Submodule.mem_top : (1 : Γ(Z, W)) ∈ _)

/-- A power of a function supported in `W₁` takes a section on the overlap to one on `W₀`. -/
theorem exists_res_eq_pow_smul [M.IsQuasicoherent] (hW₀ : IsAffineOpen W₀)
    (hW₀₁ : IsAffineOpen W₀₁) (h₀ : W₀ ≤ W) (h : W₀₁ ≤ W₀) {b : Γ(Z, W)}
    (hb : W₀ ⊓ Z.basicOpen b ≤ W₀₁) (s : Γ(M, W₀₁)) :
    ∃ (n : ℕ) (t : Γ(M, W₀)), M.res h t =
      Z.presheaf.map (homOfLE (h.trans h₀)).op b ^ n • s := by
  set b₀ := Z.presheaf.map (homOfLE h₀).op b with hb₀
  set b₁ := Z.presheaf.map (homOfLE (h.trans h₀)).op b
  have hD : Z.basicOpen b₀ ≤ W₀₁ := (Z.basicOpen_res b _).le.trans hb
  have hD' : Z.basicOpen b₁ ≤ Z.basicOpen b₀ := by
    rw [hb₀, Z.basicOpen_res, Z.basicOpen_res]
    exact inf_le_inf_right _ h
  obtain ⟨n, t, ht⟩ :=
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := M) hW₀).exists_lift b₀ (M.res hD s)
  obtain ⟨m, hm⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := M) hW₀₁).exists_torsion b₁
    (M.res h t - b₁ ^ n • s) (by
      have e := congrArg (M.res hD') ht
      rw [Scheme.Modules.res_res, Scheme.Modules.res_smul, Scheme.Modules.res_res] at e
      refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
      change M.res (Z.basicOpen_le b₁) (M.res h t) = M.res (Z.basicOpen_le b₁) (b₁ ^ n • s)
      rw [Scheme.Modules.res_res, Scheme.Modules.res_smul]
      refine e.trans (congrArg (· • _) ?_)
      simp only [hb₀, b₁, map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl)
  refine ⟨m + n, b₀ ^ m • t, ?_⟩
  have hres : Z.presheaf.map (homOfLE h).op b₀ = b₁ := by
    simp only [hb₀, b₁, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  rw [Scheme.Modules.res_smul, map_pow, hres, pow_add, mul_smul]
  rw [smul_sub, sub_eq_zero] at hm
  exact hm

variable [M.IsQuasicoherent] (hW : IsAffineOpen W) (hW₀ : IsAffineOpen W₀)
  (hW₁ : IsAffineOpen W₁) (hW₀₁ : IsAffineOpen W₀₁) (h₀ : W₀ ≤ W) (h₁ : W₁ ≤ W)
  (hcov : W ≤ W₀ ⊔ W₁) (h₀₁₀ : W₀₁ ≤ W₀) (h₀₁₁ : W₀₁ ≤ W₁) (hinf : W₀ ⊓ W₁ ≤ W₀₁)

include hW hW₀ hW₁ hW₀₁ h₀ h₁ hcov hinf in
/-- **A section on the overlap is a difference of sections on the two opens.** -/
theorem exists_res_sub_res (s : Γ(M, W₀₁)) :
    ∃ (y₀ : Γ(M, W₀)) (y₁ : Γ(M, W₁)), M.res h₀₁₁ y₁ - M.res h₀₁₀ y₀ = s := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_add_eq_one hW hcov
  obtain ⟨n, t₀, ht₀⟩ := exists_res_eq_pow_smul M hW₀ hW₀₁ h₀ h₀₁₀
    ((inf_le_inf_left _ hb).trans hinf) s
  obtain ⟨m, t₁, ht₁⟩ := exists_res_eq_pow_smul M hW₁ hW₀₁ h₁ h₀₁₁
    ((inf_le_inf_left _ ha).trans ((inf_comm _ _).le.trans hinf)) s
  obtain ⟨u, v, huv⟩ := (IsCoprime.pow (m := m) (n := n) (⟨1, 1, by rw [one_mul, one_mul, hab]⟩ :
    IsCoprime a b))
  let ρ : Γ(Z, W) →+* Γ(Z, W₀₁) := (Z.presheaf.map (homOfLE (h₀₁₀.trans h₀)).op).hom
  refine ⟨-(Z.presheaf.map (homOfLE h₀).op v • t₀), Z.presheaf.map (homOfLE h₁).op u • t₁, ?_⟩
  have e₀ : Z.presheaf.map (homOfLE h₀₁₀).op (Z.presheaf.map (homOfLE h₀).op v) = ρ v := by
    simp only [ρ, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have e₁ : Z.presheaf.map (homOfLE h₀₁₁).op (Z.presheaf.map (homOfLE h₁).op u) = ρ u := by
    simp only [ρ, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hneg : ∀ x : Γ(M, W₀), M.res h₀₁₀ (-x) = -M.res h₀₁₀ x := fun x => map_neg _ x
  rw [hneg, sub_neg_eq_add, Scheme.Modules.res_smul, Scheme.Modules.res_smul, ht₀, ht₁, e₀, e₁]
  show ρ u • ρ a ^ m • s + ρ v • ρ b ^ n • s = s
  rw [smul_smul, smul_smul, ← add_smul, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_add,
    huv, map_one, one_smul]

include hW hW₀ hW₁ hW₀₁ h₀ h₁ hcov hinf in
/-- A multiple by an ideal sheaf on the overlap is a difference of such multiples. -/
theorem exists_res_sub_res_smul (J : Z.IdealSheafData) {s : Γ(M, W₀₁)}
    (hs : s ∈ J.ideal ⟨W₀₁, hW₀₁⟩ • (⊤ : Submodule Γ(Z, W₀₁) Γ(M, W₀₁))) :
    ∃ (y₀ : Γ(M, W₀)) (y₁ : Γ(M, W₁)),
      y₀ ∈ J.ideal ⟨W₀, hW₀⟩ • (⊤ : Submodule Γ(Z, W₀) Γ(M, W₀)) ∧
        y₁ ∈ J.ideal ⟨W₁, hW₁⟩ • (⊤ : Submodule Γ(Z, W₁) Γ(M, W₁)) ∧
          M.res h₀₁₁ y₁ - M.res h₀₁₀ y₀ = s := by
  let ρ : Γ(Z, W) →+* Γ(Z, W₀₁) := (Z.presheaf.map (homOfLE (h₀₁₀.trans h₀)).op).hom
  let G : Set Γ(M, W₀₁) := {x | ∃ g ∈ J.ideal ⟨W, hW⟩, ∃ m, ρ g • m = x}
  have hG : s ∈ Submodule.span Γ(Z, W₀₁) G := by
    rw [← J.map_ideal (U := ⟨W₀₁, hW₀₁⟩) (V := ⟨W, hW⟩) (h₀₁₀.trans h₀), Ideal.map,
      ← Submodule.span_univ (R := Γ(Z, W₀₁)) (M := Γ(M, W₀₁)), Submodule.span_smul_span] at hs
    refine Submodule.span_mono ?_ hs
    intro x hx
    obtain ⟨_, ⟨g, hg, rfl⟩, m, -, rfl⟩ := Set.mem_smul.1 hx
    exact ⟨g, hg, m, rfl⟩
  clear hs
  induction hG using Submodule.closure_induction with
  | zero => exact ⟨0, 0, zero_mem _, zero_mem _, by
      change M.res h₀₁₁ (0 : Γ(M, W₁)) - M.res h₀₁₀ (0 : Γ(M, W₀)) = 0
      rw [show M.res h₀₁₁ (0 : Γ(M, W₁)) = 0 from map_zero _,
        show M.res h₀₁₀ (0 : Γ(M, W₀)) = 0 from map_zero _, sub_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x₀, x₁, hx₀, hx₁, rfl⟩ := hx
    obtain ⟨z₀, z₁, hz₀, hz₁, rfl⟩ := hy
    refine ⟨x₀ + z₀, x₁ + z₁, add_mem hx₀ hz₀, add_mem hx₁ hz₁, ?_⟩
    rw [show M.res h₀₁₁ (x₁ + z₁) = M.res h₀₁₁ x₁ + M.res h₀₁₁ z₁ from map_add _ _ _,
      show M.res h₀₁₀ (x₀ + z₀) = M.res h₀₁₀ x₀ + M.res h₀₁₀ z₀ from map_add _ _ _]
    abel
  | smul_mem c x hx =>
    obtain ⟨g, hg, m, rfl⟩ := hx
    obtain ⟨y₀, y₁, hy⟩ :=
      exists_res_sub_res M hW hW₀ hW₁ hW₀₁ h₀ h₁ hcov h₀₁₀ h₀₁₁ hinf (c • m)
    refine ⟨Z.presheaf.map (homOfLE h₀).op g • y₀, Z.presheaf.map (homOfLE h₁).op g • y₁,
      Submodule.smul_mem_smul ?_ Submodule.mem_top, Submodule.smul_mem_smul ?_ Submodule.mem_top,
      ?_⟩
    · rw [← J.map_ideal (U := ⟨W₀, hW₀⟩) (V := ⟨W, hW⟩) h₀]
      exact Ideal.mem_map_of_mem _ hg
    · rw [← J.map_ideal (U := ⟨W₁, hW₁⟩) (V := ⟨W, hW⟩) h₁]
      exact Ideal.mem_map_of_mem _ hg
    · rw [Scheme.Modules.res_smul, Scheme.Modules.res_smul, smul_comm c (ρ g) m, ← hy]
      rw [smul_sub]
      congr 2 <;> · simp only [ρ, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl

end LanglandsSpectral

end
