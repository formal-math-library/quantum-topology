/-
The lasagna machine over a commutative ring: reparam (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Reparam
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.LevelFamily.PathMap

/-!
# Over a commutative ring: reparam

The statements of
`Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Reparam`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SpaceTheory.pathMap_comp_time`: **A change of time keeps the map.**
* `SpaceTheory.pathMap_comp_relabel`: a change of parametrisation at the beginning is absorbed.
* `SpaceTheory.relabel_comp_pathMap`: a change of parametrisation at the end is absorbed.
-/

open Set Filter
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

namespace SpaceTheory

open Lasagna.GlTwo.SpaceTheory

variable {k : Type} [CommRing k] (A : SpaceTheory k) {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {W : LevelFamily Q} {γ : ℝ → Q} {L M N : SpaceLink}

/-- **A change of time keeps the map.** -/
theorem pathMap_comp_time (hγ : W.IsTransversal γ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτd : ∀ t, 0 ≤ deriv τ t) (hγτ : W.IsTransversal (γ ∘ τ))
    (hrest : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      (t < δ → γ ((1 - u) * t + u * τ t) = γ 0) ∧ (1 - δ < t → γ ((1 - u) * t + u * τ t) = γ 1))
    (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M)
    (hL' : W.IsLevelLink ((γ ∘ τ) 0) L) (hM' : W.IsLevelLink ((γ ∘ τ) 1) M) (n : ℤ) :
    A.pathMap hγτ hL' hM' n = A.pathMap hγ hL hM n := by
  obtain ⟨H, hH, hW, hends, hH0, hH1⟩ :=
    LevelFamily.exists_timeHomotopy hγ hτ hτd hγτ hrest
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism hγ hL hM
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism hγτ hL' hM'
  rw [A.pathMap_eq _ _ _ hS, A.pathMap_eq _ _ _ hS']
  exact congrFun (A.map_isotopic' S S' (LevelFamily.isotopicB_of_homotopy hH hW hends S S'
    (hH0.symm ▸ hS) (hH1.symm ▸ hS'))).symm n

/-- A change of parametrisation at the beginning is absorbed. -/
theorem pathMap_comp_relabel (hγ : W.IsTransversal γ) (hq : W.IsRegular (γ 0))
    (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 0) M) (hN : W.IsLevelLink (γ 1) N)
    (n : ℤ) : A.pathMap hγ hM hN n ∘ₗ A.relabel hq hL hM n = A.pathMap hγ hL hN n := by
  obtain ⟨τ, hτs, hτd, hrest, heq⟩ := LevelFamily.exists_time_pathJoin_left hγ
  have hC := hq.isTransversal_const
  have hj := hC.join hγ rfl
  have hj0 : pathJoin (fun _ : ℝ => γ 0) γ 0 = γ 0 := by simp [pathJoin]
  have hj1 : pathJoin (fun _ : ℝ => γ 0) γ 1 = γ 1 := by norm_num [pathJoin]
  rw [relabel, ← A.pathMap_join hC hγ rfl hL hM hN (by rw [hj0]; exact hL) (by rw [hj1]; exact hN)]
  have hγe : W.IsTransversal (γ ∘ τ) := heq ▸ hj
  have hcongr : ∀ {γ' : ℝ → Q} (_ : pathJoin (fun _ => γ 0) γ = γ') (h : W.IsTransversal γ')
      (h0 : W.IsLevelLink (γ' 0) L) (h1 : W.IsLevelLink (γ' 1) N),
      A.pathMap hj (by rw [hj0]; exact hL) (by rw [hj1]; exact hN) n = A.pathMap h h0 h1 n := by
    rintro γ' rfl h h0 h1
    rfl
  rw [hcongr heq hγe (by rw [← heq, hj0]; exact hL) (by rw [← heq, hj1]; exact hN)]
  exact A.pathMap_comp_time hγ hτs hτd hγe hrest hL hN _ _ n

/-- A change of parametrisation at the end is absorbed. -/
theorem relabel_comp_pathMap (hγ : W.IsTransversal γ) (hq : W.IsRegular (γ 1))
    (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M) (hN : W.IsLevelLink (γ 1) N)
    (n : ℤ) : A.relabel hq hM hN n ∘ₗ A.pathMap hγ hL hM n = A.pathMap hγ hL hN n := by
  obtain ⟨τ, hτs, hτd, hrest, heq⟩ := LevelFamily.exists_time_pathJoin_right hγ
  have hC := hq.isTransversal_const
  have hj := hγ.join hC rfl
  have hj0 : pathJoin γ (fun _ : ℝ => γ 1) 0 = γ 0 := by simp [pathJoin]
  have hj1 : pathJoin γ (fun _ : ℝ => γ 1) 1 = γ 1 := by norm_num [pathJoin]
  rw [relabel, ← A.pathMap_join hγ hC rfl hL hM hN (by rw [hj0]; exact hL) (by rw [hj1]; exact hN)]
  have hγe : W.IsTransversal (γ ∘ τ) := heq ▸ hj
  have hcongr : ∀ {γ' : ℝ → Q} (_ : pathJoin γ (fun _ => γ 1) = γ') (h : W.IsTransversal γ')
      (h0 : W.IsLevelLink (γ' 0) L) (h1 : W.IsLevelLink (γ' 1) N),
      A.pathMap hj (by rw [hj0]; exact hL) (by rw [hj1]; exact hN) n = A.pathMap h h0 h1 n := by
    rintro γ' rfl h h0 h1
    rfl
  rw [hcongr heq hγe (by rw [← heq, hj0]; exact hL) (by rw [← heq, hj1]; exact hN)]
  exact A.pathMap_comp_time hγ hτs hτd hγe hrest hL hN _ _ n

end SpaceTheory

end KhovanovStudies.RingMachine

end
