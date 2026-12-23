/-
Families with the same levels over an open set of parameters.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.PathMap
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Reparam
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Comap
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Homotopy
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Union

/-!
# Families that agree

When two families have the same points and one co-orientation over an open set of parameters they
have the same regular parameters and level links there, and paths in it have one map.  Agreement
is a union with a part without points.

## Main definitions and results

* `LevelFamily.vacant`: the family without points over the same parameters.
* `LevelFamily.AgreeOn`: the relation, with `AgreeOn.symm` and `AgreeOn.isLevelLink`.
* `LevelFamily.AgreeOn.pathMap_eq`: one map along paths.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W W' : LevelFamily Q} {O : Set Q}
  {q : Q} {γ : ℝ → Q}

/-- The family without points over the parameters of `W`. -/
def vacant (W : LevelFamily Q) : LevelFamily Q where
  dom := W.dom
  isOpen_dom' := W.isOpen_dom'
  carrier := ∅
  proper' K _ _ := by simp
  IsEquation _ _ := False
  isEquation' _ _ h := h.elim
  exists_equation' _ h _ := h.elim
  compatible' _ _ _ _ h := h.elim

theorem isRegular_vacant (hq : q ∈ W.dom) : (vacant W).IsRegular q :=
  ⟨hq, fun _ _ h => h.elim⟩

theorem isTransversal_vacant (hγ : W.IsTransversal γ) : (vacant W).IsTransversal γ :=
  ⟨hγ.1, hγ.2.1, hγ.2.2.1, fun _ _ h => h.elim⟩

/-- Over the parameters in `O` the two families have the same points and one co-orientation. -/
structure AgreeOn (W W' : LevelFamily Q) (O : Set Q) : Prop where
  /-- The parameters form an open set. -/
  isOpen : IsOpen O
  /-- They lie in both parameter sets. -/
  subset : O ⊆ W.dom ∧ O ⊆ W'.dom
  /-- The points are the same. -/
  carrier : ∀ q ∈ O, ∀ x, (q, x) ∈ W.carrier ↔ (q, x) ∈ W'.carrier
  /-- So is the co-orientation. -/
  compatible : ∀ U g U' g', W'.IsEquation U g → W.IsEquation U' g' → ∀ p ∈ W'.carrier, p.1 ∈ O →
    p ∈ U → p ∈ U' → ∀ a b, fderiv ℝ g p a = (1, 0) → fderiv ℝ g p b = (0, 1) →
      0 < pairDet (fderiv ℝ g' p a) (fderiv ℝ g' p b)

namespace AgreeOn

variable [FiniteDimensional ℝ Q] (h : AgreeOn W W' O)
include h

omit [FiniteDimensional ℝ Q] in
theorem isUnion : IsUnion W W' (vacant W') O :=
  ⟨h.isOpen, ⟨h.subset.1, h.subset.2, h.subset.2⟩,
    fun q hq x => (h.carrier q hq x).trans (by simp [vacant]), fun _ _ _ _ => id, h.compatible,
    fun _ _ _ _ hg => hg.elim⟩

theorem symm : AgreeOn W' W O := by
  refine ⟨h.isOpen, ⟨h.subset.2, h.subset.1⟩, fun q hq x => (h.carrier q hq x).symm,
    fun U g U' g' hg hg' p hp hO hU hU' a b ha hb => ?_⟩
  obtain ⟨c, d, hcd, hv⟩ := h.isUnion.exists_comb ((h.carrier _ hO _).1 hp) hO hg' hg hU' hU
  have e := pairDet_combination c d (fderiv ℝ g' p a) (fderiv ℝ g' p b)
  rw [← hv, ← hv, ha, hb] at e
  have h1 : pairDet ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) = 1 := by simp [pairDet]
  rw [h1] at e
  by_contra hle
  nlinarith [not_lt.1 hle]

theorem isRegular (hq : q ∈ O) (hr : W'.IsRegular q) : W.IsRegular q :=
  h.isUnion.isRegular hq hr (isRegular_vacant (h.subset.2 hq))

theorem isTransversal (hγ : ∀ t, γ t ∈ O) (hr : W'.IsTransversal γ) : W.IsTransversal γ :=
  h.isUnion.isTransversal hγ hr (isTransversal_vacant hr)

theorem agreeAlong (hγ : ∀ t, γ t ∈ O) (hs : ContDiff ℝ ∞ γ) : AgreeAlong W' γ W γ := by
  refine ⟨fun z => h.carrier _ (hγ z.2) z.1, fun z hz U g U' g' hg hg' hU hU' a b ha hb => ?_⟩
  obtain ⟨c, d, hcd, hv⟩ := h.isUnion.exists_comb_path hs hz (hγ _) hg hg' hU hU'
  rw [hv, hv, ha, hb]
  simpa using hcd

/-- Level links of one family are level links of the other. -/
theorem isLevelLink (hq : q ∈ O) (hr : W'.IsRegular q) {L : SpaceLink}
    (hL : W'.IsLevelLink q L) : W.IsLevelLink q L := by
  have hT := (h.isRegular hq hr).isTransversal_const
  exact ((isPathCobordism_cylinder hr hL).congr hr.isTransversal_const hT
    (h.agreeAlong (fun _ => hq) contDiff_const)).isLevelLink_zero hT

/-- A path in `O` has one map in the two families. -/
theorem pathMap_eq {k : Type} [Field k] (A : SpaceTheory k) (hγ : ∀ t, γ t ∈ O)
    (hW : W.IsTransversal γ) (hW' : W'.IsTransversal γ) {L M : SpaceLink}
    (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M) (hL' : W'.IsLevelLink (γ 0) L)
    (hM' : W'.IsLevelLink (γ 1) M) (n : ℤ) :
    A.pathMap hW hL hM n = A.pathMap hW' hL' hM' n := by
  obtain ⟨S, hS⟩ := exists_pathCobordism hW' hL' hM'
  rw [A.pathMap_eq hW' hL' hM' hS,
    A.pathMap_eq hW hL hM (hS.congr hW' hW (h.agreeAlong hγ hW'.1))]

/-- A path in `O`, the ends named, commutes with the comparisons of the two families. -/
theorem pathMap_relabel {k : Type} [Field k] (A : SpaceTheory k) {q₀ q₁ : Q} (e₀ : γ 0 = q₀)
    (e₁ : γ 1 = q₁) (hγ : ∀ t, γ t ∈ O) (hW : W.IsTransversal γ) (hW' : W'.IsTransversal γ)
    (r₀ : W.IsRegular q₀) (r₁ : W.IsRegular q₁) {L M L' M' : SpaceLink}
    (hL : W.IsLevelLink q₀ L) (hM : W.IsLevelLink q₁ M) (hL₀ : W.IsLevelLink q₀ L')
    (hM₀ : W.IsLevelLink q₁ M') (hL' : W'.IsLevelLink q₀ L') (hM' : W'.IsLevelLink q₁ M')
    (n : ℤ) :
    A.pathMap hW (by rwa [e₀]) (by rwa [e₁]) n ∘ₗ A.relabel r₀ hL₀ hL n =
      A.relabel r₁ hM₀ hM n ∘ₗ
        A.pathMap hW' (L := L') (M := M') (by rwa [e₀]) (by rwa [e₁]) n := by
  subst e₀ e₁
  rw [A.pathMap_comp_relabel hW r₀ hL₀ hL hM, ← h.pathMap_eq A hγ hW hW' hL₀ hM₀ hL' hM',
    A.relabel_comp_pathMap hW r₁ hL₀ hM₀ hM]

end AgreeOn

end Lasagna.GlTwo.LevelFamily

end
