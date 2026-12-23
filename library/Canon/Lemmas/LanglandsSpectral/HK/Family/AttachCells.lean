import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Gluing maps on cells

A map on a simplicial subset and maps on cells that agree with it on their preimages of the subset
and with each other outside it glue to the union of the subset and the images of the cells.

## Main results

* `LanglandsSpectral.exists_desc_attach`
-/

universe u v

open CategoryTheory SSet Opposite

namespace LanglandsSpectral

/-- Maps on cells and on a simplicial subset are glued. -/
theorem exists_desc_attach {X Y : SSet.{u}} {ι : Type v} {K : ι → SSet.{u}} (R : Y.Subcomplex)
    (φ : ∀ i, K i ⟶ Y) (f : (R : SSet.{u}) ⟶ X) (g : ∀ i, K i ⟶ X)
    (hfg : ∀ (i : ι) (Δ : SimplexCategoryᵒᵖ) (z : (K i).obj Δ) (hz : (φ i).app Δ z ∈ R.obj Δ),
      (g i).app Δ z = f.app Δ ⟨_, hz⟩)
    (hgg : ∀ (i j : ι) (Δ : SimplexCategoryᵒᵖ) (z : (K i).obj Δ) (z' : (K j).obj Δ),
      (φ i).app Δ z = (φ j).app Δ z' → (φ i).app Δ z ∉ R.obj Δ →
        (g i).app Δ z = (g j).app Δ z') :
    ∃ k : ((R ⊔ ⨆ i, Subcomplex.range (φ i) : Y.Subcomplex) : SSet.{u}) ⟶ X,
      (∀ (Δ : SimplexCategoryᵒᵖ) (x : Y.obj Δ) (hx : x ∈ R.obj Δ)
        (hk : x ∈ (R ⊔ ⨆ i, Subcomplex.range (φ i) : Y.Subcomplex).obj Δ),
        k.app Δ ⟨x, hk⟩ = f.app Δ ⟨x, hx⟩) ∧
      ∀ (i : ι) (Δ : SimplexCategoryᵒᵖ) (z : (K i).obj Δ)
        (hk : (φ i).app Δ z ∈ (R ⊔ ⨆ i, Subcomplex.range (φ i) : Y.Subcomplex).obj Δ),
        k.app Δ ⟨_, hk⟩ = (g i).app Δ z := by
  classical
  let U : Y.Subcomplex := R ⊔ ⨆ i, Subcomplex.range (φ i)
  have hpre : ∀ {Δ : SimplexCategoryᵒᵖ} (x : (U : SSet.{u}).obj Δ), x.1 ∉ R.obj Δ →
      ∃ (i : ι) (z : (K i).obj Δ), (φ i).app Δ z = x.1 := fun {Δ} x hx => by
    have h : x.1 ∈ (⨆ i, Subcomplex.range (φ i) : Y.Subcomplex).obj Δ :=
      (x.2 : x.1 ∈ R.obj Δ ∨ _).resolve_left hx
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
    obtain ⟨i, z, hz⟩ := h
    exact ⟨i, z, hz⟩
  choose idx pre hpre' using @hpre
  let val : ∀ Δ, (U : SSet.{u}).obj Δ → X.obj Δ := fun Δ x =>
    if hx : x.1 ∈ R.obj Δ then f.app Δ ⟨x.1, hx⟩ else (g (idx x hx)).app Δ (pre x hx)
  have hval : ∀ (i : ι) (Δ : SimplexCategoryᵒᵖ) (z : (K i).obj Δ) (x : (U : SSet.{u}).obj Δ),
      (φ i).app Δ z = x.1 → val Δ x = (g i).app Δ z := by
    intro i Δ z x hz
    simp only [val]
    split_ifs with hx
    · rw [hfg i Δ z (hz ▸ hx)]
      exact congrArg (fun y => f.app Δ y) (Subtype.ext hz.symm)
    · exact hgg _ _ _ _ _ ((hpre' x hx).trans hz.symm) (by rwa [hpre' x hx])
  refine ⟨{ app := fun Δ => ↾(val Δ), naturality := fun Δ Δ' θ => ?_ }, fun Δ x hx _ => dif_pos hx,
    fun i Δ z _ => hval i Δ z _ rfl⟩
  ext x
  change val Δ' ((U : SSet.{u}).map θ x) = X.map θ (val Δ x)
  by_cases hx : x.1 ∈ R.obj Δ
  · simp only [val, dif_pos hx, dif_pos (show ((U : SSet.{u}).map θ x).1 ∈ R.obj Δ' from
      R.map θ hx)]
    exact NatTrans.naturality_apply f θ ⟨x.1, hx⟩
  · refine (hval (idx x hx) Δ' ((K (idx x hx)).map θ (pre x hx)) _ ?_).trans ?_
    · rw [NatTrans.naturality_apply, hpre' x hx]
      rfl
    · rw [NatTrans.naturality_apply]
      simp only [val, dif_neg hx]

end LanglandsSpectral
