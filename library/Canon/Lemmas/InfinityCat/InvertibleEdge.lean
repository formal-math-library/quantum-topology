import Canon.CategoryTheory.InfinityTwo.Basic
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncated
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Invertible edges of a quasicategory

In a quasicategory `E` an edge is invertible (`SSet.IsInvertibleEdge`) exactly when its class in
the homotopy category is an isomorphism, and exactly when it has a left and a right inverse,
possibly different ones. The `2`-truncation of `E` is a `2`-truncated quasicategory, so every
morphism of the homotopy category is the class of an edge and equal classes are homotopic.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace SSet

variable {E : SSet.{u}}

/-! ### Tetrahedra in a quasicategory -/

theorem δ_comp_yonedaEquiv_symm {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2)) (t : X _⦋n + 1⦌) :
    stdSimplex.δ i ≫ yonedaEquiv.symm t = yonedaEquiv.symm (X.δ i t) := by
  apply yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Three triangles with the edges that the faces `0`, `2`, `3` of a tetrahedron share are
these faces of a tetrahedron of a quasicategory. -/
theorem exists_tetrahedron₁ [Quasicategory E] (t₀ t₂ t₃ : E _⦋2⦌) (h₁₂ : E.δ 2 t₀ = E.δ 0 t₃)
    (h₁₃ : E.δ 1 t₀ = E.δ 0 t₂) (h₂₃ : E.δ 2 t₂ = E.δ 2 t₃) :
    ∃ T : E _⦋3⦌, E.δ 0 T = t₀ ∧ E.δ 2 T = t₂ ∧ E.δ 3 T = t₃ := by
  obtain ⟨φ, hφ₀, hφ₂, hφ₃⟩ := horn₃₁.exists_desc (yonedaEquiv.symm t₀) (yonedaEquiv.symm t₂)
    (yonedaEquiv.symm t₃) (by rw [δ_comp_yonedaEquiv_symm, δ_comp_yonedaEquiv_symm, h₁₂])
    (by rw [δ_comp_yonedaEquiv_symm, δ_comp_yonedaEquiv_symm, h₁₃])
    (by rw [δ_comp_yonedaEquiv_symm, δ_comp_yonedaEquiv_symm, h₂₃])
  obtain ⟨ψ, rfl⟩ := Quasicategory.hornFilling (n := 3) (i := 1) (by decide) (by decide) φ
  rw [← Category.assoc, horn.ι_ι] at hφ₀ hφ₂ hφ₃
  refine ⟨yonedaEquiv ψ, ?_, ?_, ?_⟩ <;>
    rw [← stdSimplex.yonedaEquiv_δ_comp] <;> simp [hφ₀, hφ₂, hφ₃]

/-- Three triangles with the edges that the faces `0`, `1`, `3` of a tetrahedron share are
these faces of a tetrahedron of a quasicategory. -/
theorem exists_tetrahedron₂ [Quasicategory E] (t₀ t₁ t₃ : E _⦋2⦌) (h₀₂ : E.δ 2 t₁ = E.δ 1 t₃)
    (h₁₂ : E.δ 2 t₀ = E.δ 0 t₃) (h₂₃ : E.δ 0 t₀ = E.δ 0 t₁) :
    ∃ T : E _⦋3⦌, E.δ 0 T = t₀ ∧ E.δ 1 T = t₁ ∧ E.δ 3 T = t₃ := by
  obtain ⟨φ, hφ₀, hφ₁, hφ₃⟩ := horn₃₂.exists_desc (yonedaEquiv.symm t₀) (yonedaEquiv.symm t₁)
    (yonedaEquiv.symm t₃) (by rw [δ_comp_yonedaEquiv_symm, δ_comp_yonedaEquiv_symm, h₀₂])
    (by rw [δ_comp_yonedaEquiv_symm, δ_comp_yonedaEquiv_symm, h₁₂])
    (by rw [δ_comp_yonedaEquiv_symm, δ_comp_yonedaEquiv_symm, h₂₃])
  obtain ⟨ψ, rfl⟩ := Quasicategory.hornFilling (n := 3) (i := 2) (by decide) (by decide) φ
  rw [← Category.assoc, horn.ι_ι] at hφ₀ hφ₁ hφ₃
  refine ⟨yonedaEquiv ψ, ?_, ?_, ?_⟩ <;>
    rw [← stdSimplex.yonedaEquiv_δ_comp] <;> simp [hφ₀, hφ₁, hφ₃]

/-- The `2`-truncation of a quasicategory is a `2`-truncated quasicategory. -/
theorem quasicategory₂_truncation [Quasicategory E] :
    Truncated.Quasicategory₂ ((truncation 2).obj E) where
  fill21 {x₀ x₁ x₂} e₀₁' e₁₂' := by
    let e₀₁ := Edge.ofTruncated e₀₁'
    let e₁₂ := Edge.ofTruncated e₁₂'
    have w : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm e₀₁.edge =
        stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm e₁₂.edge := by
      rw [δ_comp_yonedaEquiv_symm, δ_comp_yonedaEquiv_symm, e₀₁.tgt_eq, e₁₂.src_eq]
    obtain ⟨ψ, hψ⟩ := Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide)
      (horn₂₁.isPushout.desc (yonedaEquiv.symm e₀₁.edge) (yonedaEquiv.symm e₁₂.edge) w)
    have h₀ : stdSimplex.δ 0 ≫ ψ = yonedaEquiv.symm e₁₂.edge := by
      rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, ← hψ, IsPushout.inr_desc]
    have h₂ : stdSimplex.δ 2 ≫ ψ = yonedaEquiv.symm e₀₁.edge := by
      rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hψ, IsPushout.inl_desc]
    have k₀ : E.δ 0 (yonedaEquiv ψ) = e₁₂.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
    have k₂ : E.δ 2 (yonedaEquiv ψ) = e₀₁.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
    let e₀₂ : Edge x₀ x₂ := Edge.mk (E.δ 1 (yonedaEquiv ψ))
      ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl _).symm.trans
        ((congrArg (E.δ 1) k₂).trans e₀₁.src_eq))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans
        ((congrArg (E.δ 0) k₀).trans e₁₂.tgt_eq))
    exact ⟨⟨e₀₂.toTruncated, (Edge.CompStruct.mk (e₀₁ := e₀₁) (e₁₂ := e₁₂) (e₀₂ := e₀₂)
      (yonedaEquiv ψ) k₂ k₀ rfl).toTruncated⟩⟩
  fill31 {x₀ x₁ x₂ x₃} {e₀₁ e₁₂ e₂₃ e₀₂ e₁₃ e₀₃} f₃ f₀ f₂ := by
    let g₀ := Edge.CompStruct.ofTruncated (e₀₁ := .ofTruncated e₁₂) (e₁₂ := .ofTruncated e₂₃)
      (e₀₂ := .ofTruncated e₁₃) f₀
    let g₂ := Edge.CompStruct.ofTruncated (e₀₁ := .ofTruncated e₀₁) (e₁₂ := .ofTruncated e₁₃)
      (e₀₂ := .ofTruncated e₀₃) f₂
    let g₃ := Edge.CompStruct.ofTruncated (e₀₁ := .ofTruncated e₀₁) (e₁₂ := .ofTruncated e₁₂)
      (e₀₂ := .ofTruncated e₀₂) f₃
    obtain ⟨T, h₀, h₂, h₃⟩ := exists_tetrahedron₁ g₀.simplex g₂.simplex g₃.simplex
      (g₀.d₂.trans g₃.d₀.symm) (g₀.d₁.trans g₂.d₀.symm) (g₂.d₂.trans g₃.d₂.symm)
    exact ⟨(Edge.CompStruct.mk (e₀₁ := .ofTruncated e₀₂) (e₁₂ := .ofTruncated e₂₃)
      (e₀₂ := .ofTruncated e₀₃) (E.δ 1 T)
      ((δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) T).symm.trans
        ((congrArg (E.δ 1) h₃).trans g₃.d₁))
      ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 0) le_rfl T).trans
        ((congrArg (E.δ 0) h₀).trans g₀.d₀))
      ((δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl T).symm.trans
        ((congrArg (E.δ 1) h₂).trans g₂.d₁))).toTruncated⟩
  fill32 {x₀ x₁ x₂ x₃} {e₀₁ e₁₂ e₂₃ e₀₂ e₁₃ e₀₃} f₃ f₀ f₁ := by
    let g₀ := Edge.CompStruct.ofTruncated (e₀₁ := .ofTruncated e₁₂) (e₁₂ := .ofTruncated e₂₃)
      (e₀₂ := .ofTruncated e₁₃) f₀
    let g₁ := Edge.CompStruct.ofTruncated (e₀₁ := .ofTruncated e₀₂) (e₁₂ := .ofTruncated e₂₃)
      (e₀₂ := .ofTruncated e₀₃) f₁
    let g₃ := Edge.CompStruct.ofTruncated (e₀₁ := .ofTruncated e₀₁) (e₁₂ := .ofTruncated e₁₂)
      (e₀₂ := .ofTruncated e₀₂) f₃
    obtain ⟨T, h₀, h₁, h₃⟩ := exists_tetrahedron₂ g₀.simplex g₁.simplex g₃.simplex
      (g₁.d₂.trans g₃.d₁.symm) (g₀.d₂.trans g₃.d₀.symm) (g₀.d₀.trans g₁.d₀.symm)
    exact ⟨(Edge.CompStruct.mk (e₀₁ := .ofTruncated e₀₁) (e₁₂ := .ofTruncated e₁₃)
      (e₀₂ := .ofTruncated e₀₃) (E.δ 2 T)
      ((δ_comp_δ_apply (i := (2 : Fin 3)) (j := 2) le_rfl T).symm.trans
        ((congrArg (E.δ 2) h₃).trans g₃.d₂))
      ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) T).trans
        ((congrArg (E.δ 1) h₀).trans g₀.d₁))
      ((δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl T).trans
        ((congrArg (E.δ 1) h₁).trans g₁.d₁))).toTruncated⟩

/-! ### Invertible edges -/

open Truncated in
/-- In a quasicategory an edge whose class in the homotopy category is an isomorphism is
invertible. -/
theorem nonempty_invStruct_of_isIso_homMk [Quasicategory E] {x y : E _⦋0⦌} (e : Edge x y)
    (he : IsIso (HomotopyCategory.homMk e.toTruncated)) : Nonempty e.InvStruct := by
  have := quasicategory₂_truncation (E := E)
  let Φ : ((truncation 2).obj E).HomotopyCategory ⥤
      HomotopyCategory₂ ((truncation 2).obj E) :=
    HomotopyCategory.lift HomotopyCategory₂.mk (fun f => HomotopyCategory₂.homMk f)
      (fun _ => rfl) (fun s => s.homotopyCategory₂_fac)
  have hiso : IsIso (HomotopyCategory₂.homMk e.toTruncated) := by
    have h := (inferInstance : IsIso (Φ.map (HomotopyCategory.homMk e.toTruncated)))
    have hm : Φ.map (HomotopyCategory.homMk e.toTruncated) =
        HomotopyCategory₂.homMk e.toTruncated := HomotopyCategory.lift_map_homMk _ _ _ _ _
    exact hm ▸ h
  obtain ⟨g, hg⟩ := HomotopyCategory₂.homMk_surjective
    (inv (HomotopyCategory₂.homMk e.toTruncated))
  exact ⟨{ inv := .ofTruncated g
           homInvId := .ofTruncated (.ofHomotopyCategory₂Fac
             ((congrArg (HomotopyCategory₂.homMk e.toTruncated ≫ ·) hg).trans
               (IsIso.hom_inv_id (HomotopyCategory₂.homMk e.toTruncated))))
           invHomId := .ofTruncated (.ofHomotopyCategory₂Fac
             ((congrArg (· ≫ HomotopyCategory₂.homMk e.toTruncated) hg).trans
               (IsIso.inv_hom_id (HomotopyCategory₂.homMk e.toTruncated)))) }⟩

open Truncated in
/-- In any simplicial set the class of an invertible edge is an isomorphism of the homotopy
category. -/
theorem isIso_homMk_of_invStruct {x y : E _⦋0⦌} {e : Edge x y} (I : e.InvStruct) :
    IsIso (HomotopyCategory.homMk e.toTruncated) :=
  ⟨HomotopyCategory.homMk I.inv.toTruncated,
    (HomotopyCategory.homMk_comp_homMk I.homInvId.toTruncated).trans (HomotopyCategory.homMk_id _),
    (HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated).trans
      (HomotopyCategory.homMk_id _)⟩

open Truncated in
/-- In a quasicategory an edge is invertible exactly when its class in the homotopy category is
an isomorphism. -/
theorem isInvertibleEdge_iff_isIso_homMk [Quasicategory E] {x y : E _⦋0⦌} (e : Edge x y) :
    E.IsInvertibleEdge e.edge ↔ IsIso (HomotopyCategory.homMk e.toTruncated) := by
  refine ⟨fun ⟨I⟩ => ?_, fun h => ?_⟩
  · obtain ⟨e, rfl, rfl⟩ := e
    exact isIso_homMk_of_invStruct I
  · obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk e h
    exact ⟨I.ofEq rfl⟩

open Truncated in
/-- In a quasicategory an edge with a left inverse and a right inverse, possibly different, is
invertible. -/
theorem isInvertibleEdge_of_left_right [Quasicategory E] {x y : E _⦋0⦌} (e : Edge x y)
    {g h : Edge y x} (s : Edge.CompStruct e g (Edge.id x))
    (t : Edge.CompStruct h e (Edge.id y)) : E.IsInvertibleEdge e.edge := by
  rw [isInvertibleEdge_iff_isIso_homMk]
  have hs := (HomotopyCategory.homMk_comp_homMk s.toTruncated).trans (HomotopyCategory.homMk_id _)
  have ht := (HomotopyCategory.homMk_comp_homMk t.toTruncated).trans (HomotopyCategory.homMk_id _)
  have : IsSplitMono (HomotopyCategory.homMk e.toTruncated) := ⟨⟨⟨_, hs⟩⟩⟩
  have : IsSplitEpi (HomotopyCategory.homMk e.toTruncated) := ⟨⟨⟨_, ht⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end SSet
