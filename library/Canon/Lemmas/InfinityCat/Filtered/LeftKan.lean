import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# A left fibration over a Kan complex is a Kan fibration

In a left fibration over a Kan complex every edge has a left inverse, lifted from one below, so
every edge is invertible; horns of last index are then filled by Joyal's lifting theorem, and a
vertex is lifted backwards along an edge by lifting a triangle.

## Main results

* `SSet.leftFibrations.fibration_of_kanComplex`: the statement.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SSet

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- Inner horns are left horns. -/
theorem leftFibrations.innerFibration (hq : leftFibrations q) : InnerFibration q := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  exact hq _ (leftHornInclusions.intro i hn)

/-- Two edges out of a vertex and a triangle below them have a triangle above them. -/
theorem leftFibrations.exists_triangle (hq : leftFibrations q) (f g : X _⦋1⦌)
    (σ : B _⦋2⦌) (h : X.δ 1 f = X.δ 1 g) (hf : B.δ 2 σ = q.app _ f) (hg : B.δ 1 σ = q.app _ g) :
    ∃ τ : X _⦋2⦌, X.δ 2 τ = f ∧ X.δ 1 τ = g ∧ q.app _ τ = σ := by
  let φ : ∀ (j : Fin 3) (_ : j ≠ 0), (Δ[1] : SSet.{u}) ⟶ X :=
    fun j _ ↦ yonedaEquiv.symm (if j = 1 then g else f)
  have hφ : horn.IsCompatible (n := 1) (i := (0 : Fin 3)) φ := by
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
    exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ((congrArg yonedaEquiv.symm h.symm).trans
      (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm)
  have sq : CommSq hφ.desc (Λ[2, (0 : Fin 3)] : (Δ[2] : SSet.{u}).Subcomplex).ι q
      (yonedaEquiv.symm σ) := ⟨horn.hom_ext' fun j hj ↦ by
    rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    obtain rfl | rfl : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
    · exact hg.symm
    · exact hf.symm⟩
  have := hq _ (leftHornInclusions.intro (n := 1) (0 : Fin 3) (by decide))
  have face : ∀ j (hj : j ≠ (0 : Fin 3)), X.δ j (yonedaEquiv sq.lift) =
      if j = 1 then g else f := fun j hj ↦ by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 0 j hj, Category.assoc, sq.fac_left,
      horn.IsCompatible.ι_desc, Equiv.apply_symm_apply]
  refine ⟨yonedaEquiv sq.lift, face 2 (by decide), face 1 (by decide), ?_⟩
  rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- Over a Kan complex two edges out of a vertex have a triangle below any lift of them. -/
theorem exists_triangle_of_kanComplex [KanComplex B] (f g : B _⦋1⦌) (h : B.δ 1 f = B.δ 1 g) :
    ∃ σ : B _⦋2⦌, B.δ 2 σ = f ∧ B.δ 1 σ = g := by
  let φ : ∀ (j : Fin 3) (_ : j ≠ 0), (Δ[1] : SSet.{u}) ⟶ B :=
    fun j _ ↦ yonedaEquiv.symm (if j = 1 then g else f)
  have hφ : horn.IsCompatible (n := 1) (i := (0 : Fin 3)) φ := by
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
    exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ((congrArg yonedaEquiv.symm h.symm).trans
      (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm)
  obtain ⟨τ, hτ⟩ := hφ.exists_lift_of_kanComplex
  refine ⟨yonedaEquiv τ, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hτ 2 (by decide), Equiv.apply_symm_apply]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hτ 1 (by decide), Equiv.apply_symm_apply]
    rfl

/-- An edge of a left fibration over a Kan complex has a left inverse. -/
theorem leftFibrations.exists_left_inverse [KanComplex B] (hq : leftFibrations q) {x y : X _⦋0⦌}
    (f : Edge x y) : ∃ g : Edge y x, Nonempty (Edge.CompStruct f g (Edge.id x)) := by
  have h : X.δ 1 f.edge = X.δ 1 (Edge.id x).edge := by rw [f.src_eq, (Edge.id x).src_eq]
  obtain ⟨σ, hσ₂, hσ₁⟩ :=
    exists_triangle_of_kanComplex (q.app _ f.edge) (q.app _ (Edge.id x).edge)
    (by rw [← δ_naturality_apply, h, δ_naturality_apply])
  obtain ⟨τ, hτ₂, hτ₁, -⟩ := hq.exists_triangle f.edge (Edge.id x).edge σ h hσ₂ hσ₁
  refine ⟨Edge.mk (X.δ 0 τ) ?_ ?_, ⟨Edge.CompStruct.mk τ hτ₂ rfl hτ₁⟩⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans f.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans (Edge.id x).tgt_eq)

open Truncated in
/-- Every edge of a left fibration over a Kan complex is invertible. -/
theorem leftFibrations.nonempty_invStruct [KanComplex B] (hq : leftFibrations q)
    {x y : X _⦋0⦌} (f : Edge x y) : Nonempty f.InvStruct := by
  have := hq.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨g, ⟨s⟩⟩ := hq.exists_left_inverse f
  obtain ⟨f', ⟨t⟩⟩ := hq.exists_left_inverse g
  have hg := (isInvertibleEdge_iff_isIso_homMk g).1 (isInvertibleEdge_of_left_right g t s)
  refine nonempty_invStruct_of_isIso_homMk f ?_
  have hs := (HomotopyCategory.homMk_comp_homMk s.toTruncated).trans (HomotopyCategory.homMk_id _)
  rw [(IsIso.eq_inv_of_inv_hom_id hs : HomotopyCategory.homMk f.toTruncated = inv _)]
  infer_instance

/-- A vertex of a left fibration over a Kan complex lifts backwards along an edge. -/
theorem leftFibrations.exists_edge_to [KanComplex B] (hq : leftFibrations q) (y : X _⦋0⦌)
    (f : B _⦋1⦌) (hf : B.δ 0 f = q.app _ y) :
    ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ q.app _ e = f := by
  let φ : ∀ (j : Fin 3) (_ : j ≠ 2), (Δ[1] : SSet.{u}) ⟶ B :=
    fun j _ ↦ yonedaEquiv.symm (if j = 0 then f else q.app _ (Edge.id y).edge)
  have hφ : horn.IsCompatible (n := 1) (i := (2 : Fin 3)) φ := by
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by fin_cases j <;> fin_cases k <;> simp_all
    refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ((congrArg yonedaEquiv.symm ?_).trans
      (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm)
    change B.δ 0 f = B.δ 0 (q.app _ (Edge.id y).edge)
    rw [hf, ← δ_naturality_apply, (Edge.id y).tgt_eq]
  obtain ⟨σ₀, hσ₀⟩ := hφ.exists_lift_of_kanComplex
  let σ := yonedaEquiv σ₀
  have hσ : ∀ j (hj : j ≠ (2 : Fin 3)), B.δ j σ = if j = 0 then f else q.app _ (Edge.id y).edge :=
    fun j hj ↦ by rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₀ j hj, Equiv.apply_symm_apply]
  have hsrc : B.δ 1 (B.δ 2 σ) = q.app _ y := by
    refine (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).trans ?_
    change B.δ 1 (B.δ 1 σ) = _
    rw [hσ 1 (by decide), if_neg (by decide), ← δ_naturality_apply, (Edge.id y).src_eq]
  have := hq _ (leftHornInclusions.intro (n := 0) (0 : Fin 2) (by decide))
  have sq : CommSq ((Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ SSet.const y)
      (Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι q
      (yonedaEquiv.symm (B.δ 2 σ)) := ⟨horn.hom_ext' fun j hj ↦ by
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    rw [horn.ι_ι_assoc, Category.assoc, const_comp, comp_const, comp_const]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hsrc]⟩
  let g := yonedaEquiv sq.lift
  have hg : X.δ 1 g = y := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 2) 1 (by decide), Category.assoc,
      sq.fac_left, comp_const, comp_const, yonedaEquiv_const]
  have hg' : q.app _ g = B.δ 2 σ := by
    rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  obtain ⟨τ, -, hτ₁, hτ⟩ := hq.exists_triangle g (Edge.id y).edge σ
    (by rw [hg, (Edge.id y).src_eq]) hg'.symm (by rw [hσ 1 (by decide), if_neg (by decide)])
  refine ⟨X.δ 0 τ, ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans (Edge.id y).tgt_eq)
  · rw [δ_naturality_apply, hτ, hσ 0 (by decide), if_pos rfl]

/-- A left fibration over a Kan complex is a Kan fibration. -/
theorem leftFibrations.fibration_of_kanComplex [KanComplex B] (hq : leftFibrations q) :
    Fibration q := by
  rw [HomotopicalAlgebra.fibration_iff]
  intro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  by_cases hi : i < Fin.last (n + 1)
  · exact hq _ (leftHornInclusions.intro i hi)
  obtain rfl : i = Fin.last (n + 1) := le_antisymm (Fin.le_last i) (not_lt.1 hi)
  refine ⟨fun {σ v} sq ↦ ⟨⟨?_⟩⟩⟩
  refine Classical.choice ?_
  cases n with
  | zero =>
    let y := yonedaEquiv (horn.ι (Fin.last 1) 0 (by decide) ≫ σ)
    obtain ⟨e, he, hev⟩ := hq.exists_edge_to y (yonedaEquiv v) (by
      rw [← yonedaEquiv_comp, Category.assoc, sq.w, horn.ι_ι_assoc,
        stdSimplex.yonedaEquiv_δ_comp])
    refine ⟨⟨yonedaEquiv.symm e, ?_, ?_⟩⟩
    · refine horn.hom_ext' fun j hj ↦ ?_
      obtain rfl : j = 0 := by fin_cases j <;> simp_all
      apply yonedaEquiv.injective
      rw [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, he]
    · apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hev]
  | succ k =>
    have := hq.innerFibration
    let e : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) _⦋1⦌ :=
      horn.edge (k + 2) (Fin.last (k + 2)) ⟨k + 1, by omega⟩ (Fin.last (k + 2))
        (Fin.le_last _) ((Finset.card_le_two (a := (Fin.last (k + 2)))
          (b := (⟨k + 1, by omega⟩ : Fin (k + 3))) |>.trans' (Finset.card_le_card
            (by intro a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))).trans
              (Nat.le_add_left 2 k))
    obtain ⟨τ, hτ, hτq⟩ := JoyalHorn.exists_lift_horn_last_of_isEquivalenceEdge (F := q) σ v sq.w
      e rfl rfl (hq.nonempty_invStruct _)
    exact ⟨⟨τ, hτ, hτq⟩⟩

end SSet
