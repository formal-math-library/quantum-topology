/-
The part of the shape of a derivation on which its diagram is prescribed.
-/
import Canon.DerivedGeometry.Derivation
import Canon.Lemmas.InfinityCat.RangeGluing

/-!
# The outline of the shape of a derivation

The diagram of a derivation is prescribed on three triangles of its shape.  They meet in edges and
vertices, so that maps on their union are triples of maps of triangles with two edges in common.

## Main definitions and results

* `DerivedGeometry.DerivationShape.outline`: the union of the triangles.
* `DerivedGeometry.DerivationShape.outline_hom_ext`,
  `DerivedGeometry.DerivationShape.exists_outline_desc`: maps on it.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry.DerivationShape

/-- The three triangles on which the diagram of a derivation is prescribed. -/
abbrev outline : (nerve (ULift.{u} DerivationShape) : SSet.{u}).Subcomplex :=
  SSet.Subcomplex.range sourceTriangle ⊔ SSet.Subcomplex.range algebraTriangle ⊔
    SSet.Subcomplex.range extensionTriangle

/-- The triangle `a ≤ b₀ ≤ b'`, in the outline. -/
def sourceOutline : (Δ[2] : SSet.{u}) ⟶ (outline : SSet.{u}) :=
  SSet.Subcomplex.lift sourceTriangle (le_sup_left.trans le_sup_left)

/-- The triangle `a ≤ b ≤ b'`, in the outline. -/
def algebraOutline : (Δ[2] : SSet.{u}) ⟶ (outline : SSet.{u}) :=
  SSet.Subcomplex.lift algebraTriangle (le_sup_right.trans le_sup_left)

/-- The triangle `b ≤ e ≤ b'`, in the outline. -/
def extensionOutline : (Δ[2] : SSet.{u}) ⟶ (outline : SSet.{u}) :=
  SSet.Subcomplex.lift extensionTriangle le_sup_right

/-- Maps on the outline are equal when they are on the three triangles. -/
theorem outline_hom_ext {W : SSet.{u}} {F G : (outline : SSet.{u}) ⟶ W}
    (h₁ : sourceOutline ≫ F = sourceOutline ≫ G) (h₂ : algebraOutline ≫ F = algebraOutline ≫ G)
    (h₃ : extensionOutline ≫ F = extensionOutline ≫ G) : F = G := by
  ext d ⟨x, hx⟩
  rcases hx with (⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩
  · exact congrArg (fun φ : (Δ[2] : SSet.{u}) ⟶ W => φ.app d y) h₁
  · exact congrArg (fun φ : (Δ[2] : SSet.{u}) ⟶ W => φ.app d y) h₂
  · exact congrArg (fun φ : (Δ[2] : SSet.{u}) ⟶ W => φ.app d y) h₃

variable {d : SimplexCategoryᵒᵖ}

/-- Equal simplices of two triangles of the shape run through the same vertices. -/
theorem vertex_eq_of_triangle_eq {v w : Fin 3 → DerivationShape} {hv : Monotone v}
    {hw : Monotone w} {y z : (Δ[2] : SSet.{u}).obj d}
    (h : (triangle v hv).app d y = (triangle w hw).app d z) (i : Fin (d.unop.len + 1)) :
    v (SSet.stdSimplex.asOrderHom y i) = w (SSet.stdSimplex.asOrderHom z i) :=
  congrArg (fun F : ComposableArrows (ULift.{u} DerivationShape) d.unop.len => (F.obj i).down) h

/-- The triangles `a ≤ b₀ ≤ b'` and `a ≤ b ≤ b'` meet in their long edge. -/
theorem exists_edge_of_source_eq_algebra {y z : (Δ[2] : SSet.{u}).obj d}
    (h : sourceTriangle.app d y = algebraTriangle.app d z) :
    (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1).app d z = y ∧
      (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1).app d z = z := by
  have key : ∀ a b : Fin 3, (![base, overBase true, target] : Fin 3 → DerivationShape) a =
      (![base, overBase false, target] : Fin 3 → DerivationShape) b →
      Fin.succAbove (1 : Fin 3) (Fin.predAbove (0 : Fin 2) b) = a ∧
        Fin.succAbove (1 : Fin 3) (Fin.predAbove (0 : Fin 2) b) = b := by decide
  have hk := fun i => key _ _ (vertex_eq_of_triangle_eq h i)
  exact ⟨SSet.stdSimplex.ext _ _ fun i => (hk i).1, SSet.stdSimplex.ext _ _ fun i => (hk i).2⟩

/-- The triangles `a ≤ b ≤ b'` and `b ≤ e ≤ b'` meet in the edge `b ≤ b'`. -/
theorem exists_edge_of_algebra_eq_extension {y z : (Δ[2] : SSet.{u}).obj d}
    (h : algebraTriangle.app d y = extensionTriangle.app d z) :
    (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 0).app d z = y ∧
      (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1).app d z = z := by
  have key : ∀ a b : Fin 3, (![base, overBase false, target] : Fin 3 → DerivationShape) a =
      (![overBase false, extension, target] : Fin 3 → DerivationShape) b →
      Fin.succAbove (0 : Fin 3) (Fin.predAbove (0 : Fin 2) b) = a ∧
        Fin.succAbove (1 : Fin 3) (Fin.predAbove (0 : Fin 2) b) = b := by decide
  have hk := fun i => key _ _ (vertex_eq_of_triangle_eq h i)
  exact ⟨SSet.stdSimplex.ext _ _ fun i => (hk i).1, SSet.stdSimplex.ext _ _ fun i => (hk i).2⟩

/-- The triangles `a ≤ b₀ ≤ b'` and `b ≤ e ≤ b'` meet in `b'`, which is in `a ≤ b ≤ b'` too. -/
theorem algebra_eq_of_source_eq_extension {y z : (Δ[2] : SSet.{u}).obj d}
    (h : sourceTriangle.app d y = extensionTriangle.app d z) :
    sourceTriangle.app d y = algebraTriangle.app d y := by
  have key : ∀ a b : Fin 3, (![base, overBase true, target] : Fin 3 → DerivationShape) a =
      (![overBase false, extension, target] : Fin 3 → DerivationShape) b → a = 2 := by decide
  obtain rfl : y = (Δ[2] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm 2) :=
    SSet.stdSimplex.ext _ _ fun i => key _ _ (vertex_eq_of_triangle_eq h i)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact congrArg _ (ComposableArrows.ext₀ rfl)

/-- A triangle of the shape on different vertices is injective. -/
theorem triangle_injective {v : Fin 3 → DerivationShape} (hv : Monotone v)
    (h : Function.Injective v) {y z : (Δ[2] : SSet.{u}).obj d}
    (e : (triangle v hv).app d y = (triangle v hv).app d z) : y = z :=
  SSet.stdSimplex.ext _ _ fun i => h (vertex_eq_of_triangle_eq e i)

/-- Maps of triangles with two edges in common glue to the outline. -/
theorem exists_outline_desc {W : SSet.{u}} (ρ τ κ : (Δ[2] : SSet.{u}) ⟶ W)
    (hρτ : SSet.stdSimplex.δ 1 ≫ ρ = SSet.stdSimplex.δ 1 ≫ τ)
    (hτκ : SSet.stdSimplex.δ 0 ≫ τ = SSet.stdSimplex.δ 1 ≫ κ) :
    ∃ F : (outline : SSet.{u}) ⟶ W,
      sourceOutline ≫ F = ρ ∧ algebraOutline ≫ F = τ ∧ extensionOutline ≫ F = κ := by
  have h₁ : ∀ d (y z : (Δ[2] : SSet.{u}).obj d), sourceTriangle.app d y = algebraTriangle.app d z →
      ρ.app d y = τ.app d z := fun d y z h => by
    obtain ⟨hy, hz⟩ := exists_edge_of_source_eq_algebra h
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hρτ d)
      ((SSet.stdSimplex.σ 0).app d z)
    simp only [NatTrans.comp_app_apply] at e hy hz
    exact ((congrArg (ρ.app d) hy).symm.trans e).trans (congrArg (τ.app d) hz)
  have h₂ : ∀ d (y z : (Δ[2] : SSet.{u}).obj d),
      algebraTriangle.app d y = extensionTriangle.app d z → τ.app d y = κ.app d z := by
    intro d y z h
    obtain ⟨hy, hz⟩ := exists_edge_of_algebra_eq_extension h
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hτκ d)
      ((SSet.stdSimplex.σ 0).app d z)
    simp only [NatTrans.comp_app_apply] at e hy hz
    exact ((congrArg (τ.app d) hy).symm.trans e).trans (congrArg (κ.app d) hz)
  obtain ⟨F₁, hF₁, hF₂⟩ := InfinityCat.exists_desc_range sourceTriangle.{u} algebraTriangle ρ τ
    (fun d y z h => congrArg (ρ.app d) (triangle_injective _ (by decide) h))
    (fun d y z h => congrArg (τ.app d) (triangle_injective _ (by decide) h)) h₁
  let A : (nerve (ULift.{u} DerivationShape) : SSet.{u}).Subcomplex :=
    SSet.Subcomplex.range sourceTriangle ⊔ SSet.Subcomplex.range algebraTriangle
  have hcross : ∀ d (x : (A : SSet.{u}).obj d) (z : (Δ[2] : SSet.{u}).obj d),
      A.ι.app d x = extensionTriangle.app d z → F₁.app d x = κ.app d z := by
    rintro d ⟨x, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩ z h
    · have h' := algebra_eq_of_source_eq_extension h
      exact (hF₁ d y _).trans ((h₁ d y y h').trans (h₂ d y z (h'.symm.trans h)))
    · exact (hF₂ d y _).trans (h₂ d y z h)
  obtain ⟨F, hF, hF'⟩ := InfinityCat.exists_desc_range A.ι extensionTriangle.{u} F₁ κ
    (fun d y z h => congrArg (F₁.app d) (Subtype.ext h))
    (fun d y z h => congrArg (κ.app d) (triangle_injective _ (by decide) h)) hcross
  have hle : outline ≤ SSet.Subcomplex.range A.ι ⊔ SSet.Subcomplex.range extensionTriangle := by
    rintro d x (hx | hx)
    exacts [Or.inl ⟨⟨x, hx⟩, rfl⟩, Or.inr hx]
  refine ⟨SSet.Subcomplex.homOfLE hle ≫ F, ?_, ?_, ?_⟩ <;>
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  · exact (hF d ⟨_, Or.inl ⟨y, rfl⟩⟩ _).trans (hF₁ d y _)
  · exact (hF d ⟨_, Or.inr ⟨y, rfl⟩⟩ _).trans (hF₂ d y _)
  · exact hF' d y _

end DerivedGeometry.DerivationShape

end
