/-
Sections on a disjoint union are the tensor products of sections on the summands.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Equiv
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Section

/-!
# Sections on disjoint unions

The product of sections is the section which a tensor gives on a disjoint union, and it is the
only one.  Where evaluation at a curve and at its two restrictions is bijective, it identifies the
sections on the union with the tensor products of sections on the summands.

## Main results

* `LevelVacua.isSectionProduct_sectionProduct`: products are products.
* `LevelVacua.IsSectionProduct.unique`: they are unique.
* `LevelVacua.bijective_sectionProduct`: bijectivity, from that of evaluation.
* `LevelVacua.exists_isSectionProduct_equiv_of_bijective`: the equivalence.
-/

open Set Filter Function Topology BordismB CFT LieAlgebra FarTopology.ConformalBlocks
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace LevelVacua

variable {D : LevelData}

section General

variable {S T : MarkedSurface} {m n : ℕ}

variable (D) in
/-- The value of a covariantly constant section at a curve, as a vacuum. -/
def vacuumValue (l : S.points → D.Label) (c : PointedCurve S m) :
    flatSections D l →ₗ[ℂ] vacua D c l :=
  (sectionForm D l c).codRestrict _ fun Φ => Φ.2.1 m c

/-- The value as a vacuum is the value of the family. -/
theorem coe_vacuumValue {l : S.points → D.Label} (c : PointedCurve S m)
    (Φ : flatSections D l) : (vacuumValue D l c Φ).1 = Φ.1 m c :=
  rfl

variable {m₁ m₂ : ℕ} {c : PointedCurve (S.union T) n} {v : Fin m₁ ⊕ Fin m₂ ≃ Fin n}

variable {l : (S.union T).points → D.Label} {l₁ : S.points → D.Label}
  {l₂ : T.points → D.Label} (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
  (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p)

/-- **The product of sections is bijective** where the values at a split curve and at its two
restrictions determine and fill the sections. -/
theorem bijective_sectionProduct (hv : IsSplit c v) (h : Bijective (vacuumValue D l c))
    (h₁ : Bijective (vacuumValue D l₁ hv.left)) (h₂ : Bijective (vacuumValue D l₂ hv.right)) :
    Bijective (sectionProduct (D := D) hl₁ hl₂) := by
  obtain ⟨E, hE⟩ := exists_vacua_equiv_of_isSplit (D := D) hl₁ hl₂ hv
  have key : vacuumValue D l c ∘ₗ sectionProduct hl₁ hl₂ =
      E.toLinearMap ∘ₗ TensorProduct.map (vacuumValue D l₁ hv.left)
        (vacuumValue D l₂ hv.right) := by
    refine TensorProduct.ext' fun Φ Ψ => Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, hE]
    simp only [coe_vacuumValue]
    rw [sectionProduct_apply hl₁ hl₂ hv, splitValue, LinearMap.comp_apply, TensorProduct.map_tmul,
      sectionForm_apply, sectionForm_apply]
  set e₁ := LinearEquiv.ofBijective (vacuumValue D l₁ hv.left) h₁
  set e₂ := LinearEquiv.ofBijective (vacuumValue D l₂ hv.right) h₂
  have hmap : Bijective (TensorProduct.map e₁.toLinearMap e₂.toLinearMap) :=
    (TensorProduct.congr e₁ e₂).bijective
  rw [show vacuumValue D l₁ hv.left = e₁.toLinearMap from rfl,
    show vacuumValue D l₂ hv.right = e₂.toLinearMap from rfl] at key
  refine (Bijective.of_comp_iff' h _).1 ?_
  rw [← LinearMap.coe_comp, key, LinearMap.coe_comp]
  exact E.bijective.comp hmap

end General

variable {X Y : MarkedSurface.Labeled D.Label}

variable (X Y) in
/-- The product of sections on two labelled marked surfaces. -/
def labeledProduct : sectionSpace X ⊗[ℂ] sectionSpace Y →ₗ[ℂ] sectionSpace (X.sum Y) :=
  sectionProduct (l := (X.sum Y).label) (fun _ => rfl) fun _ => rfl

/-- **The product of sections is a section given by the tensor.** -/
theorem isSectionProduct_sectionProduct (t : sectionSpace X ⊗[ℂ] sectionSpace Y) :
    IsSectionProduct t (labeledProduct X Y t) := by
  intro m₁ m₂ c₁ c₂ c hc u₁ u₂ u a₁ a₂ a₃ a₄
  induction t with
  | zero => simp
  | tmul Φ Ψ =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
    show (labeledProduct X Y (Φ ⊗ₜ Ψ)).1 (m₁ + m₂) c (PiTensorProduct.tprod ℂ u) =
      Φ.1 m₁ c₁ (PiTensorProduct.tprod ℂ u₁) * Ψ.1 m₂ c₂ (PiTensorProduct.tprod ℂ u₂)
    refine ((LinearMap.congr_fun (sectionProduct_apply_union (l := (X.sum Y).label)
      (l₁ := X.label) (l₂ := Y.label) (fun _ => rfl) (fun _ => rfl) hc Φ Ψ) _).trans
      (productForm_tprod _ _ _ _ _ _ _)).trans ?_
    congr 3
    · funext i
      rcases i with p | k
      · exact a₁ p
      · exact a₃ k
    · funext i
      rcases i with p | k
      · exact a₂ p
      · exact a₄ k
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **A tensor of sections gives at most one section on the union.** -/
theorem IsSectionProduct.unique {t : sectionSpace X ⊗[ℂ] sectionSpace Y}
    {Ψ Ψ' : sectionSpace (X.sum Y)} (h : IsSectionProduct t Ψ) (h' : IsSectionProduct t Ψ') :
    Ψ = Ψ' := by
  refine Subtype.ext (funext fun n => funext fun c => ?_)
  obtain ⟨m₁, m₂, v, hv⟩ := exists_isSplit c
  obtain ⟨c', hc', hext⟩ := hv.exists_isUnion
  have heq : Ψ.1 (m₁ + m₂) c' = Ψ'.1 (m₁ + m₂) c' := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
    let u₁ : ∀ i, D.module (pointWeight D X.label i)
      | .inl p => u (.inl (MarkedSurface.sumInl _ _ p))
      | .inr k => u (.inr (Fin.castAdd m₂ k))
    let u₂ : ∀ i, D.module (pointWeight D Y.label i)
      | .inl p => u (.inl (MarkedSurface.sumInr _ _ p))
      | .inr k => u (.inr (Fin.natAdd m₁ k))
    exact (h m₁ m₂ _ _ c' hc' u₁ u₂ u (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      fun _ => rfl).trans (h' m₁ m₂ _ _ c' hc' u₁ u₂ u (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) fun _ => rfl).symm
  exact IsPropagation.eq_right hext (Ψ.2.1 n c) (Ψ'.2.1 n c) (Ψ.2.2.1 _ _ _ c' c hext)
    (heq ▸ Ψ'.2.2.1 _ _ _ c' c hext)

/-- **Sections on a disjoint union are tensor products of sections**, where evaluation at the
pointed curves is bijective and the summands have pointed curves. -/
theorem exists_isSectionProduct_equiv_of_bijective
    (hev : ∀ (Z : MarkedSurface) (l : Z.points → D.Label) (m : ℕ) (c : PointedCurve Z m),
      Bijective (vacuumValue D l c)) {m₁ m₂ : ℕ} (c₁ : PointedCurve X.toMarkedSurface m₁)
    (c₂ : PointedCurve Y.toMarkedSurface m₂) :
    ∃ E : sectionSpace (X.sum Y) ≃ₗ[ℂ] sectionSpace X ⊗[ℂ] sectionSpace Y,
      ∀ Ψ, IsSectionProduct (E Ψ) Ψ := by
  obtain ⟨c, hc⟩ := PointedCurve.exists_isUnion c₁ c₂
  have hb : Bijective (labeledProduct X Y) :=
    bijective_sectionProduct _ _ hc.isSplit (hev _ _ _ _) (hev _ _ _ _) (hev _ _ _ _)
  refine ⟨(LinearEquiv.ofBijective _ hb).symm, fun Ψ => ?_⟩
  have h := isSectionProduct_sectionProduct ((LinearEquiv.ofBijective _ hb).symm Ψ)
  rwa [show labeledProduct X Y ((LinearEquiv.ofBijective _ hb).symm Ψ) = Ψ from
    (LinearEquiv.ofBijective _ hb).apply_symm_apply Ψ] at h

end LevelVacua

end
