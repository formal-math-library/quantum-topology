import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Sections
import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting

/-!
# Components of sections in blocks

Sections of the bundle of a representation in blocks have components in the blocks, which are
sections as well.

## Main definitions

* `BundleQuotient.BlockRepresentation.rowComponent`: the component of a section over a chart.
* `BundleQuotient.BlockRepresentation.component`: the component of a pair of sections.

## Main results

* `BundleQuotient.BlockRepresentation.component_mem_sections`: components of global sections.
* `BundleQuotient.BlockRepresentation.mapPair_component`: components commute with maps of families.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace BundleQuotient.BlockRepresentation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (V : BlockRepresentation k H)

section Chart

variable {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  (P : AffineTorsor k H B) {P' : AffineTorsor k H B'}

/-- The component of a section over a chart in the block `b`. -/
def rowComponent (b : ℕ) : P.rows V.c →ₗ[B] P.rows V.c where
  toFun v := ⟨fun i ↦ if V.block i = b then (v : Fin V.n → P) i else 0, by
    refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
    have h := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 j
    split_ifs with hj
    · rw [h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rfl
      · rw [V.eq_zero_of_block_ne i j fun e ↦ hi (e.trans hj), tmul_zero, tmul_zero]
    · rw [map_zero]
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
      split_ifs with hi
      · rw [V.eq_zero_of_block_ne i j fun e ↦ hj (e.symm.trans hi), tmul_zero]
      · rw [zero_tmul]⟩
  map_add' v w := Subtype.ext (funext fun i ↦ by
    by_cases h : V.block i = b <;> simp [h])
  map_smul' r v := Subtype.ext (funext fun i ↦ by
    by_cases h : V.block i = b <;> simp [h])

variable {P}

theorem rowComponent_apply (b : ℕ) (v : P.rows V.c) (i : Fin V.n) :
    (V.rowComponent P b v : Fin V.n → P) i = if V.block i = b then (v : Fin V.n → P) i else 0 :=
  rfl

/-- Maps of torsors carry components to components. -/
theorem mapRows_rowComponent {φ : B →ₐ[k] B'} (f : AffineTorsor.Hom φ P P') (b : ℕ)
    (v : P.rows V.c) : f.mapRows (V.rowComponent P b v) = V.rowComponent P' b (f.mapRows v) :=
  Subtype.ext (funext fun i ↦ (apply_ite f.toAlgHom _ _ _).trans
    (by rw [map_zero]; rfl))

/-- A section is in a block exactly if it is its component. -/
theorem rowComponent_eq_self_iff {b : ℕ} {v : P.rows V.c} :
    V.rowComponent P b v = v ↔ ∀ i, V.block i ≠ b → (v : Fin V.n → P) i = 0 := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  · rw [← h, rowComponent_apply, if_neg hi]
  · rw [rowComponent_apply]
    split_ifs with hi
    exacts [rfl, (h i hi).symm]

end Chart

variable {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] (T : TwoChartTorsor H C R) {T' : TwoChartTorsor H C R'}

/-- The component of a pair of sections in the block `b`. -/
def component (b : ℕ) : T.P₀.rows V.c × T.P₁.rows V.c →ₗ[k] T.P₀.rows V.c × T.P₁.rows V.c :=
  ((V.rowComponent T.P₀ b).restrictScalars k).prodMap ((V.rowComponent T.P₁ b).restrictScalars k)

variable {T}

/-- The Čech maps carry components to components. -/
theorem cech_component (m : ℤ) (b : ℕ) (x : T.P₀.rows V.c × T.P₁.rows V.c) :
    T.cech V.c m (V.component T b x) = V.rowComponent T.P b (T.cech V.c m x) := by
  simp only [TwoChartTorsor.cech, LinearMap.coe_mk, AddHom.coe_mk, component,
    LinearMap.prodMap_apply, LinearMap.coe_restrictScalars, mapRows_rowComponent, map_sub, map_smul]

/-- Components of global sections are global sections. -/
theorem component_mem_sections {m : ℤ} {x : T.P₀.rows V.c × T.P₁.rows V.c}
    (hx : x ∈ T.sections V.c m) (b : ℕ) : V.component T b x ∈ T.sections V.c m := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [cech_component, hx, map_zero]

/-- Components commute with maps of families. -/
theorem mapPair_component {f : R →ₐ[k] R'} (h : TwoChartTorsor.Hom f T T') (b : ℕ)
    (x : T.P₀.rows V.c × T.P₁.rows V.c) :
    h.mapPair (V.component T b x) = V.component T' b (h.mapPair x) :=
  Prod.ext (V.mapRows_rowComponent h.hom₀ b x.1) (V.mapRows_rowComponent h.hom₁ b x.2)

/-- Components commute with scaling by the parameters. -/
theorem component_baseSMul (r : R) (b : ℕ) (x : T.P₀.rows V.c × T.P₁.rows V.c) :
    V.component T b (T.baseSMul V.c r x) = T.baseSMul V.c r (V.component T b x) :=
  Prod.ext (map_smul (V.rowComponent T.P₀ b) _ _) (map_smul (V.rowComponent T.P₁ b) _ _)

/-- A pair of sections is in a block exactly if it is its component. -/
theorem component_eq_self_iff {b : ℕ} {x : T.P₀.rows V.c × T.P₁.rows V.c} :
    V.component T b x = x ↔ (∀ i, V.block i ≠ b → (x.1 : Fin V.n → T.P₀) i = 0) ∧
      ∀ i, V.block i ≠ b → (x.2 : Fin V.n → T.P₁) i = 0 := by
  rw [← rowComponent_eq_self_iff, ← rowComponent_eq_self_iff]
  exact Prod.ext_iff

/-- Components are in their block. -/
theorem component_component (b : ℕ) (x : T.P₀.rows V.c × T.P₁.rows V.c) :
    V.component T b (V.component T b x) = V.component T b x :=
  V.component_eq_self_iff.2 ⟨fun _ hi ↦ if_neg hi, fun _ hi ↦ if_neg hi⟩

end BundleQuotient.BlockRepresentation
