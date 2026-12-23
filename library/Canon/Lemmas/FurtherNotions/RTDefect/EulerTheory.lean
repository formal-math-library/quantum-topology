/-
The defect theory that weighs strata by their Euler characteristics.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.FunctorTheory
import Canon.Lemmas.FurtherNotions.RTDefect.EulerWeight

/-!
# The Euler theory of a set of defect data

Give every label a nonzero number.  The theory with the field as every state space sends a defect
bordism to the product over its strata, without the outgoing end, of the number of the label to the
power of the Euler characteristic of the stratum.

## Main definitions

* `FurtherNotions.RTDefect.eulerTheory`: this theory.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

open DefectTQFT DefectTQFT.RTDefect StratifiedComplex Prebordism

variable {k : Type v} [Field k] {D : DefectData.{u} 3} (wt : (Σ i, D.Label i) → kˣ)

/-- The value of a defect bordism: the weight of its strata without the outgoing end. -/
def eulerValue {S T : DefectSurface D} (M : DefectCobordism S T) : kˣ :=
  weight wt M.shape.complex / weight wt T.shape.complex

/-- The weight of a bordism isomorphic to another one after collaring. -/
theorem weight_eq_of_isoRelEnds {S T : DefectSurface D} (M : DefectCobordism S T)
    {V : Prebordism S.shape T.shape} (hV : V.HasEnds)
    (e : M.shape.toPrebordism.collared.IsoRelEnds V.collared) :
    weight wt M.shape.complex = weight wt V.complex := by
  obtain ⟨e, -, -⟩ := e
  exact (weight_collared wt M.shape.hasEnds).symm.trans ((weight_eq_of_iso wt e).trans
    (weight_collared wt hV))

/-- Cylinders that rename the vertices have the value one. -/
theorem eulerValue_of_isRenaming {S T : DefectSurface D} {f : ℕ → ℕ} {A : DefectCobordism S T}
    (h : A.IsRenaming f) (hf : Set.InjOn f S.shape.complex.vertices)
    (hT : T.shape.complex = S.shape.complex.map f) : eulerValue wt A = 1 := by
  rw [eulerValue, weight_eq_of_isoRelEnds wt A (HasEnds.renumber hf hT) h.2, hT,
    weight_map wt _ hf]
  exact div_eq_one.2 (weight_prism wt S.shape)

/-- The value is multiplicative for gluings. -/
theorem eulerValue_of_isGluing {S T U : DefectSurface D} {M : DefectCobordism S T}
    {M' : DefectCobordism T U} {X : DefectCobordism S U} (h : DefectCobordism.IsGluing M M' X) :
    eulerValue wt X = eulerValue wt M * eulerValue wt M' := by
  have h1 := weight_eq_of_isoRelEnds wt X (M.shape.hasEnds.comp M'.shape.hasEnds) h.2
  have h2 := weight_comp wt M.shape.hasEnds M'.shape.hasEnds
  rw [← h1] at h2
  have h3 : weight wt X.shape.complex * weight wt T.shape.complex =
    weight wt M.shape.complex * weight wt M'.shape.complex := h2
  rw [eulerValue, eulerValue, eulerValue, div_mul_div_comm, ← h3,
    mul_comm (weight wt T.shape.complex), mul_div_mul_right_eq_div]

/-- The value is multiplicative for disjoint unions. -/
theorem eulerValue_of_isUnion {S S' T T' U U' : DefectSurface D}
    (hU' : DefectSurface.IsSum S' T' U') {M : DefectCobordism S S'} {M' : DefectCobordism T T'}
    {X : DefectCobordism U U'}
    (hU : DefectSurface.IsSum S T U) (h : DefectCobordism.IsUnion M M' X) :
    eulerValue wt X = eulerValue wt M * eulerValue wt M' := by
  obtain ⟨_, _, _, rfl, -⟩ := hU
  obtain ⟨_, _, _, rfl, -⟩ := hU'
  have h1 := weight_eq_of_isoRelEnds wt X (M.shape.hasEnds.tensor M'.shape.hasEnds) h.2
  rw [eulerValue, eulerValue, eulerValue, h1, div_mul_div_comm]
  exact congrArg₂ _ (weight_union_map wt _ _) (weight_union_map wt _ _)

/-- The Euler theory. -/
def eulerTheory : DefectTheory k D where
  obj _ := 𝟙_ (ModuleCat.{v} k)
  map M := (eulerValue wt M : k) • 𝟙 _
  μ _ := λ_ _
  ε _ := Iso.refl _
  map_comp M M' X h := by
    rw [eulerValue_of_isGluing wt h]
    simp [smul_smul, mul_comm]
  map_congr M M' h := by
    rw [eulerValue, eulerValue, weight_eq_of_isoRelEnds wt M M'.shape.hasEnds h.1]
    rfl
  map_id S I h := by
    rw [eulerValue_of_isRenaming wt h (Set.injOn_id _) StratifiedComplex.map_id.symm]
    simp
  μ_natural hU hU' M M' X h := by
    rw [eulerValue_of_isUnion wt hU' hU h]
    simp [tensorHom_def, MonoidalLinear.whiskerLeft_smul, smul_smul,
      mul_comm]
  associativity hRS hL hST hL' A hA := by
    rw [eulerValue_of_isRenaming wt hA injective_assocRename.injOn (by
      rw [hL'.shape_eq, hL.shape_eq, hST.shape_eq, hRS.shape_eq, DefectObj.complex_assoc])]
    simp only [Units.val_one, one_smul]
    monoidal
  left_unitality hE hU A hA := by
    rw [eulerValue_of_isRenaming wt hA (by
        rw [hU.shape_eq, hE.shape_eq]
        exact injOn_half_left _) (by
      rw [hU.shape_eq, hE.shape_eq]
      exact (map_half_left _).symm)]
    simp
  right_unitality hE hU A hA := by
    rw [eulerValue_of_isRenaming wt hA (by
        rw [hU.shape_eq, hE.shape_eq]
        exact injOn_half_right _) (by
      rw [hU.shape_eq, hE.shape_eq]
      exact (map_half_right _).symm)]
    simp [unitors_equal]
  braided hU hU' B hB := by
    rw [eulerValue_of_isRenaming wt hB injective_swapRename.injOn (by
      rw [hU'.shape_eq, hU.shape_eq, DefectObj.complex_swap])]
    simp [← unitors_equal]
  finite _ := Module.Finite.self k

end FurtherNotions.RTDefect

end
