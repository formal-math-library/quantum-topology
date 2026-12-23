import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.ResolvedMaps
import Canon.Lemmas.DerivedGeometry.Laft.StageForms

/-!
# Forms with coefficients in the top degree

Let `B` be a commutative dg algebra that vanishes above degree `p`.  By the Poincaré lemma a cycle
of degree `p` of `B ⊗ Ω(Δᵐ)` differs from a constant by a boundary, and there is nothing in degree
`p + 1`, so the cycle is the constant of its value at any vertex.

## Main results

* `LanglandsSpectral.constants_pointValue_of_top`: cycles of the top degree are constant.
-/

universe u

open CategoryTheory Simplicial Opposite DirectSum DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} {p : ℤ}

/-- A cycle of the top degree of forms with coefficients in `B` is a constant. -/
theorem exists_constants_eq_of_top (hB : ∀ i, p < i → ∀ b ∈ B.obj.deg i, b = 0)
    {d : SimplexCategoryᵒᵖ} {x : ((tensorForms B).obj d).obj.carrier}
    (hx : x ∈ ((tensorForms B).obj d).obj.deg p) (hdx : ((tensorForms B).obj d).obj.d x = 0) :
    ∃ b ∈ B.obj.deg p, (constants B d).hom.toAlgHom b = x := by
  classical
  obtain ⟨c, z, hc, hz⟩ := PolynomialForm.exists_cycle_add_boundary (k := k) (m := d.unop.len)
    (p := CommDGAlgCat.degreeSign B) CommDGAlgCat.degreeSign_degreeSign
    CommDGAlgCat.degreeSign_d B.obj.d_d (x := (ofForms B d).symm x) hdx
  have hz' : x = (constants B d).hom.toAlgHom c + (formsAlg B d).d (ofForms B d z) :=
    ((LinearEquiv.apply_symm_apply (ofForms B d) x).symm.trans
      (congrArg (ofForms B d) hz)).trans (map_add (ofForms B d) _ _)
  refine ⟨_, (decompose B.obj.deg c p).2, ?_⟩
  rw [CommDGAlgCat.map_decompose]
  have h₁ : (decompose ((tensorForms B).obj d).obj.deg (ofForms B d z) (p + 1) :
      ((tensorForms B).obj d).obj.carrier) = 0 :=
    eq_zero_of_mem_tensorForms_deg hB (lt_add_one p) (decompose _ _ (p + 1)).2
  have h₂ : (decompose ((tensorForms B).obj d).obj.deg
      ((formsAlg B d).d (ofForms B d z)) p : ((tensorForms B).obj d).obj.carrier) = 0 := by
    have h := CommDGAlgCat.d_decompose (A := (tensorForms B).obj d) (ofForms B d z) (p + 1)
    rw [h₁, map_zero, add_sub_cancel_right] at h
    exact h.symm
  conv_rhs => rw [← decompose_of_mem_same _ hx, hz']
  rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
  exact ((add_zero _).symm.trans (congrArg (_ + ·) h₂.symm))

/-- **Cycles of the top degree are the constants of their values at a vertex.** -/
theorem constants_pointValue_of_top (hB : ∀ i, p < i → ∀ b ∈ B.obj.deg i, b = 0)
    {d : SimplexCategoryᵒᵖ} (θ : d ⟶ op ⦋0⦌) {x : ((tensorForms B).obj d).obj.carrier}
    (hx : x ∈ ((tensorForms B).obj d).obj.deg p) (hdx : ((tensorForms B).obj d).obj.d x = 0) :
    (((tensorForms B).map θ ≫ pointValue B) ≫ constants B d).hom.toAlgHom x = x := by
  obtain ⟨b, -, rfl⟩ := exists_constants_eq_of_top hB hx hdx
  exact congrArg (fun f : B ⟶ (tensorForms B).obj d => f.hom.toAlgHom b)
    (show constants B d ≫ ((tensorForms B).map θ ≫ pointValue B) ≫ constants B d = constants B d
      by rw [← Category.assoc, constants_map_pointValue B θ, Category.id_comp])

end LanglandsSpectral

end
