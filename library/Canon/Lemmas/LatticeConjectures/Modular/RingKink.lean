/-
The curl of a strand is the topological spin.
-/
import Canon.Lemmas.LatticeConjectures.Modular.Mirror
import Canon.Lemmas.LatticeConjectures.Modular.VacuumChannel
import Canon.Lemmas.FusionTheory.Spin

/-!
# Curls

The exchange of two strands of one label, closed on one side by a pair of the loop value `d_b`, is
the topological spin, and the inverse exchange is its conjugate.  So two opposite curls cancel.

## Main results

* `LatticeConjectures.Modular.closeLabel_braiding`: the closed exchange.
* `LatticeConjectures.Modular.exists_smul_labelCoevaluation`: a pair is a multiple of the standard
  one.
* `LatticeConjectures.Modular.curl_braiding`, `LatticeConjectures.Modular.curl_braiding_inv`.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A morphism out of the unit into a label and its dual is a multiple of the creation of the
pair. -/
theorem exists_smul_labelCoevaluation (b : M)
    (w : 𝟙_ T.Obj ⟶ simpleObj T b ⊗ simpleObj T (T.dual b)) :
    ∃ z : ℂ, w = z • labelCoevaluation b := by
  obtain ⟨k, hk⟩ : ∃ k : ℂ, w ≫ adjointHom (labelCoevaluation b) = k • 𝟙 (𝟙_ T.Obj) :=
    ⟨_, eq_scalar_smul_id (a := T.one) (w ≫ adjointHom (labelCoevaluation b))⟩
  refine ⟨(T.qdim b : ℂ)⁻¹ * k, ?_⟩
  conv_lhs => rw [← comp_vacuumProjection w, vacuumProjection_pair]
  rw [Linear.comp_smul, ← Category.assoc, hk, Linear.smul_comp, Category.id_comp, smul_smul]

/-- The right half of a strand closed by the pair `w`. -/
noncomputable def curl {x y : T.Obj} (w : 𝟙_ T.Obj ⟶ x ⊗ y) (f : x ⊗ x ⟶ x ⊗ x) : x ⟶ x :=
  (ρ_ x).inv ≫ (x ◁ w) ≫ (α_ _ _ _).inv ≫ (f ▷ y) ≫ (α_ _ _ _).hom ≫
    (x ◁ adjointHom w) ≫ (ρ_ x).hom

/-- The adjoint of a curl is the curl of the adjoint. -/
theorem adjointHom_curl {x y : T.Obj} (w : 𝟙_ T.Obj ⟶ x ⊗ y) (f : x ⊗ x ⟶ x ⊗ x) :
    adjointHom (curl w f) = curl w (adjointHom f) := by
  simp [curl, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
    adjointHom_associator_hom, adjointHom_associator_inv,
    adjointHom_rightUnitor, adjointHom_rightUnitor_inv]

variable (B : T.Braiding)

/-- The exchange of two strands of one label, one of them closed, is the topological spin. -/
theorem closeLabel_braiding (b : M) :
    closeLabel b (exchange B.R (simpleObj T b) (simpleObj T b)) =
      T.topologicalSpin B b • 𝟙 (simpleObj T b) := by
  have h : exchange B.R (simpleObj T b) (simpleObj T b) =
      ∑ p : Σ c, T.V b b c × T.V b b c, B.R b b p.1 p.2.1 p.2.2 •
        (adjointHom (splitting p.2.1) ≫ splitting p.2.2) := by
    refine (Category.id_comp _).symm.trans ?_
    erw [← sum_adjointHom_splitting_comp b b]
    simp only [Preadditive.sum_comp, Category.assoc, Fintype.sum_sigma, Fintype.sum_prod_type,
      FusionTheory.Braiding.splitting_comp_exchange, Preadditive.comp_sum, Linear.comp_smul]
  rw [h, closeLabel_sum_smul]
  simp only [closeLabel_channel_pair, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [topologicalSpin, Finset.mul_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type, Matrix.trace, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.diag_apply]
  push_cast
  ring

/-- A strand closed on the right by any pair with the loop value of its label curls by the
topological spin. -/
theorem curl_braiding {b c : M} (hc : c = T.dual b)
    (w : 𝟙_ T.Obj ⟶ simpleObj T b ⊗ simpleObj T c)
    (hw : w ≫ adjointHom w = (T.qdim b : ℂ) • 𝟙 (𝟙_ T.Obj)) :
    letI := B.braidedCategory
    curl w (β_ (simpleObj T b) (simpleObj T b)).hom =
      T.topologicalSpin B b • 𝟙 (simpleObj T b) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hc
  obtain ⟨z, rfl⟩ := exists_smul_labelCoevaluation b w
  have hz : z * star z = 1 := by
    rw [adjointHom_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      labelCoevaluation_comp_adjointHom, smul_smul] at hw
    have h := congrFun (congrFun (congrFun hw T.one) (gen T T.one)) (gen T T.one)
    simp only [Obj.smul_apply, Matrix.smul_apply, smul_eq_mul] at h
    have hd : (T.qdim b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos b).ne'
    simpa [hd] using h
  calc _ = (z * star z) • closeLabel b (exchange B.R (simpleObj T b) (simpleObj T b)) := by
        simp only [curl, closeLabel, adjointHom_smul, MonoidalLinear.whiskerLeft_smul,
          Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm z]
        rfl
    _ = _ := by rw [hz, one_smul, closeLabel_braiding]

/-- The inverse curl is the conjugate of the topological spin. -/
theorem curl_braiding_inv {b c : M} (hc : c = T.dual b)
    (w : 𝟙_ T.Obj ⟶ simpleObj T b ⊗ simpleObj T c)
    (hw : w ≫ adjointHom w = (T.qdim b : ℂ) • 𝟙 (𝟙_ T.Obj)) :
    letI := B.braidedCategory
    curl w (β_ (simpleObj T b) (simpleObj T b)).inv =
      star (T.topologicalSpin B b) • 𝟙 (simpleObj T b) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [← adjointHom_braiding_hom B, ← adjointHom_curl, curl_braiding B hc w hw, adjointHom_smul,
    adjointHom_id]

end LatticeConjectures.Modular
