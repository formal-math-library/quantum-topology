/-
Quantum traces of the composites of lifted tetrahedra.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.LocalModel
import Canon.Lemmas.LatticeConjectures.CraneYetter.SymbolTransfer
import Canon.Lemmas.LatticeConjectures.Modular.Parallel
import Canon.Lemmas.LatticeConjectures.Modular.QTrace
import Canon.Lemmas.LatticeConjectures.Modular.RingKill
import Canon.Lemmas.Pivotal.Trace

/-!
# The quantum trace of a lifted tetrahedron

A strand of a label closed on either side keeps the quantum trace, so the quantum trace of the
composite of a lifted tetrahedron is that of the closed lift followed by the coupon of the bottom.
The composite of a negative four-simplex is the adjoint of a positive one at the adjoint coupons.

## Main results

* `LatticeConjectures.qtrace_rightPartialTrace`, `LatticeConjectures.qtrace_leftPartialTrace`.
* `LatticeConjectures.qtrace_networkMirrorComposite`: the reduction of the sign.
* `LatticeConjectures.qtrace_lift₀` and the same for the other positions.
-/

open CategoryTheory MonoidalCategory FusionTheory LatticeConjectures.Modular

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

noncomputable section

attribute [local instance] labelPairing labelPairingReverse

/-- **A strand of a label closed on the right keeps the quantum trace.** -/
theorem qtrace_rightPartialTrace (a : M) {X : T.Obj} (f : X ⊗ simpleObj T a ⟶ X ⊗ simpleObj T a) :
    qtrace (Pivotal.rightPartialTrace (simpleObj T a) (simpleObj T (T.dual a)) f) = qtrace f :=
  qtrace_closeLabel a f

/-- A strand of a label closed on the left keeps the quantum trace of a morphism of two strands. -/
theorem qtrace_leftPartialTrace_simpleObj (a b : M)
    (f : simpleObj T a ⊗ simpleObj T b ⟶ simpleObj T a ⊗ simpleObj T b) :
    qtrace (Pivotal.leftPartialTrace (simpleObj T a) (simpleObj T (T.dual a)) f) = qtrace f := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, closeLabel b f = c • 𝟙 (simpleObj T a) :=
    ⟨_, eq_scalar_smul_id _⟩
  have h := qtrace_closeLabel b ((λ_ (simpleObj T b)).hom ≫
    Pivotal.leftPartialTrace (simpleObj T a) (simpleObj T (T.dual a)) f ≫ (λ_ _).inv)
  rw [qtrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  rw [← h, ← qtrace_closeLabel b f, hc]
  refine Eq.trans ?_ (qtrace_smul_id_simpleObj c _).symm
  have key : closeLabel b ((λ_ (simpleObj T b)).hom ≫
      Pivotal.leftPartialTrace (simpleObj T a) (simpleObj T (T.dual a)) f ≫ (λ_ _).inv) =
      η_ (simpleObj T (T.dual a)) (simpleObj T a) ≫ simpleObj T (T.dual a) ◁ closeLabel b f ≫
        ε_ (simpleObj T a) (simpleObj T (T.dual a)) := by
    simp only [closeLabel, Pivotal.leftPartialTrace]
    generalize labelCoevaluation b = n
    generalize adjointHom n = e
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ T.Obj ◁ n ≫
            η_ (simpleObj T (T.dual a)) (simpleObj T a) ▷
              (simpleObj T b ⊗ simpleObj T (T.dual b))) ⊗≫
          (simpleObj T (T.dual a) ◁ f) ▷ simpleObj T (T.dual b) ⊗≫
          (ε_ (simpleObj T a) (simpleObj T (T.dual a)) ▷ (simpleObj T b ⊗ simpleObj T (T.dual b)) ≫
            𝟙_ T.Obj ◁ e) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ (simpleObj T (T.dual a)) (simpleObj T a) ▷ 𝟙_ T.Obj ≫
            (simpleObj T (T.dual a) ⊗ simpleObj T a) ◁ n) ⊗≫
          (simpleObj T (T.dual a) ◁ f) ▷ simpleObj T (T.dual b) ⊗≫
          (((simpleObj T (T.dual a) ⊗ simpleObj T a) ◁ e) ≫
            ε_ (simpleObj T a) (simpleObj T (T.dual a)) ▷ 𝟙_ T.Obj) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← whisker_exchange (ε_ (simpleObj T a) (simpleObj T (T.dual a))) e]
      _ = _ := by monoidal
  rw [key, hc, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, qtrace_smul]
  rw [show η_ (simpleObj T (T.dual a)) (simpleObj T a) ≫
        ε_ (simpleObj T a) (simpleObj T (T.dual a)) = (T.qdim a : ℂ) • 𝟙 (𝟙_ T.Obj) from
      adjointHom_labelEvaluation_comp a,
    qtrace_smul, qtrace_unit, mul_one]

/-- **A strand of a label closed on the left keeps the quantum trace.** -/
theorem qtrace_leftPartialTrace (a : M) {X : T.Obj}
    (f : simpleObj T a ⊗ X ⟶ simpleObj T a ⊗ X) :
    qtrace (Pivotal.leftPartialTrace (simpleObj T a) (simpleObj T (T.dual a)) f) = qtrace f := by
  calc
    _ = ∑ b : M, ∑ x : X.carrier b, qtrace (Pivotal.leftPartialTrace (simpleObj T a)
          (simpleObj T (T.dual a))
          (simpleObj T a ◁ component x ≫ f ≫ simpleObj T a ◁ coordinate x)) := by
      rw [qtrace_eq_sum_component]
      simp only [← Pivotal.leftPartialTrace_comp_left, ← Pivotal.leftPartialTrace_comp_right]
    _ = ∑ b : M, ∑ x : X.carrier b,
          qtrace (simpleObj T a ◁ (coordinate x ≫ component x) ≫ f) := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
      rw [qtrace_leftPartialTrace_simpleObj, qtrace_comp_comm (_ ◁ component x), Category.assoc,
        qtrace_comp_comm f, ← MonoidalCategory.whiskerLeft_comp]
    _ = _ := by
      simp only [← qtrace_sum, ← Preadditive.sum_comp, ← whiskerLeft_sum,
        sum_coordinate_comp_component, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable (B : T.Braiding)

/-- **The sign of a four-simplex.** The composite of a negative one has the conjugate trace of a
positive one at the adjoint coupons. -/
theorem qtrace_networkMirrorComposite {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : T.Obj}
    (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄) (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄)
    (g₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) (g₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄)
    (g₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃) :
    letI := B.braidedCategory
    qtrace (networkMirrorComposite u₁ u₃ g₀ g₂ g₄) = star (qtrace (networkComposite
      (adjointHom g₄) (adjointHom g₂) (adjointHom g₀) (adjointHom u₃) (adjointHom u₁))) := by
  let _ := B.braidedCategory
  rw [← qtrace_adjointHom]
  simp only [networkComposite, networkMirrorComposite, adjointHom_comp, adjointHom_whiskerLeft,
    adjointHom_whiskerRight, adjointHom_associator_hom, adjointHom_associator_inv,
    adjointHom_braiding_hom B, adjointHom_braiding_inv B, adjointHom_adjointHom, Category.assoc]

/-! ### The four positions -/

section Lift

variable {X₀ X₀' X₁ X₁' X₂ X₂' X₃ X₃' a₀ a₀' a₁ a₁' a₂ a₂' a₃ a₃' : T.Obj}

open LocalModel

/-- The lift of the first vertex: the strand of the second closes on the left. -/
theorem qtrace_lift₀ (a : M) [ExactPairing X₂' X₂]
    (u : a₃ ⊗ a₁ ⟶ a₂ ⊗ a₀) (f₃ : a₃' ⟶ (simpleObj T (T.dual a) ⊗ X₂) ⊗ a₃)
    (f₁ : a₁' ⟶ (X₂' ⊗ X₃) ⊗ a₁) (g₂ : (simpleObj T (T.dual a) ⊗ X₃) ⊗ a₂ ⟶ a₂')
    (h : a₂' ⊗ a₀ ⟶ a₃' ⊗ a₁') :
    letI := B.braidedCategory
    qtrace (networkComposite (bendFirst f₃ : simpleObj T a ⊗ a₃' ⟶ X₂ ⊗ a₃) (bendFirst f₁) u
        (bendFirstBack g₂) h) =
      qtrace (Pivotal.leftPartialTrace (simpleObj T a) (simpleObj T (T.dual a))
        (lift₀ u f₃ f₁ g₂) ≫ h) := by
  let _ := B.braidedCategory
  rw [← Pivotal.leftPartialTrace_comp_right, qtrace_leftPartialTrace]
  simp only [networkComposite, lift₀, Category.assoc]

/-- The lift of the second vertex: the strand of the third closes on the right. -/
theorem qtrace_lift₁ (a : M) [ExactPairing X₃' X₃]
    (u : a₃ ⊗ a₁ ⟶ a₂ ⊗ a₀) (f₃ : a₃' ⟶ (X₀ ⊗ simpleObj T (T.dual a)) ⊗ a₃)
    (g₂ : (X₀ ⊗ X₃') ⊗ a₂ ⟶ a₂') (g₀ : (simpleObj T (T.dual a) ⊗ X₃) ⊗ a₀ ⟶ a₀')
    (h : a₂' ⊗ a₀' ⟶ a₃' ⊗ a₁) :
    letI := B.braidedCategory
    qtrace (networkMirrorComposite u (bendMiddle g₂) (bendFirstBack g₀) h
        (bendMiddleBack f₃ : a₃' ⊗ simpleObj T a ⟶ X₀ ⊗ a₃)) =
      qtrace (Pivotal.rightPartialTrace (simpleObj T a) (simpleObj T (T.dual a))
        (lift₁ u f₃ g₂ g₀) ≫ h) := by
  let _ := B.braidedCategory
  rw [← Pivotal.rightPartialTrace_comp_right, qtrace_rightPartialTrace]
  simp only [networkMirrorComposite, lift₁, Category.assoc]
  conv_rhs => rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    qtrace_comp_comm]
  simp only [Category.assoc]

/-- The lift of the third vertex: the strand of the last closes on the right. -/
theorem qtrace_lift₂ (a : M) [ExactPairing X₀ X₀']
    (u : a₃ ⊗ a₁ ⟶ a₂ ⊗ a₀) (f₃ : a₃' ⟶ (X₀' ⊗ X₁) ⊗ a₃)
    (f₁ : a₁' ⟶ (X₀ ⊗ simpleObj T (T.dual a)) ⊗ a₁)
    (g₀ : (X₁ ⊗ simpleObj T (T.dual a)) ⊗ a₀ ⟶ a₀') (h : a₂ ⊗ a₀' ⟶ a₃' ⊗ a₁') :
    letI := B.braidedCategory
    qtrace (networkComposite (bendLast f₃) u (bendMiddle g₀) h
        (bendMiddleBack f₁ : a₁' ⊗ simpleObj T a ⟶ X₀ ⊗ a₁)) =
      qtrace (Pivotal.rightPartialTrace (simpleObj T a) (simpleObj T (T.dual a))
        (lift₂ u f₃ f₁ g₀) ≫ h) := by
  let _ := B.braidedCategory
  rw [← Pivotal.rightPartialTrace_comp_right, qtrace_rightPartialTrace]
  simp only [networkComposite, lift₂, Category.assoc]
  conv_rhs => rw [← Category.assoc, qtrace_comp_comm]
  simp only [Category.assoc]

/-- The lift of the last vertex: the strand of the first closes on the right. -/
theorem qtrace_lift₃ (a : M) [ExactPairing X₁' X₁]
    (u : a₃ ⊗ a₁ ⟶ a₂ ⊗ a₀) (f₁ : a₁' ⟶ (simpleObj T (T.dual a) ⊗ X₂) ⊗ a₁)
    (g₂ : (simpleObj T (T.dual a) ⊗ X₁) ⊗ a₂ ⟶ a₂') (g₀ : (X₁' ⊗ X₂) ⊗ a₀ ⟶ a₀')
    (h : a₂' ⊗ a₀' ⟶ a₃ ⊗ a₁') :
    letI := B.braidedCategory
    qtrace (networkMirrorComposite (bendLast f₁ : a₁' ⊗ simpleObj T a ⟶ a₁ ⊗ X₂) u
        (bendLastBack g₀) (bendLastBack g₂) h) =
      qtrace (Pivotal.rightPartialTrace (simpleObj T a) (simpleObj T (T.dual a))
        (lift₃ u f₁ g₂ g₀) ≫ h) := by
  let _ := B.braidedCategory
  rw [← Pivotal.rightPartialTrace_comp_right, qtrace_rightPartialTrace]
  simp only [networkMirrorComposite, lift₃, Category.assoc]
  conv_rhs => rw [qtrace_comp_comm]
  simp only [Category.assoc]

end Lift

end

end LatticeConjectures
