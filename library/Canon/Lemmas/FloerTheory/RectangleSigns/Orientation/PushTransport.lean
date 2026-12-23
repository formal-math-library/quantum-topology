/-
Transported signs in frames that vary continuously along a path of operators.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.HeightSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying

/-!
# Transport in varying frames

A path of Fredholm operators between Banach spaces read in isomorphisms that vary norm
continuously along it transports the borders read in the first and last isomorphisms with the sign
of the path: the square of the operator at one time read in the isomorphisms at another joins the
two paths, and a fixed border is transported in varying isomorphisms with the sign one.

## Main definitions

* `FloerTheory.RectangleSigns.conjOperator`, `FloerTheory.RectangleSigns.conjBorder`: operators and
  borders read in isomorphisms.

## Main results

* `FloerTheory.RectangleSigns.transportSign_push_family`: the transport.
-/

open Set Filter SingularInstanton FloerAnalysis.Orientation
open FarTopology.InstantonClosed (BorderEquiv)
open ContinuousLinearMap (IsFredholm)
open scoped Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The operator `Q D P⁻¹`. -/
def conjOperator (P : W ≃L[ℝ] W) (Q : E ≃L[ℝ] E) (D : W →L[ℝ] E) : W →L[ℝ] E :=
  (Q : E →L[ℝ] E) ∘L D ∘L (P.symm : W →L[ℝ] W)

/-- Isomorphisms of the two spaces, for borders. -/
def conjBorderEquiv (P : W ≃L[ℝ] W) (Q : E ≃L[ℝ] E) :
    BorderEquiv ((⊤ : Submodule ℝ W) : Set W) ((⊤ : Submodule ℝ E) : Set E) (boundedForms W)
      ((⊤ : Submodule ℝ W) : Set W) ((⊤ : Submodule ℝ E) : Set E) (boundedForms W) where
  unknown := P.toLinearEquiv
  rhs := Q.toLinearEquiv
  mem_unknown _ := ⟨fun _ => trivial, fun _ => trivial⟩
  mem_rhs _ := ⟨fun _ => trivial, fun _ => trivial⟩
  mem_form := comp_mem_boundedForms_iff P

/-- The border read through the two isomorphisms. -/
def conjBorder (P : W ≃L[ℝ] W) (Q : E ≃L[ℝ] E) (b : Border W E) : Border W E :=
  (conjBorderEquiv P Q).push b

omit [CompleteSpace W] [CompleteSpace E] in
/-- The isomorphisms intertwine. -/
theorem conjOperator_intertwines (P : W ≃L[ℝ] W) (Q : E ≃L[ℝ] E) (D : W →L[ℝ] E) (u : W) :
    conjOperator P Q D ((conjBorderEquiv P Q).unknown u) = (conjBorderEquiv P Q).rhs (D u) :=
  congrArg (fun w => Q (D w)) (P.symm_apply_apply u)

omit [CompleteSpace W] [CompleteSpace E] in
/-- Pushed framings are framings. -/
theorem isFraming_conjBorder (P : W ≃L[ℝ] W) (Q : E ≃L[ℝ] E) {D : W →L[ℝ] E} {b : Border W E} :
    (conjBorder P Q b).IsFraming (conjOperator P Q D) ⊤ ⊤ (boundedForms W) ↔
      b.IsFraming D ⊤ ⊤ (boundedForms W) :=
  (conjBorderEquiv P Q).isFraming_push_iff (conjOperator_intertwines P Q D) b

variable {P : ℝ → W ≃L[ℝ] W} {Q : ℝ → E ≃L[ℝ] E}
  (hP : ContinuousOn (fun τ => ((P τ).symm : W →L[ℝ] W)) (Icc 0 1))
  (hQ : ContinuousOn (fun τ => (Q τ : E →L[ℝ] E)) (Icc 0 1))
include hP hQ

/-- A border of one operator read in varying isomorphisms is transported with the sign one. -/
theorem transportSign_push_const {D : W →L[ℝ] E} (hD : IsFredholm D) {b : Border W E}
    (hb : b.IsFraming D ⊤ ⊤ (boundedForms W)) :
    IsBanachTransport (fun τ => conjOperator (P τ) (Q τ) D) (conjBorder (P 0) (Q 0) b)
      (conjBorder (P 1) (Q 1) b) 1 := by
  choose ℓ hℓ using hb.2.1
  exact (banachRealisation W E).transportSign_of_varying
    (Lt := fun τ => conjOperator (P τ) (Q τ) D)
    (ψ := fun τ j => Q τ (b.ψ j)) (Q := fun τ u i => b.Q ((P τ).symm u) i) (M := fun _ => b.M)
    (eψ := fun τ j => Q τ (b.ψ j)) (ℓ := fun τ i => (ℓ i).comp ((P τ).symm : W →L[ℝ] W))
    (fun _ _ => banachRealisation_realises _)
    (fun τ _ => (FloerAnalysis.isFredholm_equiv_comp hD (P τ).symm (Q τ)).1)
    (hQ.clm_comp (continuousOn_const.clm_comp hP))
    (fun τ _ => (isFraming_conjBorder (P τ) (Q τ)).2 hb)
    (fun τ _ j _ => rfl)
    (continuousOn_pi.2 fun j => hQ.clm_apply continuousOn_const)
    (fun τ _ i u => (congrFun (hℓ i) _).symm)
    (continuousOn_pi.2 fun i => continuousOn_const.clm_comp hP) continuousOn_const

/-- **Transport in varying frames.** -/
theorem transportSign_push_family {D : ℝ → W →L[ℝ] E}
    (hD : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (D τ)) (hDc : ContinuousOn D (Icc 0 1))
    {b b' : Border W E} (hb : b.IsFraming (D 0) ⊤ ⊤ (boundedForms W))
    (hb' : b'.IsFraming (D 1) ⊤ ⊤ (boundedForms W)) {σ : ℤ} (hσ : IsBanachTransport D b b' σ) :
    IsBanachTransport (fun τ => conjOperator (P τ) (Q τ) (D τ)) (conjBorder (P 0) (Q 0) b)
      (conjBorder (P 1) (Q 1) b') σ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set L : ℝ × ℝ → W →L[ℝ] E := fun z => conjOperator (P (z.2 * z.1)) (Q (z.2 * z.1)) (D z.1)
  have hm : MapsTo (fun z : ℝ × ℝ => z.2 * z.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun z hz => ⟨mul_nonneg hz.2.1 hz.1.1, mul_le_one₀ hz.2.2 hz.1.1 hz.1.2⟩
  have hLc : ContinuousOn L (Icc 0 1 ×ˢ Icc 0 1) :=
    (hQ.comp (by fun_prop) hm).clm_comp ((hDc.comp continuousOn_fst fun z hz => hz.1).clm_comp
      (hP.comp (by fun_prop) hm))
  have hLF : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsFredholm (L z) := fun z hz =>
    (FloerAnalysis.isFredholm_equiv_comp (hD _ hz.1) _ _).1
  obtain ⟨σ', hσ'⟩ := (banachRealisation W E).exists_transportSign
    (Dt := fun τ => ⇑(L (τ, 1))) (Lt := fun τ => L (τ, 1))
    (fun _ _ => banachRealisation_realises _) (fun τ hτ => hLF (τ, 1) ⟨hτ, h1⟩)
    (hLc.comp (f := fun τ : ℝ => (τ, (1 : ℝ))) (by fun_prop) fun τ hτ => ⟨hτ, h1⟩)
    (conjBorder (P 0) (Q 0) b) (conjBorder (P 1) (Q 1) b')
  have hi : IsBanachTransport (fun τ => L (τ, 0)) (conjBorder (P 0) (Q 0) b)
      (conjBorder (P 0) (Q 0) b') σ := by
    simp only [L, zero_mul]
    exact (conjBorderEquiv (P 0) (Q 0)).transportSign_push (fun _ _ _ _ => trivial) trivial
      (fun τ => conjOperator_intertwines (P 0) (Q 0) (D τ)) hσ
  have hl : IsBanachTransport (fun u => L (0, u)) (conjBorder (P 0) (Q 0) b)
      (conjBorder (P 0) (Q 0) b) 1 := by
    simp only [L, mul_zero]
    have := FarFloer.Taubes.transportSign_const (U0 := (⊤ : Submodule ℝ W))
      (T0 := (⊤ : Submodule ℝ E)) (isLinearMap_top (conjOperator (P 0) (Q 0) (D 0)))
      (b := conjBorder (P 0) (Q 0) b) ((isFraming_conjBorder (P 0) (Q 0)).2 hb)
    rwa [relSign_self_top ((isFraming_conjBorder (P 0) (Q 0)).2 hb)] at this
  have hr : IsBanachTransport (fun u => L (1, u)) (conjBorder (P 0) (Q 0) b')
      (conjBorder (P 1) (Q 1) b') 1 := by
    simp only [L, mul_one]
    exact transportSign_push_const hP hQ (hD 1 h1) hb'
  have key := transportSign_square hLF hLc
    (f := conjBorder (P 0) (Q 0) b) (g := conjBorder (P 0) (Q 0) b')
    (b := conjBorder (P 0) (Q 0) b) (b' := conjBorder (P 1) (Q 1) b')
    (by simpa [L] using (isFraming_conjBorder (P 0) (Q 0)).2 hb)
    (by simpa [L] using (isFraming_conjBorder (P 0) (Q 0)).2 hb')
    (by simpa [L] using (isFraming_conjBorder (P 0) (Q 0)).2 hb)
    (by simpa [L] using (isFraming_conjBorder (P 1) (Q 1)).2 hb')
    hl hσ' hi hr
  rw [one_mul, mul_one] at key
  rw [← key]
  simp only [L, one_mul] at hσ'
  exact hσ'

end FloerTheory.RectangleSigns

end
