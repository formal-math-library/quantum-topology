/-
The double as a quasi-Hamiltonian space of two copies of the group.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.FusionProduct
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Double
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Product

/-!
# The double `D(G)` with the action of `G × G`

The pair `(g₁, g₂)` sends `(a, b)` to `(g₁ a g₂⁻¹, g₂ b g₁⁻¹)`. With the two-form of the double and
the moment map `(a b, a⁻¹ b⁻¹)` this is a quasi-Hamiltonian space of `G × G`.

## Main results

* `LieGroup.doubleForm_toBilin`: the two-form in the Maurer–Cartan coordinates.
* `LieGroup.isQuasiHamiltonian_doubleForm`.
-/

open Set Function
open scoped Manifold ContDiff

universe u

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G)

/-- The action `(g₁, g₂) • (a, b) = (g₁ a g₂⁻¹, g₂ b g₁⁻¹)` of `G × G` on `G × G`. -/
@[reducible]
def doublePairAction (G : Type u) [Group G] : MulAction (G × G) (G × G) where
  smul g p := (g.1 * p.1 * g.2⁻¹, g.2 * p.2 * g.1⁻¹)
  one_smul p := show ((1 : G) * p.1 * (1 : G)⁻¹, (1 : G) * p.2 * (1 : G)⁻¹) = p by simp
  mul_smul g h p := show ((g.1 * h.1) * p.1 * (g.2 * h.2)⁻¹, (g.2 * h.2) * p.2 * (g.1 * h.1)⁻¹) =
    (g.1 * (h.1 * p.1 * h.2⁻¹) * g.2⁻¹, g.2 * (h.2 * p.2 * h.1⁻¹) * g.1⁻¹) by simp [mul_assoc]

/-- The two-form of the double on two vectors, in the Maurer–Cartan coordinates of the factors. -/
theorem doubleForm_toBilin (x : G × G) (u w : TangentSpace (I.prod I) x) :
    (m.doubleForm x).toBilin u w =
      2⁻¹ * (m.bilin (momentDeriv I (I.prod I) Prod.fst x u)
          (adjointEquiv I x.2 (momentDeriv I (I.prod I) Prod.snd x w)) -
        m.bilin (momentDeriv I (I.prod I) Prod.fst x w)
          (adjointEquiv I x.2 (momentDeriv I (I.prod I) Prod.snd x u)) +
        (m.bilin (adjointEquiv I x.1 (momentDeriv I (I.prod I) Prod.fst x u))
            (momentDeriv I (I.prod I) Prod.snd x w) -
          m.bilin (adjointEquiv I x.1 (momentDeriv I (I.prod I) Prod.fst x w))
            (momentDeriv I (I.prod I) Prod.snd x u))) := by
  show m.doubleForm x ![u, w] = _
  simp only [OrthogonalStructure.doubleForm, Pi.smul_apply, Pi.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_one, OrthogonalStructure.formCLM_apply,
    pullback_leftMaurerCartan_eq_momentDeriv, pullback_rightMaurerCartan_eq_adjointEquiv,
    smul_eq_mul]
  ring

/-- The two-form of the double as an iterated fusion of the zero form. -/
theorem doubleForm_eq_fusionForm : m.doubleForm =
    m.fusionForm (I.prod I) (m.fusionForm (I.prod I) 0 Prod.fst Prod.snd)
      (fun p => p.1⁻¹) (fun p => p.2⁻¹) := by
  refine eq_of_toBilin_eq fun x u w => ?_
  have hI : ∀ (g : G) (z : E), adjointEquiv I g⁻¹ z = (adjointEquiv I g).symm z := fun g z => rfl
  rw [doubleForm_toBilin, fusionForm_toBilin, fusionForm_toBilin]
  simp only [momentDeriv_inv (mdifferentiableAt_fst (I := I) (I' := I) (x := x)),
    momentDeriv_inv (mdifferentiableAt_snd (I := I) (I' := I) (x := x)), hI, map_neg,
    LinearEquiv.symm_apply_apply, LinearMap.neg_apply, neg_neg]
  show _ = (0 : ℝ) + _ + _
  ring

variable [I.Boundaryless]

/-- **The double.** `G × G` with the action `(g₁, g₂) • (a, b) = (g₁ a g₂⁻¹, g₂ b g₁⁻¹)`, the
two-form of the double and the moment map `(a b, a⁻¹ b⁻¹)` is a quasi-Hamiltonian space. -/
theorem isQuasiHamiltonian_doubleForm (hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    letI := doublePairAction G
    IsQuasiHamiltonian (I.prod I) (m.prod m) m.doubleForm
      (fun p : G × G => (p.1 * p.2, p.1⁻¹ * p.2⁻¹)) := by
  let _ : MulAction (G × G) (G × G) := doublePairAction G
  let _ : SMul (G × G) (G × G) := MulAction.toSemigroupAction.toSMul
  have h₁ : ContMDiff (I.prod I) I ∞ (Prod.fst : G × G → G) := contMDiff_fst
  have h₂ : ContMDiff (I.prod I) I ∞ (Prod.snd : G × G → G) := contMDiff_snd
  have hd₁ := h₁.mdifferentiable (n := ∞) (by simp)
  have hd₂ := h₂.mdifferentiable (n := ∞) (by simp)
  have hf₁ : ContMDiff (I.prod I) I ∞ fun p : G × G => p.1 * p.2 := h₁.mul h₂
  have hf₂ : ContMDiff (I.prod I) I ∞ fun p : G × G => p.1⁻¹ * p.2⁻¹ := h₁.inv.mul h₂.inv
  have hI : ∀ (g : G) (z : E), adjointEquiv I g⁻¹ z = (adjointEquiv I g).symm z := fun g z => rfl
  have hA : ∀ (g h : G) (z : E), adjointEquiv I (g * h) z =
      adjointEquiv I g (adjointEquiv I h z) := fun g h z => adjointRep_mul g h z
  have hsmul : ContMDiffSMul (I.prod I) (I.prod I) ∞ (G × G) (G × G) := by
    have hg : ContMDiff ((I.prod I).prod (I.prod I)) (I.prod I) ∞
        (Prod.fst : (G × G) × (G × G) → G × G) := contMDiff_fst
    have hp : ContMDiff ((I.prod I).prod (I.prod I)) (I.prod I) ∞
        (Prod.snd : (G × G) × (G × G) → G × G) := contMDiff_snd
    exact ⟨(((h₁.comp hg).mul (h₁.comp hp)).mul (h₂.comp hg).inv).prodMk
      (((h₂.comp hg).mul (h₂.comp hp)).mul (h₁.comp hg).inv)⟩
  have hs₀ := isSmoothForm_fusionForm m (Manifold.isSmoothForm_zero (I := I.prod I)) h₁ h₂
  have hs : Manifold.IsSmoothForm (I.prod I) m.doubleForm := by
    rw [doubleForm_eq_fusionForm]
    exact isSmoothForm_fusionForm m hs₀ h₁.inv h₂.inv
  have hd : Manifold.extDeriv (I.prod I) m.doubleForm =
      -Manifold.pullback (I.prod I) (I.prod I) (fun p : G × G => (p.1 * p.2, p.1⁻¹ * p.2⁻¹))
        (m.prod m).cartanThreeForm := by
    have h0 : Manifold.extDeriv (I.prod I)
        (0 : (p : G × G) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ) = 0 := by
      have h := Manifold.extDeriv_smul (I := I.prod I) (0 : ℝ)
        (0 : (p : G × G) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ)
      simpa using h
    have hi₁ : ContMDiff (I.prod I) I ∞ fun p : G × G => p.1⁻¹ := h₁.inv
    have hi₂ : ContMDiff (I.prod I) I ∞ fun p : G × G => p.2⁻¹ := h₂.inv
    rw [doubleForm_eq_fusionForm,
      pullback_cartanThreeForm_prodMk m m (hf₁.mdifferentiable (by simp))
        (hf₂.mdifferentiable (by simp)),
      extDeriv_fusionForm m hs₀ hi₁ hi₂,
      extDeriv_fusionForm m Manifold.isSmoothForm_zero h₁ h₂, h0,
      pullback_cartanThreeForm_inv m hd₁, pullback_cartanThreeForm_inv m hd₂]
    abel
  have hinv : ∀ g : G × G, Manifold.pullback (I.prod I) (I.prod I)
      (fun p : G × G => g • p) m.doubleForm = m.doubleForm := fun g => by
    refine eq_of_toBilin_eq fun x u w => ?_
    have hf : MDifferentiableAt (I.prod I) (I.prod I) (fun p : G × G => g • p) x :=
      mdifferentiableAt_const_smul (I.prod I) g x
    have hL : ∀ (k l : G) (Φ : G × G → G), MDifferentiableAt (I.prod I) I Φ x →
        ∀ v, momentDeriv I (I.prod I) (fun p => k * Φ p * l⁻¹) x v =
          adjointEquiv I l (momentDeriv I (I.prod I) Φ x v) := fun k l Φ hΦ v => by
      have hk : MDifferentiableAt (I.prod I) I (fun p => k * Φ p) x :=
        (mdifferentiableAt_const_mul k _).comp x hΦ
      rw [momentDeriv_mul hk mdifferentiableAt_const, momentDeriv_mul mdifferentiableAt_const hΦ,
        momentDeriv_const, momentDeriv_const, map_zero, zero_add, add_zero,
        adjointEquiv_symm_apply, inv_inv]
      rfl
    have hα : ∀ v, momentDeriv I (I.prod I) Prod.fst (g • x)
        (mfderiv (I.prod I) (I.prod I) (fun p : G × G => g • p) x v) =
          adjointEquiv I g.2 (momentDeriv I (I.prod I) Prod.fst x v) := fun v => by
      rw [← momentDeriv_comp (hd₁ _) hf]
      exact hL g.1 g.2 Prod.fst (hd₁ x) v
    have hβ : ∀ v, momentDeriv I (I.prod I) Prod.snd (g • x)
        (mfderiv (I.prod I) (I.prod I) (fun p : G × G => g • p) x v) =
          adjointEquiv I g.1 (momentDeriv I (I.prod I) Prod.snd x v) := fun v => by
      rw [← momentDeriv_comp (hd₂ _) hf]
      exact hL g.2 g.1 Prod.snd (hd₂ x) v
    rw [pullback_toBilin, doubleForm_toBilin, doubleForm_toBilin, hα, hα, hβ, hβ]
    have e₁ : ∀ z : E, adjointEquiv I (g • x).1 (adjointEquiv I g.2 z) =
        adjointEquiv I g.1 (adjointEquiv I x.1 z) := fun z => by
      rw [← hA, ← hA]
      exact congrArg (fun k : G => adjointEquiv I k z) (inv_mul_cancel_right (g.1 * x.1) g.2)
    have e₂ : ∀ z : E, adjointEquiv I (g • x).2 (adjointEquiv I g.1 z) =
        adjointEquiv I g.2 (adjointEquiv I x.2 z) := fun z => by
      rw [← hA, ← hA]
      exact congrArg (fun k : G => adjointEquiv I k z) (inv_mul_cancel_right (g.2 * x.2) g.1)
    simp only [e₁, e₂, m.bilin_adjointEquiv]
  have hone : ∀ ξ : E × E,
      momentDeriv I (I.prod I) (Prod.fst : G × G → G) 1 ξ = ξ.1 ∧
        momentDeriv I (I.prod I) (Prod.snd : G × G → G) 1 ξ = ξ.2 := fun ξ => by
    have e : ∀ z : E, @id E (mfderiv I I (fun h : G => (1 : G)⁻¹ * h) 1 z) = z := fun z => by
      rw [show (fun h : G => (1 : G)⁻¹ * h) = id from funext fun h => by simp, mfderiv_id]
      rfl
    constructor
    · simp only [momentDeriv, mfderiv_fst]
      exact e ξ.1
    · simp only [momentDeriv, mfderiv_snd]
      exact e ξ.2
  have key : ∀ x : G × G,
      (∀ (ξ : E × E) (w : TangentSpace (I.prod I) x),
        (m.doubleForm x).toBilin (infinitesimalAt (G := G × G) (I.prod I) (I.prod I) x ξ) w =
          2⁻¹ * (m.prod m).bilin ξ
            (momentDeriv (I.prod I) (I.prod I) (fun p : G × G => (p.1 * p.2, p.1⁻¹ * p.2⁻¹)) x w +
              adjointEquiv (I.prod I) (x.1 * x.2, x.1⁻¹ * x.2⁻¹)
                (momentDeriv (I.prod I) (I.prod I)
                  (fun p : G × G => (p.1 * p.2, p.1⁻¹ * p.2⁻¹)) x w))) ∧
      ∀ u, (∀ w, (m.doubleForm x).toBilin u w = 0) →
        momentDeriv (I.prod I) (I.prod I) (fun p : G × G => (p.1 * p.2, p.1⁻¹ * p.2⁻¹)) x u = 0 →
          u = 0 := fun x => by
    let P := adjointEquiv I x.1
    let Q := adjointEquiv I x.2
    have ha : ∀ u, momentDeriv (I.prod I) (I.prod I)
        (fun p : G × G => (p.1 * p.2, p.1⁻¹ * p.2⁻¹)) x u =
        (Q.symm (momentDeriv I (I.prod I) Prod.fst x u) + momentDeriv I (I.prod I) Prod.snd x u,
          -Q (P (momentDeriv I (I.prod I) Prod.fst x u)) -
            Q (momentDeriv I (I.prod I) Prod.snd x u)) := fun u => by
      rw [momentDeriv_prodMk ((hf₁ x).mdifferentiableAt (by simp))
        ((hf₂ x).mdifferentiableAt (by simp)), momentDeriv_mul (hd₁ x) (hd₂ x),
        momentDeriv_mul ((h₁.inv x).mdifferentiableAt (by simp))
          ((h₂.inv x).mdifferentiableAt (by simp)), momentDeriv_inv (hd₁ x),
        momentDeriv_inv (hd₂ x)]
      refine congrArg (Prod.mk _) ?_
      show (adjointEquiv I x.2⁻¹).symm (-P _) + -Q _ = _
      rw [map_neg, ← sub_eq_add_neg]
      exact congrArg (fun z : E => -z - _) (congrArg (fun k : G => adjointRep I k _) (inv_inv _))
    have hv : ∀ ξ : E × E,
        momentDeriv I (I.prod I) Prod.fst x
            (infinitesimalAt (G := G × G) (I.prod I) (I.prod I) x ξ) = P.symm ξ.1 - ξ.2 ∧
          momentDeriv I (I.prod I) Prod.snd x
            (infinitesimalAt (G := G × G) (I.prod I) (I.prod I) x ξ) = Q.symm ξ.2 - ξ.1 :=
      fun ξ => by
        have ho : MDifferentiableAt (I.prod I) (I.prod I) (fun k : G × G => k • x) 1 :=
          mdifferentiableAt_orbitMap x 1
        have h1 : MDifferentiableAt (I.prod I) I (Prod.fst : G × G → G) 1 := hd₁ 1
        have h2 : MDifferentiableAt (I.prod I) I (Prod.snd : G × G → G) 1 := hd₂ 1
        have hm₁ : MDifferentiableAt (I.prod I) I (fun k : G × G => k.1 * x.1) 1 :=
          (mdifferentiableAt_mul_const x.1 _).comp 1 h1
        have hm₂ : MDifferentiableAt (I.prod I) I (fun k : G × G => k.2 * x.2) 1 :=
          (mdifferentiableAt_mul_const x.2 _).comp 1 h2
        have hz : ∀ z : E, (adjointEquiv I ((1 : G × G).1)⁻¹).symm z = z ∧
            (adjointEquiv I ((1 : G × G).2)⁻¹).symm z = z ∧
            adjointEquiv I (1 : G) z = z := fun z => by
          have e : adjointEquiv I (1 : G) z = z := by
            show adjointRep I (1 : G) z = z
            unfold adjointRep
            rw [show (fun b : G => 1 * b * (1 : G)⁻¹) = id from funext fun b => by simp, mfderiv_id]
            rfl
          exact ⟨(congrArg (fun k : G => adjointRep I k z) (inv_inv 1)).trans e,
            (congrArg (fun k : G => adjointRep I k z) (inv_inv 1)).trans e, e⟩
        constructor
        · have hc := momentDeriv_comp (Φ := (Prod.fst : G × G → G))
            (f := fun k : G × G => k • x) (x := (1 : G × G)) (hd₁ _) ho ξ
          rw [one_smul] at hc
          refine hc.symm.trans ?_
          show momentDeriv I (I.prod I) (fun k : G × G => k.1 * x.1 * k.2⁻¹) 1 ξ = _
          refine (momentDeriv_mul (Φ := fun k : G × G => k.1 * x.1)
            (Ψ := fun k : G × G => (k.2)⁻¹) hm₁ ((h₂.inv 1).mdifferentiableAt (by simp))
            ξ).trans ?_
          erw [momentDeriv_mul h1 mdifferentiableAt_const, momentDeriv_inv h2, momentDeriv_const,
            add_zero, (hone ξ).1, (hone ξ).2, sub_eq_add_neg]
          exact congrArg₂ (fun a b : E => a + b) ((hz _).2.1)
            (congrArg Neg.neg ((hz ξ.2).2.2))
        · have hc := momentDeriv_comp (Φ := (Prod.snd : G × G → G))
            (f := fun k : G × G => k • x) (x := (1 : G × G)) (hd₂ _) ho ξ
          rw [one_smul] at hc
          refine hc.symm.trans ?_
          show momentDeriv I (I.prod I) (fun k : G × G => k.2 * x.2 * k.1⁻¹) 1 ξ = _
          refine (momentDeriv_mul (Φ := fun k : G × G => k.2 * x.2)
            (Ψ := fun k : G × G => (k.1)⁻¹) hm₂ ((h₁.inv 1).mdifferentiableAt (by simp))
            ξ).trans ?_
          erw [momentDeriv_mul h2 mdifferentiableAt_const, momentDeriv_inv h1, momentDeriv_const,
            add_zero, (hone ξ).1, (hone ξ).2, sub_eq_add_neg]
          exact congrArg₂ (fun a b : E => a + b) ((hz _).1)
            (congrArg Neg.neg ((hz ξ.1).2.2))
    refine ⟨fun ξ w => ?_, fun u hu hau => ?_⟩
    · rw [doubleForm_toBilin, (hv ξ).1, (hv ξ).2, ha, adjointEquiv_prod, hA, hA, hI, hI]
      rw [OrthogonalStructure.bilin_prod]
      have k₁ := QuasiHamiltonian.double_moment_fst (B := m.bilin) m.bilin_comm
        (m.bilin_adjointEquiv x.1) (m.bilin_adjointEquiv x.2) ξ.1
        (momentDeriv I (I.prod I) Prod.fst x w) (momentDeriv I (I.prod I) Prod.snd x w)
      have k₂ := QuasiHamiltonian.double_moment_snd (B := m.bilin) m.bilin_comm
        (m.bilin_adjointEquiv x.1) (m.bilin_adjointEquiv x.2) ξ.2
        (momentDeriv I (I.prod I) Prod.fst x w) (momentDeriv I (I.prod I) Prod.snd x w)
      simp only [map_sub, map_neg, map_add, LinearMap.sub_apply, LinearMap.neg_apply,
        Prod.fst_add, Prod.snd_add] at k₁ k₂ ⊢
      linear_combination k₁ + k₂
    · rw [ha] at hau
      have e₁ : Q.symm (momentDeriv I (I.prod I) Prod.fst x u) +
          momentDeriv I (I.prod I) Prod.snd x u = 0 := congrArg Prod.fst hau
      have e₂ : -Q (P (momentDeriv I (I.prod I) Prod.fst x u)) -
          Q (momentDeriv I (I.prod I) Prod.snd x u) = 0 := congrArg Prod.snd hau
      obtain ⟨t, ht⟩ := (bijective_momentDeriv_fst_snd (I := I) x).2
        (0, Q.symm (momentDeriv I (I.prod I) Prod.fst x u) +
          P (momentDeriv I (I.prod I) Prod.fst x u))
      have t₁ : momentDeriv I (I.prod I) Prod.fst x t = 0 := congrArg Prod.fst ht
      have t₂ : momentDeriv I (I.prod I) Prod.snd x t =
          Q.symm (momentDeriv I (I.prod I) Prod.fst x u) +
            P (momentDeriv I (I.prod I) Prod.fst x u) := congrArg Prod.snd ht
      have h := hu t
      rw [doubleForm_toBilin, t₁, t₂] at h
      simp only [map_zero, LinearMap.zero_apply, sub_zero, mul_eq_zero, inv_eq_zero,
        OfNat.ofNat_ne_zero, false_or] at h
      rw [QuasiHamiltonian.isometry_apply_right (m.bilin_adjointEquiv x.2)] at h
      have e₃ : Q.symm (momentDeriv I (I.prod I) Prod.fst x u) +
          P (momentDeriv I (I.prod I) Prod.fst x u) = 0 := m.bilin_eq_zero hm _ (by
        simp only [map_add, LinearMap.add_apply] at h ⊢
        linarith)
      have hβ : momentDeriv I (I.prod I) Prod.snd x u =
          P (momentDeriv I (I.prod I) Prod.fst x u) := by
        have := e₁.trans e₃.symm
        exact add_left_cancel this
      rw [hβ, ← neg_add', neg_eq_zero, ← two_smul ℝ, smul_eq_zero] at e₂
      have hα : momentDeriv I (I.prod I) Prod.fst x u = 0 := by
        simpa using e₂.resolve_left two_ne_zero
      refine (bijective_momentDeriv_fst_snd (I := I) x).1 ?_
      show (_, _) = _
      rw [hα, hβ, hα, map_zero]
      simp
  refine isQuasiHamiltonian_of_disjoint (m.prod_pos m hm hm) hsmul hs (hf₁.prodMk hf₂)
    (fun g p => ?_) hinv hd (fun x => (key x).1) fun x => (key x).2
  show (g.1 * p.1 * g.2⁻¹ * (g.2 * p.2 * g.1⁻¹),
    (g.1 * p.1 * g.2⁻¹)⁻¹ * (g.2 * p.2 * g.1⁻¹)⁻¹) = _
  refine Prod.ext ?_ ?_ <;> simp [mul_assoc]

end LieGroup

end
