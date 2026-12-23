/-
A Dehn twist that fixes a point of the moduli space and moves a tangent vector there.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Tangent
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HandleTwist
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HandleRep

/-!
# Dehn twists with a unipotent differential

Let a representation of the surface group be trivial on the first curve of a handle.  The Dehn twist
that multiplies the second generator of the handle by the first fixes it.  Its differential is not
the identity: it takes a velocity `v` of the first generator to `v + w`, where `w` is the same
velocity of the second generator, and it fixes `w`.

## Main result

* `FurtherProofs.HitchinFlatness.exists_twist_eq_add`
-/

open FurtherTheory.Faithful FlatConnection Matrix QuantumRep.SUn
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace FurtherProofs.HitchinFlatness

variable {g n : ℕ} {d : ZMod n} {ρ : IrreducibleRep g n d} {i : Fin g}

/-- Velocities on a handle on which the first generator acts trivially and the second fixes them are
those of a cocycle. -/
theorem exists_handleCocycle (h0 : adjointAction ρ (FreeGroup.of (i, 0)) = 1)
    {X : Fin 2 → skewTraceFree n} (hX : ∀ k, adjointAction ρ (FreeGroup.of (i, 1)) (X k) = X k) :
    ∃ c : ρ.tangentCocycles, ∀ x, cocycleValue c (FreeGroup.of x) =
      if x.1 = i then X x.2 else 0 := by
  obtain ⟨c, hc⟩ := exists_tangentCocycle ρ
    (fun j => if j = i then X 0 else 0, fun j => if j = i then X 1 else 0) (by
    simp only [Goldman.relatorDifferential, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      have ha : adjointAction ρ (handleA j) = 1 := h0
      have ha' : adjointAction ρ (handleA j)⁻¹ = 1 := by
        have h := (adjointAction ρ).map_mul (handleA j) (handleA j)⁻¹
        rwa [mul_inv_cancel, map_one, ha, one_mul, eq_comm] at h
      have hb : ∀ k, adjointAction ρ (handleB j) (X k) = X k := hX
      simp [commutatorElement_def, map_mul, ha, ha', hb, ← mul_assoc]
    · simp [hj])
  refine ⟨c, fun x => ?_⟩
  obtain ⟨j, k⟩ := x
  fin_cases k
  · exact (hc j).1
  · exact (hc j).2

/-- The differential of a mapping class that fixes a representation, on cocycles. -/
theorem dPrecomp_tangentMap (Q : QuantumModuli g n d)
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL : letI := Q.charted; IsTangentMap ρ L) {α : SurfaceGroupExtension.centreAut g}
    (hα : precompRep α ρ = ρ) {c c' : ρ.tangentCocycles}
    {f : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2)}
    (hf : ∀ x, α.1 (PresentedGroup.mk _ (FreeGroup.map some (FreeGroup.of x))) =
      PresentedGroup.mk _ (FreeGroup.map some (f x)))
    (hc : ∀ x, c'.1 (FreeGroup.of x) = c.1 (f x)) :
    dPrecomp Q α ρ.toModuli (L c) = L c' := by
  let := Q.charted
  let := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  obtain ⟨γ, hγ, h0, hv⟩ := exists_curve ρ c
  have h1 : (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin (moduliDim g n))) = L c :=
    (hL.mfderiv_eq γ hγ h0).trans (congrArg L (Subtype.ext hv))
  have h2 := hL.mfderiv_eq (fun t => precompRep α (γ t)) (isSmoothRepCurve_precompRep hγ α)
    ((congrArg (precompRep α) h0).trans hα)
  have h3 := mfderiv_precompModuli h0
    ((IsModuliAtlas.contMDiff_precompModuli Q.smooth_iff hg α).mdifferentiable (by simp) _)
    ((IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg
      (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp))
  rw [← h1]
  refine h3.trans (h2.trans (congrArg L (tangentCocycles_ext fun x => ?_)))
  rw [hc, ← hv]
  exact velocity_precompRep (hf x).symm γ

/-- **A Dehn twist with a unipotent differential.** -/
theorem exists_twist_eq_add (Q : QuantumModuli g n d) (h0 : tuple ρ (i, 0) = 1)
    {X : skewTraceFree n} (hX : adjointAction ρ (FreeGroup.of (i, 1)) X = X) (hne : X ≠ 0) :
    ∃ α : SurfaceGroupExtension.centreAut g, precompModuli α ρ.toModuli = ρ.toModuli ∧
      ∃ v w, w ≠ 0 ∧ dPrecomp Q α ρ.toModuli v = v + w ∧ dPrecomp Q α ρ.toModuli w = w := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff
    (two_pos.trans_le Q.two_le_genus) ρ
  obtain ⟨α, hα, -⟩ := exists_handleTwist i 1
  have hA : ρ.holonomy (FreeGroup.of (i, 0)) = 1 := by
    rw [← values_tuple, values, h0]
    rfl
  have hA' : adjointAction ρ (FreeGroup.of (i, 0)) = 1 := LinearMap.ext fun Y => Subtype.ext (by
    show ρ.holonomy _ * Y.1 * star (ρ.holonomy _) = Y.1
    rw [hA, one_mul, star_one, mul_one])
  have hαρ : precompRep α ρ = ρ := irreducibleRep_ext fun x => by
    rw [holonomy_precompRep (hα x).symm]
    by_cases hx : x = (i, 1)
    · subst hx
      rw [Function.update_self, ρ.holonomy_mul]
      exact (congrArg _ hA).trans (mul_one _)
    · rw [Function.update_of_ne hx]
  obtain ⟨v, hv⟩ := exists_handleCocycle hA' (X := ![X, 0]) fun k => by
    fin_cases k
    · exact hX
    · exact map_zero _
  obtain ⟨w, hw⟩ := exists_handleCocycle hA' (X := ![0, X]) fun k => by
    fin_cases k
    · exact map_zero _
    · exact hX
  have hi : ∀ x : Fin g × Fin 2, x ≠ (i, 1) → x.1 = i → x = (i, 0) := fun x h h' => by
    obtain ⟨j, k⟩ := x
    obtain rfl : j = i := h'
    fin_cases k
    · rfl
    · exact absurd rfl h
  have hw0 : ∀ x, x ≠ (i, 1) → cocycleValue w (FreeGroup.of x) = 0 := fun x hx => by
    rw [hw]
    split_ifs with h
    · rw [hi x hx h]
      rfl
    · rfl
  have h2 : (1 + 1 : Fin 2) = 0 := rfl
  have hmul : ∀ c : ρ.tangentCocycles, cocycleValue c (FreeGroup.of (i, 1) * FreeGroup.of (i, 0)) =
      cocycleValue c (FreeGroup.of (i, 1)) +
        adjointAction ρ (FreeGroup.of (i, 1)) (cocycleValue c (FreeGroup.of (i, 0))) := fun c =>
    cocycleValue_mul c _ _
  refine ⟨α, congrArg IrreducibleRep.toModuli hαρ, L v, L w, fun hL0 => hne ?_, ?_, ?_⟩
  · obtain ⟨Y, hY, hY0, hwY⟩ := (hL.eq_zero_iff w).1 hL0
    have h1 : X = ⟨Y, hY, hY0⟩ - adjointAction ρ (FreeGroup.of (i, 1)) ⟨Y, hY, hY0⟩ := by
      have h2 := hw (i, 1)
      simp only [if_pos] at h2
      exact h2.symm.trans (Subtype.ext (hwY _))
    refine eq_zero_of_skewTraceForm_self ?_
    nth_rewrite 1 [h1]
    rw [map_sub, LinearMap.sub_apply]
    nth_rewrite 2 [← hX]
    rw [skewTraceForm_adjointAction, sub_self]
  · rw [← map_add]
    refine dPrecomp_tangentMap Q hL hαρ hα fun x => ?_
    by_cases hx : x = (i, 1)
    · subst hx
      rw [Function.update_self, h2]
      show (cocycleValue v (FreeGroup.of (i, 1)) + cocycleValue w (FreeGroup.of (i, 1))).1 =
        (cocycleValue v (FreeGroup.of (i, 1) * FreeGroup.of (i, 0))).1
      rw [hmul, hw, hv (i, 0)]
      simp [hX]
    · rw [Function.update_of_ne hx]
      exact congrArg Subtype.val ((congrArg (cocycleValue v _ + ·) (hw0 x hx)).trans (add_zero _))
  · refine dPrecomp_tangentMap Q hL hαρ hα fun x => ?_
    by_cases hx : x = (i, 1)
    · subst hx
      rw [Function.update_self, h2]
      show (cocycleValue w (FreeGroup.of (i, 1))).1 =
        (cocycleValue w (FreeGroup.of (i, 1) * FreeGroup.of (i, 0))).1
      rw [hmul, hw0 (i, 0) (by simp), map_zero, add_zero]
    · rw [Function.update_of_ne hx]

end FurtherProofs.HitchinFlatness
