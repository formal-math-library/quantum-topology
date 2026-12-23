/-
The signs of constant connections over an orbifold, from the two-form of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.ConstantSign
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CylinderFormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TrajectoryOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitCounts

/-!
# Signs of constant connections

A critical connection of a slice is a solution on the cylinder which does not depend on the time.
Its sign is one for coherent signs over the cylinder.  If these signs come from a one-form on the
slice, then the signs which belong to its two-form on the cylinder agree with them at the constant
connections.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.sgn_constant`
-/

open scoped Manifold Quaternion
open Set MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm bordered corner corner_bordered hull
  isInvertible_bordered pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open FurtherProofs.Orbifold.LongNeck (bothLabels bothSigns)

variable {N : SliceDatum (𝓡 3)} (b : {b // N.term.IsCritical b})

/-- The critical connection `b` at both ends. -/
private def both (k : Fin 1 ⊕ Fin 1) :
    {b // (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).term.IsCritical b} :=
  k.rec (fun _ => b) fun _ => b

private theorem constant_mem_near : (pathForm fun _ => b.1) ∈ N.cylinder.near (both b) :=
  ⟨_, 0, b.2.1.path.isConnection_pathForm, .refl _ _,
    Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl⟩

/-- The constant connection, as a field with its limits. -/
private abbrev constantField :
    N.frame.cylinder.FieldSpace {z : Unit × _ | z.2 ∈ N.cylinder.withLimits fun k => ⟦both b k⟧} :=
  ⟨((), pathForm fun _ => b.1), N.cylinder.near_subset _ (constant_mem_near b)⟩

/-- The linearised problem at the constant connection. -/
private def constantOperator :
    N.bundle.cylinder.imaginaryForms.jets × (Fin (Module.finrank ℝ Unit) → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin (Module.finrank ℝ Unit) → ℝ) :=
  bordered (((N.family Unit).problem fun _ _ => ()).linearization ((), pathForm fun _ => b.1))

private theorem constantOperator_spec (hb : ∀ v, N.term.hessian b.2.1 v = 0 → v = 0) :
    corner (constantOperator b) = N.operator (pathForm fun _ => b.1) ∧
      (constantOperator b).IsInvertible := by
  obtain ⟨D, hD, hi⟩ := isRegular_constant (C := fun _ _ => ()) b.2 hb ()
  exact ⟨(corner_bordered _).trans ((congrArg (fun L : Unit × N.bundle.cylinder.imaginaryForms.jets
    →L[ℝ] Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × Unit =>
      .fst ℝ _ Unit ∘L L ∘L .inr ℝ Unit _) hD.linearization_eq).trans
        (hD.fieldOperator_eq (isField_constant b.2.1)).symm),
    isInvertible_bordered (hD.linearization_eq ▸ hi)⟩

variable {o o₀ : N.Signs}

/-- The sign of the constant connection, from the linearised problem. -/
private theorem sgn_eq : (o (limits ⟦b⟧ ⟦b⟧)).sgn ((), pathForm fun _ => b.1)
    (((N.family Unit).problem fun _ _ => ()).linearization ((), pathForm fun _ => b.1)) =
      (o fun k => ⟦both b k⟧).sign (constantField b) (constantOperator b) := by
  have h1 {x} (hx : x = fun k => ⟦both b k⟧) : (o x).sgn ((), pathForm fun _ => b.1)
      (((N.family Unit).problem fun _ _ => ()).linearization ((), pathForm fun _ => b.1)) =
        (o fun k => ⟦both b k⟧).sign (constantField b) (constantOperator b) := by
    subst hx
    exact dif_pos (constantField b).2
  exact h1 (funext (Sum.rec (fun _ => rfl) fun _ => rfl))

/-- The linearised equation has the critical connection as limits. -/
private theorem operator_constant_mem_lines : N.operator (pathForm fun _ => b.1) ∈
    N.lines 1 (N.term.limitTerm b.2.1) (N.term.limitTerm b.2.1) :=
  ⟨.const ℝ _, tendsto_const_nhds, tendsto_const_nhds,
    operator_eq_line b.2.1.path (isField_constant b.2.1) fun _ => rfl⟩

private theorem operator_mem_labelClass {v : ∀ k, (Sum.elim (fun _ : Fin 1 => N)
    (fun _ : Fin 1 => N) k : SliceDatum (𝓡 3)).UnitForm} : N.operator (pathForm fun _ => b.1) ∈
      N.cylinder.labelClass (fun k => (.inl (both b k) : Label (v k))) 1 := by
  have hP := N.isCylindrical_family Unit
  have hm : hP.metricAt () = 1 := (MetricFrame.Metric.mk.injEq ..).mpr rfl
  have h1 := hP.operator_mem_labelClass (v := v) (l := ()) (isField_constant b.2.1)
    (constant_mem_near b)
  rwa [hm] at h1

variable {D : N.NormalSigns} {r : Fin 1 ⊕ Fin 1 → ℕ}

private theorem sign_eq_of_isOrientedBy (hN : N.term.IsRegular)
    (ho : N.cylinder.IsOrientedBy (bothSigns (fun _ => D) fun _ => D) r D.unitForm.twoForm o) :
    (o fun k => ⟦both b k⟧).sign (constantField b) (constantOperator b) =
      D.signs (.inl b) (.inl b) (constantOperator b) := by
  obtain ⟨hc, hi⟩ := constantOperator_spec b (hN b.1 b.2)
  obtain ⟨σ', hσ', h1⟩ := ho
  obtain ⟨σ, hσ, h2⟩ := D.exists_areFormSigns hN r
  have h3 := h1 () 1 rfl (both b) (isField_constant b.2.1) (constant_mem_near b) _ hc hi
  have h4 := hσ.isMultiple hσ' (Sum.rec (fun _ => hN) fun _ => hN) (fun k => .inl (both b k)) 1 _
    (mem_of_eq_of_mem hc (operator_mem_labelClass b)) hi
  have h5 := h2 (.inl b) (.inl b) _ (mem_of_eq_of_mem hc (operator_constant_mem_lines b)) hi
  have h6 : bothLabels (fun _ => .inl b) (fun _ => .inl b) = fun k => (.inl (both b k) :
      Label ((bothSigns (fun _ : Fin 1 => D) fun _ : Fin 1 => D) k).unitForm) :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  rw [h6] at h5
  exact h3.symm.trans (h4.trans ((one_mul _).trans (h5.trans (one_mul _))))

/-- **The sign of a constant connection** is one if the signs belong to the two-form of the
cylinder. -/
theorem NormalSigns.sgn_constant {d : N.CriticalClass → ZMod 2} (hN : N.term.IsRegular)
    (h : N.IsCoherent d o₀)
    (hD : ∀ x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N)
      (fun _ : Fin 1 => N) j).term.IsCritical B},
      ((N.cylinder.nearSigns o₀ univ x).comap (continuous_subtype_val
        (p := fun y => N.bundle.cylinder.theory.IsField y.1.2))).IsGivenBy
          (fun _ => hull (N.lines 1 (N.term.limitTerm (x (.inl 0)).2.1)
            (N.term.limitTerm (x (.inr 0)).2.1)))
          fun _ => D.signs (.inl (x (.inr 0))) (.inl (x (.inl 0))))
    (ho : N.cylinder.IsOrientedBy (bothSigns (fun _ => D) fun _ => D) r D.unitForm.twoForm o) :
    (o (limits ⟦b⟧ ⟦b⟧)).sgn ((), pathForm fun _ => b.1)
      (((N.family Unit).problem fun _ _ => ()).linearization ((), pathForm fun _ => b.1)) = 1 := by
  obtain ⟨hc, hi⟩ := constantOperator_spec b (hN b.1 b.2)
  have h1 := (hD (both b)).sign_eq (y := ⟨⟨((), pathForm fun _ => b.1), mem_univ _,
    constant_mem_near b⟩, isField_constant b.2.1⟩) hc hi
  exact (sgn_eq b).trans ((sign_eq_of_isOrientedBy b hN ho).trans (h1.symm.trans
    ((sgn_eq b).symm.trans (h.sgn_constant b (hN b.1 b.2)))))

end FurtherProofs.Orbifold.SliceDatum
