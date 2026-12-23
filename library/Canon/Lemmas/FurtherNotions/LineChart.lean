/-
Charts of the line given by homeomorphisms.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian
import Canon.Geometry.Orbifold.Topological

/-!
# Homeomorphisms as charts of the line

The line, reduced by the trivial group, is the line. A homeomorphism of the line, such as the cube
or its inverse, is an orbifold chart of this space in the topological sense.

## Main results

* `FurtherNotions.ReducedAtlas.exists_homeomorph_cube`: the cube.
* `FurtherNotions.ReducedAtlas.exists_embedding_reducedLine`: the reduced space.
* `FurtherNotions.ReducedAtlas.exists_lineChart`: the chart of a homeomorphism and a finite group.
-/

open TopologicalSpace TopologicalOrbifold

noncomputable section

namespace FurtherNotions.ReducedAtlas

open LieGroup

/-- The cube is a homeomorphism of the line. -/
theorem exists_homeomorph_cube : ∃ e : ℝ ≃ₜ ℝ, ∀ x, e x = x ^ 3 := by
  have hs : Function.Surjective fun x : ℝ => x ^ 3 := fun y =>
    mem_range_of_exists_le_of_exists_ge (continuous_pow 3)
      ⟨-(|y| + 1), by nlinarith [abs_nonneg y, neg_abs_le y, pow_nonneg (abs_nonneg y) 3]⟩
      ⟨|y| + 1, by nlinarith [abs_nonneg y, le_abs_self y, pow_nonneg (abs_nonneg y) 3]⟩
  have hm : StrictMono fun x : ℝ => x ^ 3 := Odd.strictMono_pow (by decide)
  exact ⟨(hm.orderIsoOfSurjective _ hs).toHomeomorph, fun x => rfl⟩

/-- The line reduced by the trivial group is the line. -/
theorem exists_embedding_reducedLine : ∃ red : reducedSpace (fun _ : ℝ => PUnit.unit) 1 → ℝ,
    Continuous red ∧ Function.Injective red ∧ ∀ p, red (Quotient.mk _ p) = p.1 :=
  ⟨Quotient.lift (fun p => p.1) fun p q h => by
      obtain ⟨g, hg⟩ := h
      exact (hg.symm :),
    continuous_quot_lift _ continuous_subtype_val, fun p q => Quotient.inductionOn₂ p q fun _ _ h =>
      congrArg (Quotient.mk _) (Subtype.ext h), fun _ => rfl⟩

/-- The line reduced by the trivial group has a chart, in the topological sense, that covers it by a
given homeomorphism and whose group is a given finite group, acting trivially. -/
theorem exists_lineChart (e : ℝ ≃ₜ ℝ) (Γ : Type) [Group Γ] [Finite Γ] :
    ∃ c : Chart 1 (reducedSpace (fun _ : ℝ => PUnit.unit) 1), c.domain = ⊤ ∧
      Nonempty (c.Γ ≃* Γ) ∧ ∀ w, c.proj w = Quotient.mk _ ⟨e (w.1 0), rfl⟩ := by
  obtain ⟨red, hred, -, hred'⟩ := exists_embedding_reducedLine
  let root (x : ℝ) : EuclideanSpace ℝ (Fin 1) := e.symm x • EuclideanSpace.single 0 1
  have hroot : ∀ x, root x 0 = e.symm x := fun x => by simp [root]
  let cover (v : EuclideanSpace ℝ (Fin 1)) : reducedSpace (fun _ : ℝ => PUnit.unit) 1 :=
    Quotient.mk _ ⟨e (v 0), rfl⟩
  have hcover : Continuous cover := continuous_quotient_mk'.comp
    ((e.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).subtype_mk _)
  have hroot' : Continuous root := e.symm.continuous.smul continuous_const
  let act : MulAction Γ (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) :=
    { smul := fun _ v => v, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let c : Chart 1 (reducedSpace (fun _ : ℝ => PUnit.unit) 1) :=
    { domain := ⊤
      Γ := Γ
      cover := ⊤
      mulAction := act
      continuousConstSMul := @ContinuousConstSMul.mk _ _ _ act.toSMul fun _ => continuous_id
      φ :=
        { toFun := fun q => Quotient.mk _ ⟨root (red q.1), trivial⟩
          invFun := Quotient.lift (fun v => ⟨cover v.1, trivial⟩) fun v w h => by
            obtain ⟨g, hg⟩ := h
            rw [show v = w from hg.symm]
          left_inv := by
            rintro ⟨q, -⟩
            induction q using Quotient.ind with | _ p => ?_
            refine Subtype.ext (congrArg (Quotient.mk _) (Subtype.ext ?_))
            show e (root (red (Quotient.mk _ p)) 0) = p.1
            rw [hred', hroot, e.apply_symm_apply]
          right_inv := fun q => Quotient.inductionOn q fun v => by
            refine congrArg (Quotient.mk _) (Subtype.ext ?_)
            show root (red (cover v.1)) = v.1
            ext i
            rw [hred', Subsingleton.elim i 0, hroot, e.symm_apply_apply]
          continuous_toFun := continuous_quotient_mk'.comp
            ((hroot'.comp (hred.comp continuous_subtype_val)).subtype_mk _)
          continuous_invFun := continuous_quot_lift _
            ((hcover.comp continuous_subtype_val).subtype_mk _) } }
  exact ⟨c, rfl, ⟨MulEquiv.refl Γ⟩, fun w => rfl⟩

end FurtherNotions.ReducedAtlas

end
