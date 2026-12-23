import Canon.Lemmas.CobordismSingularities.ConeSpace
import Canon.Lemmas.FurtherNotions.SingularManifold.Basic

/-!
# The space glued from cut-open strata is the space of a configuration

For a configuration of strata, as the points of a member of a tuple are, the quotient `GluedSpace`
of the cut-open strata is the glued space of `Canon.Lemmas.CobordismSingularities.ConeSpace`, in
which every class has a chosen point off the walls.  So it is Hausdorff.

## Main results

* `CobordismSingularities.GluedSpace.homeoSpace h`: the comparison.
* `CobordismSingularities.GluedSpace.t2Space`: the glued space is Hausdorff.
-/

open HigherBord Topology

namespace CobordismSingularities.GluedSpace

variable {n k l : ℕ} {P : Fin (k + 1) → Set (TotalInf n l)}
  {B : Set ((Fin n → ℝ) × ExtSimplex l)} (h : ConeSpace.IsConfiguration P B)

/-- The space glued from cut-open strata is the glued space of the configuration. -/
noncomputable def homeoSpace : GluedSpace P ≃ₜ ConeSpace.Space h k where
  toFun := Quot.lift (fun x => ConeSpace.glue h ⟨⟨x.1, Nat.le_of_lt_succ x.1.isLt⟩, x.2⟩) (by
    rintro _ _ ⟨hj, x, y, h0, hy⟩
    have e := ConeSpace.glue_step h (c := k) ⟨⟨_, Nat.le_of_lt_succ (Fin.isLt _)⟩, x⟩ _ hj
      (Fin.isLt _) h0
    rw [← e]
    exact congrArg (ConeSpace.glue h) (Sigma.ext rfl (heq_of_eq (Subtype.ext hy.symm))))
  invFun a := mk a.idx ⟨a.point, a.mem⟩
  left_inv := by
    rintro ⟨j, x⟩
    refine (ConeSpace.eq_comp_glue h (fun a : ConeSpace.Pieces P k => (mk a.1.1 a.2 : GluedSpace P))
      (fun a i hij hic h0 => ?_) ⟨⟨j, Nat.le_of_lt_succ j.isLt⟩, x⟩).symm
    exact Quot.sound (.mk hij _ _ h0 rfl)
  right_inv a := ConeSpace.glue_repr h a
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_sigma fun j => ?_)
    exact (ConeSpace.isQuotientMap_glue h).continuous.comp
      (continuous_sigmaMk (i := (⟨j, Nat.le_of_lt_succ j.isLt⟩ : {j : Fin (k + 1) // (j : ℕ) ≤ k}))
        (σ := fun j : {j : Fin (k + 1) // (j : ℕ) ≤ k} => P j.1))
  continuous_invFun := by
    refine (ConeSpace.continuous_iff h).2 fun j => ?_
    have hc : Continuous fun x : P j.1 => (mk j.1 x : GluedSpace P) :=
      continuous_quot_mk.comp continuous_sigmaMk
    refine hc.congr fun x => ?_
    exact ConeSpace.eq_comp_glue h (fun a : ConeSpace.Pieces P k => (mk a.1.1 a.2 : GluedSpace P))
      (fun a i hij hic h0 => Quot.sound (.mk hij _ _ h0 rfl)) ⟨j, x⟩

/-- A point of a cut-open stratum goes to its class. -/
theorem homeoSpace_mk (j : Fin (k + 1)) (x : P j) :
    homeoSpace h (mk j x) = ConeSpace.glue h ⟨⟨j, Nat.le_of_lt_succ j.isLt⟩, x⟩ :=
  rfl

include h in
/-- The space glued from the strata of a configuration is Hausdorff. -/
theorem t2Space : T2Space (GluedSpace P) :=
  have := ConeSpace.t2Space h (c := k)
  (homeoSpace h).isEmbedding.t2Space

end CobordismSingularities.GluedSpace
