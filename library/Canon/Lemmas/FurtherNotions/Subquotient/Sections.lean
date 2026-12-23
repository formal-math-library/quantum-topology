/-
Sections of all weights of subquotients that are direct summands.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientHom
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation
import Canon.Lemmas.FurtherNotions.Subquotient.Retraction

/-!
# Sections of all weights of subquotients that are direct summands

On an open the sum of the weights of the sheaf of a subquotient is the module of its sections modulo
those set to zero.  If the sections are a direct summand of the free module, the classes of the
members of a retraction that keeps weights generate it.

## Main definitions and results

* `FurtherNotions.SplitSubquotient.toTot`, with `toTot_of_isHomogeneous`, `exists_toTot_eq`,
  `toTot_eq_zero_iff`
-/

noncomputable section

namespace FurtherNotions.SplitSubquotient

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram Subquotient

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {ι : Type} [Fintype ι] {U : P}

variable (S : X.Subquotient ι) {g : ι → ι → X.ring U}

/-- The linear map of the free module to the sections of all weights that carries the basis vectors
to the classes of the members `g i`. -/
def toTot (hg : ∀ i, g i ∈ S.num U ∧ IsHomogeneous S.exp (S.exp i) (g i)) :
    (ι → X.ring U) →ₗ[X.ring U] Tot S.toModule U :=
  Fintype.linearCombination (X.ring U) fun i => totOf S.toModule U (S.exp i)
    (Submodule.Quotient.mk (p := S.weightZero ⟨U, S.exp i⟩) ⟨g i, hg i⟩)

variable {S} (hg : ∀ i, g i ∈ S.num U ∧ IsHomogeneous S.exp (S.exp i) (g i))
  (hgen : ∀ v ∈ S.num U, ∑ i, v i • g i = v)

include hgen in
/-- A vector of pure weight goes to its class. -/
theorem toTot_of_isHomogeneous {k : ℤ} {v : ι → X.ring U}
    (hv : v ∈ S.num U ∧ IsHomogeneous S.exp k v) :
    toTot S hg v =
      totOf S.toModule U k (Submodule.Quotient.mk (p := S.weightZero ⟨U, k⟩) ⟨v, hv⟩) := by
  have hi (i : ι) : v i ∈ X.piece U (k - S.exp i) := hv.2 i
  let f (i : ι) : (⟨U, S.exp i⟩ : X.Site) ⟶ ⟨U, k⟩ := Site.homMk le_rfl (hi i)
  rw [toTot, Fintype.linearCombination_apply]
  refine (Finset.sum_congr rfl fun i _ => smul_totOf (add_sub_cancel _ k) (hi i) _).trans ?_
  refine (map_sum (totOf S.toModule U k) _ _).symm.trans (congrArg _ ?_)
  refine (map_sum (S.weightZero ⟨U, k⟩).mkQ (fun i => ⟨act (f i) (g i), S.act_mem (f i) (hg i)⟩)
    _).symm.trans (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
  exact (Submodule.coe_sum _ _ _).trans
    ((Finset.sum_congr rfl fun i _ => act_homMk (hi i) (g i)).trans (hgen v hv.1))

include hgen in
/-- Every section is the image of a vector of the bundle. -/
theorem exists_toTot_eq (z : Tot S.toModule U) : ∃ v ∈ S.num U, toTot S hg v = z := by
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨v + w, add_mem hv hw, map_add _ _ _⟩
  | of k x =>
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨v.1, v.2.1, toTot_of_isHomogeneous hg hgen v.2⟩

include hgen in
/-- The vectors of the bundle that go to zero are those set to zero. -/
theorem toTot_eq_zero_iff (hS : S.IsQuasicoherent) (hle : S.den U ≤ S.num U) {v : ι → X.ring U}
    (hv : v ∈ S.num U) : toTot S hg v = 0 ↔ v ∈ S.den U := by
  have hn := le_span_of_generatedAbove hS.num U
  have hd := le_span_of_generatedAbove hS.den U
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let τ : Tot S.toModule U →ₗ[ℂ] (ι → X.ring U) ⧸ (S.den U).restrictScalars ℂ :=
      DirectSum.toModule ℂ ℤ _ fun k => (S.weightZero ⟨U, k⟩).liftQ
        (((S.den U).restrictScalars ℂ).mkQ ∘ₗ (S.weightPart ⟨U, k⟩).subtype) fun w hw =>
          (Submodule.Quotient.mk_eq_zero _).2 hw
    have key : τ (toTot S hg v) = Submodule.Quotient.mk v := by
      refine homogeneous_induction hn
        (motive := fun v => τ (toTot S hg v) = Submodule.Quotient.mk v)
        (fun k w hw hk => ?_) (fun v w hv hw => ?_) hv
      · rw [toTot_of_isHomogeneous hg hgen ⟨hw, hk⟩]
        exact DirectSum.toModule_lof _ _ _
      · rw [map_add, map_add, hv, hw]
        rfl
    rw [h, map_zero] at key
    exact (Submodule.Quotient.mk_eq_zero _).1 key.symm
  · refine homogeneous_induction hd (motive := fun v => toTot S hg v = 0) (fun k w hw hk => ?_)
      (fun v w hv hw => by rw [map_add, hv, hw, add_zero]) h
    rw [toTot_of_isHomogeneous hg hgen ⟨hle hw, hk⟩]
    exact (congrArg (totOf S.toModule U k) ((Submodule.Quotient.mk_eq_zero _).2 hw)).trans
      (map_zero _)

end FurtherNotions.SplitSubquotient

end
