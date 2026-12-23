/-
The generators of the Floer complex of a link with an arc that orientations of paths give.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.Floer

/-!
# The generators of the Floer complex

A class `β` of critical points with an orientation of the paths from the base point to `β` gives an
element of the Floer complex, a generator of the summand `ℤΛ(β)`.

## Main definition

* `SingularInstanton.FloerChain.ofOrientation`: the generator.

## Main results

* `SingularInstanton.FloerChain.bijOn_path_orientation`: **the two-element set `Λ(β)`.**
* `SingularInstanton.FloerChain.exists_basis_ofOrientation`: **the chain group `⨁ ℤΛ(β)`.**
* `SingularInstanton.FloerChain.floerDifferential_ofOrientation`: **the differential.**
-/

open scoped Quaternion
open Metric (sphere)

noncomputable section

namespace SingularInstanton

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- **The generator `κ` of the summand `ℤΛ(β)`** of the Floer complex, for a class `β` of critical
points with an orientation `κ` of the paths from the base point to `β`. -/
def FloerChain.ofOrientation (a : AuxData Γ M) (J : TangentField Γ.link)
    (x : a.tame.OrientedClass J) : FloerChain a J :=
  (exists_equiv_pathOrientations a J).choose.symm (QuotientAddGroup.mk (Finsupp.single x 1))

variable {a : AuxData Γ M} {J : TangentField Γ.link}

/-- Framings of the base point and of a critical point that give the orientation. -/
theorem FloerChain.ofOrientation_eq_mk (x : a.tame.OrientedClass J)
    (p : Generator Γ.complement a.tame.metric M a.tame.perturbation
      (unitField a.tame.metric J.toFun) a.tame.basepoint) (hp : p.1.1 ∈ x.1.1)
    (h : (x.2.path ⟨p.1.1, hp⟩).HasEnds J p.1.2.1 p.1.2.2 1) :
    ofOrientation a J x = QuotientAddGroup.mk (Finsupp.single p 1) := by
  have h1 := ((exists_equiv_pathOrientations a J).choose_spec.1 p).2 x hp h
  exact (AddEquiv.symm_apply_eq _).2 h1.symm

/-- The two orientations of a class have different signs, which are those of the orientations of the
paths to one connection. -/
private theorem exists_sign (a : AuxData Γ M) (J : TangentField Γ.link) :
    ∃ (S : a.tame.OrientedClass J → ℤ) (t : (B : Form) → a.tame.PathOrientation a.tame.basepoint B →
        ℤ), (∀ x, IsUnit (S x)) ∧
      (∀ x (B : x.1.1), S x = t B (x.2.path B)) ∧
      (∀ (β : a.tame.criticalClasses) (κ κ' : a.tame.ClassOrientation J β),
        S ⟨β, κ⟩ = S ⟨β, κ'⟩ → κ = κ') ∧
      (∀ (β : a.tame.criticalClasses) {s : ℤ}, IsUnit s → ∃ κ, S ⟨β, κ⟩ = s) ∧
      ∀ B ∈ criticalSet Γ.complement a.tame.metric M a.tame.perturbation,
        (∀ κ, IsUnit (t B κ)) ∧ Function.Injective (t B) := by
  by_cases h : (criticalSet Γ.complement a.tame.metric M a.tame.perturbation).Nonempty
  · obtain ⟨C, _, cls, σ₀, σ, ε, m, t, hO, hm, ht⟩ :=
      AuxData.exists_isCountedBy_areEndSigns (FurtherNotions.InstantonSigns.isTame_tame a) h J
    obtain ⟨S, h1, h2, h3, h4⟩ := hO.exists_sign_orientedClass ht
    exact ⟨S, t, h1, h2, h3, h4, fun B hB => ⟨(ht B hB).isUnit, (ht B hB).injective⟩⟩
  · have h1 (β : a.tame.criticalClasses) : False := β.2.elim fun B hB => h ⟨B, hB.1⟩
    exact ⟨1, 1, fun x => (h1 x.1).elim, fun x => (h1 x.1).elim, fun β => (h1 β).elim,
      fun β => (h1 β).elim, fun B hB => (h ⟨B, hB⟩).elim⟩

/-- **The two elements of `Λ(β)`** are the two orientations of the determinant line of the operator
of a path `A` from the base point to a connection `B` of the class `β`. -/
theorem FloerChain.bijOn_path_orientation {β : a.tame.criticalClasses} (B : β.1)
    (A : a.tame.paths a.tame.basepoint B) :
    Set.BijOn (fun κ : a.tame.ClassOrientation J β => (κ.path B).orientation A) Set.univ
      ((cylinderData Γ.complement a.tame.metric).orientations
        (linearizedOperator Γ.complement a.tame.metric a.tame.perturbation A)) := by
  obtain ⟨S, t, -, h2, h3, h4, h5⟩ := exists_sign a J
  have hB : B.1 ∈ criticalSet Γ.complement a.tame.metric M a.tame.perturbation := by
    obtain ⟨B', -, e⟩ := β.2
    exact (e.superset B.2).2.1
  obtain ⟨R, P, hP⟩ := AuxData.exists_arePathSigns (FurtherNotions.InstantonSigns.isTame_tame a) J
    (B := fun i : Bool => i.rec a.tame.basepoint B.1)
    (Bool.forall_bool.2 ⟨a.tame.isAdmissible.2.2.2.2.2.2, hB.1⟩)
  have h6 : Function.Bijective fun κ : a.tame.ClassOrientation J β => κ.path B := by
    refine ⟨fun κ κ' e => h3 β κ κ' ?_, fun κ₀ => ?_⟩
    · exact (h2 ⟨β, κ⟩ B).trans ((congrArg (t B) e).trans (h2 ⟨β, κ'⟩ B).symm)
    · obtain ⟨κ, hκ⟩ := h4 β ((h5 B hB).1 κ₀)
      exact ⟨κ, (h5 B hB).2 ((h2 ⟨β, κ⟩ B).symm.trans hκ)⟩
  exact (hP.bijOn_orientation (i := false) (j := true) A).comp (Set.bijOn_univ.2 h6)

/-- **The Floer complex is the group `⨁ ℤΛ(β)`**: orientations of the paths from the base point to
the classes `β` of critical points, one for each, are a basis, and the other orientation of a class
gives the negative. -/
theorem FloerChain.exists_basis_ofOrientation (κ : ∀ β, a.tame.ClassOrientation J β) :
    ∃ b : Module.Basis a.tame.criticalClasses ℤ (FloerChain a J), ∀ β,
      b β = ofOrientation a J ⟨β, κ β⟩ ∧ ∀ κ' ≠ κ β, ofOrientation a J ⟨β, κ'⟩ = -b β := by
  obtain ⟨S, -, h1, -, h2, h3, -⟩ := exists_sign a J
  obtain ⟨e, he⟩ := AuxData.exists_equiv_pathChain (E := .refl a.tame.criticalClasses)
    (S := fun x => S x * S ⟨x.1, κ x.1⟩) (fun x => (h1 x).mul (h1 _))
    (fun β κ₁ κ₂ h => h2 β κ₁ κ₂ ((h1 _).mul_left_injective h)) fun β s hs => by
      obtain ⟨κ', hκ'⟩ := h3 β (hs.mul (h1 ⟨β, κ β⟩))
      exact ⟨κ', by rw [hκ', mul_assoc, Int.isUnit_mul_self (h1 _), mul_one]⟩
  let f : FloerChain a J ≃+ (a.tame.criticalClasses →₀ ℤ) :=
    (exists_equiv_pathOrientations a J).choose.trans e
  have h4 (β : a.tame.criticalClasses) :
      f.symm (Finsupp.single β 1) = ofOrientation a J ⟨β, κ β⟩ := by
    have h5 : e (QuotientAddGroup.mk (Finsupp.single ⟨β, κ β⟩ 1)) = Finsupp.single β 1 :=
      (he ⟨β, κ β⟩).trans (congrArg _ (Int.isUnit_mul_self (h1 _)))
    exact (AddEquiv.symm_apply_eq f).2
      (h5.symm.trans (congrArg e (AddEquiv.apply_symm_apply _ _).symm))
  refine ⟨.ofRepr f.toIntLinearEquiv, fun β => ⟨h4 β, fun κ' h => ?_⟩⟩
  have h5 : (QuotientAddGroup.mk (Finsupp.single ⟨β, κ'⟩ 1) : a.tame.PathChain J) +
      QuotientAddGroup.mk (Finsupp.single ⟨β, κ β⟩ 1) = 0 := by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.subset_closure ⟨β, κ', κ β, h, rfl⟩
  exact (eq_neg_of_add_eq_zero_left ((map_add _ _ _).symm.trans
    ((congrArg _ h5).trans (map_zero _)))).trans (congrArg _ (h4 β).symm)

variable (x : a.tame.OrientedClass J)

/-- **The differential** is the sum over the trajectories `A` of index one: with its orientation `κ`
by the translations of time, `A` carries an orientation of the class where it starts to the product
with `κ`. -/
theorem FloerChain.floerDifferential_ofOrientation :
    ∃ T : Finset (_ × a.tame.OrientedClass J),
      floerDifferential a J (ofOrientation a J x) = ∑ y ∈ T, ofOrientation a J y.2 ∧
      ∀ y, y ∈ T ↔ ∃ (B : x.1.1) (C : y.2.1.1) (A : a.tame.paths B C)
        (κ : a.tame.PathOrientation B C), y.1 = trajectoryOrbit Γ.complement A ∧
          IsFlowLine Γ.complement a.tame.metric M a.tame.perturbation B C A ∧
          κ.IsTranslation A ∧ κ.IsProduct (x.2.path B) (y.2.2.path C) 1 := by
  obtain ⟨T, hT, h⟩ := (exists_equiv_pathOrientations a J).choose_spec.2 x
  have h1 := ((AddEquiv.symm_apply_eq _).2 h.symm).symm
  exact ⟨T, h1.trans (map_sum _ _ _), hT⟩

end SingularInstanton
