/-
Singly based diagrams joined to the Clifford diagram have normalised copies of the hat complex.
-/
import Canon.Lemmas.FloerAnalysis.BP.Assembly
import Canon.Lemmas.FloerAnalysis.INV.Chain
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.CliffordGrading

/-!
# Normalised copies

A filtered diagram with one basepoint whose diagram is joined by admissible moves to the Clifford
diagram, which has one generator, has for generic paths copies of its hat complex, one of them
with homology `F₂` in degree zero and zero elsewhere, and all of them are shifts of that one.
This is the start of the induction on pairs of basepoints.

## Main results

* `FloerAnalysis.BP.exists_hasTensorForm_zero`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open GridConcordance _root_.HeegaardFloer

/-- The complex with one generator of degree and level zero on a given one-point type. -/
def pointComplex (G : Type) [Finite G] : FilteredComplex where
  Generator := G
  finite_generator := inferInstance
  maslov _ := 0
  level _ := 0
  d := 0
  d_comp_d := by simp
  maslov_of_mem_support x y hy := by simp at hy
  level_le_of_mem_support x y hy := by simp at hy

/-- A complex on one generator of degree zero has homology `F₂` in degree zero alone. -/
theorem degreeHomology_pointComplex (G : Type) [Finite G] [Unique G] :
    Nonempty (degreeHomology (pointComplex G) 0 ≃ₗ[ZMod 2] ZMod 2) ∧
      ∀ e, e ≠ 0 → Subsingleton (degreeHomology (pointComplex G) e) := by
  have hd : (pointComplex G).d = 0 := rfl
  have htop : (pointComplex G).grading 0 = ⊤ :=
    eq_top_iff.2 fun v _ => (Finsupp.mem_supported _ v).2 fun x _ => rfl
  have hbot : ∀ e, e ≠ 0 → (pointComplex G).grading e = ⊥ := fun e he =>
    eq_bot_iff.2 fun v hv => by
      refine (Submodule.mem_bot _).2 (Finsupp.support_eq_empty.1
        (Finset.eq_empty_of_forall_notMem fun x hx => he ?_))
      exact ((Finsupp.mem_supported _ v).1 hv hx).symm
  refine ⟨?_, fun e he => Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun v _ => ?_)⟩
  · exact ⟨(Submodule.quotEquivOfEqBot _ (by simp [hd])).trans
      ((LinearEquiv.ofEq _ ⊤ (by simp [hd, htop])).trans (Submodule.topEquiv.trans
        (Finsupp.uniqueLinearEquiv (α := G) (ZMod 2) (ZMod 2) (default : G))))⟩
  · have hv : (v : (pointComplex G).Generator →₀ ZMod 2) = 0 :=
      (Submodule.mem_bot _).1 ((hbot e he).le v.2.1)
    simp [hv]

/-- **The start of the induction.**  A filtered diagram with one basepoint, joined to the Clifford
diagram by admissible moves of diagrams without further points, has the tensor form of exponent
zero for a complex with the homology of the three-sphere. -/
theorem exists_hasTensorForm_zero (I : MoveInputs) {D : PointedDiagram} {z : Finset D.Surface}
    (hD : IsFiltered ⟨D, z⟩) (hj : ClassesJoin D z)
    (hjoin : D.AreJoinedByAdmissibleMoves ∅ CliffordDiagram.diagram ∅) :
    ∃ C₁ : FilteredComplex, Nonempty (degreeHomology C₁ 0 ≃ₗ[ZMod 2] ZMod 2) ∧
      (∀ e, e ≠ 0 → Subsingleton (degreeHomology C₁ e)) ∧ HasTensorForm ⟨D, z⟩ C₁ 0 := by
  classical
  have hch := INV.reflTransGen_filteredStep ⟨D, ∅⟩ rfl hjoin.2
  have hP : IsFiltered ⟨D, ∅⟩ := INV.isFiltered_empty hD.1
  obtain ⟨data⟩ := I.nonempty_data D
  obtain ⟨data'⟩ := I.nonempty_data CliffordDiagram.diagram
  obtain ⟨Q, Q', hQ, hQ', he⟩ := (areEquivalentForAllData_of_joined I hP hch.2).2 data data'
  obtain ⟨B, B', hB, hB', hrefl⟩ := areEquivalentForAllData_refl I hD data data
  obtain ⟨J, hJQ, hJB⟩ := I.meet D data Q B' hQ hB'
  obtain ⟨J', hJ', -⟩ := I.meet _ data' Q' Q' hQ' hQ'
  have heq := he J J' hJQ hJ'
  -- the Clifford diagram has one generator, of degree zero
  set G := CliffordDiagram.diagram.Generator
  have hfin : Finite G := CliffordDiagram.diagram.finite_generator
  have := CliffordDiagram.subsingleton_generator
  obtain ⟨x₀⟩ := CliffordDiagram.nonempty_generator
  have : Unique G := { default := x₀, uniq := fun y => Subsingleton.elim y x₀ }
  have hrg := heq.1.2.1
  have hd0 : CliffordDiagram.diagram.hatDifferential J' = 0 := Finsupp.lhom_ext' fun x =>
    LinearMap.ext_ring <| Finsupp.ext fun y => by
      by_contra hy
      have := CliffordDiagram.eq_zero_of_hasDegreeDifference
        (hrg.deg_of_mem_support x y (Finsupp.mem_support_iff.2 hy))
      omega
  have hC' : IsHatComplex CliffordDiagram.diagram J' ∅ (pointComplex G) := by
    refine ⟨Equiv.refl G, fun x y m hm => ?_, fun x y φ c n _ _ => by simp [pointComplex],
      fun x y => ?_⟩
    · exact (sub_self (0 : ℤ)).trans (CliffordDiagram.eq_zero_of_hasDegreeDifference hm).symm
    · rw [hd0]; rfl
  have hjC : ClassesJoin CliffordDiagram.diagram ∅ := fun x y => by
    obtain rfl : x = y := Subsingleton.elim x y
    obtain ⟨φ, μ, nw, hμ, hw, -⟩ := hrg.deg_self x
    exact ⟨φ, nw 0, fun _ => 0, μ, fun i => by rw [Subsingleton.elim i 0]; exact hw 0,
      fun p hp => absurd hp (Finset.notMem_empty p), hμ⟩
  have hjD : ClassesJoin D ∅ := fun x y => by
    obtain ⟨φ, c, n, μ, hw, -, hμ⟩ := hj x y
    exact ⟨φ, c, n, μ, hw, fun p hp => absurd hp (Finset.notMem_empty p), hμ⟩
  obtain ⟨hu0, hune⟩ := degreeHomology_pointComplex G
  have hG : ¬ Subsingleton (degreeHomology (pointComplex G) 0) := fun _ => by
    have : Subsingleton (ZMod 2) := hu0.some.symm.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton (ZMod 2)
  obtain ⟨C, hC⟩ := exists_isHatComplex_of_areEquivalent heq hP.2 hjD hjC hC' ⟨0, hG⟩
  obtain ⟨m, a, hCm⟩ := exists_equivalent_shift_of_areEquivalent heq hP.2 hjD hjC hC hC'
  have hN := isHatComplex_shift hC (-m)
  have hNeq : (shift C (-m) 0).Equivalent (shift (pointComplex G) 0 a) := by
    have := (equivalent_shiftComplex hCm (-m) 0).trans (equivalent_shift_shift _ m a (-m) 0)
    rwa [add_neg_cancel, add_zero] at this
  have hiso : ∀ e, Nonempty (degreeHomology (shift C (-m) 0) e ≃ₗ[ZMod 2]
      degreeHomology (pointComplex G) e) := fun e => by
    obtain ⟨φ⟩ := nonempty_degreeHomology_equiv_of_equivalent hNeq e
    obtain ⟨χ⟩ := nonempty_degreeHomology_shift_equiv (pointComplex G) 0 a e
    rw [add_zero] at χ
    exact ⟨φ.trans χ⟩
  -- levels for the further points
  obtain ⟨e, hM, -, hd⟩ := hN
  obtain ⟨K, hK⟩ : ∃ K, B K := ⟨_, (I.meet D data B B hB hB).choose_spec.1⟩
  have hJJ := (hrefl K J hK hJB).symm
  obtain ⟨A, hA⟩ := (hJJ.2.1 hD.2).2.1
  obtain ⟨A', -, hAA⟩ := (hJJ.2.1 hD.2).2.2 A hA
  have hsupp : ∀ x y, y ∈ ((shift C (-m) 0).d (Finsupp.single x 1)).support →
      A (e y) ≤ A (e x) := fun x y hy =>
    hAA.1.level_le_of_mem_support (e x) (e y) (Finsupp.mem_support_iff.2 (by
      rw [← hd]; exact Finsupp.mem_support_iff.1 hy))
  let C₁ : FilteredComplex :=
    { Generator := (shift C (-m) 0).Generator
      finite_generator := (shift C (-m) 0).finite_generator
      maslov := (shift C (-m) 0).maslov
      level := A ∘ e
      d := (shift C (-m) 0).d
      d_comp_d := (shift C (-m) 0).d_comp_d
      maslov_of_mem_support := (shift C (-m) 0).maslov_of_mem_support
      level_le_of_mem_support := hsupp }
  have hC₁ : IsHatComplex D J z C₁ := by
    refine ⟨e, hM, ?_, hd⟩
    change D.IsLevel z ((A ∘ e) ∘ e.symm)
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have h0 : Nonempty (degreeHomology C₁ 0 ≃ₗ[ZMod 2] ZMod 2) := by
    obtain ⟨φ⟩ := hiso 0
    obtain ⟨χ⟩ := hu0
    exact ⟨φ.trans χ⟩
  have hne : ∀ e, e ≠ 0 → Subsingleton (degreeHomology C₁ e) := fun e he => by
    obtain ⟨φ⟩ := hiso e
    have := hune e he
    exact φ.toEquiv.subsingleton
  refine ⟨C₁, h0, hne, fun data₁ => ?_⟩
  obtain ⟨P, P', hP1, hP', heq'⟩ := areEquivalentForAllData_refl I hD data₁ data
  obtain ⟨J₁, hJ₁, hJ₁B⟩ := I.meet D data P' B hP' hB
  obtain ⟨S, hS, hdense, hmem⟩ := hP1
  refine ⟨S, hS, hdense, fun L hL => exists_and_forall_isShiftedPower
    ((heq' _ J₁ (hmem L hL) hJ₁).trans (hrefl J₁ J hJ₁B hJB))
    hD hj hj h0 hne hC₁ (isShiftedPower_zero (m := 0) (a := 0) ?_)⟩
  exact equivalent_of_entries (C := C₁) (C' := shift C₁ 0 0) (Equiv.refl C₁.Generator)
    (fun _ => add_zero _) (fun _ => add_zero _) fun _ _ => rfl

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
