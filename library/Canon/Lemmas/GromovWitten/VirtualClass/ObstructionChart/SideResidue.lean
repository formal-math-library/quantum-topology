/-
The residues at all vertices of a fixed map as a section of one orbibundle.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.SideBundle

/-!
# The residues at all vertices

The stable maps near a fixed map are given by vectors of the charts at its vertices for which the
residues vanish.  The residues at all vertices are a section of one orbibundle over the total space
of another one.  It respects the actions of the torus.

## Main definitions

* `GromovWitten.VertexChart.sideResidue`: the section.

## Main results

* `GromovWitten.VertexChart.sideResidue_mem_range_zero`: its zeros.
-/

open Set StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

/-- The number zero moves every vector to a zero vector. -/
theorem CurveBundle.zero_smul_mem_range {g n : ℕ} {ι : Type} {w : ι → ℕ} {V : CurveBundle g n w}
    (hw : ∀ i, 0 < w i) (x : V.Total) : (0 : ℂ) • x ∈ range V.zeroSection := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  obtain ⟨φ, hφ⟩ := V.exists_frame C
  rw [Total.smul_mk, Total.mk_mem_range_zeroSection]
  exact φ.map_eq_zero_iff.1 (funext fun i => by
    rw [hφ, zero_pow (hw i).ne', zero_mul, Pi.zero_apply])

namespace VertexChart

section

variable {g n m r : ℕ} (X : VertexChart g n m r) (hm : 0 < m) {x : X.bundle.Total}
  (hx : x ∈ range X.bundle.zeroSection)

include hx in
/-- The scalars fix the zero vectors. -/
theorem smul_eq_self (t : ℂ) : t • x = x := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  obtain rfl := CurveBundle.Total.mk_mem_range_zeroSection.1 hx
  rw [CurveBundle.Total.smul_mk, map_zero]

include hm hx

/-- The residues of a zero vector vanish. -/
theorem mem_zeros_of_mem_range : x ∈ X.zeros := by
  rw [← X.smul_eq_self hx 0]
  exact mem_of_eq_of_mem (s := range _) (X.residue_smul 0 x)
    (CurveBundle.zero_smul_mem_range (fun _ => Nat.mul_pos hm one_pos) _)

/-- All branch points of a zero vector are `0`. -/
theorem eq_zero_of_mem_branch {z : ℂ} (hz : z ∈ X.branch x) : z = 0 := by
  rw [← X.smul_eq_self hx 0, X.branch_smul x (X.mem_zeros_of_mem_range hm hx)] at hz
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hz
  rw [zero_pow hm.ne', zero_mul]

end

variable {a b m : ℕ} {g n r : Fin a ⊕ Fin b → ℕ} (X : ∀ v, VertexChart (g v) (n v) m (r v))
  (hg : ∀ v, 2 < 2 * g v + n v) (hm : 0 < m)

/-- The vectors of the charts at all vertices. -/
abbrev sideVectors :=
  CurveBundle.sides (fun v => (X v).bundle) (fun v => (X v).weight_pos) hg

/-- The action of the torus on these vectors. -/
abbrev sideVectorsAction : (sideVectors X hg).LinearAction :=
  CurveBundle.sidesAction (fun v => (X v).bundle) (fun v => (X v).weight_pos) hg

/-- The vectors of this orbibundle are the families of vectors. -/
abbrev sideVectorsTotal : (∀ v, (X v).bundle.Total) ≃ₜ (sideVectors X hg).Total :=
  CurveBundle.sidesTotal (fun v => (X v).bundle) (fun v => (X v).weight_pos) hg

/-- The linear forms on the differentials of the curves at all vertices. -/
abbrev sideForms :=
  CurveBundle.sides (fun v => (hodgeBundle (g v) (n v)).dual.power m)
    (fun _ _ => Nat.mul_pos hm one_pos) hg

/-- The action of the torus on these linear forms. -/
abbrev sideFormsAction : (sideForms hg hm).LinearAction :=
  CurveBundle.sidesAction (fun v => (hodgeBundle (g v) (n v)).dual.power m)
    (fun _ _ => Nat.mul_pos hm one_pos) hg

/-- The vectors of this orbibundle are the families of linear forms. -/
abbrev sideFormsTotal :
    (∀ v, ((hodgeBundle (g v) (n v)).dual.power m).Total) ≃ₜ (sideForms hg hm).Total :=
  CurveBundle.sidesTotal (fun v => (hodgeBundle (g v) (n v)).dual.power m)
    (fun _ _ => Nat.mul_pos hm one_pos) hg

/-- **The residues at all vertices.** -/
def sideResidue : C((sideVectors X hg).Total, (sideForms hg hm).Total) where
  toFun x := sideFormsTotal hg hm fun v => (X v).residue ((sideVectorsTotal X hg).symm x v)
  continuous_toFun := by fun_prop

theorem sideResidue_apply (y : ∀ v, (X v).bundle.Total) :
    sideResidue X hg hm (sideVectorsTotal X hg y) =
      sideFormsTotal hg hm fun v => (X v).residue (y v) :=
  congrArg (fun y : ∀ v, (X v).bundle.Total => sideFormsTotal hg hm fun v => (X v).residue (y v))
    ((sideVectorsTotal X hg).symm_apply_apply y)

/-- The zeros of this section. -/
theorem sideResidue_mem_range_zero {y : ∀ v, (X v).bundle.Total} :
    sideResidue X hg hm (sideVectorsTotal X hg y) ∈ range (sideForms hg hm).zero ↔
      ∀ v, y v ∈ (X v).zeros := by
  rw [sideResidue_apply]
  exact CurveBundle.sidesTotal_mem_range_zero ..

/-- It is a section. -/
theorem proj_sideResidue (x : (sideVectors X hg).Total) :
    (sideForms hg hm).proj (sideResidue X hg hm x) = (sideVectors X hg).proj x := by
  obtain ⟨y, rfl⟩ := (sideVectorsTotal X hg).surjective x
  rw [sideResidue_apply, CurveBundle.proj_sidesTotal, CurveBundle.proj_sidesTotal]
  exact congrArg (toSmallSides g n) (funext fun v => (X v).proj_residue (y v))

/-- It respects the actions of the torus. -/
theorem sideResidue_act (t : ℂˣ) (x : (sideVectors X hg).Total) :
    sideResidue X hg hm ((sideVectorsAction X hg).act t x) =
      (sideFormsAction hg hm).act t (sideResidue X hg hm x) := by
  obtain ⟨y, rfl⟩ := (sideVectorsTotal X hg).surjective x
  rw [CurveBundle.sidesAction_sidesTotal, sideResidue_apply, sideResidue_apply,
    CurveBundle.sidesAction_sidesTotal]
  exact congrArg (sideFormsTotal hg hm) (funext fun v => (X v).residue_smul _ (y v))

end VertexChart

end GromovWitten
