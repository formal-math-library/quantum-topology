/-
The torsion of a cellular cochain complex does not depend on the orientations of the cells.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.CellMatrix
import Canon.Lemmas.Torsion.Milnor.Basic

/-!
# Orientations of the cells

Other orientations of the lifted cells change the basis of the cellular cochains with coefficients
in a representation by signs.  So Milnor's torsion, up to the sign, does not depend on them.

## Main result

* `EquivariantCochains.isMilnorTorsion_faceBasis_iff`
-/

open AlgebraicTopology Topology.CWComplex Topology.RelCWComplex Gauge.IsReidemeisterTorsion

noncomputable section

namespace Topology.CWComplex.FundamentalFamily

universe u w

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]

/-- The orientations are the signs of the chains of the lifted cells. -/
theorem cellularBasis_eq_units_smul (f : FundamentalFamily p) (hp : IsQuotientCoveringMap p G)
    (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (n : ℕ) (i : cell (Set.univ : Set X) n) :
    f.cellularBasis hp o n i = o n i • f.cellularBasis hp (fun _ _ => 1) n i := by
  have _ := hp.toContinuousConstSMul
  have h : ∀ o : ∀ n, cell (Set.univ : Set X) n → ℤˣ, f.cellularBasis hp o n i =
      o n i • equivariantCellClass ℤ (Set.univ : Set X) G (fun g _ => hp.map_smul g) n
        (f.lift n i) := fun o => Module.Basis.mk_apply _ _ i
  rw [h, h, one_smul]

end Topology.CWComplex.FundamentalFamily

namespace EquivariantCochains

variable {X E : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] {Γ : Type} [Group Γ]
  [MulAction Γ E] {p : E → X} (hp : IsQuotientCoveringMap p Γ) {T : TriangulationB X}
  {V : Type} [AddCommGroup V] [Module ℝ V] {r : ℕ} (α : Representation ℝ Γ V)
  (v : Module.Basis (Fin r) ℝ V) (f : @FundamentalFamily E X _ _ T.cwComplex p)

/-- **The orientations of the cells do not matter.**  The torsion of the cellular cochain complex is
the same in the basis given by lifts of the cells and any orientations and in the basis of the
lifted simplices. -/
theorem isMilnorTorsion_faceBasis_iff {κ : ℕ → Type} :
    letI := T.cwComplex
    ∀ (o : ∀ q, cell (Set.univ : Set X) q → ℤˣ)
      (h : ∀ q, Module.Basis (κ q) ℝ ((complex α (coveringCellularChainComplex hp)).homology q))
      (t : ℝ),
      Torsion.IsMilnorTorsion _ (faceBasis hp α v f) h t ↔ Torsion.IsMilnorTorsion _
        (fun q => basis α ((f.cellularBasis hp o q).reindex Equiv.ulift) v) h t := by
  let _ := T.cwComplex
  intro o h t
  let b := fun q => (f.cellularBasis hp (fun _ _ => 1) q).reindex (cellEquivFace T q)
  let b' : ∀ q, Module.Basis (T.Simplex q) (MonoidAlgebra ℤ Γ)
      ((coveringCellularChainComplex hp).X q) :=
    fun q => (f.cellularBasis hp o q).reindex Equiv.ulift
  let ε : ∀ q, Face (faces T) q ≃ T.Simplex q := fun q => faceEquivSimplex T q
  have hε : ∀ q i, b' q (ε q i) = o q ⟨ε q i⟩ • b q i := fun q i =>
    (Module.Basis.reindex_apply _ _ _).trans ((f.cellularBasis_eq_units_smul hp o q ⟨ε q i⟩).trans
      (congrArg (o q ⟨ε q i⟩ • ·) (Module.Basis.reindex_apply (f.cellularBasis hp (fun _ _ => 1) q)
        (cellEquivFace T q) i).symm))
  constructor
  · intro ht
    exact ht.of_abs_det_eq_one (fun q => (ε q).prodCongr (Equiv.refl _)) fun q =>
      abs_det_basis v (ε q) (fun i => o q ⟨ε q i⟩) (hε q)
  · intro ht
    refine ht.of_abs_det_eq_one (fun q => (ε q).symm.prodCongr (Equiv.refl _)) fun q =>
      abs_det_basis v (ε q).symm (fun i => o q ⟨i⟩) fun i => ?_
    have h1 := hε q ((ε q).symm i)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, smul_smul, Int.units_mul_self, one_smul]

end EquivariantCochains
