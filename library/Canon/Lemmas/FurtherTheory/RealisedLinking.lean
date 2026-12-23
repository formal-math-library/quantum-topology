/-
Every admissible matrix is the linking matrix of a Lagrangian class.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Brackets
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedClass
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryLinkingMatrix

/-!
# Realising linking matrices

A symmetric matrix is the matrix of writhes of a tangle without circles, which presents a
cobordism of a bottom-top tangle in the cube.  The linking matrix of this tangle is the given one,
so the cobordism is Lagrangian when the block between top components vanishes.

## Main results

* `FiniteTypeFoundations.IsPresentedClass.exists_isLinkingMatrix`.
* `FiniteTypeFoundations.exists_hasLinking`.
-/

open Matrix AlgebraicTopology

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- A tangle presented without circles lies in a homology cube. -/
theorem IsSurgeryOn.isHomologyCube {S : FramedTangleB (g + f) 0}
    {B : BottomTopTangle g f} (hS : IsSurgeryOn S B) :
    B.toCobordism.IsHomologyCube := by
  obtain ⟨K, J, -, h, ν, hinj, -, hcov, -⟩ := hS
  have hJ : cubeExterior J = standardCube := by simp [cubeExterior]
  have hK : IsCompact standardCube := isCompact_iff_compactSpace.2 cubeCobordism.compactSpace
  have : CompactSpace (cubeExterior J) := isCompact_iff_compactSpace.1 (hJ ▸ hK)
  have : ContractibleSpace (cubeExterior J) := by
    rw [hJ]
    exact convex_standardCube.contractibleSpace
      (nonempty_interior_standardCube.mono interior_subset)
  have hsurj : Function.Surjective h := by
    rw [← Set.range_eq_univ, ← hcov]
    simp
  have : ContractibleSpace B.carrier :=
    (h.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨hinj, hsurj⟩)).symm
      |>.contractibleSpace
  let A := ModuleCat.of ℤ (ULift.{0} ℤ)
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨(singularHomologyZeroLinearEquivOfPathConnected A B.carrier).trans
      (singularHomologyZeroLinearEquivOfPathConnected A Unit).symm⟩
  · have : Subsingleton (singularHomology ℤ n Unit) :=
      subsingleton_singularHomology_of_contractibleSpace A hn Unit
    have : Subsingleton (singularHomology ℤ n B.carrier) :=
      subsingleton_singularHomology_of_contractibleSpace A hn _
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **The writhes are the linking numbers**: a class presented without circles has for linking
matrix the writhes of any diagram of the tangle, halved off the diagonal. -/
theorem IsPresentedClass.exists_isLinkingMatrix {S : FramedTangleB (g + f) 0}
    {x : CobordismClass g f} (hx : IsPresentedClass S x)
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin 0)}
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 0))) S)
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ}
    (hW : ∀ a b, D.writhe (.inl a) (.inl b) = (if a = b then 1 else 2) * L a b) :
    ∃ M : Cobordism g f, Quot.mk _ M = x ∧ M.IsLinkingMatrix L := by
  obtain ⟨T, M, hS, hTM, hMx⟩ := hx
  have hT := hS.isHomologyCube
  obtain ⟨L', hL', -⟩ := T.existsUnique_isLinkingMatrix hT
  have h := hS.det_smul_linkingMatrix (Lk := 0) ⟨1, one_pos, fun _ _ i => i.elim0⟩ hD
    (U := L) (C := 0) (fun u v => by
      rcases u with a | a
      · rcases v with b | b
        · simpa using hW a b
        · exact b.elim0
      · exact a.elim0) hL'
  obtain rfl : L' = L := by simpa [Matrix.det_isEmpty] using h
  exact ⟨M, hMx, T, hT, hTM, hL'⟩

/-- Every admissible matrix is the linking matrix of a Lagrangian class that a tangle without
circles presents. -/
theorem exists_isPresentedClass_hasLinking (A : Matrix (Fin g) (Fin f) ℤ)
    {B : Matrix (Fin f) (Fin f) ℤ} (hB : B.IsSymm) :
    ∃ (S : FramedTangleB (g + f) 0) (c : LagrangianClass g f), IsPresentedClass S c.1 ∧
      c.HasLinking (fromBlocks 0 A Aᵀ B) := by
  set L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ := fromBlocks 0 A Aᵀ B with hL
  set C : Matrix (ArcIndex g f) (Fin 0) ℤ := 0
  have hLs : L.IsSymm := IsSymm.fromBlocks isSymm_zero rfl hB
  obtain ⟨S, x, ⟨-, D, hD, hW⟩, hx⟩ :=
    exists_hasWrithe_isPresentedClass (fromBlocks L C Cᵀ 0) (IsSymm.fromBlocks hLs rfl isSymm_zero)
  obtain ⟨M, rfl, hM⟩ := hx.exists_isLinkingMatrix (L := L) hD
    (fun a b => by simpa [C] using hW (.inl a) (.inl b))
  exact ⟨S, ⟨_, M, rfl, hM.isLagrangian fun i j => by simp [hL]⟩, hx, M, rfl, hM⟩

/-- **Every admissible matrix is the linking matrix of a Lagrangian class.** -/
theorem exists_hasLinking (A : Matrix (Fin g) (Fin f) ℤ) (B : Matrix (Fin f) (Fin f) ℤ)
    (hB : B.IsSymm) : ∃ c : LagrangianClass g f, c.HasLinking (fromBlocks 0 A Aᵀ B) :=
  let ⟨_, c, _, h⟩ := exists_isPresentedClass_hasLinking A hB
  ⟨c, h⟩

end FiniteTypeFoundations

end
