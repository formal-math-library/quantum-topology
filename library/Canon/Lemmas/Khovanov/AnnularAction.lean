/-
The action of the exterior current algebra on sutured annular Khovanov homology exists.
-/
import Canon.Lemmas.Khovanov.AnnularFiltration
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.DirectSum.Module

/-!
# The action on sutured annular Khovanov homology, and its weights

* `KhovanovB.currentOperator_comm_even`, `KhovanovB.currentOperator_comm_odd`: the chain operators
  super-commute with the sutured differential.
* `KhovanovB.exists_isAnnularAction`: they induce a representation of `sl₂(∧)` on homology.
* `KhovanovB.eigenspace_h_eq_skhWeightPiece`: in it `h ⊗ 1` acts on the part of annular degree
  `k` by `k`, and has no other eigenvectors.
-/

namespace KhovanovB

open Diagram CircleWeight HomogeneousPart Matrix

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The pairs `(a, b)`, standing for `a ⊗ 1 + b ⊗ ω`, on which `sl₂(∧)` lives. -/
abbrev SlTwoWedge : Type :=
  ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)

variable {A : AnnularPD} {w : A.toPD.Edge → ℤ}

/-- The span of a set of generators is the set of the chains supported on it. -/
theorem mem_span_generators {R : Type u} [CommRing R] {D : PD} (S : Set (EnhancedState D))
    (z : EnhancedState D → R) :
    z ∈ Submodule.span R (Pi.basisFun R (EnhancedState D) '' S) ↔ ∀ x, z x ≠ 0 → x ∈ S := by
  rw [Module.Basis.mem_span_image]
  simp [Set.subset_def]

/-- The sutured differential raises the height by one and keeps degree and annular grading. -/
theorem incidence_degrees {x y : EnhancedState A.toPD}
    (h : (if kDegree A y = kDegree A x + 0 then cubeIncidence mulCoeff comulCoeff A.toPD x y
      else 0) ≠ 0) :
    y.height = x.height + 1 ∧ y.qDegree = x.qDegree ∧ kDegree A y = kDegree A x := by
  by_cases hk : kDegree A y = kDegree A x + 0
  · rw [if_pos hk] at h
    obtain ⟨h1, h2⟩ := incidence_ne_zero A.toPD.isPlanar h
    exact ⟨h1, h2, by rw [hk, add_zero]⟩
  · exact absurd (if_neg hk) h

/-- The tridegree of a generator: height, degree and annular grading. -/
def triDegree (A : AnnularPD) (x : EnhancedState A.toPD) : ℤ × ℤ × ℤ :=
  (x.height, x.qDegree, kDegree A x)

/-- The part of one tridegree of a cycle of the sutured differential is a cycle. -/
theorem restrict_mem_ker (R : Type u) [CommRing R] (t : ℤ × ℤ × ℤ)
    {z : EnhancedState A.toPD → R} (hz : z ∈ LinearMap.ker (annularDifferential R A)) :
    (fun x => if triDegree A x = t then z x else 0) ∈
      LinearMap.ker (annularDifferential R A) := by
  rw [LinearMap.mem_ker, annularDifferential, kComponent, Matrix.vecMulLinear_apply] at hz ⊢
  funext y
  have hy := congrFun hz y
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at hy ⊢
  by_cases hyt : triDegree A y = t + (1, 0, 0)
  · refine (Finset.sum_congr rfl fun x _ => ?_).trans hy
    by_cases hM : (if kDegree A y = kDegree A x + 0 then
        cubeIncidence mulCoeff comulCoeff A.toPD x y else 0) = 0
    · split_ifs at hM ⊢ <;> simp [hM]
    · obtain ⟨h1, h2, h3⟩ := incidence_degrees hM
      have : triDegree A x = t := by
        have e : triDegree A y = triDegree A x + (1, 0, 0) := by
          simp [triDegree, h1, h2, h3]
        exact add_right_cancel (e.symm.trans hyt)
      rw [if_pos this]
  · refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hM : (if kDegree A y = kDegree A x + 0 then
        cubeIncidence mulCoeff comulCoeff A.toPD x y else 0) = 0
    · split_ifs at hM ⊢ <;> simp [hM]
    · obtain ⟨h1, h2, h3⟩ := incidence_degrees hM
      rw [if_neg, zero_mul]
      rintro rfl
      exact hyt (by simp [triDegree, h1, h2, h3])

/-- The class of a cycle lies in a submodule of homology as soon as the classes of its parts of
one tridegree do. -/
theorem class_mem_of_parts (R : Type u) [CommRing R] (V : Submodule R (SKh R A))
    (z : ↥(LinearMap.ker (annularDifferential R A)))
    (h : ∀ t hm, (∃ x, z.1 x ≠ 0 ∧ triDegree A x = t) →
      SKh.class R A ⟨fun x => if triDegree A x = t then z.1 x else 0, hm⟩ ∈ V) :
    SKh.class R A z ∈ V := by
  classical
  have hsum : z = ∑ t ∈ ((Finset.univ.filter fun x => z.1 x ≠ 0).image (triDegree A)),
      (⟨fun x => if triDegree A x = t then z.1 x else 0, restrict_mem_ker R t z.2⟩ :
        ↥(LinearMap.ker (annularDifferential R A))) := by
    refine Subtype.ext (funext fun x => ?_)
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    by_cases hx : z.1 x = 0
    · simp [hx]
    · rw [Finset.sum_ite_eq, if_pos]
      exact Finset.mem_image.2 ⟨x, by simp [hx], rfl⟩
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun t ht => ?_
  obtain ⟨x, hx, hxt⟩ := Finset.mem_image.1 ht
  exact h t _ ⟨x, (Finset.mem_filter.1 hx).2, hxt⟩

/-- Generators of one tridegree have the same three gradings of the oriented diagram. -/
theorem tridegree_gradings (o : A.toPD.Orientation) {x y : EnhancedState A.toPD}
    (h : triDegree A y = triDegree A x) :
    y.homologicalDegree o = x.homologicalDegree o ∧ y.quantumDegree o = x.quantumDegree o ∧
      kDegree A y = kDegree A x := by
  obtain ⟨h1, h2, h3⟩ : y.height = x.height ∧ y.qDegree = x.qDegree ∧
      kDegree A y = kDegree A x := by
    simpa [triDegree] using h
  simp only [EnhancedState.height] at h1
  have h4 : y.pDegree = x.pDegree := by
    simp only [EnhancedState.qDegree, EnhancedState.height] at h2
    simp only [EnhancedState.pDegree]
    omega
  have h5 : y.homologicalDegree o = x.homologicalDegree o := by
    simp only [EnhancedState.homologicalDegree, h1]
  exact ⟨h5, by simp only [EnhancedState.quantumDegree, h4, h5], h3⟩

/-- The class of a cycle of one parity of the homological degree lies in that part of the
homology. -/
theorem class_mem_skhParity (o : A.toPD.Orientation) (a : ZMod 2)
    (z : ↥(LinearMap.ker (annularDifferential ℂ A)))
    (hz : ∀ x, z.1 x ≠ 0 → (x.homologicalDegree o : ZMod 2) = a) :
    SKh.class ℂ A z ∈ skhParity A o a := by
  refine class_mem_of_parts ℂ _ z fun t hm ht => ?_
  obtain ⟨x, hx, rfl⟩ := ht
  refine Submodule.mem_iSup_of_mem (x.homologicalDegree o) (Submodule.mem_iSup_of_mem (hz x hx)
    (Submodule.mem_iSup_of_mem (x.quantumDegree o) (Submodule.mem_iSup_of_mem (kDegree A x)
      ⟨⟨_, hm⟩, ?_, rfl⟩)))
  show _ ∈ annularPiece ℂ A o _ _ _
  refine (mem_span_generators _ _).2 fun y hy => ?_
  replace hy : (if triDegree A y = triDegree A x then z.1 y else 0) ≠ 0 := hy
  simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hy
  exact tridegree_gradings o hy.1

/-- Chains of one parity of the homological degree. -/
def parityChains (A : AnnularPD) (o : A.toPD.Orientation) (a : ZMod 2) :
    Submodule ℂ (EnhancedState A.toPD → ℂ) :=
  Submodule.span ℂ (Pi.basisFun ℂ (EnhancedState A.toPD) ''
    {x | (x.homologicalDegree o : ZMod 2) = a})

/-- A matrix whose entries shift the parity of the homological degree by `i` shifts the chains of
one parity accordingly. -/
theorem vecMul_mem_parityChains (o : A.toPD.Orientation) (i : ZMod 2)
    (M : Matrix (EnhancedState A.toPD) (EnhancedState A.toPD) ℂ)
    (hM : ∀ x y, M x y ≠ 0 →
      (y.homologicalDegree o : ZMod 2) = (x.homologicalDegree o : ZMod 2) + i)
    (a : ZMod 2) {v : EnhancedState A.toPD → ℂ} (hv : v ∈ parityChains A o a) :
    Matrix.vecMul v M ∈ parityChains A o (a + i) := by
  refine (mem_span_generators _ _).2 fun y hy => ?_
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have := (mem_span_generators _ _).1 hv x (left_ne_zero_of_mul hx)
  simp only [Set.mem_ofPred_eq] at this ⊢
  rw [hM x y (right_ne_zero_of_mul hx), this]

/-- An even operator keeps the homological degree. -/
theorem evenMatrix_parity (o : A.toPD.Orientation) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (x y : EnhancedState A.toPD) (h : evenMatrix ℂ A M x y ≠ 0) :
    (y.homologicalDegree o : ZMod 2) = (x.homologicalDegree o : ZMod 2) + 0 := by
  simp only [evenMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply] at h
  obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hC
  split_ifs at hb with hcond
  · rw [hcond.2, add_zero]
    rfl
  · exact absurd rfl hb

/-- An entry of the cube of resolutions changes the parity of the homological degree. -/
theorem cubeIncidence_parity (o : A.toPD.Orientation) (m Δ : Bool → Bool → Bool → ℤ)
    (x y : EnhancedState A.toPD) (h : cubeIncidence m Δ A.toPD x y ≠ 0) :
    (y.homologicalDegree o : ZMod 2) = (x.homologicalDegree o : ZMod 2) + 1 := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have he := right_ne_zero_of_mul hc
  unfold edgeIncidence at he
  by_cases hcond : x.state c = false ∧ y.state = Function.update x.state c true
  · have hh := CubeDegree.height_of_update (x := EnhancedState.equivSigma A.toPD x)
      (y := EnhancedState.equivSigma A.toPD y) hcond.1 hcond.2
    simp only [CubeDegree.height] at hh
    change (((Finset.univ.filter fun k => y.state k = true).card : ℤ) =
      ((Finset.univ.filter fun k => x.state k = true).card : ℤ) + 1) at hh
    simp only [EnhancedState.homologicalDegree, hh]
    push_cast
    abel
  · rw [if_neg fun hh => hcond ⟨hh.1, hh.2.1⟩] at he
    exact absurd rfl he

/-- Components of maps of the cube of resolutions change the parity of the homological degree. -/
theorem kComponent_parity (o : A.toPD.Orientation) (m Δ : Bool → Bool → Bool → ℤ) (r : ℤ)
    (a : ZMod 2) {v : EnhancedState A.toPD → ℂ} (hv : v ∈ parityChains A o a) :
    kComponent ℂ m Δ A r v ∈ parityChains A o (a + 1) := by
  refine vecMul_mem_parityChains o 1 _ (fun x y hxy => ?_) a hv
  refine cubeIncidence_parity o m Δ x y fun h0 => hxy ?_
  simp [h0]

/-- An element of `sl₂(∧)` of parity `i` shifts the parity of chains by `i`. -/
theorem currentOperator_mem_parityChains (o : A.toPD.Orientation) {i a : ZMod 2} {x : SlTwoWedge}
    (hx : x ∈ slTwoWedge.part i) {v : EnhancedState A.toPD → ℂ}
    (hv : v ∈ parityChains A o a) : currentOperator A x v ∈ parityChains A o (a + i) := by
  have heven : ∀ M a (v : EnhancedState A.toPD → ℂ), v ∈ parityChains A o a →
      evenOperator ℂ A M v ∈ parityChains A o a := fun M a v hv => by
    have h := vecMul_mem_parityChains o 0 _ (evenMatrix_parity o M) a hv
    rw [add_zero] at h
    exact h
  have key := fun u => CurrentRelations.pairOperator_shift (e := evenOperator ℂ A !![0, 1; 0, 0])
    (f := evenOperator ℂ A !![0, 0; 1, 0]) (h := evenOperator ℂ A !![1, 0; 0, -1])
    (dMinus := lowerOperator A) (leePlus := raiseOperator A) (parityChains A o)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]; exact ⟨heven _, heven _, heven _⟩)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]; exact ⟨fun a v hv => kComponent_parity o _ _ _ a hv,
          fun a v hv => kComponent_parity o _ _ _ a hv⟩) u a v hv
  rw [currentOperator_eq_pairOperator]
  rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ _ hx with ⟨rfl, u, rfl⟩ | ⟨rfl, u, rfl⟩
  · simpa using (key u).1
  · exact (key u).2

/-- The even elements commute with the sutured differential. -/
theorem currentOperator_comm_even (hw : IsAnnularWeight A w) (x : SlTwoWedge)
    (hx : x ∈ slTwoWedge.part 0) :
    currentOperator A x * annularDifferential ℂ A = annularDifferential ℂ A * currentOperator A x := by
  rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ _ hx with ⟨-, u, rfl⟩ | ⟨h, -⟩
  · rw [currentOperator_eq_pairOperator, CurrentRelations.pairOperator_apply]
    simpa using ((annular_currentRelations ℂ hw).even_d₀ u.1).eq
  · exact absurd h (by decide)

/-- The odd elements anticommute with the sutured differential. -/
theorem currentOperator_comm_odd (hw : IsAnnularWeight A w) (x : SlTwoWedge)
    (hx : x ∈ slTwoWedge.part 1) :
    currentOperator A x * annularDifferential ℂ A =
      -(annularDifferential ℂ A * currentOperator A x) := by
  rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ _ hx with ⟨h, -⟩ | ⟨-, u, rfl⟩
  · exact absurd h (by decide)
  · rw [currentOperator_eq_pairOperator, CurrentRelations.pairOperator_apply]
    simpa [lowerOperator, raiseOperator] using (annular_currentRelations ℂ hw).odd_d₀ u.1

/-- Sutured annular homology is the sum of its two parts of even and odd homological degree. -/
theorem isCompl_skhParity (A : AnnularPD) (o : A.toPD.Orientation) :
    IsCompl (skhParity A o 0) (skhParity A o 1) := by
  have h := isInternal_skhPiece A ℂ o
  let S : ZMod 2 → Set (ℤ × ℤ × ℤ) := fun a => {t | (t.1 : ZMod 2) = a}
  have hS : ∀ a, skhParity A o a = ⨆ t ∈ S a, skhPiece ℂ A o t.1 t.2.1 t.2.2 := fun a =>
    le_antisymm (iSup_le fun i => iSup_le fun hi => iSup_le fun j => iSup_le fun k =>
        le_iSup₂_of_le ((i, j, k) : ℤ × ℤ × ℤ) hi le_rfl)
      (iSup₂_le fun t ht => le_iSup_of_le t.1 (le_iSup_of_le ht
        (le_iSup_of_le t.2.1 (le_iSup_of_le t.2.2 le_rfl))))
  rw [hS, hS]
  refine IsCompl.of_eq ?_ ?_
  · exact disjoint_iff.1 (h.submodule_iSupIndep.disjoint_biSup_biSup
      (Set.disjoint_left.2 fun t h0 h1 => zero_ne_one (α := ZMod 2) (h0.symm.trans h1)))
  · refine eq_top_iff.2 (h.submodule_iSup_eq_top.ge.trans (iSup_le fun t => ?_))
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) (t.1 : ZMod 2) with ht | ht
    · exact le_sup_of_le_left (le_iSup₂_of_le t ht le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le t ht le_rfl)

/-- **The operators induce a representation of `sl₂(∧)` on homology.** -/
theorem exists_isAnnularAction (hw : IsAnnularWeight A w) (o : A.toPD.Orientation) :
    ∃ ρ, IsAnnularAction A o ρ := by
  have r := annular_currentRelations ℂ hw
  let ρ : SlTwoWedge →ₗ[ℂ] Module.End ℂ (SKh ℂ A) := r.homologyAction
  have hρ : ∀ (x : SlTwoWedge) (z : ↥(LinearMap.ker (annularDifferential ℂ A))),
      ∃ h : currentOperator A x z.1 ∈ LinearMap.ker (annularDifferential ℂ A),
        ρ x (SKh.class ℂ A z) = SKh.class ℂ A ⟨currentOperator A x z.1, h⟩ := fun x z => by
    have e : currentOperator A x z.1 = CurrentRelations.pairOperator
        (evenOperator ℂ A !![0, 1; 0, 0]) (evenOperator ℂ A !![0, 0; 1, 0])
        (evenOperator ℂ A !![1, 0; 0, -1]) (lowerOperator A) (raiseOperator A) x z.1 := by
      rw [currentOperator_eq_pairOperator]
    refine ⟨e ▸ (r.pairOperator_mem x).1 z.2, ?_⟩
    exact (r.homologyAction_mk x z).trans
      (congrArg (Submodule.Quotient.mk) (Subtype.ext e.symm))
  refine ⟨ρ, ⟨isCompl_skhParity A o, fun i a x hx v hv => ?_, fun i j x y hx hy => ?_⟩, hρ⟩
  · refine (?_ : skhParity A o a ≤ (skhParity A o (a + i)).comap (ρ x)) hv
    refine iSup_le fun i' => iSup_le fun hi' => iSup_le fun j' => iSup_le fun k' => ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hmem, heq⟩ := hρ x z
    rw [Submodule.mem_comap, heq]
    refine class_mem_skhParity o _ _ fun y hy => ?_
    refine (mem_span_generators _ _).1 (currentOperator_mem_parityChains o hx ?_) y hy
    refine (mem_span_generators _ _).2 fun y hy => ?_
    have := (mem_span_generators _ _).1 hz y hy
    show (y.homologicalDegree o : ZMod 2) = a
    rw [this.1, hi']
  · have htwo := end_eq_zero_of_add_self ℂ A.toPD
    rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ _ hx with ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩ <;>
      rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ _ hy with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩
    all_goals simp [slTwoWedge, LieSuperalgebraB.exteriorCurrent,
      LieSuperalgebraB.currentBracket, ρ]
    · exact r.homologyAction_even_even a c
    · exact r.homologyAction_even_odd a c
    · exact r.homologyAction_odd_even c a
    · rw [show ((-1 : ℂ) ^ ((1 : ZMod 2).val * (1 : ZMod 2).val)) = -1 from by
        norm_num [show (1 : ZMod 2).val = 1 from rfl], neg_one_smul, sub_neg_eq_add]
      exact (map_zero r.homologyAction).trans (r.homologyAction_odd_odd htwo a c).symm

/-- **The weights of `h`.**  In any action induced by the chain operators, `h ⊗ 1` has the part
of annular degree `k` as eigenspace for `k`; these parts decompose the homology and there are no
other eigenvalues. -/
theorem eigenspace_h_eq_skhWeightPiece (hw : IsAnnularWeight A w) (o : A.toPD.Orientation)
    {ρ : SlTwoWedge →ₗ[ℂ] Module.End ℂ (SKh ℂ A)} (hρ : IsAnnularAction A o ρ)
    (h : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) (hh : h.1 = !![1, 0; 0, -1]) :
    DirectSum.IsInternal (skhWeightPiece ℂ A) ∧
    (∀ k : ℤ, Module.End.eigenspace (ρ (h, 0)) (k : ℂ) = skhWeightPiece ℂ A k) ∧
      (⨆ k : ℤ, Module.End.eigenspace (ρ (h, 0)) (k : ℂ)) = ⊤ ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (ρ (h, 0)) μ → ∃ k : ℤ, μ = k := by
  set T := ρ (h, 0) with hT
  have hop : ∀ v x, currentOperator A (h, 0) v x = (kDegree A x : ℂ) * v x := by
    intro v x
    rw [currentOperator_eq_pairOperator, CurrentRelations.pairOperator_apply]
    simp only [hh, ZeroMemClass.coe_zero, map_zero, add_zero, CurrentRelations.combination_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_smul, zero_smul]
    rw [evenOperator_eq ℂ hw _ (by simp), CurrentRelations.combination_apply, chainHom_transpose,
      chainHom_transpose, chainHom_transpose]
    simp [Matrix.vecMul, dotProduct, Matrix.diagonal_apply, hw.kDegree_eq, mul_comm]
  have hle : ∀ k : ℤ, skhWeightPiece ℂ A k ≤ Module.End.eigenspace T (k : ℂ) := by
    rintro k _ ⟨z, hz, rfl⟩
    obtain ⟨hmem, heq⟩ := hρ.2 (h, 0) z
    rw [Module.End.mem_eigenspace_iff, hT, heq, ← map_smul]
    refine congrArg _ (Subtype.ext (funext fun x => ?_))
    show currentOperator A (h, 0) z.1 x = (k : ℂ) * z.1 x
    rw [hop]
    by_cases hx : z.1 x = 0
    · simp [hx]
    · rw [show kDegree A x = k from (mem_span_generators _ _).1 hz x hx]
  have htop : ⨆ k : ℤ, skhWeightPiece ℂ A k = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine class_mem_of_parts ℂ _ z fun t hm _ => ?_
    refine Submodule.mem_iSup_of_mem t.2.2 ⟨⟨_, hm⟩, ?_, rfl⟩
    refine (mem_span_generators _ _).2 fun y hy => ?_
    replace hy : (if triDegree A y = t then z.1 y else 0) ≠ 0 := hy
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hy
    show kDegree A y = t.2.2
    rw [← hy.1, triDegree]
  have hind := Module.End.eigenspaces_iSupIndep T
  have hindZ : iSupIndep fun k : ℤ => Module.End.eigenspace T (k : ℂ) :=
    hind.comp Int.cast_injective
  have heq : ∀ k : ℤ, Module.End.eigenspace T (k : ℂ) = skhWeightPiece ℂ A k := by
    refine fun k => le_antisymm (fun v hv => ?_) (hle k)
    have hv' : v ∈ skhWeightPiece ℂ A k ⊔ ⨆ (k') (_ : k' ≠ k), skhWeightPiece ℂ A k' := by
      have hall : (⊤ : Submodule ℂ (SKh ℂ A)) ≤
          skhWeightPiece ℂ A k ⊔ ⨆ (k') (_ : k' ≠ k), skhWeightPiece ℂ A k' := by
        rw [← htop]
        refine iSup_le fun k' => ?_
        rcases eq_or_ne k' k with rfl | hne
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup₂_of_le k' hne le_rfl)
      exact hall Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv'
    have hb0 : b = 0 := by
      refine Submodule.disjoint_def.1 (hindZ k) b ?_ (iSup₂_mono (fun k' _ => hle k') hb)
      simpa using sub_mem hv (hle k ha)
    rwa [hb0, add_zero]
  have hsup : (⨆ k : ℤ, Module.End.eigenspace T (k : ℂ)) = ⊤ := by rw [iSup_congr heq, htop]
  refine ⟨?_, heq, hsup, fun μ hμ => ?_⟩
  · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ htop
    exact hindZ.mono hle
  · by_contra hne
    push Not at hne
    have hd := hind.disjoint_biSup (y := Set.range fun k : ℤ => (k : ℂ)) (x := μ)
      (by rintro ⟨k, rfl⟩; exact hne k rfl)
    rw [iSup_range, hsup, disjoint_top] at hd
    exact hμ hd

end KhovanovB
