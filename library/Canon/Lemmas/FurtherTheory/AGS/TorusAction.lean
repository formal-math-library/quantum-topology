import Canon.Lemmas.DefectTQFT.AGS.StabilizerGenerators
import Canon.Lemmas.FurtherTheory.AGS.HandleAction
import Canon.Lemmas.FurtherTheory.AGS.ModuliAction
import Canon.Lemmas.FurtherTheory.AGS.TorusLift
import Canon.Lemmas.FurtherTheory.TorusAction.Orientation
import Canon.Lemmas.Knot.GenusOneFibred.PunctureTwists
import Canon.Lemmas.Surface.FlatTorusClass

/-!
# The mapping classes of the torus on its loop algebra

An automorphism of the free group on the loops `a` and `b` that fixes the element around the cilium
is a word in the two twists.  Those that act trivially on the exponents are the powers of the twist
about the disc, which fixes the invariant elements of the loop algebra, and every matrix of
determinant one is that of such an automorphism.  So every diffeomorphism of the torus lifts, and
the elements over the identity fix the invariant elements of the loop algebra.

## Main results

* `FurtherTheory.AGS.mem_zpowers_conj_of_abelianMap`: the powers of the twist about the disc.
* `FurtherTheory.AGS.exists_isLift_torus`: every diffeomorphism lifts.
* `FurtherTheory.AGS.exists_flatSL_isLift`: every automorphism is a lift.
* `FurtherTheory.AGS.isLift_one_torus_iff`: the elements over the identity.
* `FurtherTheory.AGS.comp_loopAction_of_isLift_one`: they fix the invariant elements.
-/

open CategoryTheory MonoidalCategory
open Knot.GenusOneFibred (twistAction twistMatrix abelianMap aut_ext)
open DefectTQFT DefectTQFT.AGS
open scoped Matrix MatrixGroups Manifold ContDiff

namespace FurtherTheory.AGS

section FreeGroup

/-- The automorphism `b ↦ b⁻¹`. -/
def invertB : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (FreeGroup.lift ![.of 0, (.of 1)⁻¹]) (FreeGroup.lift ![.of 0, (.of 1)⁻¹])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)

/-- It carries the two twists that fix the commutator to the inverses of those about the loops of
the handle. -/
theorem invertB_conj : MulAut.conj invertB (twistAction (.of 0)) = (twistA (0 : Fin 1))⁻¹ ∧
    MulAut.conj invertB (twistAction (.of 1)) = (twistB (0 : Fin 1))⁻¹ ∧
    invertB Knot.GenusOneFibred.boundaryWord = boundaryWord 1 := by
  rw [Knot.GenusOneFibred.twistAction_zero, Knot.GenusOneFibred.twistAction_one]
  refine ⟨aut_ext fun i => ?_, aut_ext fun i => ?_, by decide⟩
  · revert i
    decide
  · revert i
    decide

/-- An automorphism that fixes the element around the cilium of the torus is a word in the
twists. -/
theorem exists_twistAction {ρ : MulAut (FreeGroup (Fin 2))}
    (hρ : ρ (boundaryWord 1) = boundaryWord 1) :
    ∃ w, MulAut.conj invertB (twistAction w) = ρ := by
  have h : twistGroup 1 ≤ ((MulAut.conj invertB).toMonoidHom.comp twistAction).range := by
    refine (Subgroup.closure_le _).2 ?_
    rintro ρ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, i', hne, he, rfl⟩)
    · obtain rfl := Subsingleton.elim i 0
      exact ⟨(.of 0)⁻¹, by
        rw [map_inv]
        exact inv_eq_iff_eq_inv.2 invertB_conj.1⟩
    · obtain rfl := Subsingleton.elim i 0
      exact ⟨(.of 1)⁻¹, by
        rw [map_inv]
        exact inv_eq_iff_eq_inv.2 invertB_conj.2.1⟩
    · exact absurd (Subsingleton.elim _ _) hne
  exact h (twistGroup_eq 1 ρ hρ)

/-- The sign by which `b ↦ b⁻¹` acts on the exponents. -/
def signB : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

theorem signB_mul_self : signB * signB = 1 := by decide

theorem abelianMap_invertB (x : FreeGroup (Fin 2)) :
    (abelianMap (invertB x)).toAdd = signB *ᵥ (abelianMap x).toAdd := by
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of j =>
    have h : ∀ k : Fin 2, invertB (.of k) = ![.of 0, (.of 1)⁻¹] k := by decide
    funext r
    fin_cases j <;> fin_cases r <;> simp [abelianMap, h, signB]
  | inv_of j h => simp [Matrix.mulVec_neg, h]
  | mul u v hu hv => simp [Matrix.mulVec_add, hu, hv]

/-- The action of a word in the twists on the exponents. -/
theorem abelianMap_conj_twistAction (w x : FreeGroup (Fin 2)) :
    (abelianMap (MulAut.conj invertB (twistAction w) x)).toAdd =
      (signB * (twistMatrix w).1 * signB) *ᵥ (abelianMap x).toAdd := by
  obtain ⟨y, rfl⟩ := invertB.surjective x
  rw [MulAut.conj_apply, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self,
    abelianMap_invertB, abelianMap_invertB, Knot.GenusOneFibred.toAdd_abelianMap_twistAction,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc _ signB, signB_mul_self,
    Matrix.mul_one]

/-- **Only the powers of the twist about the disc** fix the element around the cilium and act
trivially on the exponents. -/
theorem mem_zpowers_conj_of_abelianMap {ρ : MulAut (FreeGroup (Fin 2))}
    (hρ : ρ (boundaryWord 1) = boundaryWord 1) (h : ∀ x, abelianMap (ρ x) = abelianMap x) :
    ρ ∈ Subgroup.zpowers (MulAut.conj (boundaryWord 1)) := by
  obtain ⟨w, rfl⟩ := exists_twistAction hρ
  have hw : signB * (twistMatrix w).1 * signB = 1 := by
    ext i j
    have e := congrFun ((abelianMap_conj_twistAction w (.of j)).symm.trans
      (congrArg Multiplicative.toAdd (h (.of j)))) i
    have e' : (abelianMap (.of j)).toAdd = Pi.single j 1 := by simp [abelianMap]
    rw [e', Matrix.mulVec_single_one] at e
    rw [Matrix.one_apply]
    exact e.trans (Pi.single_apply _ _ _)
  have hw' : twistMatrix w = 1 := Subtype.ext <| by
    calc (twistMatrix w).1 = signB * signB * (twistMatrix w).1 * (signB * signB) := by
          rw [signB_mul_self, Matrix.one_mul, Matrix.mul_one]
      _ = signB * (signB * (twistMatrix w).1 * signB) * signB := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hw, Matrix.mul_one, signB_mul_self]
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
    (Knot.GenusOneFibred.twistAction_mem_zpowers_of_ker hw')
  refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
  rw [← hn, map_zpow, ← invertB_conj.2.2]
  congr 1
  ext x : 1
  simp

/-- Every matrix of determinant one is that of an automorphism that fixes the element around the
cilium of the torus, and every such automorphism has such a matrix. -/
theorem exists_abelianMap_eq : (∀ A : SL(2, ℤ), ∃ ρ : MulAut (FreeGroup (Fin 2)),
    ρ (boundaryWord 1) = boundaryWord 1 ∧
      ∀ x, (abelianMap (ρ x)).toAdd = A.1 *ᵥ (abelianMap x).toAdd) ∧
    ∀ ρ : MulAut (FreeGroup (Fin 2)), ρ (boundaryWord 1) = boundaryWord 1 →
      ∃ A : SL(2, ℤ), ∀ x, (abelianMap (ρ x)).toAdd = A.1 *ᵥ (abelianMap x).toAdd := by
  have hd : ∀ A : SL(2, ℤ), (signB * A.1 * signB).det = 1 := fun A => by
    rw [Matrix.det_mul, Matrix.det_mul, A.2, signB, Matrix.det_fin_two_of]
    rfl
  refine ⟨fun A => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨w, hw⟩ := Matrix.SpecialLinearGroup.surjective_of_transvections
      Knot.GenusOneFibred.coe_twistMatrix_zero Knot.GenusOneFibred.coe_twistMatrix_one ⟨_, hd A⟩
    refine ⟨MulAut.conj invertB (twistAction w), ?_, fun x => ?_⟩
    · rw [← invertB_conj.2.2, MulAut.conj_apply, MulAut.mul_apply, MulAut.mul_apply,
        MulAut.inv_apply_self, Knot.GenusOneFibred.twistAction_boundaryWord]
    · rw [abelianMap_conj_twistAction, hw]
      simp only [← Matrix.mul_assoc, signB_mul_self, Matrix.one_mul]
      rw [Matrix.mul_assoc, signB_mul_self, Matrix.mul_one]
  · obtain ⟨w, rfl⟩ := exists_twistAction hρ
    exact ⟨⟨_, hd (twistMatrix w)⟩, abelianMap_conj_twistAction w⟩

end FreeGroup

section Torus

open Surface Manifold Torus

/-- Every orientation-preserving diffeomorphism of the torus is homotopic to a linear one. -/
theorem exists_homotopic_flatSL
    (f : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
    ∃ A, ((f : FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)).Homotopic
      (flatSL A : FlatTorus 2 ≃ₜ FlatTorus 2) := by
  let Ψ := FlatTorus.circleProd
  let h := conjHomeo Ψ.toHomeomorph.symm (f : FlatTorus 2 ≃ₜ FlatTorus 2)
  have hh : h ∈ diffeoGroup torusOrientation (∅ : Set (Circle × Circle)) :=
    conjHomeo_mem_diffeoGroup Ψ.symm
      (preserves_diffeomorph_symm _ FlatTorus.preserves_circleProd) f.2
  let A : SL(2, ℤ) := ⟨loopMatrix h, homeomorphPreserves_iff.1 (diffeoGroup_le_homeoGroup _ hh).1⟩
  refine ⟨A, ?_⟩
  have h1 : (h : C(Circle × Circle, Circle × Circle)).Homotopic
      (Torus.slDiffeo torusOrientation A : Circle × Circle ≃ₜ Circle × Circle) :=
    homotopic_monomialMap_loopMatrix _
  have h2 := ((ContinuousMap.Homotopic.refl
    (Ψ.toHomeomorph.symm : C(Circle × Circle, FlatTorus 2))).comp h1).comp
      (ContinuousMap.Homotopic.refl (Ψ.toHomeomorph : C(FlatTorus 2, Circle × Circle)))
  convert h2 using 1
  · ext1 x
    show f.1 x = Ψ.symm (Ψ (f.1 (Ψ.symm (Ψ x))))
    rw [Ψ.symm_apply_apply, Ψ.symm_apply_apply]
  · rfl

variable (e : FatGraph (standardPattern 1) (FlatTorus.orientation 2))

/-- The loops of a fat graph of the torus are a basis of its first homology. -/
theorem exists_loopTurns_eq : ∃ P : Matrix (Fin 2) (Fin 2) ℤ, IsUnit P.det ∧
    ∀ w i, (loopTurns e i w).toAdd = (P *ᵥ (abelianMap w).toAdd) i := by
  refine ⟨Matrix.of fun i j => (loopTurns e i (FreeGroup.of j)).toAdd, ?_, fun w i => ?_⟩
  · rw [Matrix.det_fin_two, mul_comm (Matrix.of _ 0 1)]
    exact isUnit_cross_turns e.isFatGraphEmbedding.1
      (fun i j => (loopTurns e j (FreeGroup.of i)).toAdd) fun i j => rfl
  · induction w using FreeGroup.induction_on with
    | C1 => simp
    | of j =>
      have h : (abelianMap (.of j)).toAdd = Pi.single j 1 := by simp [abelianMap]
      rw [h, Matrix.mulVec_single_one]
      rfl
    | inv_of j h => simpa [Matrix.mulVec_neg] using h
    | mul u v hu hv => simp [Matrix.mulVec_add, hu, hv]

/-- The lifts of linear diffeomorphisms in terms of the exponents. -/
theorem isLift_flatSL_iff_abelianMap {P : Matrix (Fin 2) (Fin 2) ℤ} (hP : IsUnit P.det)
    (hturn : ∀ w i, (loopTurns e i w).toAdd = (P *ᵥ (abelianMap w).toAdd) i) (A B : SL(2, ℤ))
    (h : P * B.1 = A.1 * P) (ρ : MulAut (FreeGroup (Fin (2 * 1)))) :
    IsLift 1 0 e (flatSL A) ρ ↔ ρ (boundaryWord 1) = boundaryWord 1 ∧
      ∀ w, (abelianMap (ρ w)).toAdd = B.1 *ᵥ (abelianMap w).toAdd := by
  rw [isLift_flatSL_iff]
  refine and_congr_right fun _ => forall_congr' fun w => ?_
  rw [← (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det P).2 hP)).eq_iff,
    Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, funext_iff]
  refine forall_congr' fun i => ?_
  rw [hturn, hturn, hturn]
  generalize P *ᵥ (abelianMap w).toAdd = v
  simp [Matrix.mulVec, dotProduct]

/-- **Every diffeomorphism of the torus lifts.** -/
theorem exists_isLift_torus (f : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
    ∃ ρ, IsLift 1 0 e f ρ := by
  obtain ⟨A, ⟨H⟩⟩ := exists_homotopic_flatSL f
  obtain ⟨P, hP, hturn⟩ := exists_loopTurns_eq e
  have hP' : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 hP
  let B : SL(2, ℤ) := ⟨P⁻¹ * A.1 * P, by rw [Matrix.det_conj' hP', A.2]⟩
  obtain ⟨ρ, hρ, h⟩ := exists_abelianMap_eq.1 B
  have hl := (isLift_flatSL_iff_abelianMap e hP hturn A B (by
    show P * (P⁻¹ * A.1 * P) = A.1 * P
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hP]) ρ).2 ⟨hρ, h⟩
  exact ⟨ρ, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.of_homotopy H⟩

/-- **Every automorphism that fixes the element around the cilium of the torus is a lift** of a
linear diffeomorphism. -/
theorem exists_flatSL_isLift {ρ : MulAut (FreeGroup (Fin (2 * 1)))}
    (hρ : ρ (boundaryWord 1) = boundaryWord 1) : ∃ A, IsLift 1 0 e (flatSL A) ρ := by
  obtain ⟨P, hP, hturn⟩ := exists_loopTurns_eq e
  have hP' : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 hP
  obtain ⟨B, hB⟩ := exists_abelianMap_eq.2 ρ hρ
  exact ⟨⟨P * B.1 * P⁻¹, by rw [Matrix.det_conj hP', B.2]⟩,
    (isLift_flatSL_iff_abelianMap e hP hturn _ B (by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]) ρ).2 ⟨hρ, hB⟩⟩

/-- **The elements over the identity** of the torus are the powers of the twist about the disc. -/
theorem isLift_one_torus_iff {ρ : MulAut (FreeGroup (Fin (2 * 1)))} :
    IsLift 1 0 e 1 ρ ↔ ρ ∈ Subgroup.zpowers (MulAut.conj (boundaryWord 1)) := by
  obtain ⟨P, hP, hturn⟩ := exists_loopTurns_eq e
  rw [← map_one flatSL, isLift_flatSL_iff_abelianMap e hP hturn 1 1 (by simp)]
  constructor
  · rintro ⟨hρ, h⟩
    exact mem_zpowers_conj_of_abelianMap hρ fun x => Multiplicative.toAdd.injective (by simp [h])
  · intro h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
    have hc : ∀ w, (MulAut.conj (boundaryWord 1) ^ n) w =
        boundaryWord 1 ^ n * w * (boundaryWord 1 ^ n)⁻¹ := fun w => by
      rw [← map_zpow, MulAut.conj_apply]
    exact ⟨by rw [hc]; group, fun w => by
      rw [hc, map_mul abelianMap, map_mul abelianMap, map_inv abelianMap, mul_inv_cancel_comm]
      simp⟩

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ : 𝟭 C ≅ 𝟭 C} {F : BraidedCategory.CoendAlgebra C}

/-- **The elements over the identity of the torus fix the invariant elements** of the loop
algebra. -/
theorem comp_loopAction_of_isLift_one (hθ : TensorCat.IsModular k θ) (ρ : boundaryMod 1 0)
    (hρ : IsLift 1 0 e 1 ρ.1) (x : 𝟙_ C ⟶ (_root_.AGS.graphAlgebra F 1).X) :
    x ≫ (loopAction hθ F 1 0 ρ).hom.hom = x := by
  have := hθ.1.1
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts k C
  let τ : boundaryMod 1 0 := ⟨MulAut.conj (boundaryWord 1)⁻¹, by
    show MulAut.conj (boundaryWord 1)⁻¹ (boundaryWord 1) = boundaryWord 1
    simp, 1, fun j => j.elim0⟩
  -- the automorphisms of the loop algebra that fix the invariant elements
  let H : Subgroup (boundaryMod 1 0) :=
    { carrier := {σ | ∀ y : 𝟙_ C ⟶ _, y ≫ (loopAction hθ F 1 0 σ).hom.hom = y}
      one_mem' := fun y => by
        rw [map_one]
        exact Category.comp_id y
      mul_mem' := fun {σ σ'} h h' y => by
        have e1 := congrArg (· ≫ (loopAction hθ F 1 0 σ).hom.hom) (h' y)
        rw [map_mul]
        exact (Category.assoc y _ _).symm.trans (e1.trans (h y))
      inv_mem' := fun {σ} h y => by
        have e1 : (loopAction hθ F 1 0 σ).hom.hom ≫ (loopAction hθ F 1 0 σ⁻¹).hom.hom = 𝟙 _ := by
          rw [map_inv]
          exact congrArg Mon.Hom.hom (loopAction hθ F 1 0 σ).hom_inv_id
        have e2 := congrArg (· ≫ (loopAction hθ F 1 0 σ⁻¹).hom.hom) (h y)
        exact e2.symm.trans ((Category.assoc _ _ _).trans
          ((congrArg (y ≫ ·) e1).trans (Category.comp_id y))) }
  have hτ : τ ∈ H := fun y =>
    comp_conj_boundaryWord hθ (isMonodromyEndomorphism_loopAction hθ τ) y
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 ((isLift_one_torus_iff e).1 hρ)
  have h : ρ = τ ^ (-n) := Subtype.ext (by
    rw [← hn]
    simp [τ])
  exact (h ▸ H.zpow_mem hτ (-n) : ρ ∈ H) x

end Torus

end FurtherTheory.AGS
