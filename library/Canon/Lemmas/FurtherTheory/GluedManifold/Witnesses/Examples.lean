import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Basic
import Mathlib.Analysis.Complex.Circle

/-!
# Examples of spaces glued from disks

Products of spaces glued from disks are glued from disks, and so are the spheres and the tori.

## Main results

* `exists_isGluedClass`: the class of spaces glued from disks exists in every dimension.
* `IsGluedClass.prod`, `IsGluedClass.prod_real`: products, and the product with the line.
* `IsGluedClass.of_homeomorph_sphere`, `IsGluedClass.circle_prod`,
  `IsGluedClass.of_homeomorph_torus`: the spheres, the products with the circle, and the tori.
-/

universe u

open FactorizationHomology Set Metric

namespace FurtherTheory.GluedManifold

/-- The class of spaces glued from disks of dimension `n` exists: it is the intersection of all
properties with the two closure rules. -/
theorem exists_isGluedClass (n : ℕ) :
    ∃ P : ∀ (M : Type u) [TopologicalSpace M], Prop, IsGluedClass n P :=
  ⟨fun M _ => ∀ Q : ∀ (M : Type u) [TopologicalSpace M], Prop,
    (∀ (M : Type u) [TopologicalSpace M] (k : ℕ),
      (M ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) → Q M) →
    (∀ (M : Type u) [TopologicalSpace M] (f : C(M, ℝ)), IsCollarGluing n f →
      Q (f ⁻¹' Ico (-1 : ℝ) 1) → Q (f ⁻¹' Ioc (-1 : ℝ) 1) → Q ((f ⁻¹' {(0 : ℝ)}) × ℝ) → Q M) →
    Q M,
  { disks := fun M _ k e _ h _ => h M k e
    glue := fun M _ f hf h₁ h₂ h₀ Q hQ hQ' =>
      hQ' M f hf (h₁ Q hQ hQ') (h₂ Q hQ hQ') (h₀ Q hQ hQ')
    least := fun Q hQ hQ' _ _ h => h Q hQ hQ' }⟩

/-- The product of topological manifolds of dimensions `m` and `n` is a topological manifold of
dimension `m + n`. -/
theorem isManifold_prod {m n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (hM : IsCollarGluing.IsManifold m M) (hN : IsCollarGluing.IsManifold n N) :
    IsCollarGluing.IsManifold (m + n) (M × N) := by
  obtain ⟨_, _, ⟨_⟩⟩ := hM
  obtain ⟨_, _, ⟨_⟩⟩ := hN
  refine ⟨inferInstance, inferInstance, ⟨?_⟩⟩
  letI : ChartedSpace (EuclideanSpace ℝ (Fin (m + n)))
      (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) :=
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := n)).toHomeomorph.chartedSpace
  exact ChartedSpace.comp _
    (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) _

/-- The part of a product over a subset of the first factor. -/
def preimageFst {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (f : C(M, ℝ)) (S : Set ℝ) :
    ((f.comp ContinuousMap.fst : C(M × N, ℝ)) ⁻¹' S) ≃ₜ (f ⁻¹' S) × N where
  toFun x := (⟨x.1.1, x.2⟩, x.1.2)
  invFun x := ⟨(x.1.1, x.2), x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The function of a collar-gluing of a manifold `M` gives a collar-gluing of its product with a
manifold `N`. -/
theorem isCollarGluing_comp_fst {m n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {f : C(M, ℝ)} (hf : IsCollarGluing m f) (hN : IsCollarGluing.IsManifold n N) :
    IsCollarGluing (m + n) (f.comp ContinuousMap.fst : C(M × N, ℝ)) := by
  obtain ⟨φ, hφ⟩ := hf.exists_homeomorph_prod_Ioo
  refine isCollarGluing_of_homeomorph_prod (F := (f ⁻¹' {(0 : ℝ)}) × N) _
    (isManifold_prod hf.1 hN) (fun x => hf.2.1 x.1) ?_
    ((preimageFst f _).trans ((φ.prodCongr (Homeomorph.refl N)).trans
      (((Homeomorph.prodComm _ _).prodCongr (Homeomorph.refl N)).trans
        (Homeomorph.prodAssoc _ _ _)))) fun x => hφ _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (f ⁻¹' {(0 : ℝ)}) := ⟨fun x => by
      have hx : f x.1 = 0 := x.2
      rcases ((isCollarGluing_zero_iff f).1 hf).2 x.1 with h | h <;>
        exact absurd (h.symm.trans hx) (by norm_num)⟩
    exact ⟨ChartedSpace.empty _ _⟩
  · rw [Nat.sub_add_comm hm]
    exact (isManifold_prod hf.2.2.1 hN).2.2

namespace IsGluedClass

variable {m n : ℕ} {P Q R : ∀ (M : Type u) [TopologicalSpace M], Prop}
  {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The product of a space glued from disks with a manifold `N` whose products with disks are glued
from disks. -/
theorem prod_of_disks (hP : IsGluedClass m P) (hR : IsGluedClass (m + n) R)
    (hN : IsCollarGluing.IsManifold n N)
    (h : ∀ (D : Type u) [TopologicalSpace D] (k : ℕ), (D ≃ₜ Fin k × EuclideanSpace ℝ (Fin m)) →
      R (D × N)) (hM : P M) : R (M × N) := by
  refine hP.least (fun M _ => R (M × N)) h (fun M _ f hf h₁ h₂ h₀ => ?_) M hM
  refine hR.glue _ _ (isCollarGluing_comp_fst hf hN) (hR.of_homeomorph h₁ (preimageFst f _).symm)
    (hR.of_homeomorph h₂ (preimageFst f _).symm) (hR.of_homeomorph h₀ ?_)
  exact ((Homeomorph.prodAssoc _ _ _).trans (((Homeomorph.refl _).prodCongr
    (Homeomorph.prodComm _ _)).trans (Homeomorph.prodAssoc _ _ _).symm)).trans
      ((preimageFst f _).symm.prodCongr (Homeomorph.refl ℝ))

/-- The product of two spaces glued from disks is glued from disks. -/
theorem prod (hP : IsGluedClass m P) (hQ : IsGluedClass n Q) (hR : IsGluedClass (m + n) R)
    (hM : P M) (hN : Q N) : R (M × N) := by
  refine hP.prod_of_disks hR (hQ.isManifold hN) (fun D _ k e => ?_) hM
  refine hR.of_homeomorph (hQ.prod_of_disks (add_comm m n ▸ hR) (hP.isManifold (hP.disks D k e))
    (fun D' _ k' e' => ?_) hN) (Homeomorph.prodComm N D)
  refine hR.disks _ (k * k') ((Homeomorph.prodComm _ _).trans ((e.prodCongr e').trans
    ((Homeomorph.prodProdProdComm _ _ _ _).trans ?_)))
  exact finProdFinEquiv.toHomeomorphOfDiscrete.prodCongr
    EuclideanSpace.finAddEquivProd.toHomeomorph.symm

/-- The product of a space glued from disks with the line is glued from disks. -/
theorem prod_real (hP : IsGluedClass n P) (hR : IsGluedClass (n + 1) R) (hM : P M) :
    R (M × ℝ) := by
  obtain ⟨Q, hQ⟩ := exists_isGluedClass.{u} 1
  refine hR.of_homeomorph (hP.prod hQ hR hM (hQ.disks (ULift.{u} ℝ) 1 (Homeomorph.ulift.trans ?_)))
    ((Homeomorph.refl M).prodCongr Homeomorph.ulift)
  exact (Homeomorph.funUnique (Fin 1) ℝ).symm.trans
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph.trans (Homeomorph.uniqueProd _ _).symm)

/-- A finite discrete space is glued from disks of dimension `0`. -/
theorem of_finite (hP : IsGluedClass 0 P) [Finite M] [DiscreteTopology M] : P M := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  exact hP.disks M k (e.toHomeomorphOfDiscrete.trans (Homeomorph.prodUnique _ _).symm)

/-- The sphere of dimension `n` is glued from disks. -/
theorem of_homeomorph_sphere (hP : IsGluedClass n P)
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : P M := by
  induction n generalizing P M with
  | zero =>
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (0 + 1))) = 0 + 1) := ⟨by simp⟩
    have hd := (IsCollarGluing.isManifold_zero_iff.1 ⟨inferInstance, inferInstance,
      ⟨EuclideanSpace.instChartedSpaceSphere⟩⟩ :
        DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) ∧ _).1
    have := e.isEmbedding.discreteTopology
    have := e.symm.compactSpace
    have := finite_of_compact_of_discrete (X := M)
    exact hP.of_finite
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := exists_isGluedClass.{u} n
    obtain ⟨hf, ⟨e₀⟩⟩ := isCollarGluing_sphereHeight n
    obtain ⟨⟨p, hp⟩, q, hq⟩ := exists_sphereHeight_preimage_eq n
    let f : C(M, ℝ) := (sphereHeight n).comp ⟨e, e.continuous⟩
    have res : ∀ S : Set ℝ, (f ⁻¹' S) ≃ₜ (sphereHeight n ⁻¹' S) := fun S =>
      e.subtype fun _ => Iff.rfl
    have disk : ∀ (S : Set ℝ) (x), sphereHeight n ⁻¹' S = {x}ᶜ → P (f ⁻¹' S) := fun S x h =>
      hP.disks _ 1 ((res S).trans ((Homeomorph.setCongr h).trans
        ((nonempty_homeomorph_sphere_compl_singleton (n + 1) x).some.trans
          (Homeomorph.uniqueProd _ _).symm)))
    exact hP.glue M f (isCollarGluing_comp_homeomorph hf e) (disk _ p hp) (disk _ q hq)
      (hQ.prod_real hP (ih hQ ((res _).trans e₀)))

/-- The product of the circle with a space glued from disks is glued from disks. -/
theorem circle_prod (hP : IsGluedClass n P) (hR : IsGluedClass (n + 1) R) (hM : P M) :
    R (Circle × M) := by
  obtain ⟨Q, hQ⟩ := exists_isGluedClass.{u} 1
  have e : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
      simp [Submonoid.unitSphere]
  exact hR.of_homeomorph (hP.prod hQ hR hM (hQ.of_homeomorph_sphere (M := ULift.{u} Circle)
    (Homeomorph.ulift.trans e))) ((Homeomorph.prodComm _ _).trans
      (Homeomorph.ulift.prodCongr (Homeomorph.refl M)))

/-- The torus of dimension `n` is glued from disks. -/
theorem of_homeomorph_torus (hP : IsGluedClass n P) (e : M ≃ₜ (Fin n → Circle)) : P M := by
  induction n generalizing P M with
  | zero =>
    have := e.toEquiv.unique
    exact hP.of_finite
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := exists_isGluedClass.{u} n
    exact hP.of_homeomorph (hQ.circle_prod hP (ih hQ (M := ULift.{u} (Fin n → Circle))
      Homeomorph.ulift)) ((Homeomorph.prodComm _ _).trans ((Homeomorph.ulift.prodCongr
        (Homeomorph.funUnique (Fin 1) Circle).symm).trans
          ((Fin.appendHomeomorph n 1).trans e.symm)))

end IsGluedClass

end FurtherTheory.GluedManifold
