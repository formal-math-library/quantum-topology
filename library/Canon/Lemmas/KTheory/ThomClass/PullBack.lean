/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.Opposite
import Canon.Lemmas.FurtherProofs.PushForward.Localise.FixedLines
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesPull

/-!
# Pull-backs of equivariant classes and of Thom classes

An equivariant class does not change when it is pulled back along an element of the group.  A map of
representations that lifts to the spinors pulls the Thom class back to the Thom class, and to its
product with a character if it lifts up to this character.

## Main definitions

* `KTheory.scalarRestrict`: an equivariant class as one for a subgroup.

## Main results

* `KTheory.scalarPull_smul`: equivariant classes are invariant.
* `KTheory.SpinorModule.scalarPull_thomClass_eq_twistClass`: Thom classes along maps of spinors.
* `KTheory.SpinorModule.scalarPull_thomClass_eq_neg`: Thom classes along odd maps.
-/

noncomputable section

open Matrix Topology

namespace KTheory

open CompactOperatorBundle

variable {G K V W : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]

/-- The trivial character changes no class. -/
theorem twistClass_one {R : Type*} [Semiring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)} {ν : G →* ℂ}
    (hν : Continuous ν) (h : ∀ g, ν g = 1) (z : equivariantK0 σ) : twistClass hν z = z := by
  obtain rfl : ν = 1 := MonoidHom.ext h
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := twistClass hν)
    (ψ := AddMonoidHom.id _) fun P => ?_) z
  rw [twistClass_of, AddMonoidHom.id_apply]
  refine congrArg equivariantK0.of ?_
  obtain ⟨n, ρ, hρ, e, he, hq⟩ := P
  have h : scalarTwistRep 1 ρ = ρ := MonoidHom.ext fun g => one_smul ℂ (ρ g)
  simp only [twistIdempotent]
  congr 1

/-- **The restriction to a subgroup** of an equivariant class of scalar functions. -/
def scalarRestrict [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] (H : Subgroup G) :
    ScalarK G V →+ ScalarK H V :=
  scalarPull (ψ := H.subtype) continuous_subtype_val isProperMap_id fun _ _ => rfl

/-- **Equivariant classes are invariant**: the pull-back does not change when the map is followed by
an element of the group that commutes with the image of the other group. -/
theorem scalarPull_smul [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
    [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W] {ψ : K →* G} (hψ : Continuous ψ)
    {v v' : W → V} (hv : IsProperMap v) (hvg : ∀ k w, v (k • w) = ψ k • v w)
    (hv' : IsProperMap v') (hvg' : ∀ k w, v' (k • w) = ψ k • v' w) {g : G}
    (hg : ∀ k, Commute g (ψ k)) (h : ∀ w, v' w = g • v w) (u : ScalarK G V) :
    scalarPull hψ hv' hvg' u = scalarPull hψ hv hvg u := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := scalarPull hψ hv' hvg')
    (ψ := scalarPull hψ hv hvg) fun P => ?_) u
  rw [scalarPull, scalarPull, restrictMap_of, restrictMap_of]
  let F := sectionUnitMap (scalarsComp (G := G) (K := K) hv)
  let F' := sectionUnitMap (scalarsComp (G := G) (K := K) hv')
  have hF : ∀ a, F ((trivialTwisting G V ℂ).action g⁻¹ a) = F' a := fun a => by
    refine Unitization.ext ?_ ?_
    · rw [fst_sectionUnitMap, fst_sectionUnitMap, CompactOperatorBundle.fst_action]
    · rw [snd_sectionUnitMap, snd_sectionUnitMap, snd_action]
      refine Subtype.ext (funext fun r => ?_)
      let r' : (trivialProjectiveRep G ℂ).Frames V := (v r.1, r.2)
      have hr : g⁻¹⁻¹ • r' = (v' r.1, r.2) := by
        rw [inv_inv, smul_trivialTwisting, h]
      exact congrArg a.snd.1 hr
  let c (M : Matrix (Fin P.rank) (Fin P.rank) ℂ) := M.map (algebraMap ℂ
    (Unitization ℂ (trivialTwisting K W ℂ).sectionAlgebra))
  have hone (g h : G) (hgh : g * h = 1) : c (P.rep g) * c (P.rep h) = 1 := by
    refine (Matrix.map_mul ..).symm.trans ?_
    rw [← map_mul, hgh, map_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hc (M : Matrix (Fin P.rank) (Fin P.rank) ℂ) : (M.map (algebraMap ℂ _)).map F = c M :=
    Matrix.ext fun i j => AlgHom.commutes F (M i j)
  have hconj : c (P.rep g⁻¹) * P.matrix.map F' = P.matrix.map F * c (P.rep g⁻¹) := by
    have h1 := congrArg (Matrix.map · F) (P.equivariant g⁻¹)
    simp only [Matrix.map_mul, hc] at h1
    rw [show P.matrix.map F' = (P.matrix.map ((trivialTwisting G V ℂ).action g⁻¹)).map F from
      Matrix.ext fun i j => (hF (P.matrix i j)).symm]
    exact h1
  exact equivariantK0.of_eq_of_equivalent (IdemEquiv.of_conj
    (intertwines_map_algebraMap (u := P.rep g⁻¹) fun k => (map_mul P.rep _ _).symm.trans
      ((congrArg P.rep (hg k).inv_left.eq.symm).trans (map_mul P.rep _ _)))
    (intertwines_map_algebraMap (u := P.rep g) fun k => (map_mul P.rep _ _).symm.trans
      ((congrArg P.rep (hg k).eq.symm).trans (map_mul P.rep _ _))) (hone _ _ (mul_inv_cancel g))
    (hone _ _ (inv_mul_cancel g)) (mapIdempotent _ hψ P).isIdempotentElem
    (mapIdempotent _ hψ P).equivariant hconj)

/-- The projections on the even and the odd spinors in terms of the grading. -/
theorem SpinorModule.evenProj_eq [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
    {q : V → ℝ} (S : SpinorModule G V q) :
    S.evenProj = (2⁻¹ : ℂ) • (1 + (S.evenProj - S.oddProj)) ∧
      S.oddProj = (2⁻¹ : ℂ) • (1 - (S.evenProj - S.oddProj)) := by
  constructor <;>
  · rw [← S.oddProj_mul_self.2.2.2.2]
    module

variable [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W]
  {q : V → ℝ} {q' : W → ℝ}

/-- **Thom classes along maps of spinors.**  If a proper map of representations lifts to the
spinors, up to a character of the group, then it takes the Thom class to the Thom class times the
character. -/
theorem SpinorModule.scalarPull_thomClass_eq_twistClass (S : SpinorModule G V q)
    (S' : SpinorModule K W q') {ψ : K →* G} (hψ : Continuous ψ) {v : W → V} (hv : IsProperMap v)
    (hvg : ∀ k w, v (k • w) = ψ k • v w) (hq : ∀ w, q (v w) = q' w) {ν : K →* ℂ}
    (hν : Continuous ν) {U : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S'.m)) ℂ}
    {U' : Matrix (Fin (2 ^ S'.m)) (Fin (2 ^ S.m)) ℂ} (h : U * U' = 1) (h' : U' * U = 1)
    (hrep : ∀ k, S.rep (ψ k) * U = U * (ν k • S'.rep k)) (heven : S.evenProj * U = U * S'.evenProj)
    (hcl : ∀ w, S.clifford (v w) * U = U * S'.clifford w) :
    scalarPull hψ hv hvg S.thomClass = twistClass hν S'.thomClass := by
  let F := sectionUnitMap (scalarsComp (G := G) (K := K) hv)
  let c {n m : Type} (M : Matrix n m ℂ) := M.map (algebraMap ℂ
    (Unitization ℂ (trivialTwisting K W ℂ).sectionAlgebra))
  have hmul {n m k : Type} [Fintype m] (M : Matrix n m ℂ) (N : Matrix m k ℂ) :
      c M * c N = c (M * N) := (Matrix.map_mul ..).symm
  have hodd : S.oddProj = U * S'.oddProj * U' := by
    rw [← sub_eq_of_eq_add' S.oddProj_mul_self.2.2.2.2.symm,
      ← sub_eq_of_eq_add' S'.oddProj_mul_self.2.2.2.2.symm, Matrix.mul_sub, Matrix.sub_mul,
      ← heven, Matrix.mul_assoc S.evenProj, Matrix.mul_one, h, Matrix.mul_one]
  have hev : S.evenProj = U * S'.evenProj * U' := by
    rw [← heven, Matrix.mul_assoc, h, Matrix.mul_one]
  have hclif (w : W) : S.clifford (v w) = U * S'.clifford w * U' := by
    rw [← hcl, Matrix.mul_assoc, h, Matrix.mul_one]
  have hgraph (w : W) : S.graphProj (v w) = U * S'.graphProj w * U' := by
    rw [graphProj, graphProj, hq, hodd, hev, hclif]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  have key {e : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) _} {f : Matrix (Fin (2 ^ S'.m)) _ _}
      (he : IsIdempotentElem e) (heq : Intertwines (trivialTwisting K W ℂ).action
        (S.rep.comp ψ) (S.rep.comp ψ) e) (hef : e = c U * f * c U') :
      IdemEquiv (trivialTwisting K W ℂ).action (S.rep.comp ψ) e (scalarTwistRep ν S'.rep) f := by
    refine IdemEquiv.of_conj (w := c U') (w' := c U) (intertwines_map_algebraMap fun k => ?_)
      (intertwines_map_algebraMap fun k => hrep k) ?_ ?_ he heq ?_
    · calc ν k • S'.rep k * U' = U' * U * (ν k • S'.rep k) * U' := by rw [h', Matrix.one_mul]
        _ = U' * S.rep (ψ k) := by
          rw [Matrix.mul_assoc U', ← hrep, ← Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
    · rw [hmul, h]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    · rw [hmul, h']
      exact Matrix.map_one _ (map_zero _) (map_one _)
    · rw [hef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, h']
      have h1 : c (1 : Matrix (Fin (2 ^ S'.m)) _ ℂ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
      rw [h1, Matrix.one_mul]
  have hm : S.graphMatrix.map F = c U * S'.graphMatrix * c U' := by
    refine matrix_ext ?_ fun r => ?_
    · have h1 : (S.graphMatrix.map F).map (Unitization.fstHom ℂ _) = S.oddProj := by
        rw [← S.graphMatrix_map_fst, Matrix.map_map]
        exact Matrix.ext fun i j => fst_sectionUnitMap _ _
      have h2 {n m : Type} (M : Matrix n m ℂ) : (c M).map (Unitization.fstHom ℂ _) = M :=
        Matrix.ext fun i j => Unitization.fst_inl ℂ _
      rw [h1, Matrix.map_mul, Matrix.map_mul, h2, h2, S'.graphMatrix_map_fst, hodd]
    · have h1 : (S.graphMatrix.map F).map (evalAt r) =
          (S.graphProj (v r.1)).map (algebraMap ℂ (ℂ →L[ℂ] ℂ)) := by
        refine Eq.trans ?_ (S.graphMatrix_map_evalAt (v r.1, r.2))
        rw [Matrix.map_map]
        refine Matrix.ext fun i j => ?_
        simp [F, sectionUnitMap, evalAt, Unitization.lift_apply, scalarsComp,
          Unitization.algebraMap_eq_inl]
        rfl
      have h2 {n m : Type} (M : Matrix n m ℂ) :
          (c M).map (evalAt r) = M.map (algebraMap ℂ (ℂ →L[ℂ] ℂ)) :=
        Matrix.ext fun i j => AlgHom.commutes (evalAt r) (M i j)
      rw [h1, Matrix.map_mul, Matrix.map_mul, h2, h2, S'.graphMatrix_map_evalAt, hgraph,
        Matrix.map_mul, Matrix.map_mul]
  have hm' : (S.oddProj.map (algebraMap ℂ _)).map F = c U * c S'.oddProj * c U' := by
    rw [hmul, hmul, ← hodd]
    exact Matrix.ext fun i j => AlgHom.commutes F (S.oddProj i j)
  rw [thomClass, thomClass, map_sub, map_sub, scalarPull, restrictMap_of, restrictMap_of,
    twistClass_of, twistClass_of]
  exact congrArg₂ (· - ·)
    (equivariantK0.of_eq_of_equivalent (key (mapIdempotent _ hψ S.graphIdempotent).isIdempotentElem
      (mapIdempotent _ hψ S.graphIdempotent).equivariant hm))
    (equivariantK0.of_eq_of_equivalent (key (mapIdempotent _ hψ S.oddIdempotent).isIdempotentElem
      (mapIdempotent _ hψ S.oddIdempotent).equivariant hm'))

/-- **Thom classes along odd maps of spinors.**  If a proper map of representations lifts to the
spinors, up to a character of the group, and the lift exchanges even and odd spinors, then it takes
the Thom class to minus the Thom class times the character. -/
theorem SpinorModule.scalarPull_thomClass_eq_neg (S : SpinorModule G V q)
    (S' : SpinorModule K W q') {ψ : K →* G} (hψ : Continuous ψ) {v : W → V} (hv : IsProperMap v)
    (hvg : ∀ k w, v (k • w) = ψ k • v w) (hq : ∀ w, q (v w) = q' w) {ν : K →* ℂ}
    (hν : Continuous ν) {U : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S'.m)) ℂ}
    {U' : Matrix (Fin (2 ^ S'.m)) (Fin (2 ^ S.m)) ℂ} (h : U * U' = 1) (h' : U' * U = 1)
    (hrep : ∀ k, S.rep (ψ k) * U = U * (ν k • S'.rep k)) (heven : S.evenProj * U = U * S'.oddProj)
    (hcl : ∀ w, S.clifford (v w) * U = U * S'.clifford w) :
    scalarPull hψ hv hvg S.thomClass = -twistClass hν S'.thomClass := by
  obtain ⟨ho, he, heo, hoe, hone⟩ := S'.oddProj_mul_self
  generalize hγ : S'.evenProj - S'.oddProj = γ
  have hγγ : γ * γ = 1 := by
    rw [← hone, ← hγ, sub_mul, mul_sub, mul_sub, ho, he, heo, hoe]
    abel
  have hγO : S'.oddProj * γ = γ * S'.oddProj := by
    rw [← hγ, mul_sub, sub_mul, heo, hoe]
  have hcγ (w : W) : S'.clifford w * γ = -(γ * S'.clifford w) := by
    obtain ⟨h₁, h₂⟩ := S'.evenProj_clifford w
    rw [← hγ, mul_sub, sub_mul, h₁, h₂, neg_sub]
  have hrγ (k : K) : S'.rep k * γ = γ * S'.rep k := by
    rw [← hγ, mul_sub, sub_mul, (S'.rep_oddProj k).1, (S'.rep_oddProj k).2]
  rw [← map_neg, ← S'.thomClass_opposite]
  refine S.scalarPull_thomClass_eq_twistClass S'.opposite hψ hv hvg hq hν (U := U * γ)
    (U' := γ * U') ?_ ?_ (fun k => ?_) ?_ fun w => ?_
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc γ, hγγ, Matrix.one_mul, h]
  · show γ * U' * (U * γ) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U', h', Matrix.one_mul, hγγ]
  · show S.rep (ψ k) * (U * γ) = U * γ * ν k • S'.rep k
    rw [← Matrix.mul_assoc, hrep, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hrγ, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, heven, Matrix.mul_assoc, hγO, ← Matrix.mul_assoc]
    exact congrArg (U * γ * ·) S'.evenProj_opposite.symm
  · show S.clifford (v w) * (U * γ) = U * γ * -S'.clifford w
    rw [← Matrix.mul_assoc, hcl, Matrix.mul_assoc, hcγ, Matrix.mul_neg, Matrix.mul_neg,
      Matrix.mul_assoc]

end KTheory

end
