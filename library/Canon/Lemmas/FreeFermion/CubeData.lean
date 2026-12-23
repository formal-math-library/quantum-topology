import Canon.Lemmas.FreeFermion.MomentumRelations
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Cube pairs of momentum pairs

A matrix family constant near infinity, drawn into the cube, gives a pair on the cube relative to
its boundary; its class only depends on the family up to isometry.

## Main definitions

* `FreeFermion.cubePair`: two families on momentum space pulled back to the cube.
* `FreeFermion.cubeData`: a family drawn into the cube, with its limit as the reference.
-/

namespace FreeFermion

open Matrix AltlandZirnbauer
open scoped unitInterval InnerProductSpace

namespace Phases

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {Y : Set X} {n : Type}
  [Fintype n] [DecidableEq n]

/-- Pairs with equal fields are equal. -/
lemma _root_.FreeFermion.Data.eq_of_fields {d e : Data G τ Y n} (hR : d.rep = e.rep)
    (hH : d.H = e.H) (hH₀ : d.H₀ = e.H₀) : d = e := by
  cases d; cases e; subst hR hH hH₀; rfl

/-- A path of pairs for one representation keeps the class. -/
lemma cls_path (D : I → Data G τ Y n) (hrep : ∀ t, (D t).rep = (D 0).rep)
    (hH : Continuous fun p : X × I => (D p.2).H p.1)
    (hH₀ : Continuous fun p : X × I => (D p.2).H₀ p.1) : cls (D 0) = cls (D 1) := by
  have := cls_homotopy (n := n)
    ({ rep := (D 0).rep
       H := fun p => (D p.2).H p.1
       H₀ := fun p => (D p.2).H₀ p.1
       ham := isHam_cylinder hH (fun p => (D p.2).ham.herm _) (fun p => (D p.2).ham.unit _)
         fun i x t => hrep t ▸ (D t).ham.equiv i x
       ham₀ := isHam_cylinder hH₀ (fun p => (D p.2).ham₀.herm _) (fun p => (D p.2).ham₀.unit _)
         fun i x t => hrep t ▸ (D t).ham₀.equiv i x
       eqOn := fun p hp => (D p.2).eqOn hp.1 } : Data G (cylinderAct τ) (Y ×ˢ Set.univ) n)
  convert this using 2
  · exact Data.eq_of_fields rfl rfl rfl
  · exact Data.eq_of_fields (hrep 1) rfl rfl

end Phases

variable {L : CartanLabel} {d : ℕ} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m]

/-- The coordinates of a point of the cube, as a continuous map. -/
abbrev cubeValMap (d : ℕ) : C(Cube d, Fin d → ℝ) := ⟨cubeVal, continuous_cubeVal⟩

/-- The coordinates commute with the symmetries. -/
lemma cubeVal_momAct {G : Symm} (i : G.ι) (x : Cube d) :
    cubeVal (momAct G (cubeNeg d) i x) = momAct G (vecNeg d) i (cubeVal x) := by
  cases h : G.anti i
  · simp [momAct, h]
  · funext j; simp [momAct, h, vecNeg, cubeVal, cubeNeg, siAct]

/-- The nearest point commutes with the symmetries. -/
lemma cubeOf_momAct {G : Symm} (i : G.ι) (v : Fin d → ℝ) :
    cubeOf (momAct G (vecNeg d) i v) = momAct G (cubeNeg d) i (cubeOf v) := by
  cases h : G.anti i <;> simp [momAct, h, vecNeg, cubeOf_neg]

/-- Two families on momentum space pulled back to the cube. -/
def cubePair {G : Symm} {R : Rep G n} {A B : (Fin d → ℝ) → Matrix n n ℂ}
    (hA : IsHam R (momAct G (vecNeg d)) A) (hB : IsHam R (momAct G (vecNeg d)) B)
    (f : C(Cube d, Fin d → ℝ))
    (hf : ∀ i x, f (momAct G (cubeNeg d) i x) = momAct G (vecNeg d) i (f x))
    (heq : ∀ x ∈ cubeBoundary d, A (f x) = B (f x)) :
    Data G (momAct G (cubeNeg d)) (cubeBoundary d) n where
  rep := R
  H x := A (f x)
  H₀ x := B (f x)
  ham := hA.comp f hf
  ham₀ := hB.comp f hf
  eqOn := heq

omit [Fintype n] [DecidableEq n] in
/-- On the boundary a scaled family is the limit. -/
lemma rush_one_boundary (H : (Fin d → ℝ) → Matrix n n ℂ) (c : Matrix n n ℂ) {x : Cube d}
    (hx : x ∈ cubeBoundary d) : rush c H ((1 : I) : ℝ) (cubeVal x) = c := by
  simp [rush, norm_of_mem_boundary hx]

/-- The pair on the cube of a family constant near infinity. -/
noncomputable def cubeData {R : Rep (labelSymm L) n} {H : (Fin d → ℝ) → Matrix n n ℂ}
    {c : Matrix n n ℂ} (h : IsMomPair R H c) :
    Data (labelSymm L) (momAct _ (cubeNeg d)) (cubeBoundary d) n :=
  cubePair (isHam_rush h.ham h.hamLim h.radius.choose_spec 1) h.hamLim (cubeValMap d)
    cubeVal_momAct fun _ hx => rush_one_boundary H c hx

section Space

variable (P : MomentumPair L d) (b : OrthonormalBasis n ℂ P.space.carrier)

/-- The matrices of a momentum pair. -/
noncomputable def pairMat (v : Fin d → ℝ) : Matrix n n ℂ :=
  matOf b b (P.hamiltonian (WithLp.toLp 2 v))

/-- The matrices of a momentum pair form a family with a limit. -/
lemma isMomPair_pairMat :
    IsMomPair (spaceRep P.space b) (pairMat P b) (matOf b b P.atInfinity) := by
  have key : ∀ (i : (labelSymm L).ι) (v : Fin d → ℝ),
      (⟨WithLp.toLp 2, PiLp.continuous_toLp 2 _⟩ : C(Fin d → ℝ, MomSpace d))
        (momAct (labelSymm L) (vecNeg d) i v) = momAct (labelSymm L) (momNeg d) i
          ((⟨WithLp.toLp 2, PiLp.continuous_toLp 2 _⟩ : C(Fin d → ℝ, MomSpace d)) v) := by
    intro i v
    rcases i with _ | _ | _ <;> simp [momAct, momNeg, vecNeg]
  obtain ⟨r, hr⟩ := P.eventually_eq
  exact ⟨(isHam_matOf P.space b (momNeg d) (fun _ => rfl) P.hamiltonian.continuous
      P.isAdmissible).comp _ key,
    (isHam_matOf P.space b (momNeg d) (fun _ => rfl) continuous_const
      P.isAdmissible_atInfinity).comp _ key,
    ⟨r, fun v hv => congrArg (fun A : P.space.carrier →L[ℂ] P.space.carrier => matOf b b ⇑A)
      (hr (WithLp.toLp 2 v) (hv.trans_le (norm_ofLp_le _)))⟩⟩

omit [DecidableEq m] in
/-- The coordinates in the standard basis. -/
lemma coord_basisFun (x : EuclideanSpace ℂ m) :
    coord (EuclideanSpace.basisFun m ℂ) x = x.ofLp := by
  classical
  funext i
  simp [coord, EuclideanSpace.inner_single_left]

/-- Isometric families have one class on the cube. -/
lemma cls_cubeData_eq {R : Rep (labelSymm L) m} {K : (Fin d → ℝ) → Matrix m m ℂ}
    {c : Matrix m m ℂ} (h : IsMomPair R K c)
    (f : P.space.carrier ≃ₗᵢ[ℂ] EuclideanSpace ℂ m)
    (hT : ∀ ε hε v, f (P.space.timeReversalOp ε hε v) =
      (ofMatrix h).space.timeReversalOp ε hε (f v))
    (hC : ∀ ε hε v, f (P.space.particleHoleOp ε hε v) =
      (ofMatrix h).space.particleHoleOp ε hε (f v))
    (hS : ∀ hε v, f (P.space.chiralOp hε v) = (ofMatrix h).space.chiralOp hε (f v))
    (hH : ∀ k v, f (P.hamiltonian k v) = (ofMatrix h).hamiltonian k (f v))
    (hI : ∀ v, f (P.atInfinity v) = (ofMatrix h).atInfinity (f v)) :
    Phases.cls (cubeData (isMomPair_pairMat P b)) = Phases.cls (cubeData h) := by
  set e := EuclideanSpace.basisFun m ℂ
  set W : Matrix m n ℂ := matOf b e f
  have hW : ∀ v, W *ᵥ coord b v = (f v).ofLp := fun v => by
    rw [← coord_basisFun (f v)]
    exact matOf_mulVec b e f.toLinearEquiv.toLinearMap v
  have lin : ∀ (A : P.space.carrier →L[ℂ] P.space.carrier) (M : Matrix m m ℂ),
      (∀ v, (f (A v)).ofLp = M *ᵥ (f v).ofLp) → W * matOf b b A = M * W := fun A M hA =>
    eq_of_coord b fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hW]
      erw [matOf_mulVec b b A.toLinearMap]
      rw [← hA]
      exact hW _
  have surj : ∀ u : n → ℂ, ∃ v, coord b v = u := fun u => ⟨∑ i, u i • b i, funext fun i => by
    simp [coord, inner_sum, inner_smul_right, b.inner_eq_ite]⟩
  have anti : ∀ (T : P.space.carrier ≃ₗᵢ⋆[ℂ] P.space.carrier) (M : Matrix m m ℂ),
      (∀ v, (f (T v)).ofLp = M *ᵥ star (f v).ofLp) →
        W * matOf b b T = M * cj true W := fun T M hA =>
    eq_of_coord b fun u => by
      obtain ⟨v, hv⟩ := surj (star (coord b u))
      rw [← star_star (coord b u), ← hv, ← mulVec_mulVec, ← mulVec_mulVec, ← star_mulVec_eq, hW]
      erw [matOf_mulVec_anti b b T.toLinearEquiv.toLinearMap]
      rw [← hA]
      exact hW _
  have lin' : ∀ (S : P.space.carrier ≃ₗᵢ[ℂ] P.space.carrier) (M : Matrix m m ℂ),
      (∀ v, (f (S v)).ofLp = M *ᵥ (f v).ofLp) → W * matOf b b S = M * W := fun S M hA =>
    have := P.space.finiteDimensional
    lin (LinearMap.toContinuousLinearMap (𝕜 := ℂ) S.toLinearEquiv.toLinearMap) M hA
  refine (Phases.cls_iso (W := W) ⟨matOf_unitary b e f, ?_, ?_, fun x => ?_, fun x => ?_⟩).symm
  · ext i j
    rw [mul_apply, one_apply]
    calc ∑ k, W i k * Wᴴ k j = ⟪e i, e j⟫_ℂ := by
          rw [← (b.map f).sum_inner_mul_inner (e i) (e j)]
          simp [W, matOf]
      _ = _ := by rw [e.inner_eq_ite]
  · rintro (ε | ε | hA)
    · exact anti _ _ fun v => congrArg WithLp.ofLp (hT ε.1 ε.2 v)
    · exact anti _ _ fun v => congrArg WithLp.ofLp (hC ε.1 ε.2 v)
    · exact lin' _ _ fun v => congrArg WithLp.ofLp (hS hA.down v)
  · show W * rush _ (pairMat P b) _ _ = rush c K _ _ * W
    unfold rush
    split_ifs
    · refine lin _ _ fun v => ?_
      exact congrArg WithLp.ofLp (hH (WithLp.toLp 2 _) v)
    · exact lin _ _ fun v => congrArg WithLp.ofLp (hI v)
  · exact lin _ _ fun v => congrArg WithLp.ofLp (hI v)

end Space

end FreeFermion
