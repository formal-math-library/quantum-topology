/-
The top cohomology of a circle.
-/
import Canon.FoamCategories.Webster.Proofs.CapModules
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.BaseValue
import Canon.Lemmas.FloerLinks.Webster.BoxCrossingSymmetry
import Canon.Lemmas.FloerLinks.Webster.DerivedTop
import Canon.Lemmas.FloerLinks.Webster.DiagramFunctor
import Canon.Lemmas.FloerLinks.Webster.EulerShift
import Canon.Lemmas.FloerLinks.Webster.Moves.ArcLabels
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxPairing
import Canon.Lemmas.FoamCategories.Webster.FundamentalCupValue
import Canon.Lemmas.FoamCategories.Webster.LongestWords

/-!
# The top cohomology of a circle

The value of a circle at the ground field has no cohomology above the degree `2ρ^∨(μ)`, and in
that degree a line in internal degree `-2 D ⟨μ, ρ⟩`, for the left label `μ`: it is the module of
the box paired with its reflection, moved by the shift of the cup (Webster, Proposition 7.5 and
Definition 7.4). These numbers are those of the dual label, so the circle of a pair and that of
the exchanged pair differ by no shift but zero.

## Main results

* `FloerLinks.Webster.finrank_capValue_cupValue`
* `FloerLinks.Webster.finrank_cohomology_circle`
* `FloerLinks.Webster.hasRigidCircles`
-/

universe u v

open CategoryTheory Limits HomologicalComplex MulOpposite
open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open TensorProductAlgebra (regularZero)
open RightGradedModuleCat.GradedBimodule (rightAct_tmul)

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}

omit [Fintype I] [DecidableEq I] in
/-- The pieces of a tensor product commute with a shift of the grading. -/
theorem finrank_piece_tensorWith_gradingShift {l l' : ℕ} {ls : Fin l → I → ℕ}
    {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    (M : Mod C Q D ls ν) (s : StendhalTriple ls' ν') (a q : ℤ) :
    Module.finrank k ((piece C Q D ls' s q).obj
        ((tensorWith P).obj ((gradingShift C Q D ls ν (-a)).obj M))) =
      Module.finrank k ((piece C Q D ls' s (q + a)).obj ((tensorWith P).obj M)) :=
  ((piece C Q D ls' s q).mapIso ((finiteBimoduleShiftIso (TensorProductAlgebra.flipHom Q ls)
    (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P
      (-a)).app M) ≪≫
    (gradingShiftPieceIso C Q D ls' s a q).app ((tensorWith P).obj M)).toLinearEquiv.finrank_eq

section Box

variable (lam : I → ℕ)

variable (C w) in
/-- The labels of a pair. -/
abbrev pairLabels : Fin 2 → I → ℕ := ![lam, dualWeight C w lam]

variable (C Q w) in
/-- The block below the cap of a pair. -/
abbrev PairAlgebra : Type (max u v) :=
  TensorProductAlgebra Q (pairLabels C w lam)
    ((0 : Multiset I) + capContent C w (pairLabels C w lam) 0)

variable (C Q w) in
/-- The block above the cap of a pair. -/
abbrev EmptyAlgebra : Type (max u v) :=
  TensorProductAlgebra Q (pairLabels C w lam ∘ gapSkip 0) (0 : Multiset I)

variable (C Q w) in
/-- The box as the block below the cap of a pair, with nothing outside it. -/
def boxBelow : Block C Q w lam (dualWeight C w lam) ≃ₐ[k] PairAlgebra C Q w lam :=
  belowEquiv C Q w (pairLabels C w lam)

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
theorem boxBelow_flip (z : Block C Q w lam (dualWeight C w lam)) :
    boxBelow C Q w lam (TensorProductAlgebra.flip Q _ z) =
      TensorProductAlgebra.flip Q _ (boxBelow C Q w lam z) :=
  relabelEquiv_flip Q _ _ z

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
theorem boxBelow_mem_grading {i : ℤ} {z : Block C Q w lam (dualWeight C w lam)} :
    boxBelow C Q w lam z ∈ grading C Q D (pairLabels C w lam)
        ((0 : Multiset I) + capContent C w (pairLabels C w lam) 0) i ↔
      z ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
        ![lam, dualWeight C w lam] (content C w lam) i :=
  relabelEquiv_mem_grading Q _ _ _ _

omit [Fintype I] [DecidableEq I] in
theorem boxBelow_mem_boxKilled_iff (x : CapPlace (pairLabels C w lam) 0 (0 : Multiset I))
    (u : Block C Q w lam (dualWeight C w lam)) :
    boxBelow C Q w lam u ∈ boxKilled C Q D w x ↔
      TensorProductAlgebra.flip Q _ u ∈ killedSpan C Q D w lam :=
  mem_boxKilled_zero_iff x u

variable (x : CapPlace (pairLabels C w lam) 0 (0 : Multiset I))

variable (C Q D w) in
/-- The generator of the bimodule of the cup of a pair. -/
def cupGenerator : (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).carrier :=
  capClassOf (D := D) (capTensor C Q w 1 x 1)

variable (C Q D w)
  [Module.Finite k (RestrictScalars k (EmptyAlgebra C Q w lam)
    (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).carrier)]

/-- The value of the cup of a pair at the ground field. -/
abbrev cupValue : Mod C Q D (pairLabels C w lam)
    ((0 : Multiset I) + capContent C w (pairLabels C w lam) 0) :=
  (tensorWith (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I))).obj
    (regularZero (form C D) (symmetrizer C D) Q (pairLabels C w lam ∘ gapSkip 0))

/-- Tensoring the unit of the ground field. -/
def unitTensor : (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).carrier →+
    (cupValue C Q w D lam).obj.carrier :=
  tensorOf (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I))
    (regularZero (form C D) (symmetrizer C D) Q (pairLabels C w lam ∘ gapSkip 0)).obj
    (1 : EmptyAlgebra C Q w lam)

/-- The block below the cap, sent to the value of the cup by the generator. -/
def cupValueMap : PairAlgebra C Q w lam →ₗ[k]
    (toVector C Q D (pairLabels C w lam)).obj (cupValue C Q w D lam) where
  toFun b := b • unitTensor C Q w D lam (cupGenerator C Q w D lam x)
  map_add' a b := add_smul a b (unitTensor C Q w D lam (cupGenerator C Q w D lam x))
  map_smul' r b := by
    show (r • b) • unitTensor C Q w D lam (cupGenerator C Q w D lam x) =
      algebraMap k (PairAlgebra C Q w lam) r • b •
        unitTensor C Q w D lam (cupGenerator C Q w D lam x)
    rw [Algebra.smul_def, mul_smul_obj]

variable {C Q D w}

omit [Fintype I] [Module.Finite k (RestrictScalars k (EmptyAlgebra C Q w lam)
  (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).carrier)] in
theorem tmul_smul_cupGenerator (b : PairAlgebra C Q w lam) :
    ((1 : EmptyAlgebra C Q w lam) ⊗ₜ[k] b :
        EmptyAlgebra C Q w lam ⊗[k] PairAlgebra C Q w lam) •
      (show (coevaluationBimodule C Q D w (pairLabels C w lam) 0 0).carrier from
        cupGenerator C Q w D lam x) =
      capClassOf (D := D) (capTensor C Q w 1 x (TensorProductAlgebra.flip Q _ b)) := by
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  refine congrArg _ ?_
  show (1 ⊗ₜ[k] b : EmptyAlgebra C Q w lam ⊗[k] PairAlgebra C Q w lam) *
    capTensor C Q w 1 x 1 = _
  rw [tmul_mul_capTensor, one_mul]

omit [Fintype I] in
theorem cupValueMap_apply (b : PairAlgebra C Q w lam) :
    cupValueMap C Q w D lam x b = unitTensor C Q w D lam
      (capClassOf (D := D) (capTensor C Q w 1 x (TensorProductAlgebra.flip Q _ b))) := by
  rw [← tmul_smul_cupGenerator]
  refine (rightAct_tmul (A := EmptyAlgebra C Q w lam)
    (P := (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).carrier)
    (TensorProductAlgebra.flipHom Q _ b) _ (cupGenerator C Q w D lam x)).trans (congrArg _ ?_)
  show ((1 : EmptyAlgebra C Q w lam) ⊗ₜ[k]
      TensorProductAlgebra.flip Q _ (TensorProductAlgebra.flip Q _ b) :
      EmptyAlgebra C Q w lam ⊗[k] PairAlgebra C Q w lam) •
    (show (coevaluationBimodule C Q D w (pairLabels C w lam) 0 0).carrier from
      cupGenerator C Q w D lam x) = _
  rw [TensorProductAlgebra.flip_flip]

variable (hcap : HasCapModules C Q D w (pairLabels C w lam) 0 (0 : Multiset I))
include hcap

omit [Fintype I] in
theorem cupValueMap_eq_zero_iff (b : PairAlgebra C Q w lam) :
    cupValueMap C Q w D lam x b = 0 ↔ (boxBelow C Q w lam).symm b ∈ killedSpan C Q D w lam := by
  have hscalar : ∀ r : k, algebraMap k (EmptyAlgebra C Q w lam) r •
      (show (regularZero (form C D) (symmetrizer C D) Q
        (pairLabels C w lam ∘ gapSkip 0)).obj.carrier from (1 : EmptyAlgebra C Q w lam)) = 0 →
        r = 0 := fun r hr =>
    (TensorProductAlgebra.algebraMap_zero_bijective Q (pairLabels C w lam ∘ gapSkip 0)).1
      ((mul_one _).symm.trans (hr.trans (map_zero _).symm))
  have h1 : cupValueMap C Q w D lam x b = 0 ↔
      capClassOf (D := D) (capTensor C Q w 1 x (TensorProductAlgebra.flip Q _ b)) = 0 := by
    rw [cupValueMap_apply]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hp
      exact tensorOf_ne_zero _ _ _ _ _ (surjective_algebraMap_empty Q _ _) _ _ hscalar _ hp h
    · rw [h]
      exact map_zero _
  rw [h1]
  refine (Submodule.Quotient.mk_eq_zero _).trans (((hcap x).1 _).trans ?_)
  rw [← (boxBelow C Q w lam).apply_symm_apply (TensorProductAlgebra.flip Q _ b)]
  refine (boxBelow_mem_boxKilled_iff lam x _).trans ?_
  have hflip : TensorProductAlgebra.flip Q _
      ((boxBelow C Q w lam).symm (TensorProductAlgebra.flip Q _ b)) =
        (boxBelow C Q w lam).symm b := by
    refine (boxBelow C Q w lam).injective ?_
    rw [boxBelow_flip, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      TensorProductAlgebra.flip_flip]
  rw [hflip]

omit [Fintype I] [Module.Finite k (RestrictScalars k (EmptyAlgebra C Q w lam)
  (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).carrier)] in
/-- Every element of the bimodule of the cup is a class of a diagram below the cap. -/
theorem exists_eq_capClassOf
    (p : (coevaluationBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).carrier) :
    ∃ z, p = capClassOf (D := D) (capTensor C Q w 1 x z) := by
  obtain ⟨z, hz⟩ := exists_smul_eq_capClassOf hcap x p
  have h1 : (TensorProductAlgebra.idem Q (pairLabels C w lam ∘ gapSkip 0) x.triple ⊗ₜ[k]
      (1 : PairAlgebra C Q w lam) : EmptyAlgebra C Q w lam ⊗[k] PairAlgebra C Q w lam) = 1 := by
    rw [idem_eq_one]
    rfl
  rw [h1, one_smul] at hz
  exact ⟨z, hz⟩

omit [Fintype I] in
theorem cupValueMap_surjective : Function.Surjective (cupValueMap C Q w D lam x) := by
  intro y
  induction y using BalancedTensorProduct.tmul_induction with
  | zero => exact ⟨0, map_zero _⟩
  | add y y' hy hy' =>
    obtain ⟨b, rfl⟩ := hy
    obtain ⟨b', rfl⟩ := hy'
    exact ⟨b + b', map_add _ b b'⟩
  | tmul m p =>
    obtain ⟨r, hr⟩ := surjective_algebraMap_empty Q (pairLabels C w lam ∘ gapSkip 0)
      (0 : Multiset I) (show EmptyAlgebra C Q w lam from m)
    let q : (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).carrier :=
      algebraMap k (EmptyAlgebra C Q w lam) r • p
    have hq := exists_eq_capClassOf lam x hcap q
    obtain ⟨z, hz⟩ := hq
    refine ⟨TensorProductAlgebra.flip Q _ z, (cupValueMap_apply lam x _).trans ?_⟩
    refine (congrArg (fun z' => unitTensor C Q w D lam
      (capClassOf (D := D) (capTensor C Q w 1 x z'))) (TensorProductAlgebra.flip_flip Q _ z)).trans
        ((congrArg (unitTensor C Q w D lam) hz.symm).trans ?_)
    refine ((tensorOf_scalar (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
      (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I))
      (regularZero (form C D) (symmetrizer C D) Q (pairLabels C w lam ∘ gapSkip 0)).obj r
      (1 : EmptyAlgebra C Q w lam) p).1.symm).trans ?_
    refine congrArg (fun m => tensorOf (TensorProductAlgebra.flipHom Q _)
      (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
      (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I))
      (regularZero (form C D) (symmetrizer C D) Q (pairLabels C w lam ∘ gapSkip 0)).obj m p) ?_
    show algebraMap k (EmptyAlgebra C Q w lam) r * 1 = _
    rw [mul_one]
    exact hr

omit [Fintype I] hcap in
theorem cupValueMap_mem_deg {m : ℤ} {b : PairAlgebra C Q w lam}
    (hb : b ∈ grading C Q D (pairLabels C w lam)
      ((0 : Multiset I) + capContent C w (pairLabels C w lam) 0) m) :
    (ofVector (cupValueMap C Q w D lam x b) : (cupValue C Q w D lam).obj.carrier) ∈
      (cupValue C Q w D lam).obj.deg (m - (D : ℤ) * boxShift C w lam) := by
  have hγ : cupGenerator C Q w D lam x ∈
      (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).deg
        (-((D : ℤ) * boxShift C w lam)) := by
    have h1 : (1 : PairAlgebra C Q w lam) ∈ grading C Q D (pairLabels C w lam)
        ((0 : Multiset I) + capContent C w (pairLabels C w lam) 0) 0 :=
      SetLike.GradedOne.one_mem
    have h := capClassOf_mem_deg (capTensor_mem_grading x h1)
    rw [zero_sub] at h
    exact h
  have hone : (1 : EmptyAlgebra C Q w lam) ∈
      (regularZero (form C D) (symmetrizer C D) Q (pairLabels C w lam ∘ gapSkip 0)).obj.deg 0 :=
    TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D)
  have h := tensorOf_mem_deg (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
    (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)) _ hone hγ
  have h' := (cupValue C Q w D lam).obj.smul_mem hb h
  rw [show m - (D : ℤ) * boxShift C w lam = m + (0 + -((D : ℤ) * boxShift C w lam)) by ring]
  exact h'

variable (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
include hC hw

/-- What the box kills in the value of the cup is the kernel of the pairing with the reflection,
read on the line `e' z e`. -/
theorem exists_killedPart_eq_ker {u₀ : Block C Q w lam (dualWeight C w lam)} (hu₀ : u₀ ≠ 0)
    (hline : ∀ z, ∃ c : k, flipBoxElt C Q w lam * z * boxElt C Q w lam = c • u₀) :
    ∃ θ : (toVector C Q D (pairLabels C w lam)).obj (cupValue C Q w D lam) →ₗ[k] k,
      (∀ b, flipBoxElt C Q w lam * (boxBelow C Q w lam).symm b * boxElt C Q w lam =
        θ (cupValueMap C Q w D lam x b) • u₀) ∧
        killedPart x (cupValue C Q w D lam) = LinearMap.ker θ := by
  let φ := boxBelow C Q w lam
  let gl := cupValueMap C Q w D lam x
  have hsurj : Function.Surjective gl := cupValueMap_surjective lam x hcap
  have hcancel : ∀ c c' : k, c • u₀ = c' • u₀ → c = c' := fun c c' h => by
    by_contra hne
    rw [Algebra.smul_def, Algebra.smul_def, ← sub_eq_zero, ← sub_mul, ← map_sub] at h
    refine hu₀ ?_
    rw [← one_mul u₀, ← map_one (algebraMap k (Block C Q w lam (dualWeight C w lam))),
      ← inv_mul_cancel₀ (sub_ne_zero.2 hne), map_mul, mul_assoc, h, mul_zero]
  choose c hc using fun b => hline (φ.symm b)
  have hwd : ∀ b b', gl b = gl b' → c b = c b' := fun b b' h => by
    refine hcancel _ _ ?_
    rw [← hc, ← hc, ← sub_eq_zero, ← sub_mul, ← mul_sub, ← map_sub]
    have h0 : gl (b - b') = 0 := by
      show (b - b') • unitTensor C Q w D lam (cupGenerator C Q w D lam x) = 0
      rw [sub_smul, sub_eq_zero]
      exact h
    simpa using flip_boxElt_mul_eq_zero C Q D w lam hC hw
      ((cupValueMap_eq_zero_iff lam x hcap _).1 h0) 1
  obtain ⟨s, hs⟩ := hsurj.hasRightInverse
  let θ : (toVector C Q D (pairLabels C w lam)).obj (cupValue C Q w D lam) →ₗ[k] k :=
    { toFun := fun y => c (s y)
      map_add' := fun y y' => by
        rw [hwd (s (y + y')) (s y + s y') (by rw [hs, map_add, hs, hs])]
        refine hcancel _ _ ?_
        rw [add_smul, ← hc, ← hc, ← hc, map_add, mul_add, add_mul]
      map_smul' := fun r y => by
        rw [hwd (s (r • y)) (r • s y) (by rw [hs, map_smul, hs])]
        refine hcancel _ _ ?_
        rw [RingHom.id_apply, smul_eq_mul, mul_smul, ← hc, ← hc, map_smul, mul_smul_comm,
          smul_mul_assoc] }
  have hθg : ∀ b, flipBoxElt C Q w lam * φ.symm b * boxElt C Q w lam = θ (gl b) • u₀ := fun b => by
    rw [show θ (gl b) = c b from hwd _ _ (hs _)]
    exact hc b
  have hmem : ∀ b, gl b ∈ LinearMap.ker θ ↔
      flipBoxElt C Q w lam * φ.symm b * boxElt C Q w lam = 0 := fun b => by
    rw [LinearMap.mem_ker, hθg]
    exact ⟨fun h => by rw [h, zero_smul], fun h => hcancel _ _ (h.trans (zero_smul k u₀).symm)⟩
  refine ⟨θ, hθg, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · rintro y ⟨g, hg, n, hn⟩
    obtain ⟨b, rfl⟩ := hsurj n
    obtain rfl : y = gl (g * b) := hn.trans (mul_smul_obj (cupValue C Q w D lam).obj g b
      (unitTensor C Q w D lam (cupGenerator C Q w D lam x))).symm
    rw [SetLike.mem_coe, hmem]
    have hu := (boxBelow_mem_boxKilled_iff lam x (φ.symm g)).1 (by rwa [AlgEquiv.apply_symm_apply])
    have h := flip_boxElt_mul_eq_zero C Q D w lam hC hw hu
      (TensorProductAlgebra.flip Q _ (φ.symm b))
    have h' := congrArg (TensorProductAlgebra.flip Q ![lam, dualWeight C w lam]) h
    rw [mul_assoc (flipBoxElt C Q w lam), flip_mul_mul, TensorProductAlgebra.flip_flip,
      TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip,
      TensorProductAlgebra.flip_flip, map_zero, ← map_mul] at h'
    exact h'
  · obtain ⟨b, rfl⟩ := hsurj y
    rw [hmem] at hy
    -- `b` is the sum of a part the box kills and a part in the kernel
    have hsplit : gl b = gl (φ (1 - flipBoxElt C Q w lam) * b) +
        gl (φ (flipBoxElt C Q w lam) * b) := by
      rw [← map_add, map_sub, map_one, ← add_mul, sub_add_cancel, one_mul]
    have h2 : gl (φ (flipBoxElt C Q w lam) * b) = 0 := by
      refine (cupValueMap_eq_zero_iff lam x hcap _).2 ?_
      rw [map_mul, φ.symm_apply_apply]
      have h3 := one_sub_mul_mem_killedSpan C Q D w lam (flipBoxElt C Q w lam * φ.symm b)
      rwa [hy, sub_zero] at h3
    rw [hsplit, h2, add_zero]
    refine Submodule.subset_span ⟨φ (1 - flipBoxElt C Q w lam),
      (boxBelow_mem_boxKilled_iff lam x _).2 ?_, gl b,
        mul_smul_obj (cupValue C Q w D lam).obj (φ (1 - flipBoxElt C Q w lam)) b
          (unitTensor C Q w D lam (cupGenerator C Q w D lam x))⟩
    have h1 := one_sub_mul_mem_killedSpan C Q D w lam (1 : Block C Q w lam (dualWeight C w lam))
    rw [one_mul] at h1
    rwa [map_sub, TensorProductAlgebra.flip_flip,
      show TensorProductAlgebra.flip Q ![lam, dualWeight C w lam]
        (1 : Block C Q w lam (dualWeight C w lam)) = 1 from
          congrArg unop (map_one (TensorProductAlgebra.flipHom Q ![lam, dualWeight C w lam]))]

/-- **The value of a circle at the box.** Tensoring the value of a cup at the ground field with
the reflected bimodule gives a line in internal degree `0`. -/
theorem finrank_capValue_cupValue
    [Module.Finite k (RestrictScalars k (PairAlgebra C Q w lam)
      (capBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).carrier)]
    (t : StendhalTriple (pairLabels C w lam ∘ gapSkip 0) (0 : Multiset I)) (i : ℤ) :
    Module.finrank k ((piece C Q D (pairLabels C w lam ∘ gapSkip 0) t i).obj
      ((tensorWith (capBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I))).obj
        (cupValue C Q w D lam))) = if i = 0 then 1 else 0 := by
  classical
  let x : CapPlace (pairLabels C w lam) 0 (0 : Multiset I) := ⟨(t, 0), fun m => m.elim0⟩
  refine (finrank_piece_tensorWith_capBimodule hcap x _ i).trans ?_
  set N := cupValue C Q w D lam
  set σ : ℤ := (D : ℤ) * boxShift C w lam
  obtain ⟨p, hp0, hpdeg, hline⟩ := exists_boxPairing C Q D w lam hC hw
  set u₀ := flipBoxElt C Q w lam * p * boxElt C Q w lam
  obtain ⟨θ, hθg, hkilled⟩ := exists_killedPart_eq_ker lam x hcap hC hw hp0 hline
  have hsurj := cupValueMap_surjective lam x hcap
  have hψdeg : ∀ m b, b ∈ grading C Q D (pairLabels C w lam)
      ((0 : Multiset I) + capContent C w (pairLabels C w lam) 0) m →
      θ (cupValueMap C Q w D lam x b) • u₀ ∈ TensorProductAlgebra.grading (form C D)
        (symmetrizer C D) Q ![lam, dualWeight C w lam] (content C w lam) m := by
    intro m b hb
    rw [← hθg]
    have hb' := (boxBelow_mem_grading lam).1
      (((boxBelow C Q w lam).apply_symm_apply b).symm ▸ hb)
    have he := boxIdem_mem_grading C Q D w lam (dualWeight C w lam)
    have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (TensorProductAlgebra.flip_mem_grading Q _ (form C D) (symmetrizer C D) (form_comm C D) he)
      hb') he
    rwa [zero_add, add_zero] at h
  -- the image of one degree lies in one degree
  have hle : ∀ y ∈ degreePart (i + σ) N, θ y • u₀ ∈ TensorProductAlgebra.grading (form C D)
      (symmetrizer C D) Q ![lam, dualWeight C w lam] (content C w lam) (i + σ + σ) := by
    intro y hy
    obtain ⟨b, rfl⟩ := hsurj y
    let A' := GradedModuleCatB.regular (grading C Q D (pairLabels C w lam)
      ((0 : Multiset I) + capContent C w (pairLabels C w lam) 0))
    let cm : ℤ → PairAlgebra C Q w lam := fun m =>
      GradedModule.component A'.isInternal m (show A'.carrier from b)
    have hcm : ∀ m, cm m ∈ A'.deg m := fun m => GradedModule.component_mem A'.isInternal m _
    obtain ⟨Sd, hSd⟩ := @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _ A'
      (isFiniteDimensional_regular C Q D (pairLabels C w lam) _)
    let gmap : PairAlgebra C Q w lam →+ N.obj.carrier :=
      AddMonoidHom.mk' (fun b => ofVector (cupValueMap C Q w D lam x b))
        fun a b => map_add (cupValueMap C Q w D lam x) a b
    have hdeg : ∀ m, gmap (cm m) ∈ N.obj.deg (m - σ) := fun m =>
      cupValueMap_mem_deg lam x (hcm m)
    have hsum : b = ∑ m ∈ Sd, cm m := (hSd b).symm
    have h1 : gmap b = gmap (cm (i + σ + σ)) := by
      conv_lhs => rw [← GradedModule.component_of_mem N.obj.isInternal
        (show gmap b ∈ N.obj.deg (i + σ) from hy), hsum, map_sum, map_sum]
      rw [Finset.sum_eq_single (i + σ + σ)]
      · refine GradedModule.component_of_mem _ ?_
        have h := hdeg (i + σ + σ)
        rwa [add_sub_cancel_right] at h
      · intro m _ hm
        exact GradedModule.component_of_mem_ne _ (hdeg m) fun h => hm (by omega)
      · intro hm
        have h0 : cm (i + σ + σ) = 0 := by
          show GradedModule.component A'.isInternal (i + σ + σ) (show A'.carrier from b) = 0
          rw [← hSd b, map_sum]
          exact Finset.sum_eq_zero fun m hm' => GradedModule.component_of_mem_ne _
            (GradedModule.component_mem _ m b) fun h => hm (h ▸ hm')
        rw [h0, map_zero, map_zero]
    rw [show cupValueMap C Q w D lam x b = cupValueMap C Q w D lam x (cm (i + σ + σ)) from h1]
    exact hψdeg _ _ (hcm _)
  -- the images of the degrees under the pairing
  have himage : Module.finrank k ((degreePart (i + σ) N).map θ) = if i = 0 then 1 else 0 := by
    split_ifs with hi
    · subst hi
      suffices h : (degreePart (0 + σ) N).map θ = ⊤ by rw [h, finrank_top, Module.finrank_self]
      refine top_le_iff.1 fun r _ => ?_
      obtain ⟨m, q, hq, hq0⟩ := exists_mem_grading_ne_zero C Q D w lam
        ((AddMonoidHom.mulLeft (flipBoxElt C Q w lam)).comp
          (AddMonoidHom.mulRight (boxElt C Q w lam))) (x := p)
        (by simpa [u₀, mul_assoc] using hp0)
      replace hq0 : flipBoxElt C Q w lam * q * boxElt C Q w lam ≠ 0 := by
        simpa [mul_assoc] using hq0
      have hb := (boxBelow_mem_grading lam).2 hq
      have hqc := hθg (boxBelow C Q w lam q)
      rw [AlgEquiv.symm_apply_apply] at hqc
      set c := θ (cupValueMap C Q w D lam x (boxBelow C Q w lam q))
      rw [hqc] at hq0
      have hc0 : c ≠ 0 := fun h => hq0 (by rw [h, zero_smul])
      have hm : m = 2 * σ := DirectSum.degree_eq_of_mem_mem _ (hψdeg m _ hb)
        (Submodule.smul_mem _ c hpdeg) hq0
      refine ⟨(r * c⁻¹) • cupValueMap C Q w D lam x (boxBelow C Q w lam q),
        Submodule.smul_mem _ _ ?_, ?_⟩
      · show ofVector (cupValueMap C Q w D lam x (boxBelow C Q w lam q)) ∈ N.obj.deg (0 + σ)
        have h := cupValueMap_mem_deg lam x hb
        rwa [show m - σ = 0 + σ by omega] at h
      · rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    · suffices h : (degreePart (i + σ) N).map θ = ⊥ by rw [h, finrank_bot]
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨y, hy, rfl⟩
      by_contra hne
      have hne' : θ y • u₀ ≠ 0 := fun h => hp0 (by
        rw [← one_smul k u₀, ← inv_mul_cancel₀ hne, mul_smul, h, smul_zero])
      have := DirectSum.degree_eq_of_mem_mem _ (hle y hy) (Submodule.smul_mem _ _ hpdeg) hne'
      omega
  show quotDim x N (i + σ) = _
  have hcomp : θ = (killedPart x N).liftQ θ hkilled.le ∘ₗ (killedPart x N).mkQ :=
    (Submodule.liftQ_mkQ _ _ _).symm
  have hinj : Function.Injective ((killedPart x N).liftQ θ hkilled.le) :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hkilled.ge)
  rw [quotDim, (Submodule.equivMapOfInjective _ hinj _).finrank_eq, ← Submodule.map_comp,
    ← hcomp, himage]

end Box

section Circle

variable [NeZero D] (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
  (hres : ∀ {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
include hC hw hres

omit [Fintype I] [NeZero D] hC hw hres in
/-- The shifted value of a derived tensor product with the bimodule of the cup at the ground field
is one module in one degree. -/
theorem nonempty_iso_shift_cupValue (lam : I → ℕ) (a n : ℤ)
    [Module.Finite k (RestrictScalars k (EmptyAlgebra C Q w lam)
      (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).carrier)]
    {K : ScaledDerivedCategory C Q D (pairLabels C w lam ∘ gapSkip 0) (0 : Multiset I) ⥤
      ScaledDerivedCategory C Q D (pairLabels C w lam)
        ((0 : Multiset I) + capContent C w (pairLabels C w lam) 0)}
    (hK : IsDerivedTensor (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)) K) :
    Nonempty ((shift C Q D (pairLabels C w lam) _ a (-n)).obj
        (K.obj (unitObj C Q D (pairLabels C w lam ∘ gapSkip 0) (0 : Multiset I))) ≅
      (scaledQuasiIso C Q D _ _).Q.obj (moduleAt n ((gradingShift C Q D (pairLabels C w lam)
        ((0 : Multiset I) + capContent C w (pairLabels C w lam) 0) (-a)).obj
          (cupValue C Q w D lam)))) := by
  let lp := pairLabels C w lam
  let ν := (0 : Multiset I) + capContent C w lp 0
  let P := cupBimodule C Q D w lp 0 (0 : Multiset I)
  let L := (shiftComplex C Q D lp ν a (-n)).obj
    ((termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj (emptyUnit C D Q lp))
  have hzero : ∀ i, i ≠ n → IsZero (L.obj.X i) := fun i hi => by
    refine (gradingShift C Q D lp ν (-a)).map_isZero ((tensorWith P).map_isZero ?_)
    show IsZero (if i + -n = 0 then regularZero (form C D) (symmetrizer C D) Q (lp ∘ gapSkip 0)
      else GradedModuleCatB.fdZero k _)
    rw [if_neg (by omega)]
    refine (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (Subtype.ext ?_))
    ext z
    exact PUnit.ext _ _
  have : CochainComplex.IsStrictlyGE L.obj n :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => hzero i (by omega)
  have : CochainComplex.IsStrictlyLE L.obj n :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hzero i (by omega)
  obtain ⟨M, ⟨eL⟩⟩ := CochainComplex.exists_iso_single L.obj n
  let M₀ := (gradingShift C Q D lp ν (-a)).obj (cupValue C Q w D lam)
  let eM : M ≅ M₀ :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n M).symm ≪≫
      ((HomologicalComplex.eval _ (ComplexShape.up ℤ) n).mapIso eL).symm ≪≫
      (gradingShift C Q D lp ν (-a)).mapIso ((tensorWith P).mapIso
        (eqToIso (if_pos (show n + -n = 0 by omega))))
  let eK : L ≅ moduleAt n M₀ :=
    ObjectProperty.isoMk _ (eL ≪≫ (HomologicalComplex.single _ (ComplexShape.up ℤ) n).mapIso eM)
  obtain ⟨et⟩ := nonempty_iso_termwise_of_isDerivedTensor P (surjective_algebraMap_empty Q _ _) hK
    (emptyUnit C D Q lp)
  have hunit : unitObj C Q D (lp ∘ gapSkip 0) (0 : Multiset I) =
      (scaledQuasiIso C Q D _ _).Q.obj (emptyUnit C D Q lp) := by
    rw [unitObj, dif_pos rfl]
    rfl
  exact ⟨(shift C Q D lp ν a (-n)).mapIso (eqToIso (congrArg K.obj hunit) ≪≫ et) ≪≫
    eqToIso (shift_obj_Q C D Q _ a (-n)) ≪≫ (scaledQuasiIso C Q D lp ν).Q.mapIso eK⟩

omit [NeZero D] hres in
/-- The tensor product of the shifted value of the cup with the reflected bimodule. -/
theorem finrank_capValue_gradingShift_cupValue (lam : I → ℕ) (a q : ℤ)
    [Module.Finite k (RestrictScalars k (EmptyAlgebra C Q w lam)
      (cupBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).carrier)]
    [Module.Finite k (RestrictScalars k (PairAlgebra C Q w lam)
      (capBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I)).carrier)]
    (s : StendhalTriple (pairLabels C w lam ∘ gapSkip 0) (0 : Multiset I)) :
    Module.finrank k ((piece C Q D (pairLabels C w lam ∘ gapSkip 0) s q).obj
      ((tensorWith (capBimodule C Q D w (pairLabels C w lam) 0 (0 : Multiset I))).obj
        ((gradingShift C Q D (pairLabels C w lam)
          ((0 : Multiset I) + capContent C w (pairLabels C w lam) 0) (-a)).obj
            (cupValue C Q w D lam)))) = if q = -a then 1 else 0 := by
  rw [finrank_piece_tensorWith_gradingShift, finrank_capValue_cupValue lam
    (hasCapModules_of_isLongestWord C Q D w (pairLabels C w lam) 0 hw rfl 0) hC hw s (q + a)]
  exact if_congr (by omega) rfl rfl

omit [NeZero D] in
/-- The functors of a cup and of a cap of a pair send the ground field to an object with no
cohomology above `2ρ^∨`, and with a line in that degree. -/
theorem finrank_cohomology_cupCap (lam : I → ℕ)
    {Φ₁ : Cat C Q D (pairLabels C w lam ∘ gapSkip 0) ⥤ Cat C Q D (pairLabels C w lam)}
    {Φ₂ : Cat C Q D (pairLabels C w lam) ⥤ Cat C Q D (pairLabels C w lam ∘ gapSkip 0)}
    (h₁ : IsCup C D Q w (pairLabels C w lam) 0 Φ₁) (h₂ : IsCap C D Q w (pairLabels C w lam) 0 Φ₂)
    (s : StendhalTriple (pairLabels C w lam ∘ gapSkip 0) (0 : Multiset I)) :
    (∀ i q, (twoRhoCheck C w lam : ℤ) < i →
      Module.finrank k ((cohomology C Q D (pairLabels C w lam ∘ gapSkip 0) s i q).obj
        (Φ₂.obj (Φ₁.obj (unitObj C Q D _)) 0)) = 0) ∧
    ∀ q, Module.finrank k
      ((cohomology C Q D (pairLabels C w lam ∘ gapSkip 0) s (twoRhoCheck C w lam : ℤ) q).obj
        (Φ₂.obj (Φ₁.obj (unitObj C Q D _)) 0)) =
      if q = -((D : ℤ) * twoRho C w lam) then 1 else 0 := by
  have := finite_cupBimodule C D Q w (pairLabels C w lam) (0 : Fin 1) (0 : Multiset I)
  have := finite_capBimodule C D Q w (pairLabels C w lam) (0 : Fin 1) (0 : Multiset I)
  obtain ⟨K₁, hK₁, ⟨e₁⟩⟩ := h₁.1 0
  obtain ⟨K₂, hK₂, ⟨e₂⟩⟩ := h₂ 0
  obtain ⟨eM⟩ := nonempty_iso_shift_cupValue lam ((D : ℤ) * twoRho C w lam)
    (twoRhoCheck C w lam : ℤ) hK₁
  let e := e₂.app (Φ₁.obj (unitObj C Q D (pairLabels C w lam ∘ gapSkip 0))) ≪≫
    K₂.mapIso (e₁.app (unitObj C Q D (pairLabels C w lam ∘ gapSkip 0)) ≪≫ eM)
  obtain ⟨htop₀, htop⟩ := finrank_cohomology_tensor_moduleAt (hres _ _) _ hK₂
    (twoRhoCheck C w lam : ℤ) ((gradingShift C Q D (pairLabels C w lam)
      ((0 : Multiset I) + capContent C w (pairLabels C w lam) 0) (-((D : ℤ) * twoRho C w lam))).obj
        (cupValue C Q w D lam)) s
  have hfin := fun i q =>
    ((cohomology C Q D (pairLabels C w lam ∘ gapSkip 0) s i q).mapIso e).toLinearEquiv.finrank_eq
  have hlast := fun q => finrank_capValue_gradingShift_cupValue (k := k) (Q := Q) (D := D) hC hw lam
    ((D : ℤ) * twoRho C w lam) q s
  exact ⟨fun i q hi => (hfin i q).trans (htop₀ i q hi), fun q =>
    (hfin _ q).trans ((htop q).trans (hlast q))⟩

/-- **The top cohomology of a circle.** -/
theorem finrank_cohomology_circle {r : Fin (0 + 2) → (I → ℕ) × Bool} {j : Fin (0 + 1)}
    {h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)}
    {Φ : Cat C Q D (labels C w (r ∘ gapSkip j)) ⥤ Cat C Q D (labels C w (r ∘ gapSkip j))}
    (hΦ : IsDiagramFunctor C D Q w (.cup r j h (.cap r j h (.nil _))) Φ)
    (s : StendhalTriple (labels C w (r ∘ gapSkip j)) (0 : Multiset I)) :
    (∀ i q, (twoRhoCheck C w (labels C w r j.castSucc) : ℤ) < i →
      Module.finrank k ((cohomology C Q D (labels C w (r ∘ gapSkip j)) s i q).obj
        (Φ.obj (unitObj C Q D _) 0)) = 0) ∧
    ∀ q, Module.finrank k ((cohomology C Q D (labels C w (r ∘ gapSkip j)) s
        (twoRhoCheck C w (labels C w r j.castSucc) : ℤ) q).obj
        (Φ.obj (unitObj C Q D _) 0)) =
      if q = -((D : ℤ) * twoRho C w (labels C w r j.castSucc)) then 1 else 0 := by
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  obtain ⟨Φ₁, Φ', h₁, hΦ', ⟨e⟩⟩ := splitsFirst hΦ
  obtain ⟨Φ₂, Φ₃, h₂, h₃, ⟨e'⟩⟩ := splitsFirst hΦ'
  obtain ⟨e''⟩ := splitsFirst h₃
  let X := unitObj C Q D (labels C w (r ∘ gapSkip 0))
  let E : Φ.obj X 0 ≅ Φ₂.obj (Φ₁.obj X) 0 :=
    (Pi.eval _ (0 : Multiset I)).mapIso (e.app X ≪≫ e'.app (Φ₁.obj X) ≪≫ e''.app _)
  have hfin : ∀ i q, Module.finrank k
      ((cohomology C Q D (labels C w (r ∘ gapSkip 0)) s i q).obj (Φ.obj X 0)) =
        Module.finrank k
      ((cohomology C Q D (labels C w (r ∘ gapSkip 0)) s i q).obj (Φ₂.obj (Φ₁.obj X) 0)) :=
    fun i q => ((cohomology C Q D _ s i q).mapIso E).toLinearEquiv.finrank_eq
  simp only [X] at hfin
  simp only [hfin]
  clear hfin
  change StendhalTriple (labels C w r ∘ gapSkip (0 : Fin (0 + 1))) (0 : Multiset I) at s
  change IsCup C D Q w (labels C w r) 0 Φ₁ at h₁
  change IsCap C D Q w (labels C w r) 0 Φ₂ at h₂
  have hls : labels C w r = pairLabels C w (labels C w r (Fin.castSucc 0)) := by
    funext p
    fin_cases p
    · rfl
    · exact labels_arc hw h
  generalize labels C w r (Fin.castSucc 0) = lam at hls ⊢
  suffices key : ∀ ls : Fin 2 → I → ℕ, ls = pairLabels C w lam →
      ∀ (Ψ₁ : Cat C Q D (ls ∘ gapSkip 0) ⥤ Cat C Q D ls)
        (Ψ₂ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ gapSkip 0)),
        IsCup C D Q w ls 0 Ψ₁ → IsCap C D Q w ls 0 Ψ₂ →
        ∀ t : StendhalTriple (ls ∘ gapSkip 0) (0 : Multiset I),
          (∀ i q, (twoRhoCheck C w lam : ℤ) < i → Module.finrank k
            ((cohomology C Q D (ls ∘ gapSkip 0) t i q).obj
              (Ψ₂.obj (Ψ₁.obj (unitObj C Q D _)) 0)) = 0) ∧
          ∀ q, Module.finrank k ((cohomology C Q D (ls ∘ gapSkip 0) t
              (twoRhoCheck C w lam : ℤ) q).obj (Ψ₂.obj (Ψ₁.obj (unitObj C Q D _)) 0)) =
            if q = -((D : ℤ) * twoRho C w lam) then 1 else 0 from
    key _ hls Φ₁ Φ₂ h₁ h₂ s
  rintro _ rfl Ψ₁ Ψ₂ g₁ g₂ t
  exact finrank_cohomology_cupCap hC hw hres lam g₁ g₂ t

/-- **The two circles of a pair differ by no shift but zero.** -/
theorem hasRigidCircles : HasRigidCircles C k Q w D := by
  intro r i j h h' e Φ Φ' x y hΦ hΦ' hiso
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  let r' := r ∘ ⇑(crossingPerm i)⁻¹
  obtain ⟨s⟩ : Nonempty (StendhalTriple (labels C w (r ∘ gapSkip (0 : Fin (0 + 1))))
      (0 : Multiset I)) := ⟨⟨⟨Fin.elim0, rfl⟩, ⟨fun m => m.elim0, fun m => m.elim0⟩⟩⟩
  -- the weight sums of the two left labels agree
  have hsym : content C w (labels C w r' (Fin.castSucc 0)) =
      content C w (labels C w r (Fin.castSucc 0)) := by
    have h1 : labels C w r' (Fin.castSucc 0) = labels C w r (Fin.succ 0) := by
      unfold labels
      rw [show r' (Fin.castSucc 0) = r (Fin.succ 0) from
        (swapped_apply_of_eq_lo r i _ (show (0 : ℕ) = i by omega)).trans
          (congrArg r (Fin.ext (show (i : ℕ) + 1 = 1 by omega)))]
    rw [h1, labels_arc hw h, content_dualWeight hw]
  have hρ' : twoRhoCheck C w (labels C w r' (Fin.castSucc 0)) =
      twoRhoCheck C w (labels C w r (Fin.castSucc 0)) := by
    rw [twoRhoCheck_eq_card_content, twoRhoCheck_eq_card_content, hsym]
  have hρ : twoRho C w (labels C w r' (Fin.castSucc 0)) =
      twoRho C w (labels C w r (Fin.castSucc 0)) := by
    rw [twoRho_eq_sum_content, twoRho_eq_sum_content, hsym]
  set n : ℤ := (twoRhoCheck C w (labels C w r (Fin.castSucc 0)) : ℤ)
  set a : ℤ := (D : ℤ) * twoRho C w (labels C w r (Fin.castSucc 0))
  have hA := finrank_cohomology_circle hC hw hres hΦ
  have hB := finrank_cohomology_circle hC hw hres hΦ'
  suffices key : ∀ (ls ls' : Fin 0 → I → ℕ) (h₀ : ls = ls')
      (Ψ : Cat C Q D ls ⥤ Cat C Q D ls) (Ψ' : Cat C Q D ls' ⥤ Cat C Q D ls'),
      Nonempty (Ψ ⋙ castFunctor h₀ ≅ castFunctor h₀ ⋙ Ψ' ⋙ shiftAll C Q D ls' x y) →
      StendhalTriple ls (0 : Multiset I) →
      (∀ t, (∀ p q, n < p →
          Module.finrank k ((cohomology C Q D ls t p q).obj (Ψ.obj (unitObj C Q D ls) 0)) = 0) ∧
        ∀ q, Module.finrank k ((cohomology C Q D ls t n q).obj (Ψ.obj (unitObj C Q D ls) 0)) =
          if q = -a then 1 else 0) →
      (∀ t, (∀ p q, n < p →
          Module.finrank k ((cohomology C Q D ls' t p q).obj (Ψ'.obj (unitObj C Q D ls') 0)) = 0) ∧
        ∀ q, Module.finrank k ((cohomology C Q D ls' t n q).obj (Ψ'.obj (unitObj C Q D ls') 0)) =
          if q = -a then 1 else 0) → x = 0 ∧ y = 0 by
    refine key _ _ (congrArg (labels C w) e) Φ Φ' hiso s hA fun t => ?_
    have h3 := hB t
    rw [hρ, hρ'] at h3
    exact h3
  rintro ls _ rfl Ψ Ψ' ⟨f⟩ t hΨ hΨ'
  have hf : ∀ p q, Module.finrank k ((cohomology C Q D ls t p q).obj (Ψ.obj (unitObj C Q D ls) 0)) =
      Module.finrank k
        ((cohomology C Q D ls t (p + y) (q + x)).obj (Ψ'.obj (unitObj C Q D ls) 0)) := fun p q => by
    obtain ⟨g⟩ := nonempty_cohomology_shift_iso C Q D ls t x y p q (Ψ'.obj (unitObj C Q D ls) 0)
    exact ((cohomology C Q D ls t p q).mapIso
      ((Pi.eval _ (0 : Multiset I)).mapIso (f.app (unitObj C Q D ls))) ≪≫
        g).toLinearEquiv.finrank_eq
  have h1 : Module.finrank k
      ((cohomology C Q D ls t (n + y) (-a + x)).obj (Ψ'.obj (unitObj C Q D ls) 0)) = 1 := by
    rw [← hf, (hΨ t).2, if_pos rfl]
  have h2 := hf (n - y) (-a - x)
  rw [sub_add_cancel, sub_add_cancel, (hΨ' t).2, if_pos rfl] at h2
  have hy : y = 0 := by
    rcases lt_trichotomy y 0 with hy | hy | hy
    · rw [(hΨ t).1 _ _ (show n < n - y by omega)] at h2
      omega
    · exact hy
    · rw [(hΨ' t).1 _ _ (show n < n + y by omega)] at h1
      omega
  subst hy
  rw [add_zero, (hΨ' t).2] at h1
  refine ⟨?_, rfl⟩
  split_ifs at h1 with hx
  omega

end Circle

end FloerLinks.Webster
