/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.RepresentationClass
import Canon.Lemmas.KTheory.FHT.ZeroSection
import Canon.Lemmas.KTheory.FiniteGroup
import Canon.Lemmas.KTheory.PointRank

/-!
# The push-forward from the identity element of a finite group

A finite group has no Lie algebra, so a tube of its identity element is that element, and the
push-forward from there is an extension by zero.  For a twisting by the Hilbert space `ℂ` its rank
is that of the class at the identity element, up to the sign of the spinors, and zero at all other
elements.

## Main results

* `KTheory.SpinorModule.rankAt_thomClass_of_subsingleton`: the Thom class of a point.
* `KTheory.CompactOperatorBundle.IsRepresentationClass.rankAt_eq`: the rank of the class of a
  representation.
* `KTheory.ConjugationTwisting.exists_tube_of_finite`: the tube of the identity element.
* `KTheory.ConjugationTwisting.rankAt_tubularPushforward_of_finite`: the ranks of the push-forward.
-/

noncomputable section

open Matrix Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- The rank of the Thom class of a space that is a point is `1` or `-1`, as the spinors are even
or odd. -/
theorem SpinorModule.rankAt_thomClass_of_subsingleton {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
    [Subsingleton V] {q : V → ℝ} (S : SpinorModule G V q) (i : Fin (2 ^ S.m))
    (r : (trivialProjectiveRep G ℂ).Frames V) :
    (trivialTwisting G V ℂ).rankAt r S.thomClass = if S.even i then 1 else -1 := by
  have hm : 2 ^ S.m = 1 := by
    have h := S.finrank_eq
    rw [Module.finrank_zero_of_subsingleton] at h
    rw [show S.m = 0 by omega, pow_zero]
  have : Subsingleton (Fin (2 ^ S.m)) := by rw [hm]; infer_instance
  have hc : S.clifford r.1 = 0 := by rw [Subsingleton.elim r.1 0, map_zero]
  have hq : q r.1 = 0 := by
    have h := congrFun (congrFun (S.clifford_mul_self r.1) i) i
    simpa [hc] using h.symm
  rw [SpinorModule.rankAt_thomClass]
  cases he : S.even i <;>
    simp [SpinorModule.graphProj, SpinorModule.evenProj, SpinorModule.oddProj, hc, hq,
      Matrix.trace, Fintype.sum_subsingleton _ i, he]

namespace CompactOperatorBundle

variable {G X P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P] {σ : CompactOperatorBundle G X ℂ P}

/-- The rank does not depend on the frame over a point. -/
theorem rankAt_eq_of_proj_eq {p q : P} (h : σ.proj p = σ.proj q) : σ.rankAt p = σ.rankAt q := by
  have e : σ.valueAt p = σ.valueAt q := AlgHom.ext fun x => by
    rw [valueAt_apply, valueAt_apply, σ.apply_eq_of_proj_eq x.snd h]
  rw [rankAt, rankAt, e]

/-- For a twisting by `ℂ` the rank of the class of a twisted representation is its dimension. -/
theorem IsRepresentationClass.rankAt_eq [IsTopologicalGroup G] [CompactSpace G] [Unique X] {p : P}
    {k : ℕ} {V : σ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ} {c : σ.twistedK}
    (h : σ.IsRepresentationClass p V c) (q : P) : σ.rankAt q c.1 = k := by
  obtain ⟨e, T, hfst, hc, hT, hr, -⟩ := h
  rw [hc]
  exact σ.rankAt_of_range e hfst T hT hr q

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle QuantisationTheory.SurfaceCorrespondence

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [Finite G]

/-- The exponentials of the Lie algebra of a finite group are one. -/
theorem eq_one_of_toMatrix_eq_exp {g : G} {r : ℝ} {A : AdjointSpace G}
    (h : toMatrix G g = NormedSpace.exp (r • A.out.out)) : g = 1 := by
  have := subsingleton_adjointSpace_of_finite (G := G)
  refine Subtype.ext (Subtype.ext (h.trans ?_))
  rw [Subsingleton.elim A 0]
  show NormedSpace.exp (r • (0 : Matrix n n ℂ)) = 1
  rw [smul_zero, NormedSpace.exp_zero]

variable {P : Type*} [TopologicalSpace P] [MulAction G P]

section tube

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  (τ : CompactOperatorBundle G (Conjugation G) H P) (d : ℕ)

/-- **The tube of the identity element of a finite group**, with the twisting along it identified
with its fibre at the identity. -/
theorem exists_tube_of_finite :
    ∃ (j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d))
      (_ : IsOpenEmbedding j.1)
      (κ : CompactOperatorBundle.Pairing (fibreTwisting τ) (trivialTwisting G (ThomSpace G d) ℂ)
        (τ.pullback (⟨(EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d)
          (Conjugation G)).1.comp j.1, fun g y => congrArg Prod.fst (j.2 g y)⟩ :
            EquivariantMap G (FixedPoint G × ThomSpace G d) (Conjugation G)))
        (⟨ContinuousMap.id _, fun _ _ => rfl⟩ :
          EquivariantMap G (FixedPoint G × ThomSpace G d) (FixedPoint G × ThomSpace G d))),
      (∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j.1 y).2 = y.2.2 ∧
        toMatrix G (j.1 y).1.out = NormedSpace.exp (f y.2.1 • y.2.1.out.out)) ∧
      ∀ p r, r.1 = 0 → ∃ w : unitary (H →L[ℂ] H), (∀ v, (w : H →L[ℂ] H) (κ.tensor v 1) = v) ∧
        (κ.frame p r).1.2 = τ.act p.1.2 w := by
  have := subsingleton_adjointSpace_of_finite (G := G)
  have : Unique (AdjointSpace G) := uniqueOfSubsingleton 0
  have : Finite (Conjugation G) := ‹Finite G›
  have h₁ : IsOpenEmbedding (Conjugation.oneMap (G := G) (FixedPoint G)).1 :=
    .of_continuous_injective_isOpenMap (Conjugation.oneMap (G := G) (FixedPoint G)).1.continuous
      (Function.injective_of_subsingleton _) fun _ _ => isOpen_discrete _
  have h₂ : IsOpenEmbedding (Prod.snd : ThomSpace G d → _) :=
    (Homeomorph.uniqueProd (AdjointSpace G) _).isOpenEmbedding
  refine ⟨⟨⟨_, (h₁.prodMap h₂).continuous⟩, fun g y => Prod.ext
    ((Conjugation.oneMap (FixedPoint G)).2 g y.1) rfl⟩, h₁.prodMap h₂,
    τ.scalarPairing (Conjugation.oneMap (FixedPoint G)), ⟨fun _ => 1, continuous_const, fun y =>
      ⟨one_pos, rfl, ?_⟩⟩, fun p r _ => ⟨1, fun v => one_smul ℂ v, (τ.act_one _).symm⟩⟩
  rw [Subsingleton.elim y.2.1 0]
  show toMatrix G 1 = NormedSpace.exp ((1 : ℝ) • (0 : Matrix n n ℂ))
  rw [smul_zero, NormedSpace.exp_zero]
  rfl

end tube

section rank

variable {τ : CompactOperatorBundle G (Conjugation G) ℂ P}
  {j : EquivariantMap G (FixedPoint G × ThomSpace G 0) (Suspended G (Conjugation G) 0)}
  (hj : IsOpenEmbedding j.1) (h₁ : ∀ y, (j.1 y).1.out = 1)
  {S : SpinorModule G (ThomSpace G 0) thomForm} (i : Fin (2 ^ S.m)) {k : ℂ}
  (q : τ.PullbackFrames (EquivariantMap.fst :
    EquivariantMap G (Suspended G (Conjugation G) 0) (Conjugation G)))

include h₁

/-- A push-forward from the identity element of a finite group has there the rank of the class, with
the sign of the spinors, and rank zero at every other element. -/
theorem rankAt_of_isTubularPushforward_of_finite {c : equivariantK0 (fibreTwisting τ).action}
    (hc : ∀ p, (fibreTwisting τ).rankAt p c = k) {x : equivariantK0 (τ.suspension 0).action}
    (h : ∃ κ, τ.IsTubularPushforward (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) 0) (Conjugation G)) j hj κ S c x) :
    (τ.suspension 0).rankAt q x =
      if q.1.1.1.out = 1 then k * (if S.even i then 1 else -1) else 0 := by
  have := subsingleton_adjointSpace_of_finite (G := G)
  have : Subsingleton (ThomSpace G 0) := ⟨fun _ _ => Prod.ext (Subsingleton.elim _ _)
    (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)⟩
  refine h.elim fun ν hν => hν.elim fun z hz => ?_
  refine (congrArg ((τ.suspension 0).rankAt q) hz.2.symm).trans ?_
  by_cases hq : q.1.1.1.out = 1
  · let p := Function.surjInv (fibreTwisting τ).surjective_proj default
    let r : (trivialProjectiveRep G ℂ).Frames (ThomSpace G 0) := (0, Frame.one)
    refine (congrFun (congrArg DFunLike.coe (rankAt_eq_of_proj_eq (σ := τ.suspension 0)
      (q := τ.frameMap _ _ j (fun _ => rfl) (ν.frame p r)) ?_)) _).trans
        ((rankAt_pushOpen τ _ _ j (fun _ => rfl) hj z (ν.frame p r)).trans ?_)
    · exact Prod.ext (hq.trans (h₁ _).symm)
        (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
    · exact ((Pairing.IsProduct.rankAt_eq hz.1 p r).trans (congrArg₂ (· * ·) (hc p)
        (S.rankAt_thomClass_of_subsingleton i r))).trans (if_pos hq).symm
  · refine ((rankAt_pushOpen_of_notMem_range τ _ _ j (fun _ => rfl) hj z ?_).trans
      (rankHom_fst_eq_zero _ hz.1.augmentation_product)).trans (if_neg hq).symm
    rintro ⟨y, hy⟩
    exact hq ((congrArg (fun u => u.1.out) hy).symm.trans (h₁ y))

/-- **The ranks of the push-forward from the identity element of a finite group.** -/
theorem rankAt_tubularPushforward_of_finite
    {κ : CompactOperatorBundle.Pairing (fibreTwisting τ) (trivialTwisting G (ThomSpace G 0) ℂ)
      (τ.pullback (⟨(EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) 0)
        (Conjugation G)).1.comp j.1, fun g y => congrArg Prod.fst (j.2 g y)⟩ :
          EquivariantMap G (FixedPoint G × ThomSpace G 0) (Conjugation G)))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ :
        EquivariantMap G (FixedPoint G × ThomSpace G 0) (FixedPoint G × ThomSpace G 0))}
    {c : (fibreTwisting τ).twistedK} (hc : ∀ p, (fibreTwisting τ).rankAt p c.1 = k)
    {x : τ.TwistedKDegree 0} (hx : τ.tubularPushforward (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) 0) (Conjugation G)) j hj κ S c = x) :
    (τ.suspension 0).rankAt q x.1 =
      if q.1.1.1.out = 1 then k * (if S.even i then 1 else -1) else 0 :=
  rankAt_of_isTubularPushforward_of_finite hj h₁ i q hc ⟨κ, isTubularPushforward_of_eq hx⟩

end rank

end ConjugationTwisting

end KTheory
