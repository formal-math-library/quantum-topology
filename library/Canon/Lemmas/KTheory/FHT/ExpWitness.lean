/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Charts
import Canon.Lemmas.KTheory.FHT.Squeeze
import Canon.Lemmas.KTheory.FHT.Tube

/-!
# The open embeddings of the push-forward from the identity

The push-forward from the identity element uses an open embedding `(A, t) ↦ (exp (f A • A), t)`
of the Lie algebra times `ℝ^d` in `G × ℝ^d`, `f` positive and continuous.  One exists; the
standard one, for a squeeze of small radius, is any given one composed with an open embedding
of the Lie algebra times `ℝ^d` in itself that is isotopic to the identity.

## Main results

* `KTheory.ConjugationTwisting.exists_expEmbedding`: the embedding exists.
* `KTheory.ConjugationTwisting.exists_isotopy_expEmbedding`: the isotopy.
-/

open Topology Module Set NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}

/-- An element of the normed Lie algebra as a point of the Lie algebra with the adjoint action. -/
def adjointPoint (X : lieSubmodule G) : AdjointSpace G :=
  X

/-- A point of the Lie algebra with the adjoint action as an element of the normed Lie algebra. -/
def liePoint (A : AdjointSpace G) : lieSubmodule G :=
  A

/-- The norm is invariant. -/
theorem norm_liePoint_smul (g : G) (A : AdjointSpace G) :
    ‖liePoint (g • A)‖ = ‖liePoint A‖ :=
  norm_smul_out g A.out

/-- The adjoint action commutes with multiplication by numbers. -/
theorem adjoint_smul_comm (c : ℝ) (g : G) (A : AdjointSpace G) : c • (g • A) = g • (c • A) := by
  refine Subtype.ext ?_
  show c • (toMatrix G g * A.out.out * star (toMatrix G g)) =
    toMatrix G g * (c • A.out.out) * star (toMatrix G g)
  rw [mul_smul_comm, smul_mul_assoc]

/-- The adjoint action is additive. -/
theorem adjoint_smul_add (g : G) (A B : AdjointSpace G) : g • (A + B) = g • A + g • B := by
  refine Subtype.ext ?_
  show toMatrix G g * (A.out.out + B.out.out) * star (toMatrix G g) =
    toMatrix G g * A.out.out * star (toMatrix G g) + toMatrix G g * B.out.out * star (toMatrix G g)
  rw [mul_add, add_mul]

/-- A squeeze commutes with the adjoint action. -/
theorem adjointPoint_squeeze_smul (ε : ℝ) (g : G) (A : AdjointSpace G) :
    adjointPoint (squeeze ε (liePoint (g • A))) = g • adjointPoint (squeeze ε (liePoint A)) := by
  show (ε / (1 + ‖liePoint (g • A)‖)) • (g • A) = g • ((ε / (1 + ‖liePoint A‖)) • A)
  rw [norm_liePoint_smul, adjoint_smul_comm]

variable [CompactSpace G]

/-- The exponential intertwines the adjoint action with conjugation. -/
theorem mk_expGroup_smul (g : G) (A : AdjointSpace G) :
    Conjugation.mk (expGroup (liePoint (g • A))) = g • Conjugation.mk (expGroup (liePoint A)) := by
  show expGroup (liePoint (g • A)) = g * expGroup (liePoint A) * g⁻¹
  refine injective_toMatrix ?_
  rw [toMatrix_expGroup, toMatrix_mul, toMatrix_mul, toMatrix_expGroup, toMatrix_inv]
  have hinv : (toMatrix G g)⁻¹ = star (toMatrix G g) := Matrix.inv_eq_right_inv (toMatrix_mul_star g)
  show exp (toMatrix G g * A.out.out * star (toMatrix G g)) =
    toMatrix G g * exp A.out.out * star (toMatrix G g)
  rw [← hinv, Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ (toMatrix_mul_star g))]

/-- The exponential is injective on a small ball. -/
theorem exists_injOn_expGroup_ball :
    ∃ r > 0, InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 r) := by
  obtain ⟨U, hU, hinj⟩ := exists_injOn_expGroup (G := G)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨r, hr, hinj.mono hrU⟩

omit [CompactSpace G] in
/-- Charts of the source. -/
theorem hasModel_fixedPoint_thomSpace : HasModel (FixedPoint G × ThomSpace G d)
    (lieSubmodule G × EuclideanSpace ℝ (Fin d)) :=
  HasModel.of_homeomorph
    { toFun := fun y => (liePoint y.2.1, WithTrivialAction.out y.2.2)
      invFun := fun v => (WithTrivialAction.mk PUnit.unit, (adjointPoint v.1, WithTrivialAction.mk v.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd
      continuous_invFun := continuous_const.prodMk continuous_id }

/-- The standard embedding is an open embedding when the exponential is injective on the ball of
its radius. -/
theorem exists_expEmbedding_of_injOn {δ : ℝ} (hδ : 0 < δ)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 δ)) :
    ∃ j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d),
      IsOpenEmbedding j.1 ∧
      (∀ y, j.1 y = (Conjugation.mk (expGroup (squeeze δ (liePoint y.2.1))), y.2.2)) ∧
      ∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j.1 y).2 = y.2.2 ∧
        toMatrix G (j.1 y).1.out = exp (f y.2.1 • y.2.1.out.out) := by
  let e : FixedPoint G × ThomSpace G d → Suspended G (Conjugation G) d := fun y =>
    (Conjugation.mk (expGroup (squeeze δ (liePoint y.2.1))), y.2.2)
  have hc : Continuous e :=
    (continuous_expGroup.comp (continuous_squeeze.comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  have hi : Function.Injective e := fun y y' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    have h3 : liePoint y.2.1 = liePoint y'.2.1 := injective_squeeze hδ
      (hinj (mem_ball_zero_iff.2 (norm_squeeze_lt hδ _))
        (mem_ball_zero_iff.2 (norm_squeeze_lt hδ _)) h1)
    exact Prod.ext (Subsingleton.elim _ _) (Prod.ext h3 h2)
  have ho : IsOpenEmbedding e :=
    (isOpenEmbedding_family hasModel_fixedPoint_thomSpace (hasModel_suspended d) rfl
      (fun _ => e) (hc.comp continuous_fst) fun _ _ => hi).2 ⟨0, left_mem_Icc.2 zero_le_one⟩
  refine ⟨⟨⟨e, hc⟩, fun g y => ?_⟩, ho, fun _ => rfl, fun A => δ / (1 + ‖liePoint A‖),
    continuous_const.div (continuous_const.add (continuous_norm.comp
      (continuous_id : Continuous (liePoint : AdjointSpace G → lieSubmodule G))))
      fun _ => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne',
    fun y => ⟨by positivity, rfl, toMatrix_expGroup _⟩⟩
  show ((Conjugation.mk (expGroup (squeeze δ (liePoint (g • y.2.1)))), y.2.2) :
      Suspended G (Conjugation G) d) =
    (g • Conjugation.mk (expGroup (squeeze δ (liePoint y.2.1))), y.2.2)
  refine Prod.ext ?_ rfl
  have h := mk_expGroup_smul g (adjointPoint (squeeze δ (liePoint y.2.1)))
  rw [← adjointPoint_squeeze_smul] at h
  exact h

/-- **The open embedding of the push-forward from the identity exists.** -/
theorem exists_expEmbedding :
    ∃ (δ : ℝ) (j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)),
      0 < δ ∧ IsOpenEmbedding j.1 ∧
      ∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j.1 y).2 = y.2.2 ∧
        toMatrix G (j.1 y).1.out = exp (f y.2.1 • y.2.1.out.out) := by
  obtain ⟨r, hr, hinj⟩ := exists_injOn_expGroup_ball (G := G)
  obtain ⟨j, hj, -, hf⟩ := exists_expEmbedding_of_injOn (d := d) hr hinj
  exact ⟨r, j, hr, hj, hf⟩

/-- An open embedding of the push-forward from the identity is the exponential of an injective
radial equivariant map. -/
theorem exists_radial_of_expWitness
    {j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)}
    (hj : IsOpenEmbedding j.1)
    (hf : ∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j.1 y).2 = y.2.2 ∧
      toMatrix G (j.1 y).1.out = exp (f y.2.1 • y.2.1.out.out)) :
    ∃ φ : lieSubmodule G → lieSubmodule G, Continuous φ ∧ IsRadial φ ∧ Function.Injective φ ∧
      (∀ (g : G) (A : AdjointSpace G),
        adjointPoint (φ (liePoint (g • A))) = g • adjointPoint (φ (liePoint A))) ∧
      ∀ y, j.1 y = (Conjugation.mk (expGroup (φ (liePoint y.2.1))), y.2.2) := by
  obtain ⟨f, hfc, hf⟩ := hf
  let p : lieSubmodule G → FixedPoint G × ThomSpace G d := fun X =>
    (WithTrivialAction.mk PUnit.unit, (adjointPoint X, 0))
  let φ : lieSubmodule G → lieSubmodule G := fun X => f (adjointPoint X) • X
  have hjq : ∀ y, j.1 y = (Conjugation.mk (expGroup (φ (liePoint y.2.1))), y.2.2) := fun y => by
    obtain ⟨-, h2, h3⟩ := hf y
    refine Prod.ext ?_ h2
    show (j.1 y).1.out = expGroup (φ (liePoint y.2.1))
    refine injective_toMatrix ?_
    rw [toMatrix_expGroup]
    exact h3
  have hφc : Continuous φ := (hfc.comp continuous_id).smul continuous_id
  have hφr : IsRadial φ := fun X => ⟨_, (hf (p X)).1, rfl⟩
  have hφi : Function.Injective φ := fun X Y h =>
    congrArg (fun y : FixedPoint G × ThomSpace G d => liePoint y.2.1)
      (hj.injective (show j.1 (p X) = j.1 (p Y) by
        rw [hjq, hjq]
        show ((Conjugation.mk (expGroup (φ X)), 0) : Suspended G (Conjugation G) d) = _
        rw [h]
        rfl))
  refine ⟨φ, hφc, hφr, hφi, fun g A => ?_, hjq⟩
  -- by equivariance of `j` and the star shape of the range, `f` is invariant away from `0`
  have key : ∀ (g : G) (A : AdjointSpace G), f A ≤ f (g • A) →
      f (g • A) • (g • A) = g • (f A • A) := fun g A hle => by
    have hpos : ∀ B, 0 < f B := fun B => (hf (p (liePoint B))).1
    obtain ⟨X, hX⟩ := hφr.smul_mem_range hφc hφi
      ⟨(div_pos (hpos A) (hpos (g • A))).le, (div_le_one (hpos (g • A))).2 hle⟩ (liePoint (g • A))
    have hX' : adjointPoint (φ X) = g • (f A • A) := by
      rw [hX, ← adjoint_smul_comm]
      show (f A / f (g • A)) • (f (g • A) • (g • A)) = _
      rw [smul_smul, div_mul_cancel₀ _ (hpos (g • A)).ne']
    have he : j.1 (p X) = j.1 (p (liePoint (g • A))) := by
      have h2 : j.1 (g • p (liePoint A)) = g • j.1 (p (liePoint A)) := j.2 g _
      have h3 : g • p (liePoint A) = p (liePoint (g • A)) := rfl
      rw [h3] at h2
      rw [h2, hjq, hjq]
      refine Prod.ext ?_ rfl
      have h4 := mk_expGroup_smul g (adjointPoint (φ (liePoint A)))
      rw [show g • adjointPoint (φ (liePoint A)) = adjointPoint (φ X) from hX'.symm] at h4
      exact h4
    have hXA := congrArg (fun y : FixedPoint G × ThomSpace G d => y.2.1) (hj.injective he)
    rw [show f (g • A) • (g • A) = adjointPoint (φ (liePoint (g • A))) from rfl, ← hX']
    exact congrArg (fun B => adjointPoint (φ (liePoint B))) hXA.symm
  show f (g • A) • (g • A) = g • (f A • A)
  rcases le_total (f A) (f (g • A)) with h | h
  · exact key g A h
  · have h' := key g⁻¹ (g • A) (by rwa [inv_smul_smul])
    rw [inv_smul_smul] at h'
    rw [h', smul_inv_smul]

omit [CompactSpace G] in
/-- A lift through an injective equivariant map of a segment to a squeeze is equivariant. -/
theorem adjointPoint_lift_smul {φ : lieSubmodule G → lieSubmodule G} (hi : Function.Injective φ)
    (he : ∀ (g : G) (A : AdjointSpace G),
      adjointPoint (φ (liePoint (g • A))) = g • adjointPoint (φ (liePoint A)))
    {δ s : ℝ} {L : lieSubmodule G → lieSubmodule G}
    (hL : ∀ X, φ (L X) = (1 - s) • φ X + s • squeeze δ X) (g : G) (A : AdjointSpace G) :
    adjointPoint (L (liePoint (g • A))) = g • adjointPoint (L (liePoint A)) := by
  refine hi (a₁ := L (liePoint (g • A))) (a₂ := liePoint (g • adjointPoint (L (liePoint A)))) ?_
  have h1 : adjointPoint (φ (L (liePoint (g • A)))) =
      (1 - s) • adjointPoint (φ (liePoint (g • A))) +
        s • adjointPoint (squeeze δ (liePoint (g • A))) := congrArg adjointPoint (hL _)
  have h2 : adjointPoint (φ (L (liePoint A))) =
      (1 - s) • adjointPoint (φ (liePoint A)) + s • adjointPoint (squeeze δ (liePoint A)) :=
    congrArg adjointPoint (hL _)
  show adjointPoint (φ (L (liePoint (g • A)))) =
    adjointPoint (φ (liePoint (g • adjointPoint (L (liePoint A)))))
  rw [h1, he g A, adjointPoint_squeeze_smul, he g (adjointPoint (L (liePoint A))),
    show liePoint (adjointPoint (L (liePoint A))) = L (liePoint A) from rfl, h2, adjoint_smul_add,
    adjoint_smul_comm, adjoint_smul_comm]

/-- **The standard embeddings are the given one composed with isotopies of the identity.**  For
all small radii `δ` a family `κ` of open embeddings of the Lie algebra times `ℝ^d` in itself
joins the identity to a `κ 1` with `(exp (squeeze δ A), t) = j (κ 1 (A, t))`. -/
theorem exists_isotopy_expEmbedding
    {j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d)}
    (hj : IsOpenEmbedding j.1)
    (hf : ∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j.1 y).2 = y.2.2 ∧
      toMatrix G (j.1 y).1.out = exp (f y.2.1 • y.2.1.out.out)) :
    ∃ δ₀ > 0, InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 δ₀) ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ κ : Icc (0 : ℝ) 1 → EquivariantMap G (FixedPoint G × ThomSpace G d)
          (FixedPoint G × ThomSpace G d),
        IsOpenEmbedding (fun q : (FixedPoint G × ThomSpace G d) × Icc (0 : ℝ) 1 =>
          ((κ q.2).1 q.1, q.2)) ∧
        (∀ t, IsOpenEmbedding (κ t).1) ∧ (∀ y, (κ ⟨0, left_mem_Icc.2 zero_le_one⟩).1 y = y) ∧
        (∀ t y, ((κ t).1 y).2.2 = y.2.2) ∧
        ∀ y, j.1 ((κ ⟨1, right_mem_Icc.2 zero_le_one⟩).1 y) =
          (Conjugation.mk (expGroup (squeeze δ (liePoint y.2.1))), y.2.2) := by
  obtain ⟨φ, hc, hr, hi, he, hjq⟩ := exists_radial_of_expWitness hj hf
  have hφo : IsOpenEmbedding φ := IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi
    (Brouwer.isOpenMap_of_continuous_of_injective (E := lieSubmodule G) (F := lieSubmodule G) rfl
      (ι := id) continuous_id Function.injective_id (HasModel.of_homeomorph (Homeomorph.refl _))
      (HasModel.of_homeomorph (Homeomorph.refl _)) hc hi)
  obtain ⟨r, hr0, hinj⟩ := exists_injOn_expGroup_ball (G := G)
  obtain ⟨s, hs, hsr⟩ := Metric.isOpen_iff.1 hφo.isOpen_range 0 ⟨0, hr.map_zero⟩
  refine ⟨min r s, lt_min hr0 hs, hinj.mono (Metric.ball_subset_ball (min_le_left _ _)),
    fun δ hδ hδs => ?_⟩
  obtain ⟨K, hKc, hKi, hKC⟩ := hr.exists_lift_comb hc hi hφo hδ
    ((Metric.ball_subset_ball (hδs.trans (min_le_right _ _))).trans hsr)
  let k : ℝ → FixedPoint G × ThomSpace G d → FixedPoint G × ThomSpace G d := fun t y =>
    (y.1, (adjointPoint (K t (liePoint y.2.1)), y.2.2))
  have hkc : Continuous fun q : (FixedPoint G × ThomSpace G d) × ℝ => k q.2 q.1 :=
    (continuous_fst.comp continuous_fst).prodMk
      ((hKc.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)).prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have hki : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (k t) := fun t ht y y' h => by
    simp only [k, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (hKi t ht h.2.1) h.2.2)
  have hO := isOpenEmbedding_family (hasModel_fixedPoint_thomSpace (G := G) (d := d))
    hasModel_fixedPoint_thomSpace rfl k hkc hki
  refine ⟨fun t => ⟨⟨k t, hkc.comp (continuous_id.prodMk continuous_const)⟩, fun g y =>
    Prod.ext rfl (Prod.ext (adjointPoint_lift_smul hi he (fun X => hKC (t : ℝ) X) g y.2.1) rfl)⟩,
    hO.1, hO.2, fun y => ?_, fun _ _ => rfl, fun y => ?_⟩
  · have h0 : K 0 (liePoint y.2.1) = liePoint y.2.1 := hi (by
      rw [hKC, projIcc_of_mem (zero_le_one' ℝ) (left_mem_Icc.2 zero_le_one)]
      simp)
    exact Prod.ext rfl (Prod.ext h0 rfl)
  · show j.1 (k 1 y) = _
    rw [hjq]
    show ((Conjugation.mk (expGroup (φ (K 1 (liePoint y.2.1)))), y.2.2) :
      Suspended G (Conjugation G) d) = _
    rw [hKC, projIcc_of_mem (zero_le_one' ℝ) (right_mem_Icc.2 zero_le_one)]
    simp

end KTheory.ConjugationTwisting
