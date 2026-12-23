/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.RepresentationClass
import Canon.Lemmas.FurtherNotions.RepresentationClass.Twisted
import Canon.Lemmas.FurtherNotions.RepresentationClass.Untwisted

/-!
# The class of a twisted representation

Over a point the twisted group is the group of the twisted representations of the extension of a
frame, and the class of such a representation is the element that goes to it.  A representation of
the extension has a class exactly when it is continuous and the scalars act on it as scalars.

## Main results

* `FurtherNotions.RepresentationClass.twistedKEquivClasses`: the isomorphism.
* `FurtherNotions.RepresentationClass.isRepresentationClass_iff_twistedKEquivClasses`: the classes.
* `FurtherNotions.RepresentationClass.existsUnique_isRepresentationClass_iff`: which have one.
* `FurtherNotions.RepresentationClass.exists_isRepresentationClass_of_isClassFor`: the classes for a
  splitting.
-/

noncomputable section

open KTheory CompactOperatorBundle

namespace FurtherNotions.RepresentationClass

variable {G Z H Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TopologicalSpace Z] [Unique Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] {σ : CompactOperatorBundle G Z H Q} {p : Q} {k : ℕ}
  {V : σ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ}

variable (σ p) in
/-- The twisted group of a point is the group of the twisted representations of the extension of a
frame. -/
def twistedKEquivClasses : σ.twistedK ≃+ twistedClasses (σ.frameHom p) (σ.frameScalar p) :=
  σ.twistedKEquiv.symm.trans (σ.isCompactOperatorModel p).k0Equiv

/-- **The class of a twisted representation** of the extension is the element of the twisted group
that goes to the representation. -/
theorem isRepresentationClass_iff_twistedKEquivClasses (hV : Continuous V)
    (hs : IsTwisted (σ.frameHom p) (σ.frameScalar p) V) {c : σ.twistedK} :
    σ.IsRepresentationClass p V c ↔
      (twistedKEquivClasses σ p c : equivariantK0 (1 : σ.FrameExtension p →* (ℂ →ₐ[ℂ] ℂ))) =
        equivariantK0.of (EquivariantIdempotent.ofRep 1 V hV) := by
  have key : ∀ {c : σ.twistedK}, σ.IsRepresentationClass p V c →
      (twistedKEquivClasses σ p c : equivariantK0 (1 : σ.FrameExtension p →* (ℂ →ₐ[ℂ] ℂ))) =
        equivariantK0.of (EquivariantIdempotent.ofRep 1 V hV) := by
    rintro c ⟨e, T, he, hc, hT, hr, hVT⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := σ.twistedKEquiv.surjective c
    obtain rfl : x = equivariantK0.of e := hc
    exact k0Equiv_of_twistedIdempotent hV he hT
      (hr.trans (congrArg Set.range (matrixOperator_idempotent e p he)))
      (fun z w => funext fun i => (hVT z w i).trans
        (tensorAction_apply (e.rep.comp (σ.frameHom p)) (σ.frameUnitary p) z (T w) i).symm) hx
  refine ⟨key, fun h => ?_⟩
  obtain ⟨e, T, he, hT, hr, hVT⟩ := exists_twistedIdempotent hV hs
  have hc : equivariantK0.of e ∈ σ.twistedK := by
    show σ.augmentation (equivariantK0.of e) = 0
    rw [augmentation, equivariantK0.map_of]
    exact equivariantK0.of_eq_zero_of_matrix_eq_zero _ (Matrix.ext fun i j => he i j)
  have h' : σ.IsRepresentationClass p V ⟨equivariantK0.of e, hc⟩ := ⟨e, T, he, rfl, hT,
    hr.trans (congrArg Set.range (matrixOperator_idempotent e p he)).symm,
    fun z w i => (congrFun (hVT z w) i).trans
      (tensorAction_apply (e.rep.comp (σ.frameHom p)) (σ.frameUnitary p) z (T w) i)⟩
  rwa [(twistedKEquivClasses σ p).injective (Subtype.ext (h.trans (key h').symm))]

omit [T2Space G] in
/-- A representation with a class is continuous, and the scalars act on it as scalars. -/
theorem continuous_and_isTwisted {c : σ.twistedK} (h : σ.IsRepresentationClass p V c) :
    Continuous V ∧ IsTwisted (σ.frameHom p) (σ.frameScalar p) V := by
  obtain ⟨e, T, he, -, hT, hr, hVT⟩ := h
  rw [matrixOperator_idempotent e p he] at hr
  refine ⟨continuous_matrix fun i j => ?_, fun z hz => ?_⟩
  · obtain ⟨S, hS⟩ := exists_coordinates _ T hT hr
    have hST : ∀ w, S (T w) = w := fun w => hT (by
      obtain ⟨x, hx⟩ : T w ∈ Set.range (matrixOperator p e.matrix) := hr ▸ ⟨w, rfl⟩
      rw [hS, ← hx, ← matrixOperator_mul, e.isIdempotentElem.eq])
    have h : ∀ z, V z i j = S (fun i => ∑ l, e.rep (σ.frameHom p z) i l •
        σ.frameRep p z (T (Pi.single j 1) l)) i := fun z => by
      rw [← funext (hVT z (Pi.single j 1)), hST, Matrix.mulVec_single_one, Matrix.col_apply]
    simp only [h]
    refine (continuous_apply i).comp (S.continuous.comp (continuous_pi fun i =>
      continuous_finsetSum _ fun l _ => ?_))
    exact ((e.continuous_rep.comp (σ.continuous_frameHom p)).matrix_elem i l).smul
      (σ.continuous_frameRep_apply p _)
  · refine Matrix.toLin'.injective (LinearMap.ext fun w => hT (funext fun i => ?_))
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hVT, hz, map_one,
      σ.frameRep_eq_frameScalar_smul_one p hz, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]
    simp [Matrix.one_apply]

/-- **The representations with a class** are the continuous ones on which the scalars act as
scalars, and they have one class. -/
theorem existsUnique_isRepresentationClass_iff : (∃! c, σ.IsRepresentationClass p V c) ↔
    Continuous V ∧ IsTwisted (σ.frameHom p) (σ.frameScalar p) V := by
  refine ⟨fun ⟨_, h, _⟩ => continuous_and_isTwisted h, fun ⟨hV, hs⟩ => ?_⟩
  have hmem : equivariantK0.of (EquivariantIdempotent.ofRep 1 V hV) ∈
      twistedClasses (σ.frameHom p) (σ.frameScalar p) := by
    rw [← idemClass_matrix]
    exact idemClass_mem_twistedClasses hV hs _ _
  obtain ⟨c, hc⟩ := (twistedKEquivClasses σ p).surjective ⟨_, hmem⟩
  refine ⟨c, (isRepresentationClass_iff_twistedKEquivClasses hV hs).2 (congrArg Subtype.val hc),
    fun c' hc' => (twistedKEquivClasses σ p).injective (Subtype.ext ?_)⟩
  rw [hc, (isRepresentationClass_iff_twistedKEquivClasses hV hs).1 hc']

omit [T2Space G] in
/-- The class of a twisted representation is that of its restriction along a splitting. -/
theorem isClassFor_of_isRepresentationClass {π : G →* unitary (H →L[ℂ] H)}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} {W : σ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ}
    {c : σ.twistedK} (hπ : ∀ g, g • p = σ.act p (π g))
    (hW : ∀ z, σ.frameUnitary p z = π (σ.frameHom p z) → W z = V (σ.frameHom p z))
    (h : σ.IsRepresentationClass p W c) : IsClassFor σ p π V c.1 := by
  obtain ⟨e, T, he, hc, hT, hr, hVT⟩ := h
  refine ⟨e, T, he, hc, hT, hr, fun g v i => ?_⟩
  have h := hVT (splittingHom hπ g) v i
  rwa [hW (splittingHom hπ g) rfl] at h

/-- **The classes of a representation for a splitting** `π` are those of a twisted representation,
which is `V` on the elements that `π` gives. -/
theorem exists_isRepresentationClass_of_isClassFor {π : G →* unitary (H →L[ℂ] H)}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} {c : σ.twistedK}
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g))
    (hV : Continuous V) (h : IsClassFor σ p π V c.1) :
    ∃ W : σ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ,
      (∀ z, σ.frameUnitary p z = π (σ.frameHom p z) → W z = V (σ.frameHom p z)) ∧
        σ.IsRepresentationClass p W c := by
  obtain ⟨W, hWc, hWt, hW⟩ := exists_isTwisted hπc hπ hV
  obtain ⟨c', hc', -⟩ := existsUnique_isRepresentationClass_iff.2 ⟨hWc, hWt⟩
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_isClassFor hπc hπ
  have h' := (hΦ V hV _).1 (isClassFor_of_isRepresentationClass hπ hW hc')
  exact ⟨W, hW, by rwa [Subtype.ext (((hΦ V hV _).1 h).trans h'.symm)]⟩

/-- **Every character splits an untwisted point**: for each continuous character `χ` and continuous
representation `V` there is a class for the splitting by `χ`, and it is `V` divided by `χ`. -/
theorem exists_isRepresentationClass_of_character {Q : Type*} [TopologicalSpace Q] [MulAction G Q]
    (σ : CompactOperatorBundle G Z ℂ Q) (p : Q) {χ : G →* Circle} (hχ : Continuous χ)
    {V : G →* Matrix (Fin k) (Fin k) ℂ} (hV : Continuous V) :
    ∃ (π : G →* unitary (ℂ →L[ℂ] ℂ)) (W : σ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ)
      (c : σ.twistedK), (∀ g, (π g : ℂ →L[ℂ] ℂ) = (χ g : ℂ) • 1) ∧
      (∀ v : ℂ, Continuous fun g => (π g : ℂ →L[ℂ] ℂ) v) ∧ (∀ g, g • p = σ.act p (π g)) ∧
      (∀ z, σ.frameUnitary p z = π (σ.frameHom p z) → W z = V (σ.frameHom p z)) ∧
      σ.IsRepresentationClass p W c ∧ ∀ q g, (χ g : ℂ) * equivariantK0.character g
        (σ.restrictPoint q (fun _ => Subsingleton.elim _ _) c.1) = (V g).trace := by
  let π : G →* unitary (ℂ →L[ℂ] ℂ) :=
    { toFun := fun g => circleSmul (χ g) 1
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g g' => Subtype.ext (by simp [smul_smul, mul_comm]) }
  have hπc : ∀ v : ℂ, Continuous fun g => (π g : ℂ →L[ℂ] ℂ) v := fun v =>
    (continuous_subtype_val.comp hχ).smul continuous_const
  have hself : ∀ u : unitary (ℂ →L[ℂ] ℂ), σ.act p u = p := fun u =>
    (σ.act_eq_self_iff p u).2 ⟨(u : ℂ →L[ℂ] ℂ) 1, ContinuousLinearMap.ext fun z =>
      clm_apply_eq_mul (u : ℂ →L[ℂ] ℂ) z⟩
  have hπ : ∀ g, g • p = σ.act p (π g) := fun g => by
    obtain ⟨u, hu⟩ := σ.exists_act_eq p (g • p) (Subsingleton.elim _ _)
    rw [← hu, hself, hself]
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_isClassFor hπc hπ
  have hc := (hΦ V hV _).2 rfl
  obtain ⟨W, hW, h⟩ := exists_isRepresentationClass_of_isClassFor hπc hπ hV hc
  exact ⟨π, W, _, fun _ => rfl, hπc, hπ, hW, h, fun q g =>
    (congrArg (· * _) (mul_one (χ g : ℂ)).symm).trans (hc.mul_character_restrictPoint q g)⟩

end FurtherNotions.RepresentationClass
