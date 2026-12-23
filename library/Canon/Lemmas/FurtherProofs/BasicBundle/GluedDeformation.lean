/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Dimension
import Canon.Lemmas.FurtherProofs.BasicBundle.Charts
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedFamily

/-!
# First-order deformations of a torsor glued by a point of the group

The deformations of a torsor on a curve glued by a point `w` of the group on the overlap are glued
by the points over the dual numbers that reduce to `w`. Finitely many of them span all deformations:
a family over an affine space that has them among its tangent vectors has all of them.

## Main definitions

* `MvPolynomial.tangentPoint`: tangent vectors of an affine space.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.IsTransition.exists_lift`
* `ClassicalLanglands.BunG.TwoChartTorsor.IsGluedBy.isVersalAt`
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_spanning_points`
-/

noncomputable section

universe u

open TensorProduct
open HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MvPolynomial

variable {k σ M N : Type*} [Field k] [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
  [IsCentralScalar k M] [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]

/-- The tangent vector `v` of an affine space at the point `z`. -/
def tangentPoint (z : σ → k) (v : σ → M) : MvPolynomial σ k →ₐ[k] TrivSqZeroExt k M :=
  aeval fun j ↦ TrivSqZeroExt.inl (z j) + TrivSqZeroExt.inr (v j)

/-- A tangent vector at `z` reduces to `z`. -/
theorem fstHom_comp_tangentPoint (z : σ → k) (v : σ → M) :
    (TrivSqZeroExt.fstHom k k M).comp (tangentPoint z v) = aeval z :=
  algHom_ext fun j ↦ by simp [tangentPoint]

/-- Linear maps act on tangent vectors. -/
theorem map_comp_tangentPoint (φ : M →ₗ[k] N) (z : σ → k) (v : σ → M) :
    (TrivSqZeroExt.map φ).comp (tangentPoint z v) = tangentPoint z (φ ∘ v) :=
  algHom_ext fun j ↦ by simp [tangentPoint]

end MvPolynomial

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {T : TwoChartTorsor H C R} {s₀ : T.P₀.Trivialisation} {s₁ : T.P₁.Trivialisation}
  {w : Points k H (R ⊗[k] C.A)}

/-- Trivialisations lift along square-zero surjections of the parameters. -/
theorem IsTransition.exists_lift [Algebra.Smooth k H] (h : T.IsTransition s₀ s₁ w)
    {f : R' →ₐ[k] R} (hf : Function.Surjective f) (sq : RingHom.ker f.toRingHom ^ 2 = ⊥)
    {T' : TwoChartTorsor H C R'} (q : Hom f T' T) :
    ∃ (s₀' : T'.P₀.Trivialisation) (s₁' : T'.P₁.Trivialisation) (g : Points k H (R' ⊗[k] C.A)),
      T'.IsTransition s₀' s₁' g ∧ q.hom₀.mapTrivialisation s₀' = s₀ ∧
        q.hom₁.mapTrivialisation s₁' = s₁ ∧
          paramMap H C.A f g = w := by
  obtain ⟨s₀', h₀⟩ := AffineTorsor.exists_lift_trivialisation (surjective_map_id hf C.A₀)
    ⟨2, ker_map_id_sq hf sq C.A₀⟩ q.hom₀ s₀
  obtain ⟨s₁', h₁⟩ := AffineTorsor.exists_lift_trivialisation (surjective_map_id hf C.A₁)
    ⟨2, ker_map_id_sq hf sq C.A₁⟩ q.hom₁ s₁
  replace h₀ : q.hom₀.mapTrivialisation s₀' = s₀ := AffineTorsor.Hom.ext h₀
  replace h₁ : q.hom₁.mapTrivialisation s₁' = s₁ := AffineTorsor.Hom.ext h₁
  obtain ⟨g, hg, -⟩ := T'.existsUnique_isTransition s₀' s₁'
  obtain ⟨u₀, u₁, e₀, e₁, e⟩ := hg.exists_points h q
  obtain rfl := AffineTorsor.eq_one_of_translateLeft_eq (e₀.symm.trans h₀)
  obtain rfl := AffineTorsor.eq_one_of_translateLeft_eq (e₁.symm.trans h₁)
  exact ⟨s₀', s₁', g, hg, h₀, h₁, by simpa using e⟩

variable {T' : TwoChartTorsor H C R'} {s₀' : T'.P₀.Trivialisation} {s₁' : T'.P₁.Trivialisation}
  {w' : Points k H (R' ⊗[k] C.A)}

/-- The images of trivialisations under a map of families are compared by the image of the point. -/
theorem IsTransition.map (h : T.IsTransition s₀ s₁ w) {f : R →ₐ[k] R'} (φ : Hom f T T') :
    T'.IsTransition (φ.hom₀.mapTrivialisation s₀) (φ.hom₁.mapTrivialisation s₁)
      (paramMap H C.A f w) := by
  rw [IsTransition, ← φ.mapTrivialisation_ι₀, h, AffineTorsor.Hom.mapTrivialisation_translateLeft,
    φ.mapTrivialisation_ι₁]

/-- A family maps to the family glued by the image of its transition. -/
theorem IsTransition.exists_hom_of_eq (h : T.IsTransition s₀ s₁ w)
    (h' : T'.IsTransition s₀' s₁' w') (f : R →ₐ[k] R')
    (hw : paramMap H C.A f w = w') :
    ∃ φ : Hom f T T', φ.hom₀.mapTrivialisation s₀ = s₀' ∧ φ.hom₁.mapTrivialisation s₁ = s₁' := by
  obtain ⟨φ, h₀, h₁⟩ := h.exists_hom h' f 1 1 (by rw [hw, map_one, map_one, mul_one, one_mul])
  exact ⟨φ, h₀.trans (AffineTorsor.translateLeft_one _),
    h₁.trans (AffineTorsor.translateLeft_one _)⟩

variable {R'' : Type u} [CommRing R''] [Algebra k R'']

/-- The map of glued families that is the identity on the charts. -/
theorem exists_glue_hom {f : R →ₐ[k] R'} {g : Points k H (R ⊗[k] C.A)}
    {g' : Points k H (R' ⊗[k] C.A)} (h : paramMap H C.A f g = g') :
    ∃ φ : Hom f (glue C g) (glue C g'),
      φ.hom₀.mapTrivialisation (trivialisation₀ g) = trivialisation₀ g' ∧
      φ.hom₁.mapTrivialisation (trivialisation₁ g) = trivialisation₁ g' :=
  (isTransition_glue g).exists_hom_of_eq (isTransition_glue g') f h

section Classes

variable {W : Type u} [AddCommGroup W] [Module k W] {w : Points k H (k ⊗[k] C.A)}
  (κ : ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
    [Module.Finite k M] (T' : TwoChartTorsor H C (TrivSqZeroExt k M)),
      Hom (TrivSqZeroExt.fstHom k k M) T' (glue C w) → M ⊗[k] W)

open Classical in
/-- The class of the torsor over the dual numbers glued by a point that reduces to `w`. -/
def pointClass (g : Points k H (TrivSqZeroExt k k ⊗[k] C.A)) : k ⊗[k] W :=
  if h : paramMap H C.A (TrivSqZeroExt.fstHom k k k) g = w then
    κ k (glue C g) (exists_glue_hom h).choose else 0

/-- The class of a point is that of the glued torsor. -/
theorem pointClass_eq {g : Points k H (TrivSqZeroExt k k ⊗[k] C.A)}
    {q : Hom (TrivSqZeroExt.fstHom k k k) (glue C g) (glue C w)}
    (hg : paramMap H C.A (TrivSqZeroExt.fstHom k k k) g = w)
    (h₀ : q.hom₀.mapTrivialisation (trivialisation₀ g) = trivialisation₀ w)
    (h₁ : q.hom₁.mapTrivialisation (trivialisation₁ g) = trivialisation₁ w) :
    pointClass κ g = κ k _ q := by
  rw [pointClass, dif_pos hg]
  refine congrArg (κ k _) (Hom.ext_of_trivialisation (s₀ := trivialisation₀ g)
    (s₁ := trivialisation₁ g) ?_ ?_)
  · exact (exists_glue_hom hg).choose_spec.1.trans h₀.symm
  · exact (exists_glue_hom hg).choose_spec.2.trans h₁.symm

open MvPolynomial in
/-- The classes of the tangent vectors of a family over an affine space are linear in the vector. -/
theorem exists_linearMap_class
    (hκ : ∀ (M N : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
      [Module.Finite k M] [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
      [Module.Finite k N] (φ : M →ₗ[k] N) (T' : TwoChartTorsor H C (TrivSqZeroExt k M))
      (T'' : TwoChartTorsor H C (TrivSqZeroExt k N)) (q' : Hom _ T' (glue C w))
      (q'' : Hom _ T'' (glue C w))
      (d : Hom (TrivSqZeroExt.map φ) T' T''), (∀ a, q''.map₀ (d.map₀ a) = q'.map₀ a) →
        (∀ a, q''.map₁ (d.map₁ a) = q'.map₁ a) → κ N T'' q'' = φ.rTensor _ (κ M T' q'))
    {n : ℕ} (G : Points k H (MvPolynomial (Fin n) k ⊗[k] C.A))
    (z : Fin n → k) (hG : paramMap H C.A (aeval z) G = w) :
    ∃ ℓ : (Fin n → k) →ₗ[k] k ⊗[k] W, ∀ v,
      pointClass κ (paramMap H C.A (tangentPoint z v) G) = ℓ v := by
  let e := Pi.basisFun k (Fin n)
  have hred {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
      (v : Fin n → M) : paramMap H C.A (TrivSqZeroExt.fstHom k k M)
        (paramMap H C.A (tangentPoint z v) G) = w := by
    rw [paramMap_paramMap, fstHom_comp_tangentPoint, hG]
  obtain ⟨qu, hu₀, hu₁⟩ := exists_glue_hom (hred e)
  refine ⟨LinearMap.applyₗ (κ (Fin n → k) _ qu) ∘ₗ LinearMap.rTensorHom W ∘ₗ e.toDual,
    fun v ↦ ?_⟩
  obtain ⟨q, h₀, h₁⟩ := exists_glue_hom (hred v)
  have he : e.toDual v ∘ e = v := funext fun j ↦
    (e.toDual_apply_left v j).trans (Pi.basisFun_repr k (Fin n) v j)
  obtain ⟨d, hd₀, hd₁⟩ := exists_glue_hom (C := C) (f := TrivSqZeroExt.map (e.toDual v))
    (g := paramMap H C.A (tangentPoint z e) G) (g' := paramMap H C.A (tangentPoint z v) G) (by
      rw [paramMap_paramMap, map_comp_tangentPoint, he])
  obtain ⟨e₀, e₁⟩ := Hom.comp_apply_of_trivialisation
    (s₀ := trivialisation₀ (paramMap H C.A (tangentPoint z e) G))
    (s₁ := trivialisation₁ (paramMap H C.A (tangentPoint z e) G)) (φ := d) (φ' := q) (φ'' := qu)
    (TrivSqZeroExt.algHom_ext fun m ↦ by simp)
    (by rw [hd₀, h₀, hu₀]) (by rw [hd₁, h₁, hu₁])
  rw [pointClass_eq κ (hred v) h₀ h₁]
  exact hκ (Fin n → k) k (e.toDual v) _ _ qu q d e₀ e₁

variable (hκ : ∀ (T' T'' : TwoChartTorsor H C (TrivSqZeroExt k k)) (q' : Hom _ T' (glue C w))
  (q'' : Hom _ T'' (glue C w)), κ k T' q' = κ k T'' q'' ↔
    ∃ d : Hom (AlgHom.id k (TrivSqZeroExt k k)) T' T'',
      (∀ a, q''.map₀ (d.map₀ a) = q'.map₀ a) ∧ ∀ a, q''.map₁ (d.map₁ a) = q'.map₁ a)

include hκ in
/-- Every class is that of a point. -/
theorem exists_pointClass_eq [Algebra.Smooth k H] (T' : TwoChartTorsor H C (TrivSqZeroExt k k))
    (q' : Hom (TrivSqZeroExt.fstHom k k k) T' (glue C w)) :
    ∃ g, paramMap H C.A (TrivSqZeroExt.fstHom k k k) g = w ∧ pointClass κ g = κ k T' q' := by
  obtain ⟨s₀', s₁', g, hg, h₀, h₁, hgw⟩ :=
    (isTransition_glue w).exists_lift TrivSqZeroExt.fst_surjective (ker_fstHom_sq k) q'
  refine ⟨g, hgw, ?_⟩
  obtain ⟨q, hq₀, hq₁⟩ := exists_glue_hom hgw
  obtain ⟨d, hd₀, hd₁⟩ := (isTransition_glue g).exists_hom_of_eq hg (AlgHom.id k _) (paramMap_id g)
  rw [pointClass_eq κ hgw hq₀ hq₁, hκ]
  exact ⟨d, Hom.comp_apply_of_trivialisation
    (s₀ := trivialisation₀ g) (s₁ := trivialisation₁ g) (AlgHom.comp_id _).symm
    (by rw [hd₀, h₀, hq₀]) (by rw [hd₁, h₁, hq₁])⟩

include hκ in
/-- Points have one class exactly if they differ by points on the charts that reduce to the unit. -/
theorem pointClass_eq_iff {g g' : Points k H (TrivSqZeroExt k k ⊗[k] C.A)}
    (hg : paramMap H C.A (TrivSqZeroExt.fstHom k k k) g = w)
    (hg' : paramMap H C.A (TrivSqZeroExt.fstHom k k k) g' = w) :
    pointClass κ g = pointClass κ g' ↔ ∃ (u₀ : Points k H (TrivSqZeroExt k k ⊗[k] C.A₀))
        (u₁ : Points k H (TrivSqZeroExt k k ⊗[k] C.A₁)),
      paramMap H C.A₀ (TrivSqZeroExt.fstHom k k k) u₀ = 1 ∧
      paramMap H C.A₁ (TrivSqZeroExt.fstHom k k k) u₁ = 1 ∧
      g * pointsMap k H ((C.res₁ _).restrictScalars k) u₁ =
        pointsMap k H ((C.res₀ _).restrictScalars k) u₀ * g' := by
  obtain ⟨q, hq₀, hq₁⟩ := exists_glue_hom hg
  obtain ⟨q', hq₀', hq₁'⟩ := exists_glue_hom hg'
  rw [pointClass_eq κ hg hq₀ hq₁, pointClass_eq κ hg' hq₀' hq₁', hκ]
  constructor
  · rintro ⟨d, hd₀, hd₁⟩
    obtain ⟨u₀, u₁, e₀, e₁, e⟩ := (isTransition_glue g).exists_points (isTransition_glue g') d
    rw [paramMap_id] at e
    refine ⟨u₀, u₁, AffineTorsor.eq_one_of_translateLeft_eq
      (s := trivialisation₀ w) ?_, AffineTorsor.eq_one_of_translateLeft_eq
        (s := trivialisation₁ w) ?_, e⟩
    · rw [← hq₀', ← AffineTorsor.Hom.mapTrivialisation_translateLeft, ← e₀, hq₀', ← hq₀]
      exact AffineTorsor.Hom.ext (AlgHom.ext fun x ↦ hd₀ _)
    · rw [← hq₁', ← AffineTorsor.Hom.mapTrivialisation_translateLeft, ← e₁, hq₁', ← hq₁]
      exact AffineTorsor.Hom.ext (AlgHom.ext fun x ↦ hd₁ _)
  · rintro ⟨u₀, u₁, hu₀, hu₁, e⟩
    obtain ⟨d, hd₀, hd₁⟩ := (isTransition_glue g).exists_hom (isTransition_glue g') (AlgHom.id k _)
      u₀ u₁ (by rwa [paramMap_id])
    refine ⟨d, Hom.comp_apply_of_trivialisation
      (s₀ := trivialisation₀ g) (s₁ := trivialisation₁ g) (AlgHom.comp_id _).symm ?_ ?_⟩
    · rw [hd₀, AffineTorsor.Hom.mapTrivialisation_translateLeft, hu₀, hq₀', hq₀,
        AffineTorsor.translateLeft_one]
    · rw [hd₁, AffineTorsor.Hom.mapTrivialisation_translateLeft, hu₁, hq₁', hq₁,
        AffineTorsor.translateLeft_one]

end Classes

open MvPolynomial in
/-- **The deformations of a glued torsor.** The points over the dual numbers that reduce to `w`, up
to points on the charts that reduce to the unit, are the points of a finite-dimensional space, and
the tangent vectors of a family over an affine space have classes linear in the vector. -/
theorem exists_classes_of_points [Algebra.FiniteType k H] [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (w : Points k H (k ⊗[k] C.A)) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module k W) (_ : Module.Finite k W)
      (c : Points k H (TrivSqZeroExt k k ⊗[k] C.A) → W),
      (∀ y, ∃ g, paramMap H C.A (TrivSqZeroExt.fstHom k k k) g = w ∧ c g = y) ∧
      (∀ g g', paramMap H C.A (TrivSqZeroExt.fstHom k k k) g = w →
        paramMap H C.A (TrivSqZeroExt.fstHom k k k) g' = w →
          (c g = c g' ↔ ∃ (u₀ : Points k H (TrivSqZeroExt k k ⊗[k] C.A₀))
              (u₁ : Points k H (TrivSqZeroExt k k ⊗[k] C.A₁)),
            paramMap H C.A₀ (TrivSqZeroExt.fstHom k k k) u₀ = 1 ∧
            paramMap H C.A₁ (TrivSqZeroExt.fstHom k k k) u₁ = 1 ∧
            g * pointsMap k H ((C.res₁ _).restrictScalars k) u₁ =
              pointsMap k H ((C.res₀ _).restrictScalars k) u₀ * g')) ∧
      ∀ (n : ℕ) (G : Points k H (MvPolynomial (Fin n) k ⊗[k] C.A)) (z : Fin n → k),
        paramMap H C.A (aeval z) G = w → ∃ ℓ : (Fin n → k) →ₗ[k] W,
          ∀ v, c (paramMap H C.A (tangentPoint z v) G) = ℓ v := by
  let V := HopfAlgebra.adjointComodule k H
  let b : Module.Basis (Fin (Module.finrank k V)) k (PointDerivation k H) := Module.finBasis k V
  obtain ⟨κ, hκ, hκm⟩ := (glue C w).exists_classes b (FDComod.coact_basis V b) hμ
  have := (glue C w).finite_quotient_cech (FDComod.isComatrix_coeff V b).transpose_antipode 0
  refine ⟨_, inferInstance, inferInstance, inferInstance, pointClass κ, fun y ↦ ?_,
    fun g g' hg hg' ↦ pointClass_eq_iff κ (hκ k).2 hg hg',
    fun n G z hG ↦ exists_linearMap_class κ hκm G z hG⟩
  obtain ⟨T', q', rfl⟩ := (hκ k).1 y
  exact exists_pointClass_eq κ (hκ k).2 T' q'

/-- **Versality from points of the group.** A family glued by `G` is versal at the point `z` if each
point over the dual numbers that reduces to the transition at `z` is a tangent vector of `G`, up to
points on the charts that reduce to the unit. -/
theorem IsGluedBy.isVersalAt [Algebra.Smooth k H] {G : Points k H (R ⊗[k] C.A)}
    (hT : T.IsGluedBy G) {z : R →ₐ[k] k}
    (hG : ∀ g', paramMap H C.A (TrivSqZeroExt.fstHom k k k) g' = paramMap H C.A z G →
      ∃ (t : R →ₐ[k] TrivSqZeroExt k k) (u₀ : Points k H (TrivSqZeroExt k k ⊗[k] C.A₀))
        (u₁ : Points k H (TrivSqZeroExt k k ⊗[k] C.A₁)),
        (TrivSqZeroExt.fstHom k k k).comp t = z ∧
        paramMap H C.A₀ (TrivSqZeroExt.fstHom k k k) u₀ = 1 ∧
        paramMap H C.A₁ (TrivSqZeroExt.fstHom k k k) u₁ = 1 ∧
        paramMap H C.A t G * pointsMap k H ((C.res₁ _).restrictScalars k) u₁ =
          pointsMap k H ((C.res₀ _).restrictScalars k) u₀ * g') : T.IsVersalAt z := by
  intro T₀ φ T' q
  obtain ⟨s₀, s₁, h⟩ := isGluedBy_iff.1 hT
  obtain ⟨s₀', s₁', g', hg', h₀, h₁, hw⟩ := (h.map φ).exists_lift TrivSqZeroExt.fst_surjective
    (ker_fstHom_sq k) q
  obtain ⟨t, u₀, u₁, ht, hu₀, hu₁, e⟩ := hG g' hw
  obtain ⟨χ, hχ₀, hχ₁⟩ := h.exists_hom hg' t u₀ u₁ e
  subst ht
  obtain rfl : q.comp χ = φ := by
    refine Hom.ext_of_trivialisation (s₀ := s₀) (s₁ := s₁) ?_ ?_
    · refine ((AffineTorsor.Hom.ext rfl : _ = q.hom₀.mapTrivialisation
        (χ.hom₀.mapTrivialisation s₀))).trans ?_
      rw [hχ₀, AffineTorsor.Hom.mapTrivialisation_translateLeft, hu₀, h₀,
        AffineTorsor.translateLeft_one]
    · refine ((AffineTorsor.Hom.ext rfl : _ = q.hom₁.mapTrivialisation
        (χ.hom₁.mapTrivialisation s₁))).trans ?_
      rw [hχ₁, AffineTorsor.Hom.mapTrivialisation_translateLeft, hu₁, h₁,
        AffineTorsor.translateLeft_one]
  exact ⟨t, χ, Hom.agrees_rfl _⟩

open MvPolynomial in
/-- **Finitely many deformations span.** A family over an affine space is versal at a point as soon
as finitely many given deformations are among its tangent vectors there. -/
theorem exists_spanning_points [Algebra.FiniteType k H] [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (w : Points k H (k ⊗[k] C.A)) :
    ∃ (r : ℕ) (g : Fin r → Points k H (TrivSqZeroExt k k ⊗[k] C.A)),
      (∀ l, paramMap H C.A (TrivSqZeroExt.fstHom k k k) (g l) = w) ∧
      ∀ (n : ℕ) (G : Points k H (MvPolynomial (Fin n) k ⊗[k] C.A)) (z : Fin n → k),
        paramMap H C.A (aeval z) G = w →
        (∀ l, ∃ v : Fin n → k, paramMap H C.A (tangentPoint z v) G = g l) →
          ∀ T : TwoChartTorsor H C _, T.IsGluedBy G → T.IsVersalAt (aeval z) := by
  obtain ⟨W, _, _, _, c, hc, hc', hcl⟩ := exists_classes_of_points (C := C) hμ w
  obtain ⟨r, y, hy⟩ := Module.Finite.exists_fin (R := k) (M := W)
  choose g hg hgy using fun l ↦ hc (y l)
  refine ⟨r, g, hg, fun n G z hG hv T hT ↦ hT.isVersalAt fun g' hg' ↦ ?_⟩
  obtain ⟨ℓ, hℓ⟩ := hcl n G z hG
  have hr : LinearMap.range ℓ = ⊤ := by
    refine top_unique (hy ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨l, rfl⟩
    obtain ⟨v, hv⟩ := hv l
    exact ⟨v, by rw [← hℓ, hv, hgy]⟩
  obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 hr (c g')
  rw [← hℓ] at hv
  obtain ⟨u₀, u₁, hu₀, hu₁, h⟩ := (hc' _ g' (by
    rw [paramMap_paramMap, fstHom_comp_tangentPoint, hG]) (hg'.trans hG)).1 hv
  exact ⟨tangentPoint z v, u₀, u₁, fstHom_comp_tangentPoint z v, hu₀, hu₁, h⟩

end ClassicalLanglands.BunG.TwoChartTorsor
