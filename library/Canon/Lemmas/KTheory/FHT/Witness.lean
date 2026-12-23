/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Charts
import Canon.Lemmas.KTheory.FHT.Projection
import Canon.Lemmas.KTheory.FHT.PushOpen
import Canon.Lemmas.KTheory.FHT.Squeeze
import Canon.Lemmas.KTheory.FHT.Tube

/-!
# The open embeddings of the Pontryagin product

The open embedding of `G × G × M`, `M` the matrices, into `G × M × 𝔤` in the Pontryagin product is
given by an equivariant projection `π` and a radial map of the matrices.  One exists, and any two
are isotopic through such maps, so their push-forwards agree on the twisted groups.

## Main definitions

* `KTheory.ConjugationTwisting.tubeMap`: the map of a projection and a map of the matrices.

## Main results

* `KTheory.ConjugationTwisting.exists_tubeMap_isOpenEmbedding`: the embedding exists.
* `KTheory.ConjugationTwisting.pushOpen_eq_of_witness`: any two give equal push-forwards.
-/

open Topology Module Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}

/-- The map `(g, h, A) ↦ (g h, g (1 + (w - π w)), π w)`, `w = φ A`, keeping the coordinates in
`ℝ^d × ℝ^d`. -/
def tubeMap (π : MatrixConj G → AdjointSpace G) (φ : Matrix n n ℂ → Matrix n n ℂ)
    (q : PairSpace G d × MatrixConj G) :
    (Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d :=
  (((Conjugation.mk (q.1.1.1.out * q.1.2.1.out), q.1.1.2), MatrixConj.mk
    (toMatrix G q.1.1.1.out * (1 + (φ q.2.out - (π (MatrixConj.mk (φ q.2.out))).out.out)))),
    (π (MatrixConj.mk (φ q.2.out)), q.1.2.2))

/-- The projection as a linear map of the normed space of matrices. -/
def projectionMatrix (π : MatrixConj G →ₗ[ℝ] AdjointSpace G) :
    Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ where
  toFun A := (π (MatrixConj.mk A)).out.out
  map_add' _ _ := congrArg (fun X : AdjointSpace G => X.out.out) (π.map_add _ _)
  map_smul' c _ := congrArg (fun X : AdjointSpace G => X.out.out) (π.map_smul c _)

/-- The matrix of an element of the Lie algebra depends continuously on it. -/
theorem continuous_out_out : Continuous fun X : AdjointSpace G => X.out.out :=
  continuous_induced_dom

/-- A linear map to the Lie algebra is continuous. -/
theorem continuous_projection (π : MatrixConj G →ₗ[ℝ] AdjointSpace G) : Continuous π :=
  continuous_induced_rng.2 (projectionMatrix π).continuous_of_finiteDimensional

/-- The map of a family of projections and of maps of the matrices is continuous. -/
theorem continuous_tubeMap (π π' : MatrixConj G →ₗ[ℝ] AdjointSpace G)
    {Φ : ℝ × Matrix n n ℂ → Matrix n n ℂ} (hΦ : Continuous Φ) :
    Continuous fun q : (PairSpace G d × MatrixConj G) × ℝ =>
      tubeMap (fun A => (1 - q.2) • π A + q.2 • π' A) (fun A => Φ (q.2, A)) q.1 := by
  have hw : Continuous fun q : (PairSpace G d × MatrixConj G) × ℝ => Φ (q.2, q.1.2.out) :=
    hΦ.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hp : Continuous fun q : (PairSpace G d × MatrixConj G) × ℝ =>
      (1 - q.2) • π (MatrixConj.mk (Φ (q.2, q.1.2.out))) +
        q.2 • π' (MatrixConj.mk (Φ (q.2, q.1.2.out))) :=
    continuous_induced_rng.2 (show Continuous fun q : (PairSpace G d × MatrixConj G) × ℝ =>
        (1 - q.2) • projectionMatrix π (Φ (q.2, q.1.2.out)) +
          q.2 • projectionMatrix π' (Φ (q.2, q.1.2.out)) from
      ((continuous_const.sub continuous_snd).smul
        ((projectionMatrix π).continuous_of_finiteDimensional.comp hw)).add
      (continuous_snd.smul ((projectionMatrix π').continuous_of_finiteDimensional.comp hw)))
  have hg : Continuous fun q : (PairSpace G d × MatrixConj G) × ℝ => q.1.1.1.1.out :=
    continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
  have hh : Continuous fun q : (PairSpace G d × MatrixConj G) × ℝ => q.1.1.2.1.out :=
    continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
  exact (((hg.mul hh).prodMk (by fun_prop)).prodMk
    ((continuous_toMatrix.comp hg).mul (continuous_const.add (hw.sub
      (continuous_out_out.comp hp))))).prodMk (hp.prodMk (by fun_prop))

/-- The map is equivariant for an equivariant projection and an equivariant map of the matrices. -/
theorem tubeMap_smul {π : MatrixConj G → AdjointSpace G} {φ : Matrix n n ℂ → Matrix n n ℂ}
    (hπ : ∀ (g : G) A, π (g • A) = g • π A)
    (hφ : ∀ (g : G) (A : MatrixConj G),
      (MatrixConj.mk (φ (g • A).out) : MatrixConj G) = g • MatrixConj.mk (φ A.out))
    (g : G) (q : PairSpace G d × MatrixConj G) :
    tubeMap π φ (g • q) = g • tubeMap π φ q := by
  obtain ⟨⟨⟨x, s⟩, y, s'⟩, A⟩ := q
  have he : (MatrixConj.mk (φ (g • A).out) : MatrixConj G) = g • MatrixConj.mk (φ A.out) :=
    hφ g A
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) (Prod.ext ?_ rfl)
  · show g * x.out * g⁻¹ * (g * y.out * g⁻¹) = g * (x.out * y.out) * g⁻¹
    group
  · show toMatrix G (g * x.out * g⁻¹) * (1 + (φ (g • A).out -
      (π (MatrixConj.mk (φ (g • A).out))).out.out)) =
      toMatrix G g * (toMatrix G x.out * (1 + (φ A.out - (π (MatrixConj.mk (φ A.out))).out.out))) *
        star (toMatrix G g)
    rw [he, hπ, show φ (g • A).out = toMatrix G g * φ A.out * star (toMatrix G g) from he,
      show (g • π (MatrixConj.mk (φ A.out))).out.out =
        toMatrix G g * (π (MatrixConj.mk (φ A.out))).out.out * star (toMatrix G g) from rfl]
    simp only [toMatrix_mul, toMatrix_inv, mul_add, add_mul, mul_sub, sub_mul, mul_one,
      ← mul_assoc, mul_assoc _ (star (toMatrix G g)) (toMatrix G g), star_toMatrix_mul]
  · show π (MatrixConj.mk (φ (g • A).out)) = g • π (MatrixConj.mk (φ A.out))
    rw [he, hπ]

/-- The map is injective if `g (1 + (w - π w))` and `π w` determine `g` and the value `w` of an
injective map. -/
theorem injective_tubeMap_of_forall {π : MatrixConj G → AdjointSpace G}
    {φ : Matrix n n ℂ → Matrix n n ℂ} (hφ : Function.Injective φ)
    (h : ∀ (g g' : G) (v v' : Matrix n n ℂ),
      toMatrix G g * (1 + (φ v - (π (MatrixConj.mk (φ v))).out.out)) =
        toMatrix G g' * (1 + (φ v' - (π (MatrixConj.mk (φ v'))).out.out)) →
      π (MatrixConj.mk (φ v)) = π (MatrixConj.mk (φ v')) → g = g' ∧ φ v = φ v') :
    Function.Injective (tubeMap (d := d) π φ) := fun q q' hq => by
  simp only [tubeMap, Prod.mk.injEq] at hq
  obtain ⟨⟨⟨hgh, hs⟩, hD⟩, hp, hs'⟩ := hq
  obtain ⟨hg, hv⟩ := h _ _ _ _ hD hp
  have hgh' : q.1.1.1.out * q.1.2.1.out = q'.1.1.1.out * q'.1.2.1.out := hgh
  rw [hg] at hgh'
  have hh : q.1.2.1.out = q'.1.2.1.out := mul_left_cancel hgh'
  exact Prod.ext (Prod.ext (Prod.ext hg hs) (Prod.ext hh hs')) (hφ hv)

/-- A projection is injective on a tube. -/
theorem injective_tubeMap_of_norm_le (π : MatrixConj G →ₗ[ℝ] AdjointSpace G) {C ε : ℝ}
    (hπ₁ : ∀ A : AdjointSpace G, π A.out = A) (hπC : ∀ A, ‖projectionMatrix π A‖ ≤ C * ‖A‖)
    (htube : ∀ P : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ,
      (∀ A ∈ lieSubmodule G, P A = A) → (∀ A, ‖P A‖ ≤ C * ‖A‖) →
      ∀ (g g' : G) (D D' : Matrix n n ℂ), P D = 0 → P D' = 0 → ‖D‖ < ε → ‖D'‖ < ε →
        toMatrix G g * (1 + D) = toMatrix G g' * (1 + D') → g = g' ∧ D = D')
    {φ : Matrix n n ℂ → Matrix n n ℂ} (hφ : Function.Injective φ)
    (hsmall : ∀ v, ‖φ v‖ * (1 + C) < ε) : Function.Injective (tubeMap (d := d) π φ) := by
  refine injective_tubeMap_of_forall hφ fun g g' v v' hD hp => ?_
  have hker : ∀ w : Matrix n n ℂ,
      projectionMatrix π (w - (π (MatrixConj.mk w)).out.out) = 0 := fun w => by
    rw [map_sub, sub_eq_zero]
    exact (congrArg (fun X : AdjointSpace G => X.out.out) (hπ₁ _)).symm
  have hn : ∀ v, ‖φ v - (π (MatrixConj.mk (φ v))).out.out‖ < ε := fun v =>
    lt_of_le_of_lt (norm_sub_le _ _) (lt_of_le_of_lt
      (add_le_add le_rfl (hπC _)) (by linarith [hsmall v]))
  obtain ⟨hg, hw⟩ := htube (projectionMatrix π)
    (fun A hA => congrArg (fun X : AdjointSpace G => X.out.out) (hπ₁ ⟨A, hA⟩)) hπC g g' _ _
    (hker (φ v)) (hker (φ v')) (hn v) (hn v') hD
  rw [hp, sub_left_inj] at hw
  exact ⟨hg, hw⟩

variable [CompactSpace G]

/-- Charts of the source. -/
theorem hasModel_source : HasModel (PairSpace G d × MatrixConj G)
    (((lieSubmodule G × EuclideanSpace ℝ (Fin d)) × (lieSubmodule G × EuclideanSpace ℝ (Fin d))) ×
      Matrix n n ℂ) :=
  ((hasModel_suspended d).prod (hasModel_suspended d)).prod hasModel_matrixConj

/-- Charts of the target. -/
theorem hasModel_target :
    HasModel ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d)
      (((lieSubmodule G × EuclideanSpace ℝ (Fin d)) × Matrix n n ℂ) ×
        (lieSubmodule G × EuclideanSpace ℝ (Fin d))) :=
  ((hasModel_suspended d).prod hasModel_matrixConj).prod (hasModel_thomSpace d)

/-- **Continuous families of injective tube maps consist of open embeddings.** -/
theorem isOpenEmbedding_tubeMap (π π' : MatrixConj G →ₗ[ℝ] AdjointSpace G)
    {Φ : ℝ × Matrix n n ℂ → Matrix n n ℂ} (hΦ : Continuous Φ)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (tubeMap (d := d) (fun A => (1 - t) • π A + t • π' A) fun A => Φ (t, A))) :
    IsOpenEmbedding (fun q : (PairSpace G d × MatrixConj G) × Icc (0 : ℝ) 1 =>
        (tubeMap (fun A => (1 - (q.2 : ℝ)) • π A + (q.2 : ℝ) • π' A)
          (fun A => Φ ((q.2 : ℝ), A)) q.1, q.2)) ∧
      ∀ t : Icc (0 : ℝ) 1, IsOpenEmbedding
        (tubeMap (d := d) (fun A => (1 - (t : ℝ)) • π A + (t : ℝ) • π' A)
          fun A => Φ ((t : ℝ), A)) :=
  have : FiniteDimensional ℝ (Matrix n n ℂ) := inferInstance
  have : FiniteDimensional ℝ (lieSubmodule G × EuclideanSpace ℝ (Fin d)) := inferInstance
  have : FiniteDimensional ℝ ((lieSubmodule G × EuclideanSpace ℝ (Fin d)) ×
      (lieSubmodule G × EuclideanSpace ℝ (Fin d))) := inferInstance
  have : FiniteDimensional ℝ ((lieSubmodule G × EuclideanSpace ℝ (Fin d)) × Matrix n n ℂ) :=
    inferInstance
  isOpenEmbedding_family hasModel_source hasModel_target
    (by simp only [finrank_prod]; ring)
    (fun t => tubeMap (fun A => (1 - t) • π A + t • π' A) fun A => Φ (t, A))
    (continuous_tubeMap π π' hΦ) hi

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G (Conjugation G) H P)

omit [CompactSpace G] in
/-- A squeeze commutes with conjugation. -/
theorem squeeze_smul (ε : ℝ) (g : G) (A : MatrixConj G) :
    (MatrixConj.mk (squeeze ε (g • A).out) : MatrixConj G) =
      g • MatrixConj.mk (squeeze ε A.out) := by
  rw [squeeze, norm_smul_out]
  exact ((conjLinear g).map_smul _ A).symm

omit [CompactSpace G] in
/-- Segments of equivariant maps of the matrices are equivariant. -/
theorem comb_smul (t : ℝ) (g : G) (A B : MatrixConj G) :
    (MatrixConj.mk ((1 - t) • (g • A).out + t • (g • B).out) : MatrixConj G) =
      g • MatrixConj.mk ((1 - t) • A.out + t • B.out) := by
  refine Eq.symm (((conjLinear g).map_add ((1 - t) • A) (t • B)).trans ?_)
  rw [map_smul, map_smul]
  rfl

omit [CompactSpace G] in
/-- Segments in the Lie algebra commute with the adjoint action. -/
theorem comb_smul_adjoint (t : ℝ) (g : G) (X Y : AdjointSpace G) :
    (1 - t) • (g • X) + t • (g • Y) = g • ((1 - t) • X + t • Y) := by
  refine Subtype.ext ?_
  change (MatrixConj.mk ((1 - t) • (g • X.out).out + t • (g • Y.out).out) : MatrixConj G) =
    g • MatrixConj.mk ((1 - t) • X.out.out + t • Y.out.out)
  exact comb_smul t g X.out Y.out

omit [CompactSpace G] in
/-- Segments of equivariant maps to the Lie algebra are equivariant. -/
theorem comb_equivariant {π π' : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    (hπ : ∀ (g : G) A, π (g • A) = g • π A) (hπ' : ∀ (g : G) A, π' (g • A) = g • π' A) (t : ℝ)
    (g : G) (A : MatrixConj G) :
    (1 - t) • π (g • A) + t • π' (g • A) = g • ((1 - t) • π A + t • π' A) := by
  rw [hπ, hπ']
  exact comb_smul_adjoint t g (π A) (π' A)

/-- An injective tube map of an equivariant projection and an equivariant map of the matrices is
an equivariant open embedding. -/
theorem exists_isOpenEmbedding_eq_tubeMap {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    (hπ : ∀ (g : G) A, π (g • A) = g • π A) {φ : Matrix n n ℂ → Matrix n n ℂ} (hc : Continuous φ)
    (he : ∀ (g : G) (A : MatrixConj G),
      (MatrixConj.mk (φ (g • A).out) : MatrixConj G) = g • MatrixConj.mk (φ A.out))
    (hi : Function.Injective (tubeMap (d := d) π φ)) :
    ∃ j : EquivariantMap G (PairSpace G d × MatrixConj G)
        ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d),
      IsOpenEmbedding j.1 ∧ ∀ q, j.1 q = tubeMap π φ q := by
  have hpi : ∀ t : ℝ, (fun A : MatrixConj G => (1 - t) • π A + t • π A) = π := fun t =>
    funext fun A => by rw [← add_smul, sub_add_cancel, one_smul]
  obtain ⟨-, ho⟩ := isOpenEmbedding_tubeMap (d := d) π π (Φ := fun x => φ x.2)
    (hc.comp continuous_snd) fun t _ => by
    simpa only [hpi] using hi
  have ho' := ho ⟨0, left_mem_Icc.2 zero_le_one⟩
  simp only [hpi] at ho'
  exact ⟨⟨⟨_, ho'.continuous⟩, fun g q => tubeMap_smul hπ he g q⟩, ho', fun _ => rfl⟩

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **Tube maps joined through injective ones have equal push-forwards.** -/
private theorem pushOpen_eq_of_tubeFamily {π π' : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    (hπ : ∀ (g : G) A, π (g • A) = g • π A) (hπ' : ∀ (g : G) A, π' (g • A) = g • π' A)
    {Φ : ℝ × Matrix n n ℂ → Matrix n n ℂ} (hΦ : Continuous Φ)
    (hΦe : ∀ (t : ℝ) (g : G) (A : MatrixConj G),
      (MatrixConj.mk (Φ (t, (g • A).out)) : MatrixConj G) = g • MatrixConj.mk (Φ (t, A.out)))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (tubeMap (d := d) (fun A => (1 - t) • π A + t • π' A) fun A => Φ (t, A)))
    {j j' : EquivariantMap G (PairSpace G d × MatrixConj G)
      ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d)}
    (hj : IsOpenEmbedding j.1) (hj' : IsOpenEmbedding j'.1)
    (hX : ∀ q, (targetMap d).1 (j.1 q) = (sourceMap d).1 q)
    (hX' : ∀ q, (targetMap d).1 (j'.1 q) = (sourceMap d).1 q)
    (h₀ : ∀ q, j.1 q = tubeMap π (fun A => Φ (0, A)) q)
    (h₁ : ∀ q, j'.1 q = tubeMap π' (fun A => Φ (1, A)) q)
    {z : equivariantK0 (τ.pullback (sourceMap (G := G) d)).action}
    (hz : z ∈ (τ.pullback (sourceMap (G := G) d)).twistedK) :
    τ.pushOpen (sourceMap d) (targetMap d) j hX hj z =
      τ.pushOpen (sourceMap d) (targetMap d) j' hX' hj' z := by
  have h := isOpenEmbedding_tubeMap (d := d) π π' hΦ hi
  have hJ := h.1
  have ho := h.2
  let J : Icc (0 : ℝ) 1 → EquivariantMap G (PairSpace G d × MatrixConj G)
      ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d) := fun t =>
    ⟨⟨_, (ho t).continuous⟩, fun g q => tubeMap_smul
      (π := fun A => (1 - (t : ℝ)) • π A + (t : ℝ) • π' A) (φ := fun A => Φ ((t : ℝ), A))
      (fun h A => comb_equivariant hπ hπ' (t : ℝ) h A) (fun h A => hΦe (t : ℝ) h A) g q⟩
  have hp₀ : (fun A : MatrixConj G => (1 - (0 : ℝ)) • π A + (0 : ℝ) • π' A) = π :=
    funext fun A => by simp
  have hp₁ : (fun A : MatrixConj G => (1 - (1 : ℝ)) • π A + (1 : ℝ) • π' A) = π' :=
    funext fun A => by simp
  have e₀ : ∀ q, j.1 q = (J ⟨0, left_mem_Icc.2 zero_le_one⟩).1 q := fun q => by
    show j.1 q = tubeMap (fun A => (1 - (0 : ℝ)) • π A + (0 : ℝ) • π' A) (fun A => Φ (0, A)) q
    rw [hp₀, h₀]
  have e₁ : ∀ q, j'.1 q = (J ⟨1, right_mem_Icc.2 zero_le_one⟩).1 q := fun q => by
    show j'.1 q = tubeMap (fun A => (1 - (1 : ℝ)) • π A + (1 : ℝ) • π' A) (fun A => Φ (1, A)) q
    rw [hp₁, h₁]
  exact ((τ.pushOpen_congr (sourceMap d) (targetMap d) e₀ hX (fun _ => rfl) hj (ho _) z).trans
    (τ.pushOpen_eq_of_isotopy (sourceMap d) (targetMap d) J (fun _ _ => rfl) ho hJ hz _ _)).trans
    (τ.pushOpen_congr (sourceMap d) (targetMap d) e₁ hX' (fun _ => rfl) hj' (ho _) z).symm

omit [CompactSpace G] in
/-- The open embedding of a Pontryagin product is given by a continuous injective radial
equivariant map of the matrices. -/
theorem exists_radial_of_witness {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {j : EquivariantMap G (PairSpace G d × MatrixConj G)
      ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d)}
    (hj : IsOpenEmbedding j.1) (hX : ∀ q, (targetMap d).1 (j.1 q) = (sourceMap d).1 q)
    (hf : ∃ f : MatrixConj G → ℝ, ∀ q,
      (j.1 q).1.1.2 = q.1.1.2 ∧ (j.1 q).2.2 = q.1.2.2 ∧
      (j.1 q).1.2.out =
        toMatrix G q.1.1.1.out * (1 + Real.exp (f q.2) • (q.2.out - (π q.2).out.out)) ∧
      (j.1 q).2.1 = Real.exp (f q.2) • π q.2) :
    ∃ φ : Matrix n n ℂ → Matrix n n ℂ, Continuous φ ∧ IsRadial φ ∧ Function.Injective φ ∧
      (∀ (g : G) (A : MatrixConj G),
        (MatrixConj.mk (φ (g • A).out) : MatrixConj G) = g • MatrixConj.mk (φ A.out)) ∧
      ∀ q, j.1 q = tubeMap π φ q := by
  obtain ⟨f, hf⟩ := hf
  let p : Matrix n n ℂ → PairSpace G d × MatrixConj G := fun v =>
    (((Conjugation.mk 1, 0), (Conjugation.mk 1, 0)), MatrixConj.mk v)
  have hp : Continuous p := continuous_const.prodMk continuous_id
  let φ : Matrix n n ℂ → Matrix n n ℂ := fun v => Real.exp (f (MatrixConj.mk v)) • v
  have hφ : ∀ v, φ v = (j.1 (p v)).1.2.out - 1 + (j.1 (p v)).2.1.out.out := fun v => by
    obtain ⟨-, -, hD, hπ⟩ := hf (p v)
    rw [hD, hπ]
    show Real.exp (f (MatrixConj.mk v)) • v =
      (1 : Matrix n n ℂ) * (1 + Real.exp (f (MatrixConj.mk v)) •
      (v - (π (MatrixConj.mk v)).out.out)) - 1 +
        Real.exp (f (MatrixConj.mk v)) • (π (MatrixConj.mk v)).out.out
    rw [one_mul, add_sub_cancel_left, smul_sub, sub_add_cancel]
  have hjq : ∀ q, j.1 q = tubeMap π φ q := fun q => by
    obtain ⟨hs, hs', hD, hπ⟩ := hf q
    have hπv : π (MatrixConj.mk (φ q.2.out)) = Real.exp (f q.2) • π q.2 :=
      π.map_smul _ q.2
    refine Prod.ext (Prod.ext (Prod.ext (hX q) hs) ?_) (Prod.ext ?_ hs')
    · show (j.1 q).1.2.out = toMatrix G q.1.1.1.out *
        (1 + (φ q.2.out - (π (MatrixConj.mk (φ q.2.out))).out.out))
      rw [hD, hπv, smul_sub]
      rfl
    · exact hπ.trans hπv.symm
  have hc : Continuous φ := (((show Continuous fun v => (j.1 (p v)).1.2.out from
      (continuous_snd.comp continuous_fst).comp (j.1.continuous.comp hp)).sub
        continuous_const).add (continuous_out_out.comp ((continuous_fst.comp
          continuous_snd).comp (j.1.continuous.comp hp)))).congr fun v => (hφ v).symm
  refine ⟨φ, hc, fun v => ⟨_, Real.exp_pos _, rfl⟩, fun v w h => ?_, fun g A => ?_, hjq⟩
  · exact congrArg (fun q : PairSpace G d × MatrixConj G => q.2.out)
      (hj.injective (show j.1 (p v) = j.1 (p w) by
        simp only [hjq, tubeMap, p, MatrixConj.mk, MatrixConj.out] at h ⊢
        rw [h]))
  · have hg : p (g • A).out = g • p A.out :=
      Prod.ext (Prod.ext (Prod.ext (Conjugation.smul_one_mk g).symm rfl)
        (Prod.ext (Conjugation.smul_one_mk g).symm rfl)) rfl
    show φ (g • A).out = toMatrix G g * φ A.out * star (toMatrix G g)
    rw [hφ, hφ A.out, hg, j.2]
    show toMatrix G g * (j.1 (p A.out)).1.2.out * star (toMatrix G g) - 1 +
      toMatrix G g * (j.1 (p A.out)).2.1.out.out * star (toMatrix G g) = _
    rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, toMatrix_mul_star]

omit [CompactSpace G] in
/-- A projection to the Lie algebra is bounded. -/
theorem exists_norm_projectionMatrix_le (π π' : MatrixConj G →ₗ[ℝ] AdjointSpace G) :
    ∃ C, 0 ≤ C ∧ ∀ A, ‖projectionMatrix π A‖ ≤ C * ‖A‖ ∧ ‖projectionMatrix π' A‖ ≤ C * ‖A‖ :=
  ⟨max ‖LinearMap.toContinuousLinearMap (projectionMatrix π)‖
      ‖LinearMap.toContinuousLinearMap (projectionMatrix π')‖,
    le_max_of_le_left (norm_nonneg _), fun A =>
    ⟨((LinearMap.toContinuousLinearMap (projectionMatrix π)).le_opNorm A).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg A)),
      ((LinearMap.toContinuousLinearMap (projectionMatrix π')).le_opNorm A).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg A))⟩⟩

/-- For bounded projections a squeeze of small radius gives an injective tube map, also after an
injective map of the matrices. -/
theorem exists_radius {C : ℝ} (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ π : MatrixConj G →ₗ[ℝ] AdjointSpace G,
      (∀ A : AdjointSpace G, π A.out = A) → (∀ A, ‖projectionMatrix π A‖ ≤ C * ‖A‖) →
      ∀ ψ : Matrix n n ℂ → Matrix n n ℂ, Function.Injective ψ →
        Function.Injective (tubeMap (d := d) π fun v => squeeze δ (ψ v)) := by
  obtain ⟨ε, hε, htube⟩ := exists_tube (G := G) hC
  refine ⟨min 1 (ε / (2 * (1 + C))), lt_min one_pos (by positivity), min_le_left _ _,
    fun π hπ hπC ψ hψ => injective_tubeMap_of_norm_le π hπ hπC htube
      ((injective_squeeze (lt_min one_pos (by positivity))).comp hψ) fun v => ?_⟩
  have h := norm_squeeze_lt (E := Matrix n n ℂ)
    (lt_min one_pos (show 0 < ε / (2 * (1 + C)) by positivity)) (ψ v)
  have h2 := h.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h2
  nlinarith [norm_nonneg (squeeze (min 1 (ε / (2 * (1 + C)))) (ψ v))]

/-- **All squeezes of small radius give open embeddings of the Pontryagin product.** -/
theorem exists_tubeMap_of_le {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    (hπ₁ : ∀ A : AdjointSpace G, π A.out = A) (hπ₂ : ∀ (g : G) A, π (g • A) = g • π A) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ j : EquivariantMap G (PairSpace G d × MatrixConj G)
        ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d),
      IsOpenEmbedding j.1 ∧ (∀ q, (targetMap d).1 (j.1 q) = (sourceMap d).1 q) ∧
      (∀ q, j.1 q = tubeMap π (squeeze δ) q) ∧
      ∃ f : MatrixConj G → ℝ, ∀ q,
        (j.1 q).1.1.2 = q.1.1.2 ∧ (j.1 q).2.2 = q.1.2.2 ∧
        (j.1 q).1.2.out =
          toMatrix G q.1.1.1.out * (1 + Real.exp (f q.2) • (q.2.out - (π q.2).out.out)) ∧
        (j.1 q).2.1 = Real.exp (f q.2) • π q.2 := by
  obtain ⟨C, hC, hπC⟩ := exists_norm_projectionMatrix_le π π
  obtain ⟨ε, hε, htube⟩ := exists_tube (G := G) hC
  refine ⟨ε / (1 + C), by positivity, fun δ hδ hle => ?_⟩
  obtain ⟨j, hj, hjq⟩ := exists_isOpenEmbedding_eq_tubeMap (d := d) hπ₂ continuous_squeeze
    (squeeze_smul δ) (injective_tubeMap_of_norm_le π hπ₁ (fun A => (hπC A).1) htube
      (injective_squeeze hδ) fun v => lt_of_lt_of_le
        (mul_lt_mul_of_pos_right (norm_squeeze_lt hδ v) (by positivity))
        ((le_div_iff₀ (by positivity)).1 hle))
  refine ⟨j, hj, fun q => by rw [hjq]; rfl, hjq,
    fun A => Real.log (δ / (1 + ‖A.out‖)), fun q => ⟨by rw [hjq]; rfl, by rw [hjq]; rfl, ?_, ?_⟩⟩
  · rw [hjq, Real.exp_log (by positivity)]
    show toMatrix G q.1.1.1.out * (1 + (squeeze δ q.2.out -
      (π ((δ / (1 + ‖q.2.out‖)) • q.2)).out.out)) = _
    rw [map_smul, smul_sub]
    rfl
  · rw [hjq, Real.exp_log (by positivity)]
    exact π.map_smul _ q.2

/-- **The open embedding of the Pontryagin product exists**, for a squeeze of small radius. -/
theorem exists_tubeMap_isOpenEmbedding {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    (hπ₁ : ∀ A : AdjointSpace G, π A.out = A) (hπ₂ : ∀ (g : G) A, π (g • A) = g • π A) :
    ∃ (δ : ℝ) (j : EquivariantMap G (PairSpace G d × MatrixConj G)
        ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d)),
      0 < δ ∧ IsOpenEmbedding j.1 ∧ (∀ q, (targetMap d).1 (j.1 q) = (sourceMap d).1 q) ∧
      (∀ q, j.1 q = tubeMap π (squeeze δ) q) ∧
      ∃ f : MatrixConj G → ℝ, ∀ q,
        (j.1 q).1.1.2 = q.1.1.2 ∧ (j.1 q).2.2 = q.1.2.2 ∧
        (j.1 q).1.2.out =
          toMatrix G q.1.1.1.out * (1 + Real.exp (f q.2) • (q.2.out - (π q.2).out.out)) ∧
        (j.1 q).2.1 = Real.exp (f q.2) • π q.2 :=
  have ⟨δ, hδ, h⟩ := exists_tubeMap_of_le (d := d) hπ₁ hπ₂
  ⟨δ, (h δ hδ le_rfl).choose, hδ, (h δ hδ le_rfl).choose_spec⟩

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- A tube map of a radial map has the push-forward of the one of a small squeeze. -/
private theorem pushOpen_eq_squeeze {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    (hπ : ∀ (g : G) A, π (g • A) = g • π A) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hrad : ∀ ψ : Matrix n n ℂ → Matrix n n ℂ, Function.Injective ψ →
      Function.Injective (tubeMap (d := d) π fun v => squeeze δ (ψ v)))
    {φ : Matrix n n ℂ → Matrix n n ℂ} (hc : Continuous φ) (hr : IsRadial φ)
    (hinj : Function.Injective φ)
    (he : ∀ (g : G) (A : MatrixConj G),
      (MatrixConj.mk (φ (g • A).out) : MatrixConj G) = g • MatrixConj.mk (φ A.out))
    {k k₀ : EquivariantMap G (PairSpace G d × MatrixConj G)
      ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d)}
    (hk : IsOpenEmbedding k.1) (hk₀ : IsOpenEmbedding k₀.1)
    (hkX : ∀ q, (targetMap d).1 (k.1 q) = (sourceMap d).1 q)
    (hkX₀ : ∀ q, (targetMap d).1 (k₀.1 q) = (sourceMap d).1 q)
    (hkq : ∀ q, k.1 q = tubeMap π φ q) (hk₀q : ∀ q, k₀.1 q = tubeMap π (squeeze δ) q)
    {z : equivariantK0 (τ.pullback (sourceMap (G := G) d)).action}
    (hz : z ∈ (τ.pullback (sourceMap (G := G) d)).twistedK) :
    τ.pushOpen (sourceMap d) (targetMap d) k hkX hk z =
      τ.pushOpen (sourceMap d) (targetMap d) k₀ hkX₀ hk₀ z := by
  have hpi : ∀ t : ℝ, (fun A : MatrixConj G => (1 - t) • π A + t • π A) = π := fun t =>
    funext fun A => by rw [← add_smul, sub_add_cancel, one_smul]
  have heS : ∀ (g : G) (A : MatrixConj G),
      (MatrixConj.mk (squeeze δ (φ (g • A).out)) : MatrixConj G) =
        g • MatrixConj.mk (squeeze δ (φ A.out)) := fun g A => by
    rw [show φ (g • A).out = (g • (MatrixConj.mk (φ A.out) : MatrixConj G)).out from he g A]
    exact squeeze_smul δ g _
  have hm' := exists_isOpenEmbedding_eq_tubeMap (d := d) hπ (continuous_squeeze.comp hc) heS
    (hrad φ hinj)
  have hmq : ∀ q, hm'.choose.1 q = tubeMap π (fun v => squeeze δ (φ v)) q := hm'.choose_spec.2
  have hmX : ∀ q, (targetMap d).1 (hm'.choose.1 q) = (sourceMap d).1 q := fun q => by
    rw [hmq]; rfl
  refine (pushOpen_eq_of_tubeFamily τ hπ hπ
    (Φ := fun x => (1 - x.1) • φ x.2 + x.1 • squeeze δ (φ x.2))
    (((continuous_const.sub continuous_fst).smul (hc.comp continuous_snd)).add
      (continuous_fst.smul (continuous_squeeze.comp (hc.comp continuous_snd))))
    (fun t g A => ?_) (fun t ht => ?_) hk hm'.choose_spec.1 hkX hmX (fun q => ?_) (fun q => ?_)
    hz).trans
    (pushOpen_eq_of_tubeFamily τ hπ hπ
      (Φ := fun x => squeeze δ ((1 - x.1) • φ x.2 + x.1 • x.2))
      (continuous_squeeze.comp (((continuous_const.sub continuous_fst).smul
        (hc.comp continuous_snd)).add (continuous_fst.smul continuous_snd)))
      (fun t g A => ?_) (fun t ht => ?_) hm'.choose_spec.1 hk₀ hmX hkX₀ (fun q => ?_) (fun q => ?_)
      hz)
  · rw [show φ (g • A).out = (g • (MatrixConj.mk (φ A.out) : MatrixConj G)).out from he g A,
      show squeeze δ (g • (MatrixConj.mk (φ A.out) : MatrixConj G)).out =
        (g • (MatrixConj.mk (squeeze δ (φ A.out)) : MatrixConj G)).out from squeeze_smul δ g _]
    exact comb_smul t g _ _
  · simp only [hpi]
    refine injective_tubeMap_of_forall ((injective_comb_squeeze hδ ht).comp hinj)
      fun g g' v v' hD hp => ?_
    obtain ⟨c, hc', hcv⟩ := exists_comb_squeeze_eq_smul hδ hδ1 ht (φ v)
    obtain ⟨c', hc'', hcv'⟩ := exists_comb_squeeze_eq_smul hδ hδ1 ht (φ v')
    obtain ⟨w, hw⟩ := hr.smul_mem_range hc hinj hc' v
    obtain ⟨w', hw'⟩ := hr.smul_mem_range hc hinj hc'' v'
    simp only [hcv, hcv', ← hw, ← hw'] at hD hp ⊢
    let P : G → Matrix n n ℂ → PairSpace G d × MatrixConj G := fun g v =>
      (((Conjugation.mk g, 0), (Conjugation.mk g⁻¹, 0)), MatrixConj.mk v)
    have hP : P g w = P g' w' := hk.injective <| by
      rw [hkq, hkq]
      simp only [tubeMap, P, Conjugation.out, Conjugation.mk, mul_inv_cancel, MatrixConj.out,
        MatrixConj.mk] at hD hp ⊢
      rw [hD, hp]
    exact ⟨congrArg (fun q : PairSpace G d × MatrixConj G => q.1.1.1.out) hP,
      congrArg (fun q : PairSpace G d × MatrixConj G => φ q.2.out) hP⟩
  · rw [hkq]
    simp
  · rw [hmq]
    simp
  · rw [show φ (g • A).out = (g • (MatrixConj.mk (φ A.out) : MatrixConj G)).out from he g A]
    rw [show (1 - t) • (g • (MatrixConj.mk (φ A.out) : MatrixConj G)).out + t • (g • A).out =
      (g • (MatrixConj.mk ((1 - t) • φ A.out + t • A.out) : MatrixConj G)).out from
        comb_smul t g _ _]
    exact squeeze_smul δ g _
  · simp only [hpi]
    exact hrad _ (hr.injective_comb hc hinj isRadial_id continuous_id Function.injective_id ht)
  · rw [hmq]
    simp
  · rw [hk₀q]
    simp

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **Any two open embeddings of the Pontryagin product give equal push-forwards** on the twisted
groups. -/
theorem pushOpen_eq_of_witness {π π' : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    (hπ₁ : ∀ A : AdjointSpace G, π A.out = A) (hπ₂ : ∀ (g : G) A, π (g • A) = g • π A)
    (hπ₁' : ∀ A : AdjointSpace G, π' A.out = A) (hπ₂' : ∀ (g : G) A, π' (g • A) = g • π' A)
    {j j' : EquivariantMap G (PairSpace G d × MatrixConj G)
      ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d)}
    (hj : IsOpenEmbedding j.1) (hj' : IsOpenEmbedding j'.1)
    (hX : ∀ q, (targetMap d).1 (j.1 q) = (sourceMap d).1 q)
    (hX' : ∀ q, (targetMap d).1 (j'.1 q) = (sourceMap d).1 q)
    (hf : ∃ f : MatrixConj G → ℝ, ∀ q,
      (j.1 q).1.1.2 = q.1.1.2 ∧ (j.1 q).2.2 = q.1.2.2 ∧
      (j.1 q).1.2.out =
        toMatrix G q.1.1.1.out * (1 + Real.exp (f q.2) • (q.2.out - (π q.2).out.out)) ∧
      (j.1 q).2.1 = Real.exp (f q.2) • π q.2)
    (hf' : ∃ f : MatrixConj G → ℝ, ∀ q,
      (j'.1 q).1.1.2 = q.1.1.2 ∧ (j'.1 q).2.2 = q.1.2.2 ∧
      (j'.1 q).1.2.out =
        toMatrix G q.1.1.1.out * (1 + Real.exp (f q.2) • (q.2.out - (π' q.2).out.out)) ∧
      (j'.1 q).2.1 = Real.exp (f q.2) • π' q.2)
    {z : equivariantK0 (τ.pullback (sourceMap (G := G) d)).action}
    (hz : z ∈ (τ.pullback (sourceMap (G := G) d)).twistedK) :
    τ.pushOpen (sourceMap d) (targetMap d) j hX hj z =
      τ.pushOpen (sourceMap d) (targetMap d) j' hX' hj' z := by
  have hB := exists_norm_projectionMatrix_le π π'
  let C := hB.choose
  have hC : 0 ≤ C := hB.choose_spec.1
  have hπC := hB.choose_spec.2
  have hR := exists_radius (G := G) (d := d) hC
  let δ := hR.choose
  have hδ : 0 < δ := hR.choose_spec.1
  have hδ1 : δ ≤ 1 := hR.choose_spec.2.1
  have hrad := hR.choose_spec.2.2
  have he₀ := exists_isOpenEmbedding_eq_tubeMap (d := d) hπ₂ continuous_squeeze
    (squeeze_smul δ) (hrad π hπ₁ (fun A => (hπC A).1) id Function.injective_id)
  have he₁ := exists_isOpenEmbedding_eq_tubeMap (d := d) hπ₂' continuous_squeeze
    (squeeze_smul δ) (hrad π' hπ₁' (fun A => (hπC A).2) id Function.injective_id)
  let j₀ := he₀.choose
  let j₁ := he₁.choose
  have hj₀ : IsOpenEmbedding j₀.1 := he₀.choose_spec.1
  have hj₁ : IsOpenEmbedding j₁.1 := he₁.choose_spec.1
  have hj₀q : ∀ q, j₀.1 q = tubeMap π (squeeze δ) q := he₀.choose_spec.2
  have hj₁q : ∀ q, j₁.1 q = tubeMap π' (squeeze δ) q := he₁.choose_spec.2
  have hX₀ : ∀ q, (targetMap d).1 (j₀.1 q) = (sourceMap d).1 q := fun q => by rw [hj₀q]; rfl
  have hX₁ : ∀ q, (targetMap d).1 (j₁.1 q) = (sourceMap d).1 q := fun q => by rw [hj₁q]; rfl
  have hφ := exists_radial_of_witness hj hX hf
  have hφ' := exists_radial_of_witness hj' hX' hf'
  have hs := hφ.choose_spec
  have hs' := hφ'.choose_spec
  refine ((pushOpen_eq_squeeze τ hπ₂ hδ hδ1 (hrad π hπ₁ fun A => (hπC A).1) hs.1 hs.2.1 hs.2.2.1
    hs.2.2.2.1 hj hj₀ hX hX₀ hs.2.2.2.2 hj₀q hz).trans ?_).trans (pushOpen_eq_squeeze τ hπ₂' hδ
      hδ1 (hrad π' hπ₁' fun A => (hπC A).2) hs'.1 hs'.2.1 hs'.2.2.1 hs'.2.2.2.1 hj' hj₁ hX' hX₁
      hs'.2.2.2.2 hj₁q hz).symm
  refine pushOpen_eq_of_tubeFamily τ hπ₂ hπ₂' (continuous_squeeze.comp continuous_snd)
    (fun _ => squeeze_smul δ) (fun t ht => ?_) hj₀ hj₁ hX₀ hX₁ hj₀q hj₁q hz
  refine hrad ((1 - t) • π + t • π') (fun A => ?_) (fun A => ?_) id Function.injective_id
  · show (1 - t) • π A.out + t • π' A.out = A
    rw [hπ₁, hπ₁', ← add_smul, sub_add_cancel, one_smul]
  · show ‖(1 - t) • projectionMatrix π A + t • projectionMatrix π' A‖ ≤ C * ‖A‖
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
      abs_of_nonneg (sub_nonneg.2 ht.2)]
    have h1 := mul_le_mul_of_nonneg_left (hπC A).1 (sub_nonneg.2 ht.2)
    have h2 := mul_le_mul_of_nonneg_left (hπC A).2 ht.1
    linarith

end KTheory.ConjugationTwisting
