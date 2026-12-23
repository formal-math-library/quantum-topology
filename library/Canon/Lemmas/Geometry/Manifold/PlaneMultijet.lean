import Canon.Geometry.Manifold.GenericMap.Multijet
import Canon.Lemmas.Geometry.Manifold.JetBundle.Multijet
import Canon.Lemmas.Geometry.Manifold.PlaneJet

/-!
# Pairs of jets of maps of the plane to the plane

The multijet space of maps of normed spaces has one chart, given by the charts of the jet spaces,
and a function of its coordinates has on the multijet space the differential that it has on the
model. For pairs of `2`-jets of maps `ℝ × ℝ → ℝ²` this gives five functions, `tangencyMap`, that
vanish on the tangency locus, the pairs of fold jets with the same target and the same image of
the differential, and form a submersion at the pairs of jets whose differentials have second
coordinates that are not zero: there the tangency locus lies in a submanifold of codimension `5`.

## Main definitions

* `Manifold.MultijetSpace.vecCoord`: the coordinates of a multijet of maps of normed spaces.
* `Manifold.PlaneJet.tangencyMap`: the five functions.
* `Manifold.PlaneJet.doubleFoldMap`: the map `(x, y) ↦ ((y² - 1)², x)`.

## Main statements

* `Manifold.MultijetSpace.hasMFDerivAt_comp_vecCoord`: the differential of a function of the
  coordinates.
* `Manifold.PlaneJet.exists_hasFDerivAt_tangencyMap`: `tangencyMap` is a submersion.
* `Manifold.PlaneJet.tangencyMap_vecCoord_eq_zero`: `tangencyMap` vanishes on the tangency locus.
* `Manifold.PlaneJet.jet_doubleFoldMap_mem_planeStratumTwo`: the fold jets of `doubleFoldMap`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section
namespace Manifold

namespace MultijetSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

/-- The coordinates of a multijet of maps of normed spaces: those of its jets. -/
def vecCoord {s : ℕ} (k : Fin s → ℕ) (p : MultijetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' k) :
    ∀ i, JetSpace.Model E E' (k i) :=
  fun i => JetSpace.vecChart E E' (k i) (p.1 i)

/-- The coordinates of a multijet of maps of normed spaces depend continuously on it. -/
theorem continuous_vecCoord {s : ℕ} (k : Fin s → ℕ) :
    Continuous (vecCoord (E := E) (E' := E') k) :=
  continuous_pi fun i => (JetSpace.contMDiff_vecChart (k i)).continuous.comp
    ((continuous_apply i).comp continuous_subtype_val)

/-- The differential on the multijet space of a function of the coordinates is its derivative on
the model. -/
theorem hasMFDerivAt_comp_vecCoord {s : ℕ} (k : Fin s → ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {P : (∀ i, JetSpace.Model E E' (k i)) → F}
    (p : MultijetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' k)
    {P' : (∀ i, JetSpace.Model E E' (k i)) →L[ℝ] F} (hP : HasFDerivAt P P' (vecCoord k p)) :
    HasMFDerivAt (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) 𝓘(ℝ, F)
      (P ∘ vecCoord k) p P' := by
  refine ⟨hP.continuousAt.comp (continuous_vecCoord k).continuousAt, ?_⟩
  have hrange : range (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) = univ :=
    range_eq_univ.2 fun x => ⟨x, rfl⟩
  rw [hrange]
  have hev : writtenInExtChartAt (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i)))
      𝓘(ℝ, F) p (P ∘ vecCoord k) =ᶠ[𝓝 (extChartAt
        (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) p p)] P := by
    have hnhds := extChartAt_target_mem_nhdsWithin
      (I := ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) p
    rw [hrange, nhdsWithin_univ] at hnhds
    filter_upwards [hnhds] with q hq
    have hq' : q ∈ (chartAt (ModelPi fun i => JetSpace.Model E E' (k i)) p).target := hq.2
    have hval : ((chartAt (ModelPi fun i => JetSpace.Model E E' (k i)) p).symm q).1 =
        (OpenPartialHomeomorph.pi fun i =>
          chartAt (JetSpace.Model E E' (k i)) (p.1 i)).symm q :=
      (OpenPartialHomeomorph.subtypeRestr_symm_eqOn _ _ hq').symm
    change P (vecCoord k ((chartAt (ModelPi fun i => JetSpace.Model E E' (k i)) p).symm q)) = P q
    congr 1
    funext i
    change JetSpace.vecChart E E' (k i)
      (((chartAt (ModelPi fun i => JetSpace.Model E E' (k i)) p).symm q).1 i) = q i
    rw [hval]
    exact JetSpace.vecChart_vecChart_symm (k i) (q i)
  have hP' : HasFDerivAt P P' (extChartAt
      (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i))) p p) := hP
  exact (hP'.congr_of_eventuallyEq hev).hasFDerivWithinAt

end MultijetSpace

namespace JetSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

/-- The value of the coordinates of a jet of a map of normed spaces is its target point. -/
theorem valueL_vecChart (k : ℕ) (σ : JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' k) :
    Model.valueL k (vecChart E E' k σ) = (ends 𝓘(ℝ, E) 𝓘(ℝ, E') σ).2 := by
  obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E') k σ
  rw [Model.valueL_apply, ends_jet]
  have h := value_coord_jet 𝓘(ℝ, E) 𝓘(ℝ, E') k f (refl_mem_maximalAtlas_self E)
    (refl_mem_maximalAtlas_self E') (mem_univ x) (mem_univ (f x))
  have h' : Model.value k (coord 𝓘(ℝ, E) 𝓘(ℝ, E') (OpenPartialHomeomorph.refl E)
      (OpenPartialHomeomorph.refl E') k (jet 𝓘(ℝ, E) 𝓘(ℝ, E') k f x)) = f x := by
    simpa using h
  exact h'

end JetSpace

namespace PlaneJet

/-- Points of the model of the jet space with a given value and a given first row of the
differential, the second row being zero. -/
theorem exists_model_eq (k : ℕ) (hk : 1 ≤ k) (w : Fin 2 → ℝ) (α β : ℝ) :
    ∃ q : JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) k, JetSpace.Model.valueL k q = w ∧
      modelPartial k hk (1, 0) 0 q = α ∧ modelPartial k hk (0, 1) 0 q = β ∧
      modelPartial k hk (1, 0) 1 q = 0 ∧ modelPartial k hk (0, 1) 1 q = 0 := by
  set A : ℝ × ℝ →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.pi
    ![α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ, 0] with hA
  set F : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯ :=
    ⟨fun u => w + A u, (contDiff_const.add A.contDiff).contMDiff⟩ with hF
  have hd : fderiv ℝ F 0 = A := by
    rw [hF, ContMDiffMap.coeFn_mk]
    exact (A.hasFDerivAt.const_add w).fderiv
  refine ⟨JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) k
    (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k F 0), ?_, ?_, ?_, ?_, ?_⟩
  · rw [JetSpace.valueL_vecChart, JetSpace.ends_jet]
    simp [hF]
  all_goals
    rw [modelPartial_vecChart, differential_jet_vec hk F 0, hd, hA]
    simp

/-- A family indexed by `Fin 2` with given terms. -/
theorem exists_pi_fin_two {α : Fin 2 → Type*} (x0 : α 0) (x1 : α 1) :
    ∃ x : ∀ i, α i, x 0 = x0 ∧ x 1 = x1 :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => x0
    | ⟨1, _⟩ => x1, rfl, rfl⟩

variable (k : Fin 2 → ℕ) (hk : ∀ i, 1 ≤ k i)

/-- The coefficient `dσᵢ(e)ⱼ` of the differential of the `i`-th jet of a pair of jets of maps of
the plane, as a linear function of the coordinates of the pair. -/
def pairPartial (i : Fin 2) (e : ℝ × ℝ) (j : Fin 2) :
    (∀ i, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) (k i)) →L[ℝ] ℝ :=
  (modelPartial (k i) (hk i) e j).comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun i => JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) (k i)) i)

/-- The difference of the values of a pair of jets of maps of the plane, as a linear function of
the coordinates of the pair. -/
def pairValue : (∀ i, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) (k i)) →L[ℝ] Fin 2 → ℝ :=
  (JetSpace.Model.valueL (k 0)).comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun i => JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) (k i)) 0) -
  (JetSpace.Model.valueL (k 1)).comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun i => JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) (k i)) 1)

/-- Five functions of the coordinates of a pair of jets of maps of the plane: the difference of
the two values, the two Jacobian determinants, and `(A₁ · A₂) |B₂|² - (B₁ · B₂) |A₂|²` for the
rows `A₁, A₂` and `B₁, B₂` of the two differentials. They vanish on the pairs of jets of rank `1`
with the same value and the same image of the differential. -/
def tangencyMap (q : ∀ i, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) (k i)) :
    (Fin 2 → ℝ) × ℝ × ℝ × ℝ :=
  (pairValue k q,
    pairPartial k hk 0 (1, 0) 0 q * pairPartial k hk 0 (0, 1) 1 q -
      pairPartial k hk 0 (0, 1) 0 q * pairPartial k hk 0 (1, 0) 1 q,
    pairPartial k hk 1 (1, 0) 0 q * pairPartial k hk 1 (0, 1) 1 q -
      pairPartial k hk 1 (0, 1) 0 q * pairPartial k hk 1 (1, 0) 1 q,
    (pairPartial k hk 0 (1, 0) 0 q * pairPartial k hk 0 (1, 0) 1 q +
        pairPartial k hk 0 (0, 1) 0 q * pairPartial k hk 0 (0, 1) 1 q) *
      (pairPartial k hk 1 (1, 0) 1 q ^ 2 + pairPartial k hk 1 (0, 1) 1 q ^ 2) -
    (pairPartial k hk 1 (1, 0) 0 q * pairPartial k hk 1 (1, 0) 1 q +
        pairPartial k hk 1 (0, 1) 0 q * pairPartial k hk 1 (0, 1) 1 q) *
      (pairPartial k hk 0 (1, 0) 1 q ^ 2 + pairPartial k hk 0 (0, 1) 1 q ^ 2))

/-- A map built from a linear map `V` and eight linear forms, as the difference of the values,
the two determinants and `(A₁ · A₂) |B₂|² - (B₁ · B₂) |A₂|²` are built from the coordinates of
two jets, is a submersion at a point where `|A₂|²` and `|B₂|²` are not zero, if `V` and the first
rows `A₁` and `B₁` take all values together on the points where the second rows vanish. -/
theorem exists_hasFDerivAt_surjective {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (V : P →L[ℝ] Fin 2 → ℝ) (a0 b0 c0 d0 a1 b1 c1 d1 : P →L[ℝ] ℝ) (q : P)
    (h0 : 0 < c0 q ^ 2 + d0 q ^ 2) (h1 : 0 < c1 q ^ 2 + d1 q ^ 2)
    (hex : ∀ (w : Fin 2 → ℝ) (α0 β0 α1 β1 : ℝ), ∃ δ, V δ = w ∧ a0 δ = α0 ∧ b0 δ = β0 ∧
      c0 δ = 0 ∧ d0 δ = 0 ∧ a1 δ = α1 ∧ b1 δ = β1 ∧ c1 δ = 0 ∧ d1 δ = 0) :
    ∃ L : P →L[ℝ] (Fin 2 → ℝ) × ℝ × ℝ × ℝ,
      HasFDerivAt (fun q => (V q, a0 q * d0 q - b0 q * c0 q, a1 q * d1 q - b1 q * c1 q,
        (a0 q * c0 q + b0 q * d0 q) * (c1 q ^ 2 + d1 q ^ 2) -
          (a1 q * c1 q + b1 q * d1 q) * (c0 q ^ 2 + d0 q ^ 2))) L q ∧
      Function.Surjective L := by
  have hdet0 := ((a0.hasFDerivAt (x := q)).mul d0.hasFDerivAt).sub
    ((b0.hasFDerivAt (x := q)).mul c0.hasFDerivAt)
  have hdet1 := ((a1.hasFDerivAt (x := q)).mul d1.hasFDerivAt).sub
    ((b1.hasFDerivAt (x := q)).mul c1.hasFDerivAt)
  have hm0 := ((a0.hasFDerivAt (x := q)).mul c0.hasFDerivAt).add
    ((b0.hasFDerivAt (x := q)).mul d0.hasFDerivAt)
  have hm1 := ((a1.hasFDerivAt (x := q)).mul c1.hasFDerivAt).add
    ((b1.hasFDerivAt (x := q)).mul d1.hasFDerivAt)
  have hn0 := ((c0.hasFDerivAt (x := q)).pow 2).add ((d0.hasFDerivAt (x := q)).pow 2)
  have hn1 := ((c1.hasFDerivAt (x := q)).pow 2).add ((d1.hasFDerivAt (x := q)).pow 2)
  have hχ := (hm0.mul hn1).sub (hm1.mul hn0)
  have hΨ := (V.hasFDerivAt (x := q)).prodMk (hdet0.prodMk (hdet1.prodMk hχ))
  refine ⟨_, hΨ, ?_⟩
  rintro ⟨w, z1, z2, z3⟩
  have hn0ne : c0 q ^ 2 + d0 q ^ 2 ≠ 0 := ne_of_gt h0
  have hn1ne : c1 q ^ 2 + d1 q ^ 2 ≠ 0 := ne_of_gt h1
  obtain ⟨δ, ev, ea0, eb0, ec0, ed0, ea1, eb1, ec1, ed1⟩ := hex w
    (z3 / ((c0 q ^ 2 + d0 q ^ 2) * (c1 q ^ 2 + d1 q ^ 2)) * c0 q +
      z1 / (c0 q ^ 2 + d0 q ^ 2) * d0 q)
    (z3 / ((c0 q ^ 2 + d0 q ^ 2) * (c1 q ^ 2 + d1 q ^ 2)) * d0 q -
      z1 / (c0 q ^ 2 + d0 q ^ 2) * c0 q)
    (z2 / (c1 q ^ 2 + d1 q ^ 2) * d1 q) (-(z2 / (c1 q ^ 2 + d1 q ^ 2) * c1 q))
  refine ⟨δ, ?_⟩
  simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply, Pi.add_apply,
    Pi.mul_apply, smul_eq_mul, ea0, eb0, ec0, ed0, ea1, eb1, ec1, ed1, ev, Prod.mk.injEq,
    true_and]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- The five functions `tangencyMap` form a submersion at every pair of jets whose differentials
have second coordinates that are not zero. -/
theorem exists_hasFDerivAt_tangencyMap (q : ∀ i, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) (k i))
    (h0 : 0 < pairPartial k hk 0 (1, 0) 1 q ^ 2 + pairPartial k hk 0 (0, 1) 1 q ^ 2)
    (h1 : 0 < pairPartial k hk 1 (1, 0) 1 q ^ 2 + pairPartial k hk 1 (0, 1) 1 q ^ 2) :
    ∃ L : (∀ i, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) (k i)) →L[ℝ] (Fin 2 → ℝ) × ℝ × ℝ × ℝ,
      HasFDerivAt (tangencyMap k hk) L q ∧ Function.Surjective L := by
  refine exists_hasFDerivAt_surjective (pairValue k) _ _ _ _ _ _ _ _ q h0 h1 ?_
  intro w α0 β0 α1 β1
  obtain ⟨q0, hv0, hq0a, hq0b, hq0c, hq0d⟩ := exists_model_eq (k 0) (hk 0) w α0 β0
  obtain ⟨q1, hv1, hq1a, hq1b, hq1c, hq1d⟩ := exists_model_eq (k 1) (hk 1) 0 α1 β1
  obtain ⟨δ, hδ0, hδ1⟩ := exists_pi_fin_two
    (α := fun i => JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) (k i)) q0 q1
  refine ⟨δ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pairValue, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, hδ0, hδ1, hv0, hv1, sub_zero]
  all_goals
    simp only [pairPartial, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      hδ0, hδ1, hq0a, hq0b, hq0c, hq0d, hq1a, hq1b, hq1c, hq1d]

/-- On the coordinates of a multijet, `pairPartial` is the coefficient of the differential of the
`i`-th jet. -/
theorem pairPartial_vecCoord
    (p : MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k) (i : Fin 2)
    (e : ℝ × ℝ) (j : Fin 2) :
    pairPartial k hk i e j (MultijetSpace.vecCoord k p) =
      JetSpace.differential (hk i) (p.1 i) e j :=
  modelPartial_vecChart (k i) (hk i) e j (p.1 i)

/-- On the coordinates of a multijet, `pairValue` is the difference of the two target points. -/
theorem pairValue_vecCoord
    (p : MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) k) :
    pairValue k (MultijetSpace.vecCoord k p) = (p.1 0).ends.2 - (p.1 1).ends.2 := by
  change JetSpace.Model.valueL (k 0) (JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) (k 0) (p.1 0)) -
    JetSpace.Model.valueL (k 1) (JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) (k 1) (p.1 1)) = _
  rw [JetSpace.valueL_vecChart, JetSpace.valueL_vecChart]

/-- A `1`-jet of a map of the plane in `S[0t]` has a differential whose second coordinate is not
zero. -/
theorem differential_pos_of_mem_planeStratum_zero {t : ℕ}
    {σ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 1}
    (h : σ ∈ JetSpace.planeStratum 0 t) :
    0 < JetSpace.differential le_rfl σ (1, 0) 1 ^ 2 +
      JetSpace.differential le_rfl σ (0, 1) 1 ^ 2 := by
  by_contra hneg
  have h1 : JetSpace.differential le_rfl σ (1, 0) 1 = 0 := by
    nlinarith [sq_nonneg (JetSpace.differential le_rfl σ (1, 0) 1),
      sq_nonneg (JetSpace.differential le_rfl σ (0, 1) 1)]
  have h2 : JetSpace.differential le_rfl σ (0, 1) 1 = 0 := by
    nlinarith [sq_nonneg (JetSpace.differential le_rfl σ (1, 0) 1),
      sq_nonneg (JetSpace.differential le_rfl σ (0, 1) 1)]
  have h0 : (((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
      (JetSpace.differential le_rfl σ) : ℝ × ℝ →L[ℝ] ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ) = 0 := by
    refine LinearMap.ext fun v => ?_
    change JetSpace.differential le_rfl σ v 1 = 0
    rw [plane_apply, h1, h2]
    simp
  have h3 : Module.finrank ℝ (LinearMap.range
      (((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
        (JetSpace.differential le_rfl σ) : ℝ × ℝ →L[ℝ] ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ)) + 0 =
      min (Module.finrank ℝ (ℝ × ℝ)) (Module.finrank ℝ ℝ) := h.1
  rw [h0, LinearMap.range_zero, finrank_bot] at h3
  simp at h3

/-- The five functions `tangencyMap` vanish at the coordinates of a multijet of the tangency
locus, the part `true` of the double-fold stratum, both of whose differentials have second
coordinates that are not zero. -/
theorem tangencyMap_vecCoord_eq_zero
    {p : MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) fun _ : Fin 2 => 2}
    (hp : p ∈ doubleFoldStratum 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) true)
    (hpos : ∀ i, 0 < JetSpace.differential one_le_two (p.1 i) (1, 0) 1 ^ 2 +
      JetSpace.differential one_le_two (p.1 i) (0, 1) 1 ^ 2) :
    tangencyMap (fun _ => 2) (fun _ => one_le_two) (MultijetSpace.vecCoord _ p) = 0 := by
  obtain ⟨hfold, hco, hrange⟩ := hp
  have hr := hrange.2 rfl
  have hdet : ∀ i, planeDet (JetSpace.differential one_le_two (p.1 i)) = 0 := fun i => by
    have h1 : JetSpace.truncate one_le_two (p.1 i) ∈ JetSpace.thomBoardmanStratum 1 :=
      (hfold i).1
    have hpos' : 0 < JetSpace.differential le_rfl (JetSpace.truncate one_le_two (p.1 i))
        (1, 0) 1 ^ 2 + JetSpace.differential le_rfl (JetSpace.truncate one_le_two (p.1 i))
        (0, 1) 1 ^ 2 := by
      rw [differential_truncate le_rfl one_le_two]
      exact hpos i
    have h2 := (mem_thomBoardmanStratum_one_iff hpos').1 h1
    rwa [differential_truncate le_rfl one_le_two] at h2
  have hz : JetSpace.differential one_le_two (p.1 1)
      (JetSpace.differential one_le_two (p.1 1) (1, 0) 1,
        JetSpace.differential one_le_two (p.1 1) (0, 1) 1) ∈
      LinearMap.range (JetSpace.differential one_le_two (p.1 0) : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) := by
    rw [hr]
    exact ⟨_, rfl⟩
  have hχ := eq_of_mem_range_of_planeDet_eq_zero (hdet 0) hz
  have hz0 : JetSpace.differential one_le_two (p.1 1)
      (JetSpace.differential one_le_two (p.1 1) (1, 0) 1,
        JetSpace.differential one_le_two (p.1 1) (0, 1) 1) 0 =
      JetSpace.differential one_le_two (p.1 1) (1, 0) 1 *
          JetSpace.differential one_le_two (p.1 1) (1, 0) 0 +
        JetSpace.differential one_le_two (p.1 1) (0, 1) 1 *
          JetSpace.differential one_le_two (p.1 1) (0, 1) 0 := plane_apply _ _ 0
  have hz1 : JetSpace.differential one_le_two (p.1 1)
      (JetSpace.differential one_le_two (p.1 1) (1, 0) 1,
        JetSpace.differential one_le_two (p.1 1) (0, 1) 1) 1 =
      JetSpace.differential one_le_two (p.1 1) (1, 0) 1 *
          JetSpace.differential one_le_two (p.1 1) (1, 0) 1 +
        JetSpace.differential one_le_two (p.1 1) (0, 1) 1 *
          JetSpace.differential one_le_two (p.1 1) (0, 1) 1 := plane_apply _ _ 1
  rw [hz0, hz1] at hχ
  have hd0 := hdet 0
  have hd1 := hdet 1
  unfold planeDet at hd0 hd1
  unfold tangencyMap
  simp only [pairPartial_vecCoord, pairValue_vecCoord]
  refine Prod.ext ?_ (Prod.ext hd0 (Prod.ext hd1 ?_))
  · change (p.1 0).ends.2 - (p.1 1).ends.2 = 0
    rw [hco 0 1, sub_self]
  · change _ = (0 : ℝ)
    linear_combination -hχ

/-- The multijets both of whose differentials have second coordinates that are not zero form an
open set of the multijet space. -/
theorem isOpen_setOf_forall_differential_pos :
    IsOpen {p : MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ)
        fun _ : Fin 2 => 2 | ∀ i, 0 < JetSpace.differential one_le_two (p.1 i) (1, 0) 1 ^ 2 +
      JetSpace.differential one_le_two (p.1 i) (0, 1) 1 ^ 2} := by
  have h : {p : MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ)
        fun _ : Fin 2 => 2 | ∀ i, 0 < JetSpace.differential one_le_two (p.1 i) (1, 0) 1 ^ 2 +
      JetSpace.differential one_le_two (p.1 i) (0, 1) 1 ^ 2} =
      ⋂ i : Fin 2, (fun p : MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ)
        fun _ : Fin 2 => 2 => p.1 i) ⁻¹' {σ | 0 < JetSpace.differential one_le_two σ (1, 0) 1 ^ 2 +
          JetSpace.differential one_le_two σ (0, 1) 1 ^ 2} := by
    ext p
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun i => (isOpen_setOf_differential_pos 2 one_le_two).preimage
    ((continuous_apply i).comp continuous_subtype_val)

/-- The second derivative of a map `p ↦ (G p, p.1)` of the plane, from the derivative of the
differential of `G`. -/
theorem iteratedFDeriv_two_vecTwo_fst {G : ℝ × ℝ → ℝ} {G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hG : ∀ p, HasFDerivAt G (G' p) p) {G'' : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hG' : HasFDerivAt G' G'' p) (v w : ℝ × ℝ) :
    iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ => ![G q, q.1]) p ![v, w] = ![G'' v w, 0] := by
  have h1 : fderiv ℝ (fun q : ℝ × ℝ => ![G q, q.1]) = fun q =>
      (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (Fin 2 → ℝ)).flip ![1, 0] (G' q) +
        ContinuousLinearMap.pi ![0, ContinuousLinearMap.fst ℝ ℝ ℝ] := by
    funext q
    rw [(hasFDerivAt_vecTwo (hG q) hasFDerivAt_fst).fderiv]
    refine ContinuousLinearMap.ext fun u => funext fun i => ?_
    fin_cases i <;> simp
  have h2 : HasFDerivAt (fderiv ℝ (fun q : ℝ × ℝ => ![G q, q.1]))
      (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (Fin 2 → ℝ)).flip ![1, 0]).comp G'') p := by
    rw [h1]
    exact (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (Fin 2 → ℝ)).flip
      ![1, 0]).hasFDerivAt.comp p hG').add_const _
  rw [iteratedFDeriv_two_apply, h2.fderiv]
  funext i
  fin_cases i <;> simp

/-- The map `(x, y) ↦ ((y² - 1)², x)` of the plane: it folds the plane along the lines `y = 1`,
`y = 0` and `y = -1`, and the images of the first and of the last are the same line. -/
def doubleFoldMap : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯ :=
  ⟨fun p => ![(p.2 ^ 2 - 1) ^ 2, p.1], (contDiff_pi.2 fun i => by
    fin_cases i
    · exact ((contDiff_snd.pow 2).sub contDiff_const).pow 2
    · exact contDiff_fst).contMDiff⟩

/-- The derivative of `(x, y) ↦ (y² - 1)²`. -/
theorem hasFDerivAt_snd_sq_sub_one_sq (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.2 ^ 2 - 1) ^ 2)
      ((4 * p.2 * (p.2 ^ 2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2).sub_const 1).pow 2
  refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp
  ring

/-- The differential of the map `(x, y) ↦ ((y² - 1)², x)`. -/
theorem fderiv_doubleFoldMap (p : ℝ × ℝ) :
    fderiv ℝ doubleFoldMap p = ContinuousLinearMap.pi
      ![(4 * p.2 * (p.2 ^ 2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ,
        ContinuousLinearMap.fst ℝ ℝ ℝ] :=
  (hasFDerivAt_vecTwo (hasFDerivAt_snd_sq_sub_one_sq p) hasFDerivAt_fst).fderiv

/-- The second derivative of the map `(x, y) ↦ ((y² - 1)², x)`. -/
theorem iteratedFDeriv_two_doubleFoldMap (p v w : ℝ × ℝ) :
    iteratedFDeriv ℝ 2 doubleFoldMap p ![v, w] = ![(12 * p.2 ^ 2 - 4) * v.2 * w.2, 0] := by
  have hα : HasFDerivAt (fun q : ℝ × ℝ => 4 * q.2 * (q.2 ^ 2 - 1))
      ((12 * p.2 ^ 2 - 4) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul 4).mul
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2).sub_const 1)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    simp
    ring
  have h := iteratedFDeriv_two_vecTwo_fst hasFDerivAt_snd_sq_sub_one_sq
    (hα.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)) v w
  rw [show (doubleFoldMap : ℝ × ℝ → Fin 2 → ℝ) = fun q => ![(q.2 ^ 2 - 1) ^ 2, q.1] from rfl, h]
  simp

/-- The `2`-jets of the map `(x, y) ↦ ((y² - 1)², x)` along the lines `y = 1` and `y = -1` are
fold jets, in `S[01],0`. -/
theorem jet_doubleFoldMap_mem_planeStratumTwo (t : ℝ) {ε : ℝ} (hε : ε ^ 2 = 1) :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 doubleFoldMap (t, ε) ∈
      JetSpace.planeStratumTwo 0 1 0 := by
  have hH : foldQuantity (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 doubleFoldMap (t, ε)) = 8 := by
    unfold foldQuantity
    rw [iteratedDerivative_jet_vec le_rfl doubleFoldMap, iteratedFDeriv_two_doubleFoldMap,
      differential_jet_vec one_le_two doubleFoldMap, fderiv_doubleFoldMap]
    simp [kernelVector, hε]
    norm_num
  rw [mem_planeStratumTwo_zero_one_zero_iff (jet_mem_setOf_differential_pos 2 one_le_two
    doubleFoldMap _ (by rw [fderiv_doubleFoldMap]; simp)) (by rw [hH]; norm_num),
    differential_jet_vec one_le_two doubleFoldMap, fderiv_doubleFoldMap, planeDet_pi]
  simp [hε]

end PlaneJet

end Manifold
