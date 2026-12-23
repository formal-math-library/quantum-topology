import Canon.Lemmas.FurtherNotions.FredholmK.LocallyTrivial.Basic
import Canon.Lemmas.FurtherNotions.FredholmK.Strong

/-!
# Charts of locally trivial bundles

Continuity on the total space of a locally trivial Hilbert bundle is strong continuity in charts.

## Main results

* `FurtherNotions.IsUnitaryChart.continuousAt_iff`: continuity of a map to the total space.
* `FurtherNotions.LocalHilbertBundle.IsContinuous.continuous_cfc`: functions of a Fredholm family are
  continuous.
-/

noncomputable section

open KTheory Topology Filter
open scoped InnerProductSpace

namespace FurtherNotions

namespace IsUnitaryChart

variable {X V W T Z : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [TopologicalSpace (Total X V)] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [TopologicalSpace T] [TopologicalSpace Z] {U : Set X} {φ : X → V ≃ₗᵢ[ℂ] V}
  (h : IsUnitaryChart U φ) {t₀ : T} {x₀ : X} {z₀ : Z}

include h

/-- A map to the total space is continuous if it is in a chart. -/
lemma continuousAt_iff {f : Z → X} {s : Z → V} (hz : f z₀ ∈ U) :
    ContinuousAt (fun z => (⟨f z, s z⟩ : Total X V)) z₀ ↔
      ContinuousAt f z₀ ∧ ContinuousAt (fun z => φ (f z) (s z)) z₀ := by
  rw [ContinuousAt, h.nhds_eq _ hz, tendsto_comap_iff, nhds_prod_eq, tendsto_prod_iff']
  rfl

/-- Operators from a bundle to a Hilbert space that are continuous on the total space are strongly
continuous in a chart. -/
lemma strongAt {A : T → X → V →L[ℂ] W}
    (hA : Continuous fun p : T × Total X V => A p.1 p.2.proj p.2.snd) (hx : x₀ ∈ U) :
    StrongAt (fun p : T × X => A p.1 p.2 ∘L ((φ p.2).symm : V →L[ℂ] V)) (t₀, x₀) := fun v => by
  have hf : ContinuousAt (fun q : (T × X) × V => q.1.2) ((t₀, x₀), v) := by fun_prop
  have h₁ : ContinuousAt (fun q : (T × X) × V => (⟨q.1.2, (φ q.1.2).symm q.2⟩ : Total X V))
      ((t₀, x₀), v) := (h.continuousAt_iff hx).2 ⟨hf, by simpa using continuousAt_snd⟩
  exact hA.continuousAt.comp (f := fun q : (T × X) × V =>
    (q.1.1, (⟨q.1.2, (φ q.1.2).symm q.2⟩ : Total X V))) (by fun_prop)

/-- The inverse of a chart is continuous. -/
lemma continuousAt_symm (v : V) (hx : x₀ ∈ U) : ContinuousAt (fun q : X × V =>
    (⟨q.1, (φ q.1).symm q.2⟩ : Total X V)) (x₀, v) :=
  (h.continuousAt_iff hx).2 ⟨continuousAt_fst, by simpa using continuousAt_snd⟩

/-- The position and the vector in a chart are continuous. -/
lemma continuousAt_proj {p : Total X V} (hp : p.proj ∈ U) :
    ContinuousAt (fun q : Total X V => q.proj) p ∧
      ContinuousAt (fun q : Total X V => φ q.proj q.snd) p :=
  (h.continuousAt_iff (f := fun q : Total X V => q.proj) (s := fun q => q.snd) hp).1 continuousAt_id

variable [CompleteSpace V]

/-- Operators on a bundle are continuous on the total space if they are strongly continuous in
charts. -/
lemma continuousAt_total_iff {F : T → X → V →L[ℂ] V} (hx : x₀ ∈ U) :
    (∀ v, ContinuousAt (fun p : T × Total X V => (⟨p.2.proj, F p.1 p.2.proj p.2.snd⟩ : Total X V))
      (t₀, ⟨x₀, v⟩)) ↔
      StrongAt (fun p : T × X => (φ p.2).conjStarAlgEquiv (F p.1 p.2)) (t₀, x₀) := by
  constructor
  · intro hF v
    have h₁ : ContinuousAt (fun q : (T × X) × V => (q.1.1, (⟨q.1.2, (φ q.1.2).symm q.2⟩ :
        Total X V))) ((t₀, x₀), v) := ContinuousAt.prodMk (by fun_prop)
      (ContinuousAt.comp (f := fun q : (T × X) × V => (q.1.2, q.2)) (x := ((t₀, x₀), v))
        (h.continuousAt_symm v hx) (by fun_prop))
    exact ((h.continuousAt_iff (f := fun q : (T × X) × V => q.1.2) hx).1
      ((hF ((φ x₀).symm v)).comp (x := ((t₀, x₀), v)) h₁)).2
  · intro hF v
    have h₁ := h.continuousAt_proj (p := ⟨x₀, v⟩) hx
    have h₀ : ContinuousAt (Prod.snd : T × Total X V → Total X V) (t₀, ⟨x₀, v⟩) := continuousAt_snd
    have h₂ : ContinuousAt (fun p : T × Total X V => p.2.proj) (t₀, ⟨x₀, v⟩) :=
      Tendsto.comp h₁.1 h₀
    refine (h.continuousAt_iff (f := fun p : T × Total X V => p.2.proj) hx).2 ⟨h₂, ?_⟩
    have h₃ : ContinuousAt (fun p : T × Total X V => φ p.2.proj p.2.snd) (t₀, ⟨x₀, v⟩) :=
      Tendsto.comp h₁.2 h₀
    have h₃ := StrongAt.apply (f := fun p : T × Total X V => (p.1, p.2.proj)) hF
      (continuousAt_fst.prodMk h₂) h₃
    simpa using h₃

end IsUnitaryChart

/-- Functions of an operator in a chart. -/
lemma conjStarAlgEquiv_cfc {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (e : V ≃ₗᵢ[ℂ] W) {A : V →L[ℂ] V} (hA : IsSelfAdjoint A) {f : ℝ → ℝ} (hf : Continuous f) :
    e.conjStarAlgEquiv (cfc f A) = cfc f (e.conjStarAlgEquiv A) :=
  ContinuousLinearMap.ext fun v => by
    have h := map_cfc_of_intertwine hA (hA.map e.conjStarAlgEquiv)
      (W := (e : V →L[ℂ] W).restrictScalars ℝ) (fun v => by simp) hf (e.symm v)
    simpa using h

namespace LocalHilbertBundle

variable {τ : EquivariantTwist} {E : LocalHilbertBundle τ} {T : Type} [TopologicalSpace T]
  {F : T → τ.space → E.fiber →L[ℂ] E.fiber} (hF : E.IsContinuous F)
  (hs : ∀ t x, IsSelfAdjoint (F t x))

include hF hs

/-- **Functions of a Fredholm family are continuous on the total space.** -/
theorem IsContinuous.continuous_cfc {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun p : T × Total τ.space E.fiber =>
      (⟨p.2.proj, cfc f (F p.1 p.2.proj) p.2.snd⟩ : Total τ.space E.fiber) := by
  refine continuous_iff_continuousAt.2 fun ⟨t, x, v⟩ => ?_
  obtain ⟨U, φ, hx, h⟩ := E.exists_chart x
  refine (h.continuousAt_total_iff (F := fun t x => cfc f (F t x)) hx).2 ?_ v
  simp only [conjStarAlgEquiv_cfc _ (hs _ _) hf]
  exact ((h.continuousAt_total_iff hx).1 fun v => hF.continuous.continuousAt).cfc
    (fun p => (hs p.1 p.2).map (φ p.2).conjStarAlgEquiv) hf

variable (hc : ∀ t x, IsCompactOperator (F t x * F t x - 1 : E.fiber →L[ℂ] E.fiber))

include hc

/-- **Functions of a Fredholm family between continuous families are norm continuous** if they are
multiples of `t ^ 2 - 1`. -/
theorem IsContinuous.continuous_sandwich {W W' : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    [CompleteSpace W'] {A : T → τ.space → E.fiber →L[ℂ] W} {B : T → τ.space → E.fiber →L[ℂ] W'}
    (hA : Continuous fun p : T × Total τ.space E.fiber => A p.1 p.2.proj p.2.snd)
    (hB : Continuous fun p : T × Total τ.space E.fiber => B p.1 p.2.proj p.2.snd) {f : ℝ → ℝ}
    (hf : Continuous f) : Continuous fun p : T × τ.space =>
      A p.1 p.2 ∘L cfc (fun t => f t * (t * t - 1)) (F p.1 p.2) ∘L (B p.1 p.2).adjoint := by
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  obtain ⟨U, φ, hx, h, hk⟩ := hF.continuousAt_sq t x
  have hF' (p : T × τ.space) := (hs p.1 p.2).map (φ p.2).conjStarAlgEquiv
  have hsq (p : T × τ.space) : (φ p.2).conjStarAlgEquiv (F p.1 p.2 * F p.1 p.2 - 1) =
      (φ p.2).conjStarAlgEquiv (F p.1 p.2) * (φ p.2).conjStarAlgEquiv (F p.1 p.2) - 1 := by
    rw [map_sub, map_mul, map_one]
  have hc' : IsCompactOperator ((φ x).conjStarAlgEquiv (F t x) *
      (φ x).conjStarAlgEquiv (F t x) - 1 : E.fiber →L[ℂ] E.fiber) := by
    rw [← hsq (t, x)]
    exact ((hc t x).comp_clm _).clm_comp _
  simp only [hsq] at hk
  have hK := ((h.continuousAt_total_iff hx).1 fun v =>
    hF.continuous.continuousAt).continuousAt_cfc hF' hf hk hc'
  refine ((h.strongAt hA hx).sandwich (h.strongAt hB hx) hK (fun _ => cfc_predicate _ _)
    ?_).congr (.of_forall fun p => ?_)
  · refine isCompactOperator_cfc (g := fun t => t * t - 1) (by fun_prop) (by fun_prop) ?_
      fun t ht => by rw [ht, mul_zero]
    have := hF' (t, x)
    rwa [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_mul _ _ _ (by fun_prop) (by fun_prop),
      cfc_id' ℝ _, cfc_const_one ℝ _]
  · beta_reduce
    rw [← conjStarAlgEquiv_cfc _ (hs _ _) (by fun_prop), ContinuousLinearMap.adjoint_comp,
      LinearIsometryEquiv.adjoint_eq_symm]
    ext v
    simp

end LocalHilbertBundle

end FurtherNotions
