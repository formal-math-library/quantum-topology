/-
Regular paths of families over the triangle that are constant outside the interval.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilyMono
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FurtherProofs.FloerNaturality.InnerRegularPath

/-!
# Regular paths between two families

Only the values off the vertices matter to a family over the triangle.  So the path between two
families can be taken to be equal to them, and not only off the vertices, outside the interval from
`0` to `1`.

## Main results

* `FurtherNotions.UnbrokenTriangles.inseparable_of_eqOn`: families that agree off the vertices.
* `FurtherNotions.UnbrokenTriangles.exists_regular_path`: the path.
-/

open Filter Set Metric Topology HeegaardFloer FloerAnalysis HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.UnbrokenTriangles

/-- Families that agree off the vertices have the same neighbourhoods. -/
theorem inseparable_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] {A B : EndomorphismFamily 𝓘(ℝ, E) X}
    (h : EqOn A B puncturedTriangle) : Inseparable A B := by
  show 𝓝 A = 𝓝 B
  simp only [nhds_iInf, nhds_induced]
  refine iInf_congr fun x₀ => iInf_congr fun k => ?_
  have heq : EqOn (familyInChart 𝓘(ℝ, E) A x₀) (familyInChart 𝓘(ℝ, E) B x₀)
      (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := fun p hp => by
    unfold familyInChart pathInChart
    rw [h hp.1]
  congr 1
  refine Inseparable.nhds_eq ?_
  refine (inseparable_iff_specializes_and.2 ⟨?_, ?_⟩) <;>
  · rw [specializes_iff_pure]
    refine (UniformOnFun.tendsto_iff_tendstoUniformlyOn (p := pure _) (F := id)).2 fun K hK => ?_
    intro u hu
    filter_upwards [show {_} ∈ pure _ from mem_pure.2 rfl] with F hF q hq
    rw [mem_singleton_iff] at hF
    subst hF
    simp only [Function.comp_apply, id_eq, UniformOnFun.toFun_ofFun]
    rw [iteratedFDerivWithin_congr heq (hK.2 hq)]
    exact mem_uniformity_of_eq hu rfl

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

/-- A family that agrees off the vertices with one over the triangle is one. -/
theorem isTriangleFamily_congr {J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
    {A B : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hA : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T A)
    (h : EqOn A B puncturedTriangle) :
    IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T B := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hA
  refine ⟨h0.congr fun q hq => by rw [h hq.1], fun z hz => h hz ▸ h1 z hz,
    fun z hz he => (h hz).symm.trans (h2 z hz he), fun z hz he => (h hz).symm.trans (h3 z hz he),
    fun z hz he => (h hz).symm.trans (h4 z hz he)⟩

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {x : D.Generator i j} {y : D.Generator j l}
  {v : D.Generator i l} (k : D.TriClass x y v) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m))
  {T T' : ℝ} {K K' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T K)
  (hreg : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, IsRegularTriangle p K
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
    x.1 y.1 v.1 u)
  (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T' K')
  (hreg' : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k, IsRegularTriangle p K'
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
    x.1 y.1 v.1 u)

include hij hjl hil hp hp' hJ hK hreg hK' hreg' in
/-- **A regular path between two families** whose triangles of the class `k` are regular: up to the
time `0` it is the first family, from the time `1` on the second. -/
theorem exists_regular_path : ∃ (R : ℝ) (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)),
    (∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) R (H τ)) ∧
    (∀ x₀, ContDiffOn ℝ ∞
      (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) => coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
      (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))) ∧
    Continuous H ∧ (∀ τ ≤ 0, H τ = K) ∧ (∀ τ, 1 ≤ τ → H τ = K') ∧
    ∀ a : pathModuli H k, ∀ Φ Ψ V₀ W₀ ρ R,
      IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R →
      ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2 → Function.Surjective
          (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H))
            (a.1.1, ξ)) := by
  obtain ⟨R, F, -, hF, hFs, hFc, hF₀, hF₁, hsurj⟩ :=
    FurtherProofs.FloerNaturality.exists_path_regular_inside Δ hij hjl hil (hJ 0) (hJ 1) (hJ 2)
      hp hp' (fun T _ => Δ.hasTriangleFredholm hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp' T)
      (le_max_right T 1) (hK.mono (le_max_left T 1)) hK'
  classical
  let H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun τ => if τ ≤ 0 then K else if 1 ≤ τ then K' else F τ
  have h₀ : ∀ τ ≤ 0, H τ = K := fun τ hτ => if_pos hτ
  have h₁ : ∀ τ, 1 ≤ τ → H τ = K' := fun τ hτ =>
    (if_neg (not_le.2 (zero_lt_one.trans_le hτ))).trans (if_pos hτ)
  have he : ∀ τ, EqOn (F τ) (H τ) puncturedTriangle := fun τ => by
    rcases le_or_gt τ 0 with h0 | h0
    · exact h₀ τ h0 ▸ hF₀ τ h0
    rcases le_or_gt 1 τ with h1 | h1
    · exact h₁ τ h1 ▸ hF₁ τ h1
    · rw [show H τ = F τ from (if_neg (not_le.2 h0)).trans (if_neg (not_le.2 h1))]
      exact fun _ _ => rfl
  refine ⟨R, H, fun τ => isTriangleFamily_congr Δ (hF τ) (he τ), fun x₀ => ?_, ?_, h₀, h₁,
    fun a Φ Ψ V W ρ R hc ξ hξ => ?_⟩
  · refine (hFs x₀).congr fun q hq => ?_
    unfold coefficients
    rw [he q.1 hq.2.1]
  · refine SeparationQuotient.isInducing_mk.continuous_iff.2
      ((SeparationQuotient.continuous_mk.comp hFc).congr fun τ => ?_)
    exact SeparationQuotient.mk_eq_mk.2 (inseparable_of_eqOn (he τ))
  have hmod : a.1 ∈ pathModuli F k := (triangleModuli_congr (fun z hz =>
    (he a.1.1 (ball_subset_puncturedTriangle hz)).symm) k).subset a.2
  have heq : Punctured.puncturedMap (hC := isSpaced_zero) (p := p) (triangleLead Φ F)
      (triangleZero Φ F) = Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H) :=
    Punctured.puncturedMap_congr
      (fun q hq => funext fun z => by
        simp only [triangleLead, he z.1 (trianglePoint_mem (puncturedStrip_zero ▸ hq))])
      fun q hq => funext fun z => by
        simp only [triangleZero, he z.1 (trianglePoint_mem (puncturedStrip_zero ▸ hq))]
  rw [← heq]
  refine hsurj x y v k ⟨a.1, hmod⟩ ?_ Φ Ψ V W ρ R hc ξ hξ
  rcases le_or_gt a.1.1 0 with h0 | h0
  · refine .inr ((hreg _ ?_).congr_family (hF₀ _ h0).symm)
    exact h₀ _ h0 ▸ a.2
  rcases le_or_gt 1 a.1.1 with h1 | h1
  · refine .inr ((hreg' _ ?_).congr_family (hF₁ _ h1).symm)
    exact h₁ _ h1 ▸ a.2
  · exact .inl ⟨h0, h1⟩

end FurtherNotions.UnbrokenTriangles

end
