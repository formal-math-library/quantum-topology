/-
Paths of parameters over which the solutions of a family are regular.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Composite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ChartFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyDirections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PerturbedChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TransversePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherParameters

/-!
# Paths through several parameters

On a closed four-manifold let all solutions of the equations of a family be regular if the
parameters, in an open set, are free.  If the solutions at the two ends of a path in this set are
regular for fixed parameters, then there is a path with the same ends whose solutions are regular if
only the time is free.  It is transverse to the parameters of the smooth families of solutions.

## Main results

* `FurtherProofs.InstantonKnot.Family.exists_regular_path_of_isZeroChart`: the path, if the small
  solutions near each solution are parametrised.
* `FurtherProofs.InstantonKnot.Family.exists_regular_path`: **the path** for smooth perturbations.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Topology Filter Function Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The kernel of an operator for a path of parameters. -/
private theorem surjective_and_finrank_ker_comp {Λ X Y : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {L : Λ × X →L[ℝ] Y} (hL : Surjective L) [FiniteDimensional ℝ L.ker] {k : ℕ}
    (hk : finrank ℝ L.ker = k + finrank ℝ Λ) {v : Λ}
    (hv : ∀ l, ∃ (τ : ℝ) (x : X), L (l - τ • v, x) = 0) {L' : ℝ × X →L[ℝ] Y}
    (hL' : ∀ τ x, L' (τ, x) = L (τ • v, x)) : Surjective L' ∧ finrank ℝ L'.ker = k + 1 := by
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨⟨l, x⟩, rfl⟩ := hL y
    obtain ⟨τ, x', h⟩ := hv l
    refine ⟨(τ, x - x'), ?_⟩
    rw [hL', ← sub_eq_zero, ← map_sub, ← neg_eq_zero, ← map_neg]
    simpa using h
  · let φ : L.ker × ℝ →ₗ[ℝ] Λ := (LinearMap.fst ℝ Λ X ∘ₗ L.ker.subtype).coprod
      (-(LinearMap.toSpanSingleton ℝ Λ v))
    have hφ (p : L.ker × ℝ) : φ p = p.1.1.1 - p.2 • v := by simp [φ, sub_eq_add_neg]
    have h1 : Surjective φ := fun l => by
      obtain ⟨τ, x, h⟩ := hv l
      exact ⟨(⟨_, h⟩, -τ), by simp [hφ]⟩
    let e : φ.ker ≃ₗ[ℝ] L'.ker :=
      { toFun := fun p => ⟨(p.1.2, p.1.1.1.2), by
          have h2 : p.1.1.1.1 = p.1.2 • v := sub_eq_zero.1 ((hφ _).symm.trans p.2)
          exact (hL' _ _).trans (h2 ▸ p.1.1.2)⟩
        map_add' := fun p q => rfl
        map_smul' := fun a p => rfl
        invFun := fun p => ⟨(⟨(p.1.1 • v, p.1.2), (hL' _ _).symm.trans p.2⟩, p.1.1),
          (hφ _).trans (sub_self _)⟩
        left_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
          (sub_eq_zero.1 ((hφ _).symm.trans p.2)).symm rfl)) rfl)
        right_inv := fun p => rfl }
    have h2 := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 h1, finrank_top, finrank_prod, hk, finrank_self,
      e.finrank_eq] at h2
    omega

/-- All parameters belong to the kernel if the operator is onto without them. -/
private theorem exists_apply_eq_zero {Λ X Y : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Λ × X →L[ℝ] Y} (h : Surjective fun x => L (0, x)) (l : Λ) : ∃ x, L (l, x) = 0 := by
  obtain ⟨x, hx⟩ := h (L (l, 0))
  refine ⟨-x, ?_⟩
  have h1 : L (l, -x) = L (l, 0) - L (0, x) := by
    rw [← map_sub, Prod.mk_sub_mk, sub_zero, zero_sub]
  rw [h1, ← hx, sub_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ]

/-- The solutions on a closed manifold have a countable basis. -/
private theorem secondCountableTopology_solutionSpace {Φ : Type*} [Zero Φ]
    {P : Problem F.theory Λ Φ} {K : Set (Λ × (M → FormSpace))} :
    SecondCountableTopology (P.SolutionSpace K) := by
  have h (z : P.SolutionSpace K) : T.IsNear z.field 0 :=
    ⟨by simpa using z.isSolution.isField.1.1.memLp 2 (.of_compactSpace _),
      by simpa using z.isSolution.isField.2⟩
  have := Problem.SolutionSpace.secondCountableTopology (P := P) (K := K) 0
  have h1 : IsInducing fun z : P.SolutionSpace K => (⟨z, h z⟩ : {z // T.IsNear z.field 0}) :=
    .of_comp (g := Subtype.val) (by fun_prop) continuous_subtype_val .id
  exact h1.secondCountableTopology

namespace Family

variable {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P : Family F Λ}

/-- The linearised problem of a path of parameters. -/
private theorem surjective_and_finrank_ker {c : ℝ → Λ} (hc : ContDiff ℝ ∞ c) {t : ℝ}
    {A : M → FormSpace} (hz : (P.problem fun _ _ => ()).IsSolution (c t, A)) {k : ℕ} (hk : k ≠ 0)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization (c t, A) L) (hs : Surjective L)
    (hker : finrank ℝ L.ker = k + finrank ℝ Λ)
    (h : ∀ l, ∃ (τ : ℝ) (J : F.imaginaryForms.jets), L (l - τ • deriv c t, J) = 0)
    {L' : ℝ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL' : ((P.comp hc).problem fun _ _ => ()).IsLinearization (t, A) L') :
    Surjective L' ∧ finrank ℝ L'.ker = k + 1 := by
  have := Module.finite_of_finrank_pos (R := ℝ) (M := L.ker) (by omega)
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  refine surjective_and_finrank_ker_comp hs hker h fun τ J => ?_
  rw [hL'.eq (isLinearization_comp hC hc hz hL)]
  exact congrArg (fun l => L (l, J)) (fderiv_eq_smul_deriv τ)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The derivatives of the parameters of a smooth family of solutions belong to the kernel of the
linearised problem. -/
private theorem exists_linearization_fderiv_eq_zero {K : Set (Λ × (M → FormSpace))} {V : Set X}
    {γ : X → (P.problem fun _ _ => ()).SolutionSpace K} (hV : IsOpen V)
    (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) V) {s : X} (hs : s ∈ V) {C : ℝ≥0}
    (hC : F.HasGap (γ s).field C)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization ((γ s).parameter, (γ s).field) L) (v : X) :
    ∃ J, L (fderiv ℝ (fun u => (γ u).parameter) s v, J) = 0 := by
  obtain ⟨J', -, h⟩ := Problem.SolutionSpace.exists_velocity_eq hV hf hp hs
  exact exists_linearization_eq_zero (γ s).isSolution hC hL (h v).2
    (ae_linearization_velocity hV hf hp hs hL v (h v).2)

/-- The same at the transforms of the solutions. -/
private theorem exists_linearization_fderiv_eq_zero_of_smul {K : Set (Λ × (M → FormSpace))}
    [(P.problem fun _ _ => ()).IsInvariant K] {V : Set X}
    {γ : X → (P.problem fun _ _ => ()).SolutionSpace K} (hV : IsOpen V)
    (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) V) {s : X} (hs : s ∈ V)
    {g : F.boundedGaugeGroup} {z : (P.problem fun _ _ => ()).SolutionSpace K} (hg : g • γ s = z)
    {C : ℝ≥0} (hC : F.HasGap z.field C)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization (z.parameter, z.field) L) (v : X) :
    ∃ J, L (fderiv ℝ (fun u => (γ u).parameter) s v, J) = 0 := by
  subst hg
  refine exists_linearization_fderiv_eq_zero (γ := fun u => g • γ u) hV ?_ hp hs hC hL v
  simp only [Problem.SolutionSpace.field_smul]
  exact QuaternionBundle.isSmoothFamily_gaugeTransform hV
    (QuaternionBundle.inv_mem_gaugeGroup g.1.2).1.isSmoothFamily
    (fun _ _ => QuaternionBundle.inv_mem_gaugeGroup g.1.2) hf

variable {U : Set Λ} {n : ℕ}
  (hchart : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, z.parameter ∈ U →
    (∃ C, F.HasGap z.field C) ∧
      ∃ r > 0, ∃ j : EuclideanSpace ℝ (Fin n) → Λ × F.imaginaryForms.jets,
        IsZeroChart (fun x => ∃ w, P.IsSmallSolution (z.parameter, z.field) x w) univ r j)
include hchart

/-- Countably many smooth families contain all solutions. -/
private theorem exists_countable_families : ∃ 𝒮 : Set (Set (EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) → (P.problem fun _ _ => ()).SolutionSpace univ)), 𝒮.Countable ∧
    (∀ p ∈ 𝒮, IsOpen p.1 ∧ F.forms.IsSmoothFamily p.1 (fun s => (p.2 s).field) ∧
      ContDiffOn ℝ ∞ (fun s => (p.2 s).parameter) p.1) ∧
    ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, z.parameter ∈ U →
      ∃ p ∈ 𝒮, ∃ s ∈ p.1, ∃ g : F.boundedGaugeGroup, g • p.2 s = z := by
  have := secondCountableTopology_solutionSpace (P := P.problem fun _ _ => ()) (K := univ)
  have h1 (z : {z : (P.problem fun _ _ => ()).SolutionSpace univ // z.parameter ∈ U}) :
      ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
        (γ : EuclideanSpace ℝ (Fin n) → (P.problem fun _ _ => ()).SolutionSpace univ), IsOpen V ∧
        F.forms.IsSmoothFamily V (fun s => (γ s).field) ∧
        ContDiffOn ℝ ∞ (fun s => (γ s).parameter) V ∧
        ∀ᶠ w in 𝓝 z.1, ∃ s ∈ V, ∃ g : F.boundedGaugeGroup, g • γ s = w := by
    obtain ⟨⟨C, hC⟩, r, hr, j, hj⟩ := hchart z z.2
    obtain ⟨ρ, hρ, γ, h0, hf, hp, h1, -⟩ := exists_family_of_isZeroChart hC hr hj
    refine ⟨_, γ, Metric.isOpen_ball, hf, hp, ?_⟩
    have h2 := h1.isOpen_range.mem_nhds (mem_range_self ⟨0, Metric.mem_ball_self hρ⟩)
    rw [domRestrict_apply, h0] at h2
    exact mem_of_superset (OrbitSpace.continuous_mk.tendsto z.1 h2) fun w ⟨s, hs⟩ =>
      ⟨s, s.2, OrbitSpace.mk_eq_iff.1 hs⟩
  choose V γ hV hf hp hγ using h1
  obtain ⟨S, hS, hS'⟩ := TopologicalSpace.countable_cover_nhds fun z =>
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hγ z)
  refine ⟨(fun z => (V z, γ z)) '' S, hS.image _, forall_mem_image.2 fun z _ =>
    ⟨hV z, hf z, hp z⟩, fun z hz => ?_⟩
  obtain ⟨y, hy, s, hs⟩ := mem_iUnion₂.1 (hS' ▸ mem_univ (⟨z, hz⟩ : {z //
    Problem.SolutionSpace.parameter z ∈ U}))
  exact ⟨_, mem_image_of_mem _ hy, s, hs⟩

variable (hU : IsOpen U) {c₀ : ℝ → Λ} (hc₀ : ContDiff ℝ ∞ c₀) (hU₀ : ∀ t ∈ Icc (0 : ℝ) 1, c₀ t ∈ U)
  (hend : ∀ t ∈ ({0, 1} : Set ℝ), ∀ A, (P.problem fun _ _ => ()).IsSolution (c₀ t, A) →
    ∀ L, (P.problem fun _ _ => ()).IsLinearization (c₀ t, A) L → Surjective fun J => L (0, J))
include hU hc₀ hU₀ hend

/-- A path which is transverse to the parameters of the solutions. -/
private theorem exists_transverse_path :
    ∃ c : ℝ → Λ, ContDiff ℝ ∞ c ∧ (∀ t < 1 / 4, c t = c₀ 0) ∧ (∀ t > 3 / 4, c t = c₀ 1) ∧
      (∀ t, c t ∈ U) ∧ ∀ t A, (P.problem fun _ _ => ()).IsSolution (c t, A) →
        ∀ L, (P.problem fun _ _ => ()).IsLinearization (c t, A) L →
          ∀ l, ∃ (τ : ℝ) (J : F.imaginaryForms.jets), L (l - τ • deriv c t, J) = 0 := by
  obtain ⟨𝒮, hS, hS', hS''⟩ := exists_countable_families hchart
  have := hS.to_subtype
  obtain ⟨c, hc, h0, h1, hcU, hcS⟩ := InstantonKnot.exists_transverse_path
    (fun p : 𝒮 => (hS' p p.2).1) (fun p => (hS' p p.2).2.2) hU hc₀ hU₀
  refine ⟨c, hc, h0, h1, hcU, fun t A hz L hL l => ?_⟩
  rcases hcS t with h5 | h5 | h5
  · exact ⟨0, exists_apply_eq_zero (hend 0 (by simp) A (h5 ▸ hz) L (h5 ▸ hL)) _⟩
  · exact ⟨0, exists_apply_eq_zero (hend 1 (by simp) A (h5 ▸ hz) L (h5 ▸ hL)) _⟩
  · let z : (P.problem fun _ _ => ()).SolutionSpace univ := ⟨(c t, A), hz, mem_univ _⟩
    obtain ⟨p, hp, s, hs, g, hg⟩ := hS'' z (hcU t)
    obtain ⟨τ, u, rfl⟩ := h5 ⟨p, hp⟩ s hs (congrArg Problem.SolutionSpace.parameter hg) l
    obtain ⟨C, hC⟩ := (hchart z (hcU t)).1
    obtain ⟨J, hJ⟩ := exists_linearization_fderiv_eq_zero_of_smul (hS' p hp).1 (hS' p hp).2.1
      (hS' p hp).2.2 hs hg hC hL u
    exact ⟨τ, J, by rwa [add_sub_cancel_left]⟩

/-- **Paths through several parameters.**  All solutions over the open set `U` have gaps and are
regular if the parameters are free, and those over the two ends of a path in `U` are regular for
themselves.  Then there is a path in `U` with the same ends whose solutions are regular if the time
is free. -/
theorem exists_regular_path_of_isZeroChart {k : ℕ} (hk : k ≠ 0)
    (hreg : ∀ l ∈ U, ∀ A, (P.problem fun _ _ => ()).IsSolution (l, A) →
      ∀ L, (P.problem fun _ _ => ()).IsLinearization (l, A) L →
        Surjective L ∧ finrank ℝ L.ker = k + finrank ℝ Λ) :
    ∃ (c : ℝ → Λ) (hc : ContDiff ℝ ∞ c), (∀ t < 1 / 4, c t = c₀ 0) ∧ (∀ t > 3 / 4, c t = c₀ 1) ∧
      (∀ t, c t ∈ U) ∧ ∀ t A, ((P.comp hc).problem fun _ _ => ()).IsSolution (t, A) →
        (∃ C, F.HasGap A C) ∧ ∀ L, ((P.comp hc).problem fun _ _ => ()).IsLinearization (t, A) L →
          Surjective L ∧ finrank ℝ L.ker = k + 1 := by
  obtain ⟨c, hc, h0, h1, hcU, hcS⟩ := exists_transverse_path hchart hU hc₀ hU₀ hend
  refine ⟨c, hc, h0, h1, hcU, fun t A hz => ?_⟩
  have hz' : (P.problem fun _ _ => ()).IsSolution (c t, A) := ⟨hz.1, hz.2, hz.3⟩
  refine ⟨(hchart ⟨_, hz', mem_univ _⟩ (hcU t)).1, fun L' hL' => ?_⟩
  obtain ⟨C', hC'⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨L, hL⟩ := P.exists_isLinearization (F.theory.isCondition_of_subsingleton fun _ _ => ())
    (z := (c t, A)) hz'.isField hC'
  obtain ⟨h2, h3⟩ := hreg _ (hcU t) A hz' L hL
  exact surjective_and_finrank_ker hc hz' hk hL h2 h3 (hcS t A hz' L hL) hL'

omit hchart in
/-- **Paths through several parameters** for smooth perturbations. -/
theorem exists_regular_path (hP : P.fixedTerm.IsSmoothTerm)
    (hP' : ∀ m, (P.localTerm m).IsSmoothTerm) {k : ℕ} (hk : k ≠ 0)
    (hreg : ∀ l ∈ U, ∀ A, (P.problem fun _ _ => ()).IsSolution (l, A) → (∃ C, F.HasGap A C) ∧
      ∀ L, (P.problem fun _ _ => ()).IsLinearization (l, A) L →
        Surjective L ∧ finrank ℝ L.ker = k + finrank ℝ Λ) :
    ∃ (c : ℝ → Λ) (hc : ContDiff ℝ ∞ c), (∀ t < 1 / 4, c t = c₀ 0) ∧ (∀ t > 3 / 4, c t = c₀ 1) ∧
      (∀ t, c t ∈ U) ∧ ∀ t A, ((P.comp hc).problem fun _ _ => ()).IsSolution (t, A) →
        (∃ C, F.HasGap A C) ∧ ∀ L, ((P.comp hc).problem fun _ _ => ()).IsLinearization (t, A) L →
          Surjective L ∧ finrank ℝ L.ker = k + 1 := by
  refine exists_regular_path_of_isZeroChart (n := k + finrank ℝ Λ) (fun z hz => ?_) hU hc₀ hU₀ hend
    hk fun l hl A hA => (hreg l hl A hA).2
  obtain ⟨hC, h1⟩ := hreg _ hz _ z.isSolution
  obtain ⟨C', hC'⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨L, hL⟩ : ∃ L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit,
      (P.problem fun _ _ => ()).IsLinearization (z.parameter, z.field) L :=
    P.exists_isLinearization (F.theory.isCondition_of_subsingleton fun _ _ => ())
      z.isSolution.isField hC'
  have : FiniteDimensional ℝ L.ker := .of_finrank_pos
    ((show 0 < k + finrank ℝ Λ by omega).trans_eq (h1 L hL).2.symm)
  exact ⟨hC, exists_isZeroChart hP hP' z.isSolution hL (h1 L hL).1 (h1 L hL).2⟩

end Family

end FurtherProofs.InstantonKnot
