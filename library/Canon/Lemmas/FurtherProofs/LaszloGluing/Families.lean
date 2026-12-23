/-
Smooth families of flat bundles are glued by words with smooth coefficients.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Existence

/-!
# Smooth families of gluings

## Main results

* `LaszloRoute.exists_smoothWords`: all the representations near one of them are glued by one word
  whose coefficients are smooth functions of the marking and the values of the representation.
* `LaszloRoute.exists_isGluingData_family`: smooth families of markings and representations.
-/

noncomputable section

open Set Filter Topology FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped MatrixGroups ContDiff Matrix.Norms.L2Operator

namespace LaszloRoute

variable {g N : ℕ} [NeZero N] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T}

omit [NormedSpace ℝ T] in
/-- A family of markings that are points of Teichmüller space near one parameter agrees there with a
family of such markings. -/
theorem exists_eventuallyEq_isTeichmullerPoint (hh : ∀ᶠ t in 𝓝 t₀, IsTeichmullerPoint (h t)) :
    ∃ h' : T → SurfaceGroupExtension g →* SL(2, ℝ), h' =ᶠ[𝓝 t₀] h ∧ ∀ t, IsTeichmullerPoint (h' t) := by
  classical
  refine ⟨fun t => if IsTeichmullerPoint (h t) then h t else h t₀, hh.mono fun t ht => if_pos ht,
    fun t => ?_⟩
  beta_reduce
  split_ifs with ht
  exacts [ht, hh.self_of_nhds]

/-- **The representations near one of them** are glued by one word with smooth coefficients. -/
theorem exists_smoothWords (hg : 2 ≤ g) (hh : ∀ᶠ t in 𝓝 t₀, IsTeichmullerPoint (h t))
    (hs : ∀ x i k, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i k) t₀) (ρ₀ : Rep g N) :
    ∃ L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ ×
        (T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → ℂ)),
      (∀ f ∈ L, ContDiffAt ℝ ∞ f.2.2 (t₀, ρ₀.value)) ∧
      ∀ᶠ q : T × Rep g N in 𝓝 (t₀, ρ₀), Glues (h q.1) q.2 (wordAt L (q.1, q.2.value)) := by
  obtain ⟨h', e, hh'⟩ := exists_eventuallyEq_isTeichmullerPoint hh
  obtain ⟨L, r, A, B, hr, hL, -, -, hAB⟩ := exists_isGluingData_near hg hh' (fun x i k =>
    (hs x i k).congr_of_eventuallyEq (e.mono fun t ht => by simp only [ht])) ρ₀
  refine ⟨L, hL, ?_⟩
  have hc : Continuous (Rep.value : Rep g N → _) := continuous_pi fun x =>
    continuous_subtype_val.comp ((continuous_apply (some x)).comp continuous_subtype_val)
  have h1 : Tendsto (fun q : T × Rep g N => (q.1, q.2.value)) (𝓝 (t₀, ρ₀))
      (𝓝[univ ×ˢ range Rep.value] (t₀, ρ₀.value)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.prodMk (hc.comp continuous_snd)).continuousAt,
      Eventually.of_forall fun q => ⟨mem_univ _, mem_range_self _⟩⟩
  filter_upwards [h1.eventually hAB, continuous_fst.continuousAt.eventually e] with q hq eq
  exact eq ▸ hq.isGluingOf hr

/-- **Smooth families of flat bundles** are glued by smooth families of words and matrices. -/
theorem exists_isGluingData_family (hg : 2 ≤ g) {ρ : T → Rep g N}
    (hh : ∀ᶠ t in 𝓝 t₀, IsTeichmullerPoint (h t))
    (hs : ∀ x i k, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i k) t₀)
    (hρ : ∀ x i k, ContDiffAt ℝ ∞ (fun t => (ρ t).value x i k) t₀) :
    ∃ (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ))) (r : ℝ)
      (A B : T → ℂ → Matrix (Fin N) (Fin N) ℂ), 0 < r ∧ (∀ f ∈ L, ContDiffAt ℝ ∞ f.2.2 t₀) ∧
      (∀ᶠ t in 𝓝 t₀, IsGluingData (mirrorMarking (h t)) (ρ t).value (wordAt L t) r (A t) (B t)) ∧
      (∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking (h t₀)) → ∀ i k,
        ContDiffAt ℝ ∞ (fun y : T × ℂ => A y.1 y.2 i k) (t₀, z)) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ i k,
        ContDiffAt ℝ ∞ (fun y : T × ℂ => B y.1 y.2 i k) (t₀, s) := by
  obtain ⟨h', e, hh'⟩ := exists_eventuallyEq_isTeichmullerPoint hh
  obtain ⟨L, r, A, B, hr, hL, hA, hB, hAB⟩ := exists_isGluingData_near hg hh' (fun x i k =>
    (hs x i k).congr_of_eventuallyEq (e.mono fun t ht => by simp only [ht])) (ρ t₀)
  have hφ : ContDiffAt ℝ ∞ (fun t => (t, (ρ t).value)) t₀ := by
    refine contDiffAt_id.prodMk (contDiffAt_pi.2 fun x => ?_)
    have e : (fun t => (ρ t).value x) = fun t => ∑ i, ∑ k, (ρ t).value x i k • Matrix.single i k 1 :=
      funext fun t => by
        conv_lhs => rw [Matrix.matrix_eq_sum_single ((ρ t).value x)]
        simp
    rw [e]
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (hρ x i k).smul contDiffAt_const
  have hC : ∀ {C : T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → ℂ → Matrix (Fin N) (Fin N) ℂ}
      {z : ℂ}, IsSmoothWithin (fun y : (T × _) × ℂ => C y.1 y.2)
        ((univ ×ˢ range Rep.value) ×ˢ univ) ((t₀, (ρ t₀).value), z) → ∀ i k,
      ContDiffAt ℝ ∞ (fun y : T × ℂ => C (y.1, (ρ y.1).value) y.2 i k) (t₀, z) := fun {C z} hC i k =>
    ((entryCLM i k).contDiff.restrict_scalars ℝ).contDiffAt.comp (t₀, z)
      ((hC.comp (t := univ) (z := (t₀, z)) (φ := fun y : T × ℂ => ((y.1, (ρ y.1).value), y.2))
        ((hφ.comp (t₀, z) contDiffAt_fst).prodMk contDiffAt_snd)
        (Eventually.of_forall fun y => ⟨⟨mem_univ _, mem_range_self _⟩, mem_univ _⟩)).contDiffAt
          univ_mem)
  refine ⟨L.map fun f => (f.1, f.2.1, fun t => f.2.2 (t, (ρ t).value)), r,
    fun t => A (t, (ρ t).value), fun t => B (t, (ρ t).value), hr, ?_, ?_,
    fun z hz hn => hC (hA z hz (e.self_of_nhds.symm ▸ hn)), fun s hs => hC (hB s hs)⟩
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun f hf => (hL f hf).comp t₀ hφ
  · have h1 : Tendsto (fun t => (t, (ρ t).value)) (𝓝 t₀)
        (𝓝[univ ×ˢ range Rep.value] (t₀, (ρ t₀).value)) :=
      tendsto_nhdsWithin_iff.2 ⟨hφ.continuousAt,
        Eventually.of_forall fun q => ⟨mem_univ _, mem_range_self _⟩⟩
    filter_upwards [h1.eventually hAB, e] with t ht et
    rw [et] at ht
    rwa [wordAt, List.map_map]

end LaszloRoute

end
