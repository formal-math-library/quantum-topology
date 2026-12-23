/-
The limit cocycle of transition functions between convergent connection forms.
-/
import Canon.Lemmas.Gauge.Patching.Extraction
import Canon.Lemmas.Gauge.Patching.GaugeLimit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Logic.Encodable.Basic

/-!
# The limit cocycle

Let countably many sets `U a` carry cocycles `gn n a b` with values in a compact set of an
algebra, and let them intertwine connection forms, `dg = g β - α g` for the forms `α` and `β` of
the two trivialisations read in a chart.  When the forms converge with all derivatives, a
subsequence of the cocycles converges with all derivatives, near every point of the overlaps, to
a cocycle that intertwines the limit forms: the transition functions of the limit bundle in
Uhlenbeck's compactness theorem.

## Main results

* `SmoothConvergence.TendstoNearM.tendsto_apply`: the values converge.
* `GaugePatching.exists_limit_cocycle`: the limit cocycle.
-/

open Filter Set Metric
open scoped Topology ContDiff Manifold

namespace SmoothConvergence

variable {ι : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The values converge at a point of convergence. -/
theorem TendstoNear.tendsto_apply {f : ι → E → F} {g : E → F} {x : E}
    (h : TendstoNear l f g x) : Tendsto (fun i => f i x) l (𝓝 (g x)) := by
  obtain ⟨V, -, hxV, -, -, hd⟩ := h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(hd 0).eventually_norm_sub_lt hε] with i hi
  rw [dist_eq_norm]
  exact hi x hxV

/-- The values converge at a point of convergence in a manifold. -/
theorem TendstoNearM.tendsto_apply {f : ι → M → F} {g : M → F} {x : M}
    (h : TendstoNearM I l f g x) : Tendsto (fun i => f i x) l (𝓝 (g x)) := by
  have := TendstoNear.tendsto_apply h
  simp only [Function.comp_apply, extChartAt_to_inv x] at this
  exact this

end SmoothConvergence

namespace GaugePatching

open SmoothConvergence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SecondCountableTopology M]
  {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]

/-- The right-hand side `g β - α g` of the equation of a transition function between the forms
`α` and `β`. -/
noncomputable def transitionRhs (p : 𝔸 × (E →L[ℝ] 𝔸) × (E →L[ℝ] 𝔸)) : E →L[ℝ] 𝔸 :=
  (ContinuousLinearMap.mul ℝ 𝔸 p.1).comp p.2.2 -
    ((ContinuousLinearMap.mul ℝ 𝔸).flip p.1).comp p.2.1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ 𝔸] in
/-- The right-hand side applied to a vector. -/
theorem transitionRhs_apply (g : 𝔸) (α β : E →L[ℝ] 𝔸) (v : E) :
    transitionRhs (g, α, β) v = g * β v - α v * g := by
  simp [transitionRhs]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ 𝔸] in
/-- The right-hand side is smooth. -/
theorem contDiff_transitionRhs :
    ContDiff ℝ ∞ (transitionRhs : 𝔸 × (E →L[ℝ] 𝔸) × (E →L[ℝ] 𝔸) → E →L[ℝ] 𝔸) :=
  (((ContinuousLinearMap.mul ℝ 𝔸).contDiff.comp contDiff_fst).clm_comp
      (contDiff_snd.comp contDiff_snd)).sub
    (((ContinuousLinearMap.mul ℝ 𝔸).flip.contDiff.comp contDiff_fst).clm_comp
      (contDiff_fst.comp contDiff_snd))

/-- **The limit cocycle.**  A subsequence of transition functions between convergent connection
forms converges with all derivatives to a cocycle that intertwines the limit forms. -/
theorem exists_limit_cocycle {κ : Type*} [Countable κ] {U : κ → Set M}
    {S : Set 𝔸} (hS : IsCompact S) {gn : ℕ → κ → κ → M → 𝔸}
    {α : κ → M → ℕ → E → E →L[ℝ] 𝔸} {αl : κ → M → E → E →L[ℝ] 𝔸}
    (hα : ∀ a b, ∀ x ∈ U a ∩ U b, ∃ O : Set E, IsOpen O ∧ extChartAt I x x ∈ O ∧
      (∀ z ∈ O, TendstoNear atTop (α a x) (αl a x) z ∧ TendstoNear atTop (α b x) (αl b x) z) ∧
      ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (gn n a b ∘ (extChartAt I x).symm) O ∧
        ∀ z ∈ O, gn n a b ((extChartAt I x).symm z) ∈ S ∧
          fderiv ℝ (gn n a b ∘ (extChartAt I x).symm) z =
            transitionRhs (gn n a b ((extChartAt I x).symm z), α a x n z, α b x n z))
    (hcoc : ∀ a b c, ∀ x ∈ U a ∩ U b ∩ U c,
      ∀ᶠ n in atTop, gn n a b x * gn n b c x = gn n a c x) :
    ∃ (φ : ℕ → ℕ) (g : κ → κ → M → 𝔸), StrictMono φ ∧
      (∀ a b, ∀ x ∈ U a ∩ U b, TendstoNearM I atTop (fun n => gn (φ n) a b) (g a b) x ∧
        g a b x ∈ S ∧ fderiv ℝ (g a b ∘ (extChartAt I x).symm) (extChartAt I x x) =
          transitionRhs (g a b x, αl a x (extChartAt I x x), αl b x (extChartAt I x x))) ∧
      ∀ a b c, ∀ x ∈ U a ∩ U b ∩ U c, g a b x * g b c x = g a c x := by
  classical
  have : Encodable κ := Encodable.ofCountable κ
  have hext : ∀ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ a b, Encodable.decode (α := κ × κ) m = some (a, b) →
        ∃ w : M → 𝔸, ∀ y ∈ U a ∩ U b,
          TendstoNearM I atTop (fun n => gn ((φ ∘ ψ) n) a b) w y := by
    intro m φ hφ
    rcases h : Encodable.decode (α := κ × κ) m with _ | ⟨a, b⟩
    · exact ⟨id, strictMono_id, fun _ _ hab => absurd hab (by simp)⟩
    obtain ⟨ψ, w, hψ, hw⟩ := exists_subseq_tendstoNearM_of_fderiv_eq (U := U a ∩ U b)
      (u := fun n => gn (φ n) a b) hS contDiff_transitionRhs (fun x hx => by
        obtain ⟨O, hO, hxO, hc, hev⟩ := hα a b x hx
        refine ⟨O, fun n z => (α a x (φ n) z, α b x (φ n) z), fun z => (αl a x z, αl b x z),
          hO, hxO, fun z hz => ?_, hφ.tendsto_atTop.eventually hev⟩
        obtain ⟨V, hV, hzV, hpV, hqV, hd⟩ := (hc z hz).1.prodMk (hc z hz).2
        exact ⟨V, hV, hzV, hφ.tendsto_atTop.eventually hpV, hqV,
          fun k j hj ε hε => hφ.tendsto_atTop.eventually (hd k j hj ε hε)⟩)
    refine ⟨ψ, hψ, fun a' b' hab => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj hab
    exact ⟨w, hw⟩
  obtain ⟨φ, hφ, hall⟩ := exists_diagonal_subseq
    (P := fun m φ => ∀ a b, Encodable.decode (α := κ × κ) m = some (a, b) →
      ∃ w : M → 𝔸, ∀ y ∈ U a ∩ U b, TendstoNearM I atTop (fun n => gn (φ n) a b) w y) hext
    (fun m φ φ' σ hw hσ he a b hab => by
      obtain ⟨w, hw⟩ := hw a b hab
      exact ⟨w, fun y hy => (hw y hy).comp_tendsto hσ (he.mono fun n hn => by rw [hn]; rfl)⟩)
  choose g hg using fun a b => hall (Encodable.encode (a, b)) a b (Encodable.encodek (a, b))
  refine ⟨φ, g, hφ, fun a b x hx => ⟨hg a b x hx, ?_, ?_⟩, fun a b c x hx => ?_⟩
  · obtain ⟨O, -, hxO, -, hev⟩ := hα a b x hx
    refine hS.isClosed.mem_of_tendsto (hg a b x hx).tendsto_apply ?_
    filter_upwards [hφ.tendsto_atTop.eventually hev] with n hn
    simpa only [extChartAt_to_inv x] using (hn.2 _ hxO).1
  · obtain ⟨O, hO, hxO, hc, hev⟩ := hα a b x hx
    have h1 : Tendsto (fun n => fderiv ℝ (gn (φ n) a b ∘ (extChartAt I x).symm)
        (extChartAt I x x)) atTop
        (𝓝 (fderiv ℝ (g a b ∘ (extChartAt I x).symm) (extChartAt I x x))) :=
      (SmoothConvergence.TendstoNear.fderiv (hg a b x hx)).tendsto_apply
    have h2 : Tendsto (fun n => transitionRhs (gn (φ n) a b x, α a x (φ n) (extChartAt I x x),
        α b x (φ n) (extChartAt I x x))) atTop
        (𝓝 (transitionRhs (g a b x, αl a x (extChartAt I x x), αl b x (extChartAt I x x)))) :=
      (contDiff_transitionRhs.continuous.tendsto _).comp ((hg a b x hx).tendsto_apply.prodMk_nhds
        (((hc _ hxO).1.tendsto_apply.comp hφ.tendsto_atTop).prodMk_nhds
          ((hc _ hxO).2.tendsto_apply.comp hφ.tendsto_atTop)))
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [hφ.tendsto_atTop.eventually hev] with n hn
    rw [(hn.2 _ hxO).2, extChartAt_to_inv x]
  · refine tendsto_nhds_unique
      (((hg a b x hx.1).tendsto_apply.mul (hg b c x ⟨hx.1.2, hx.2⟩).tendsto_apply).congr' ?_)
      (hg a c x ⟨hx.1.1, hx.2⟩).tendsto_apply
    exact hφ.tendsto_atTop.eventually (hcoc a b c x hx)

end GaugePatching
