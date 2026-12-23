/-
Turned ends of punctured strips and official asymptotic families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrames
import Canon.Published2.StripLikeEnd

/-!
# Turned ends

In an end of a punctured strip, with coordinates `(s, t)`, the proofs consider families `F` of
complex structures with a parameter `τ` in `[0, 1]`, and a term `A` of order zero.  The condition
`FloerAnalysis.Punctured.IsTurnedEnd` says that they have a limit of a certain kind.  They converge
in the sense of the official notion `Published2.StripLikeEnd.IsAsymptoticTo`, where the structure at
a point consists of the values and the derivatives of `F` for all `τ`, or of the value of `A`.

## Main definition

* `Published2.Links.TurnedEnd.jets`: the values and derivatives of a family at a point of the end.

## Main result

* `Published2.Links.TurnedEnd.isTurnedEnd_iff`
-/

open Set Filter
open scoped Topology ContDiff UniformConvergence

noncomputable section

namespace Published2.Links.TurnedEnd

open FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.TR FloerAnalysis.Gauge
open Published2.StripLikeEnd (IsAsymptoticTo)

/-- Convergence of families over a compact set, uniformly and jointly with the parameter. -/
private theorem tendsto_ofFun_iff {X ι E : Type*} [TopologicalSpace X] [UniformSpace E] {K : Set X}
    (hK : IsCompact K) {f : X → E} (hf : ContinuousOn f K) {G : X → ι → E} {p : Filter ι} :
    Tendsto (fun i => UniformFun.ofFun fun τ : K => G τ i) p
        (𝓝 (UniformFun.ofFun fun τ : K => f τ)) ↔
      ∀ τ ∈ K, Tendsto (fun q : X × ι => G q.1 q.2) (𝓝[K] τ ×ˢ p) (𝓝 (f τ)) := by
  rw [UniformFun.tendsto_iff_tendstoUniformly]
  refine (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe (F := fun i τ => G τ i)).symm.trans ?_
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  refine forall₂_congr fun τ hτ => ?_
  have hc : Tendsto (fun y : ι × X => f y.2) (p ×ˢ 𝓝[K] τ) (𝓝 (f τ)) :=
    Tendsto.comp (hf τ hτ) tendsto_snd
  exact ⟨fun h => (hc.congr_uniformity h).comp tendsto_prod_swap, fun h =>
    (hc.prodMk_nhds (h.comp tendsto_prod_swap)).mono_right (nhds_le_uniformity _)⟩

variable {d : ℕ}

/-- The values and the derivatives of a family `F` with parameter `τ` in `[0, 1]` at the point `x`
of an end with coordinates in `[0, 1] × ℝ`.  They converge if they do so uniformly in `τ`. -/
def jets (F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    Icc (0 : ℝ) 1 →ᵤ ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      (ℝ × ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
  UniformFun.ofFun fun τ =>
    (F (τ, x), fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (τ, x))

/-- In the coordinates of an end, asymptotic families are those with a limit at the end. -/
private theorem isAsymptoticTo_iff {𝒥 : Type*} [TopologicalSpace 𝒥] (σ : ℤˣ) (J : ℝ × ℝ → 𝒥)
    (J₀ : ℝ → 𝒥) : IsAsymptoticTo σ Complex.equivRealProd J J₀ ↔ ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto J (𝓝[Icc 0 1] s ×ˢ if σ = 1 then atTop else atBot) (𝓝 (J₀ s)) := by
  have hl : map (fun t : ℝ => ((σ : ℤ) : ℝ) * t) atTop = if σ = 1 then atTop else atBot := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  refine forall₂_congr fun s _ => ?_
  rw [← hl, ← map_id (f := 𝓝[Icc 0 1] s), prod_map_map_eq, tendsto_map'_iff, map_id]
  refine iff_of_eq (congrArg (Tendsto · _ _) (funext fun p => congrArg J ?_))
  simp

/-- **Turned ends.**  In an end of a punctured strip on which time goes to `∞`, or to `-∞` if
`σ = -1`, the family `F` and the term `A` are turned by `φ` with limit `Jl` exactly when `Jl` is
smooth and tamed, also after turning by `φ`, the values and derivatives of `F` are asymptotic to
those of `Jl`, and `A` is asymptotic to the constant term `i φ`. -/
theorem isTurnedEnd_iff (σ : ℤˣ) (φ : Fin d → ℝ)
    (F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (Jl : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    let K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => Jl (q.1, q.2.1)
    IsTurnedEnd (if σ = 1 then atTop else atBot) φ F A Jl ↔
      (IsTamedFamily K ∧ ContDiffOn ℝ ∞ K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, IsTurnedTame φ Jl τ) ∧
      IsAsymptoticTo σ Complex.equivRealProd (jets F) (fun s => jets K (s, 0)) ∧
      IsAsymptoticTo σ Complex.equivRealProd A fun _ => CR.diagTerm (fun k _ => φ k) (0, 0) := by
  intro K
  rw [isAsymptoticTo_iff, isAsymptoticTo_iff]
  have hF (hK : ContDiffOn ℝ ∞ K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) (l : Filter ℝ) {s : ℝ}
      (hs : s ∈ Icc (0 : ℝ) 1) : Tendsto (jets F) (𝓝[Icc 0 1] s ×ˢ l) (𝓝 (jets K (s, 0))) ↔
        ∀ τ ∈ Icc (0 : ℝ) 1, Tendsto F (endFilter τ s l) (𝓝 (Jl (τ, s))) ∧
          Tendsto (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) (endFilter τ s l)
            (𝓝 (fderivWithin ℝ K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (τ, s, 0))) := by
    have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
      (uniqueDiffOn_Icc zero_lt_one).prod ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)
    have hm : MapsTo (fun τ : ℝ => (τ, s, (0 : ℝ))) (Icc 0 1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun τ hτ => ⟨hτ, hs, mem_univ _⟩
    have hc : Continuous fun τ : ℝ => (τ, s, (0 : ℝ)) := by fun_prop
    refine (tendsto_ofFun_iff isCompact_Icc ((hK.continuousOn.comp hc.continuousOn hm).prodMk
      ((hK.continuousOn_fderivWithin hD (by simp)).comp hc.continuousOn hm))
        (G := fun τ x => (F (τ, x), fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)
          (τ, x)))).trans (forall₂_congr fun τ _ => ?_)
    exact Prod.tendsto_iff _ _
  constructor
  · exact fun h => ⟨⟨h.tamed, h.smooth, h.turned⟩, fun s hs => (hF h.smooth _ hs).2 fun τ hτ =>
      ⟨h.tendsto τ hτ s hs, h.tendsto_fderiv τ hτ s hs⟩, h.tendsto_term⟩
  · exact fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨h1, h2, h3,
      fun τ hτ s hs => ((hF h2 _ hs).1 (h4 s hs) τ hτ).1,
      fun τ hτ s hs => ((hF h2 _ hs).1 (h4 s hs) τ hτ).2, h5⟩

end Published2.Links.TurnedEnd
