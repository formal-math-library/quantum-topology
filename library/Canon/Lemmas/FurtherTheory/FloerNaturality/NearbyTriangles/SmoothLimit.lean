/-
Smooth functions that converge with all derivatives.
-/
import Canon.Lemmas.FloerAnalysis.HS.CompositionLimit

/-!
# Smooth limits

Functions converge with all derivatives, locally uniformly on a set, when the derivatives of each
order converge as the index and the point move together.  Such limits are kept by pairs, sums and
compositions.

## Main definitions

* `IsSmoothLimit`: the convergence.

## Main results

* `IsSmoothLimit.comp`, `IsSmoothLimit.prodMk`, `IsSmoothLimit.sum`: compositions, pairs and sums.
* `IsSmoothLimit.tendstoUniformlyOn`, `IsSmoothLimit.of_tendstoUniformlyOn`: uniform convergence on
  compact sets.
-/

open Filter Set Function
open scoped ContDiff Topology

namespace FurtherTheory.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*}
  {l : Filter ι} {s : Set E} {t : Set F}

/-- The smooth functions `f i` on `s` tend along `l`, with all derivatives and locally uniformly,
to the smooth function `f₀`. -/
structure IsSmoothLimit (l : Filter ι) (s : Set E) (f : ι → E → F) (f₀ : E → F) : Prop where
  /-- The functions are smooth. -/
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (f i) s
  /-- The limit is smooth. -/
  contDiffOn_limit : ContDiffOn ℝ ∞ f₀ s
  /-- The derivatives converge when the index and the point move. -/
  tendsto_deriv : ∀ x ∈ s, ∀ j, Tendsto (fun p : ι × E => iteratedFDerivWithin ℝ j (f p.1) s p.2)
    (l ×ˢ 𝓝[s] x) (𝓝 (iteratedFDerivWithin ℝ j f₀ s x))

namespace IsSmoothLimit

/-- A single function tends to itself. -/
theorem const (hs : UniqueDiffOn ℝ s) {f : E → F} (hf : ContDiffOn ℝ ∞ f s) :
    IsSmoothLimit l s (fun _ => f) f :=
  ⟨fun _ => hf, hf, fun _ hx => FloerAnalysis.tendsto_iteratedFDerivWithin_self hs hf hx⟩

/-- The values converge when the index and the point move. -/
theorem tendsto {f : ι → E → F} {f₀ : E → F} (hf : IsSmoothLimit l s f f₀) {x : E} (hx : x ∈ s) :
    Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝[s] x) (𝓝 (f₀ x)) := by
  have h := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp
    (hf.tendsto_deriv x hx 0)
  simpa [Function.comp_def] using h

/-- The limit depends only on the values on the set. -/
theorem congr {f g : ι → E → F} {f₀ g₀ : E → F} (hf : IsSmoothLimit l s f f₀)
    (h : ∀ i, EqOn (g i) (f i) s) (h₀ : EqOn g₀ f₀ s) : IsSmoothLimit l s g g₀ := by
  refine ⟨fun i => (hf.contDiffOn i).congr (h i), hf.contDiffOn_limit.congr h₀, fun x hx j => ?_⟩
  rw [iteratedFDerivWithin_congr h₀ hx]
  refine (hf.tendsto_deriv x hx j).congr' ?_
  filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with p hp
  exact (iteratedFDerivWithin_congr (h p.1) hp j).symm

/-- Compositions converge. -/
theorem comp (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) {f : ι → E → F} {f₀ : E → F}
    {g : ι → F → G} {g₀ : F → G} (hg : IsSmoothLimit l t g g₀) (hf : IsSmoothLimit l s f f₀)
    (hfm : ∀ i, MapsTo (f i) s t) (hf₀m : MapsTo f₀ s t) :
    IsSmoothLimit l s (fun i => g i ∘ f i) (g₀ ∘ f₀) :=
  ⟨fun i => (hg.contDiffOn i).comp (hf.contDiffOn i) (hfm i),
    hg.contDiffOn_limit.comp hf.contDiffOn_limit hf₀m, fun x hx =>
      FloerAnalysis.tendsto_iteratedFDerivWithin_comp hs ht hf.contDiffOn hf.contDiffOn_limit
        hg.contDiffOn hg.contDiffOn_limit hfm hf₀m hx (hf.tendsto_deriv x hx)
        (hg.tendsto_deriv _ (hf₀m hx))⟩

/-- Pairs converge. -/
theorem prodMk (hs : UniqueDiffOn ℝ s) {f : ι → E → F} {f₀ : E → F} {g : ι → E → G} {g₀ : E → G}
    (hf : IsSmoothLimit l s f f₀) (hg : IsSmoothLimit l s g g₀) :
    IsSmoothLimit l s (fun i x => (f i x, g i x)) fun x => (f₀ x, g₀ x) :=
  ⟨fun i => (hf.contDiffOn i).prodMk (hg.contDiffOn i),
    hf.contDiffOn_limit.prodMk hg.contDiffOn_limit, fun x hx j =>
      FloerAnalysis.tendsto_iteratedFDerivWithin_prodMk hs hf.contDiffOn hf.contDiffOn_limit
        hg.contDiffOn hg.contDiffOn_limit hx (hf.tendsto_deriv x hx j) (hg.tendsto_deriv x hx j)⟩

/-- Finite sums converge. -/
theorem sum (hs : UniqueDiffOn ℝ s) {κ : Type*} (u : Finset κ) {f : κ → ι → E → F}
    {f₀ : κ → E → F} (hf : ∀ k, IsSmoothLimit l s (f k) (f₀ k)) :
    IsSmoothLimit l s (fun i x => ∑ k ∈ u, f k i x) fun x => ∑ k ∈ u, f₀ k x :=
  ⟨fun i => ContDiffOn.sum fun k _ => (hf k).contDiffOn i,
    ContDiffOn.sum fun k _ => (hf k).contDiffOn_limit, fun x hx j =>
      FloerAnalysis.tendsto_iteratedFDerivWithin_sum hs u (fun k => (hf k).contDiffOn)
        (fun k => (hf k).contDiffOn_limit) hx fun k _ => (hf k).tendsto_deriv x hx j⟩

/-- Smooth functions of convergent functions converge. -/
theorem comp_left (hs : UniqueDiffOn ℝ s) (ht : IsOpen t) {g : F → G} (hg : ContDiffOn ℝ ∞ g t)
    {f : ι → E → F} {f₀ : E → F} (hf : IsSmoothLimit l s f f₀) (hfm : ∀ i, MapsTo (f i) s t)
    (hf₀m : MapsTo f₀ s t) : IsSmoothLimit l s (fun i => g ∘ f i) (g ∘ f₀) :=
  comp hs ht.uniqueDiffOn (const ht.uniqueDiffOn hg) hf hfm hf₀m

/-- The convergence is uniform, with all derivatives, on compact sets. -/
theorem tendstoUniformlyOn (hs : UniqueDiffOn ℝ s) {f : ι → E → F} {f₀ : E → F}
    (hf : IsSmoothLimit l s f f₀) {K : Set E} (hK : IsCompact K) (hKs : K ⊆ s) (j : ℕ) :
    TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ j (f i) s)
      (iteratedFDerivWithin ℝ j f₀ s) l K :=
  FloerAnalysis.tendstoUniformlyOn_of_tendsto_prod_nhdsWithin hK hKs
    (hf.contDiffOn_limit.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hs)
    fun x hx => hf.tendsto_deriv x (hKs hx) j

/-- Functions that converge uniformly, with all derivatives, on a compact neighbourhood of every
point have a smooth limit. -/
theorem of_tendstoUniformlyOn (hs : UniqueDiffOn ℝ s) {f : ι → E → F} {f₀ : E → F}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) s) (hf₀ : ContDiffOn ℝ ∞ f₀ s)
    (h : ∀ x ∈ s, ∃ K ∈ 𝓝[s] x, ∀ j, TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ j (f i) s)
      (iteratedFDerivWithin ℝ j f₀ s) l K) : IsSmoothLimit l s f f₀ :=
  ⟨hf, hf₀, fun x hx j =>
    have ⟨_, hK, hKj⟩ := h x hx
    FloerAnalysis.tendsto_prod_nhdsWithin_of_tendstoUniformlyOn hK
      (hf₀.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hs x hx) (hKj j)⟩

end IsSmoothLimit

end FurtherTheory.FloerNaturality
