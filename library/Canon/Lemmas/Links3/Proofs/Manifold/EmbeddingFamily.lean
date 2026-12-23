/-
Embedding families of a vector space and the official isotopies of embeddings.
-/
import Canon.Lemmas.Links.Geometry.EmbeddingIsotopy
import Canon.Lemmas.Links3.Manifold.InjectiveImmersion
import Canon.Other.Proofs.Lemmas.Analysis.EmbeddingFamily
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-!
# Families of embeddings that start at the identity

An embedding family of the proofs consists of injective immersions of a vector space in itself.  In
a finite-dimensional space these are embeddings; in an infinite-dimensional one they need not be.

## Main results

* `Published3.Links.isEmbeddingFamily_iff`: in a finite-dimensional space an embedding family is an
  official isotopy that starts at the identity.
* `Published3.Links.exists_isEmbeddingFamily_not_isEmbeddingIsotopy`: not so for the continuous
  functions on an interval.
-/

open Published.Geometry
open scoped Manifold ContDiff

namespace Published3.Links

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family of maps of a vector space is, on every compact interval of time, an official isotopy of
embeddings exactly when it is smooth and consists of embeddings. -/
theorem isEmbeddingIsotopy_segments_iff {g : ℝ → V → V} :
    (∀ a b : ℝ, a < b → IsEmbeddingIsotopy 𝓘(ℝ, V) 𝓘(ℝ, V)
        fun p : V × unitInterval => g (a + p.2 * (b - a)) p.1) ↔
      ContDiff ℝ ∞ (fun p : ℝ × V => g p.1 p.2) ∧
        ∀ s, Manifold.IsSmoothEmbedding 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (g s) := by
  rw [Published.Links.EmbeddingIsotopy.forall_segment_iff]
  refine and_congr_left fun _ => ?_
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
  exact ⟨fun h => h.comp (contDiff_snd.prodMk contDiff_fst),
    fun h => h.comp (contDiff_snd.prodMk contDiff_fst)⟩

/-- A family that starts at the identity and is an official isotopy on every compact interval of
time is an embedding family, in every normed space. -/
theorem isEmbeddingFamily_of_isEmbeddingIsotopy {g : ℝ → V → V}
    (h : ∀ a b : ℝ, a < b → IsEmbeddingIsotopy 𝓘(ℝ, V) 𝓘(ℝ, V)
      fun p : V × unitInterval => g (a + p.2 * (b - a)) p.1) (h0 : g 0 = id) :
    Canon.IsEmbeddingFamily g := by
  obtain ⟨hs, hi⟩ := isEmbeddingIsotopy_segments_iff.1 h
  refine ⟨hs, fun s => (hi s).isEmbedding.injective, fun s z => ?_, h0⟩
  rw [← mfderiv_eq_fderiv]
  exact (hi s).isImmersion.injective_mfderiv (by simp) z

/-- **The two notions agree** in finite dimensions: an embedding family is a family for all real
times that starts at the identity and is an official isotopy of the space in itself on every compact
interval of time. -/
theorem isEmbeddingFamily_iff [FiniteDimensional ℝ V] (g : ℝ → V → V) :
    Canon.IsEmbeddingFamily g ↔
      (∀ a b : ℝ, a < b → IsEmbeddingIsotopy 𝓘(ℝ, V) 𝓘(ℝ, V)
        fun p : V × unitInterval => g (a + p.2 * (b - a)) p.1) ∧ g 0 = id :=
  ⟨fun h => ⟨isEmbeddingIsotopy_segments_iff.2 ⟨h.smooth, fun s => isSmoothEmbedding_of_injective
    (h.contDiff_member s) (h.injective s) (h.injective_fderiv s)⟩, h.zero⟩,
    fun h => isEmbeddingFamily_of_isEmbeddingIsotopy h.1 h.2⟩

open Real unitInterval in
/-- **The two notions differ** in infinite dimensions: multiplication by `(1 - φ s) + φ s x`, with
the smooth step `φ`, is an embedding family of the continuous functions on the unit interval, but
multiplication by `x` is no embedding. -/
theorem exists_isEmbeddingFamily_not_isEmbeddingIsotopy :
    ∃ g : ℝ → C(I, ℝ) → C(I, ℝ), Canon.IsEmbeddingFamily g ∧
      ¬ IsEmbeddingIsotopy 𝓘(ℝ, C(I, ℝ)) 𝓘(ℝ, C(I, ℝ)) fun p : C(I, ℝ) × I => g p.2 p.1 := by
  let e : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let L (s : ℝ) : C(I, ℝ) →L[ℝ] C(I, ℝ) :=
    (1 - smoothTransition s) • ContinuousLinearMap.id ℝ _ +
      smoothTransition s • ContinuousLinearMap.mul ℝ _ e
  have hL (s : ℝ) (f : C(I, ℝ)) :
      L s f = (1 - smoothTransition s) • f + smoothTransition s • (e * f) := rfl
  have hinj (s : ℝ) : Function.Injective (L s) := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    refine DFunLike.ext' (f.continuous.ext_on (dense_compl_singleton (0 : I)) continuous_const
      fun x hx => ?_)
    have h1 : (1 - smoothTransition s) * f x + smoothTransition s * (x * f x) = 0 :=
      DFunLike.congr_fun hf x
    have hx0 : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 fun h => hx (Subtype.ext h.symm)
    have h2 : 0 < 1 - smoothTransition s + smoothTransition s * x := by
      rcases (smoothTransition.le_one s).eq_or_lt with h | h
      · rw [h]; linarith
      · have := mul_nonneg (smoothTransition.nonneg s) hx0.le
        linarith
    have h3 : (1 - smoothTransition s + smoothTransition s * x) * f x = 0 := by
      linear_combination h1
    exact (mul_eq_zero.1 h3).resolve_left h2.ne'
  refine ⟨fun s => L s, ⟨?_, hinj, fun s z => ?_, ?_⟩, fun h => ?_⟩
  · have hφ : ContDiff ℝ ∞ fun p : ℝ × C(I, ℝ) => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hφ).smul contDiff_snd).add
      (hφ.smul (contDiff_const.mul contDiff_snd))
  · rw [ContinuousLinearMap.fderiv]
    exact hinj s
  · funext f
    simp [hL]
  · have hemb : Topology.IsEmbedding (L 1) := (h.isSmoothEmbedding 1).isEmbedding
    let f (n : ℕ) : C(I, ℝ) := ⟨fun x => max 0 (1 - (n + 1) * x), by fun_prop⟩
    have hf : Filter.Tendsto (fun n => L 1 (f n)) Filter.atTop (nhds (L 1 0)) := by
      rw [map_zero]
      refine squeeze_zero_norm (fun n => (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : L 1 (f n) x = x * max 0 (1 - (n + 1) * (x : ℝ)) := by
        simp [hL, e, f]
      rw [h1, Real.norm_of_nonneg (mul_nonneg x.2.1 (le_max_left _ _)), le_div_iff₀ (by positivity)]
      rcases le_total (1 - (n + 1) * (x : ℝ)) 0 with h | h
      · rw [max_eq_left h]; simp
      · rw [max_eq_right h]
        nlinarith [x.2.1]
    have h0 := ((hemb.isInducing.tendsto_nhds_iff (f := f)).2 hf)
    have h1 := (continuous_eval_const (0 : I)).continuousAt.tendsto.comp h0
    exact zero_ne_one (tendsto_nhds_unique_of_eventuallyEq h1 tendsto_const_nhds
      (Filter.Eventually.of_forall fun n => by simp [f]))

end Published3.Links
