/-
Links and maps that are diffeomorphisms onto their images on an open set.
-/
import Canon.Lemmas.Knot.ConeTrick

/-!
# Links under open embeddings of an open set

A map `G` of a finite-dimensional real normed space into itself that is smooth and injective on
an open set `V`, with invertible differentials there, is a diffeomorphism of `V` onto its image.
It carries links inside `V` to links, and every link inside the image comes from a link inside
`V`.

## Main results

* `Knot.Link.exists_eq_comp_of_injOn`: the image under `G` of a link inside `V` is a link.
* `Knot.Link.exists_comp_eq_of_forall_mem_image`: a link inside `G '' V` is the image under `G`
  of a link inside `V`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

/-- The image of a link under a map `G` that is smooth and injective, with invertible
differentials, on an open set `V` containing the link is a link. -/
theorem exists_eq_comp_of_injOn {G : F → F} {V : Set F} (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ G V) (hGi : Set.InjOn G V) (hGd : ∀ x ∈ V, (fderiv ℝ G x).det ≠ 0)
    (L : Link 𝓘(ℝ, F) F n) (hL : ∀ i t, L i t ∈ V) :
    ∃ L' : Link 𝓘(ℝ, F) F n, ∀ i t, L' i t = G (L i t) := by
  have hGat : ∀ i t, ContDiffAt ℝ ∞ G (L i t) := fun i t =>
    hG.contDiffAt (hV.mem_nhds (hL i t))
  refine ⟨ofContDiff (fun i t => G (L i t)) (fun i => ?_) (fun i t => ?_) (fun i t h0 => ?_)
    fun i j s t hst => ?_, fun i t => rfl⟩
  · rw [contDiff_iff_contDiffAt]
    exact fun t => (hGat i t).comp t (L.contDiff i).contDiffAt
  · show G (L i (t + 2 * Real.pi)) = G (L i t)
    rw [L.periodic i t]
  · have hd : HasDerivAt (fun s => G (L i s)) (fderiv ℝ G (L i t) (deriv (L i) t)) t :=
      ((hGat i t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff i).differentiable (by simp) t).hasDerivAt
    rw [hd.deriv] at h0
    have hinj : Function.Injective (fderiv ℝ G (L i t)) :=
      ((fderiv ℝ G (L i t)).toContinuousLinearEquivOfDetNeZero (hGd _ (hL i t))).injective
    exact L.deriv_ne_zero i t (hinj (by rw [h0, map_zero]))
  · exact L.injective (hGi (hL i s) (hL j t) hst)

/-- A link inside the image `G '' V` of an open set `V` under a map `G` that is smooth and
injective on `V`, with invertible differentials there, is the image under `G` of a link inside
`V`. -/
theorem exists_comp_eq_of_forall_mem_image {G : F → F} {V : Set F} (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ G V) (hGi : Set.InjOn G V) (hGd : ∀ x ∈ V, (fderiv ℝ G x).det ≠ 0)
    (L : Link 𝓘(ℝ, F) F n) (hL : ∀ i t, L i t ∈ G '' V) :
    ∃ L₀ : Link 𝓘(ℝ, F) F n, (∀ i t, L₀ i t ∈ V) ∧ ∀ i t, G (L₀ i t) = L i t := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  choose γ hγV hγ using hL
  have hGat : ∀ i t, ContDiffAt ℝ ∞ G (γ i t) := fun i t =>
    hG.contDiffAt (hV.mem_nhds (hγV i t))
  have hsmooth : ∀ i, ContDiff ℝ ∞ (γ i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro t₀
    set a := γ i t₀ with ha
    have hGa : ContDiffAt ℝ ∞ G a := hGat i t₀
    set f' : F ≃L[ℝ] F :=
      (fderiv ℝ G a).toContinuousLinearEquivOfDetNeZero (hGd a (hγV i t₀)) with hf'
    have hf'd : HasFDerivAt G (f' : F →L[ℝ] F) a := by
      rw [hf', ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hGa.differentiableAt (by simp)).hasFDerivAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hg : ContDiffAt ℝ ∞ (hGa.localInverse hf'd hn) (G a) := hGa.to_localInverse hf'd hn
    have hright : ∀ᶠ y in nhds (G a), G (hGa.localInverse hf'd hn y) = y :=
      (hGa.hasStrictFDerivAt' hf'd hn).eventually_right_inverse
    have hmem : ∀ᶠ y in nhds (G a), hGa.localInverse hf'd hn y ∈ V := by
      have h1 : hGa.localInverse hf'd hn (G a) = a := hGa.localInverse_apply_image hf'd hn
      have h2 : Filter.Tendsto (hGa.localInverse hf'd hn) (nhds (G a)) (nhds a) := by
        have := hg.continuousAt
        rwa [ContinuousAt, h1] at this
      exact h2.eventually (hV.mem_nhds (hγV i t₀))
    have hcont : Filter.Tendsto (L i) (nhds t₀) (nhds (G a)) := by
      rw [ha, hγ i t₀]
      exact (L.contDiff i).continuous.continuousAt
    have hev : γ i =ᶠ[nhds t₀] fun t => hGa.localInverse hf'd hn (L i t) := by
      filter_upwards [hcont.eventually hright, hcont.eventually hmem] with t ht ht'
      exact hGi (hγV i t) ht' (by rw [ht, hγ i t])
    have hcomp : ContDiffAt ℝ ∞ (fun t => hGa.localInverse hf'd hn (L i t)) t₀ := by
      have hg' : ContDiffAt ℝ ∞ (hGa.localInverse hf'd hn) (L i t₀) := by
        rw [← hγ i t₀]
        exact hg
      exact hg'.comp t₀ (L.contDiff i).contDiffAt
    exact hcomp.congr_of_eventuallyEq hev
  have hγd : ∀ i t, HasDerivAt (γ i) (deriv (γ i) t) t := fun i t =>
    ((hsmooth i).differentiable (by simp) t).hasDerivAt
  refine ⟨ofContDiff γ hsmooth (fun i t => hGi (hγV i _) (hγV i t) ?_) (fun i t h0 => ?_)
    fun i j s t hst => ?_, hγV, fun i t => hγ i t⟩
  · rw [hγ, hγ, L.periodic i t]
  · have hd : HasDerivAt (fun s => G (γ i s)) (fderiv ℝ G (γ i t) (deriv (γ i) t)) t :=
      ((hGat i t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγd i t)
    have heq : (fun s => G (γ i s)) = L i := funext fun s => hγ i s
    rw [heq, h0, map_zero] at hd
    exact L.deriv_ne_zero i t hd.deriv
  · exact L.injective (by rw [← hγ i s, ← hγ j t, hst])

end Link

end Knot
