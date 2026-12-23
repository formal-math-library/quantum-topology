/-
The ring of a slide on a level surface of a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleChange
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LevelPlane
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SlidePlace

/-!
# The ring of a slide on a level surface

The standard place of a handleslide, on the surface on which a function of a three-manifold
vanishes. Here the chart of the ring has no orientation: it may be composed with the conjugation.

## Main definitions

* `IsRingPlace h a b N m j c`: the circle `b j` is slid over `b m` in the chart `c` and gives `N`.

## Main results

* `IsRingPlace.conj`: the conjugate chart.
* `isBasedCircle_of_isLevelPlane`: the circle in the middle of the ring.
-/

open Set Metric Function
open scoped Manifold ContDiff ComplexConjugate Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {g : ℕ} {a b : Fin g → Set M} {N : Set M} {m j : Fin g} {c : ℂ → M}

/-- The circle `b j` is slid over the circle `b m` in a ring of the surface `h = 0`, with the chart
`c`, and `N` is the new circle. The circles `a` run along rays near the negative axis. -/
structure IsRingPlace (h : M → ℝ) (a b : Fin g → Set M) (N : Set M) (m j : Fin g) (c : ℂ → M) :
    Prop where
  isLevelPlane : IsLevelPlane h slideRing c
  circle : b m = c '' sphere 0 1
  line : b j ∩ c '' slideRing = c '' {v ∈ slideRing | v.re = 2}
  disjoint : ∀ l, l ≠ m → l ≠ j → Disjoint (b l) (c '' slideRing)
  graph : N = (b j \ c '' {v ∈ slideRing | v.re = 2}) ∪
    c '' {v ∈ slideRing | v.re = slideProfile v.im}
  rays : ∀ i, ∀ v ∈ slideRing, c v ∈ a i → |v.im| < -v.re ∧
    ∀ r : ℝ, 0 < r → r • v ∈ slideRing → c (r • v) ∈ a i

/-- A set which is symmetric about the real axis has the same image in the conjugate chart. -/
theorem image_comp_conj {X : Type*} (c : ℂ → X) {T : Set ℂ} (hT : ∀ v ∈ T, conj v ∈ T) :
    (fun v => c (conj v)) '' T = c '' T := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, hT v hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨conj v, hT v hv, by simp⟩

theorem conj_mem_slideRing {v : ℂ} (hv : v ∈ slideRing) : conj v ∈ slideRing := by
  rwa [slideRing, mem_ofPred_eq, RCLike.norm_conj]

/-- The picture of a slide is symmetric about the real axis. -/
theorem IsRingPlace.conj (hc : IsRingPlace h a b N m j c) :
    IsRingPlace h a b N m j fun v => c (conj v) := by
  have h1 : (fun v => c (conj v)) '' slideRing = c '' slideRing :=
    image_comp_conj c fun v hv => conj_mem_slideRing hv
  have h2 : (fun v => c (conj v)) '' {v ∈ slideRing | v.re = 2} = c '' {v ∈ slideRing | v.re = 2} :=
    image_comp_conj c fun v hv => ⟨conj_mem_slideRing hv.1, by simpa using hv.2⟩
  refine ⟨⟨hc.1.isOpen, ?_, fun v hv w hw e => ?_, fun z hz => ?_, fun z hz => ?_⟩, ?_, ?_,
    fun l hm hj => ?_, ?_, fun i v hv hva => ?_⟩
  · exact hc.1.contMDiffOn.comp (Complex.conjCLE.contDiff.contMDiff.contMDiffOn)
      fun v hv => conj_mem_slideRing hv
  · exact (starRingEnd ℂ).injective (hc.1.injOn (conj_mem_slideRing hv) (conj_mem_slideRing hw) e)
  · have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun v : ℂ => conj v) z
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) := Complex.conjCLE.hasFDerivAt.hasMFDerivAt
    have h4 := (((hc.1.contMDiffOn.contMDiffAt (hc.1.isOpen.mem_nhds (conj_mem_slideRing hz))
      ).mdifferentiableAt (by simp)).hasMFDerivAt.comp z h3).mfderiv
    rw [show (fun v => c (conj v)) = c ∘ fun v => conj v from rfl, h4]
    exact (hc.1.injective_mfderiv _ (conj_mem_slideRing hz)).comp Complex.conjCLE.injective
  · exact hc.1.apply_eq_zero _ (conj_mem_slideRing hz)
  · rw [hc.circle, image_comp_conj c fun v hv => ?_]
    rwa [mem_sphere_zero_iff_norm, RCLike.norm_conj, ← mem_sphere_zero_iff_norm]
  · rw [h1, h2, hc.line]
  · rw [h1]
    exact hc.disjoint l hm hj
  · rw [h2, image_comp_conj c (T := {v ∈ slideRing | v.re = slideProfile v.im}) fun v hv =>
      ⟨conj_mem_slideRing hv.1, by simpa [slideProfile_neg] using hv.2⟩]
    exact hc.graph
  · obtain ⟨h3, h4⟩ := hc.rays i _ (conj_mem_slideRing hv) hva
    refine ⟨by simpa using h3, fun r hr hrv => ?_⟩
    have h5 := h4 r hr
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal] at h5 hrv ⊢
    exact h5 (by simpa using conj_mem_slideRing hrv)

/-- The circle in the middle of the ring. -/
theorem isBasedCircle_of_isLevelPlane [T2Space M] (hc : IsLevelPlane h slideRing c) :
    IsBasedCircle (𝓡 3) fun z : Circle => c z := by
  have hmem : ∀ z : Circle, (z : ℂ) ∈ slideRing := fun z => by
    rw [slideRing, mem_ofPred_eq, Circle.norm_coe]
    norm_num
  have hexp : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((Circle.exp s : Circle) : ℂ))
      (Complex.exp (s * Complex.I) * Complex.I) s := fun s => by
    simpa [Circle.coe_exp] using ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).cexp
  have hat : ∀ z : Circle, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ c z := fun z =>
    hc.contMDiffOn.contMDiffAt (hc.isOpen.mem_nhds (hmem z))
  refine ⟨((continuous_iff_continuousAt.2 fun z => (hat z).continuousAt.comp
    (f := fun z : Circle => (z : ℂ)) continuous_subtype_val.continuousAt).isClosedEmbedding
      fun z w e => Subtype.ext (hc.injOn (hmem z) (hmem w) e)).isEmbedding,
    fun s => (hat _).comp (f := fun s : ℝ => ((Circle.exp s : Circle) : ℂ)) s ?_,
    fun τ _ h0 => ?_⟩
  · simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).contMDiff.contMDiffAt
  · have h1 := ((hat (Circle.exp τ)).mdifferentiableAt (by simp)).hasMFDerivAt.comp τ
      (f := fun s : ℝ => ((Circle.exp s : Circle) : ℂ)) (hexp τ).hasFDerivAt.hasMFDerivAt
    have h2 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) c (Circle.exp τ) (Complex.exp (τ * Complex.I) * Complex.I) =
        0 := by
      refine Eq.trans ?_ ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
        h1.mfderiv).symm.trans h0)
      show _ = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) c (Circle.exp τ)
        ((1 : ℝ) • (Complex.exp (τ * Complex.I) * Complex.I))
      rw [one_smul]
    exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
      (hc.injective_mfderiv _ (hmem _) (h2.trans (map_zero _).symm))

end FurtherProofs.KuperbergFramed
