/-
The symmetric products of a smooth family of surfaces near a parameter.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SurfaceFamily
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DeformedProduct
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedFamily

/-!
# The symmetric products of a smooth family of surfaces

Let `R t` be a smooth family of complex structures on a closed surface with a real parameter, with
metrics of one area form.  Near a parameter `t₀` the symmetric products of the `R t` are identified
with that of `R t₀` by diffeomorphisms that are the identity of the points off a neighbourhood of
the tuples with a repeated point, and the family is a trivialised one.

## Main results

* `FurtherTheory.FloerNaturality.IsSurfaceFamily.exists_isTrivialisedFamily`: the identification.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter FloerAnalysis FloerAnalysis.Beltrami HeegaardFloer
  HeegaardFloer.PathCoefficients

noncomputable section

namespace FurtherTheory.FloerNaturality.IsSurfaceFamily

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {R : ℝ → Type} [∀ t, TopologicalSpace (R t)] [∀ t, ChartedSpace ℂ (R t)]
  [∀ t, RiemannSurface (R t)] [∀ t, Nonempty (R t)] {B : Set ℝ}
  {h : ∀ t, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R t} {d : ℕ}

/-- **The symmetric products of a smooth family of surfaces near a parameter.** -/
theorem exists_isTrivialisedFamily (hh : IsSurfaceFamily B h) (hB : IsOpen B) {t₀ : ℝ}
    (ht₀ : t₀ ∈ B)
    {g : ∀ t, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : R t => TangentSpace 𝓘(ℝ, ℂ) x}
    (hg : ∀ t ∈ B, IsInvariantI (g t)) {area : S → ℂ → ℂ → ℝ}
    (harea : ∀ t ∈ B, ∀ (x : S) (v w : ℂ),
      (g t).inner (h t x) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) x w) = area x v w)
    {V : Set (SymmetricProductSpace (R t₀) d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → R t₀ | ¬ Injective p} ⊆ V) :
    ∃ (ε : ℝ) (τ : ℝ → ℝ) (W : Set (SymmetricProductSpace (R t₀) d))
      (Φ : ∀ a, SymmetricProductSpace (R t₀) d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
        SymmetricProductSpace (R (τ a)) d),
      0 < ε ∧ ContDiff ℝ ∞ τ ∧ (∀ a ∈ Metric.ball t₀ ε, τ a = a) ∧ (∀ a, τ a ∈ B) ∧ W ⊆ V ∧
      IsTrivialisedFamily (T := fun a => R (τ a)) (fun a => (h t₀).symm.trans (h (τ a))) Φ
        (g t₀) (fun a => g (τ a)) univ t₀ W := by
  classical
  have hcpt : CompactSpace (R t₀) := (h t₀).toHomeomorph.compactSpace
  obtain ⟨hX, hC⟩ :=
    SymFamily.IsComplexFamily.compactSpace_and_isCompact_repeated (S := R t₀) (d := d)
  obtain ⟨W₀, hW₀, hCW, hWV⟩ := normal_exists_closure_subset hC.isClosed hV fun x hx => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact hdiag ⟨p, fun hp => hx (SymmetricProductSpace.nodup_points_mk.2 hp), rfl⟩
  obtain ⟨s, T, U, φ, ht₀T, hTB, hA, hbased⟩ := hh.exists_isComplexFamily hB ht₀
  set hA₀ := hA.comp_diffeomorph (h t₀).symm with hA₀def
  have hb : hA₀.IsBasedAt t₀ := hbased t₀ ht₀T
  obtain ⟨J, G, G', hG⟩ := hA₀.exists_isTrivialisation hb ht₀T hW₀ (d := d) fun x hx => hCW hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG.isOpen_times t₀ hG.base_mem
  obtain ⟨ε, τ, hε, hτ, hτball, hτid⟩ := Deformation.exists_smooth_clamp t₀ hδ
  have hτJ : ∀ a, τ a ∈ J := fun a => hball (hτball a)
  set ι : ∀ a, R t₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R (τ a) := fun a => (h t₀).symm.trans (h (τ a)) with hι
  have hR : ∀ a, (hA₀.comp_diffeomorph (ι a).symm).IsBasedAt (τ a) := fun a i => by
    have h1 := hbased (τ a) (hG.times_subset (hτJ a)) i
    have h2 : ∀ q : R (τ a), (h t₀).symm ((ι a).symm q) = (h (τ a)).symm q := fun q =>
      (h t₀).symm_apply_apply ((h (τ a)).symm q)
    refine (h1.mono fun q hq => ?_).congr fun q hq => ?_
    · have h3 : (h t₀).symm ((ι a).symm q) ∈ U i := hq
      rwa [h2 q] at h3
    · exact congrArg (φ i (τ a)) (h2 q)
  have hG'₀ : ∀ z, G' (t₀, z) = z := fun z => by
    conv_lhs => rw [← hG.apply_base z]
    exact hG.left_inv t₀ hG.base_mem z
  have hτ₀ : τ t₀ = t₀ := hτid t₀ (Metric.mem_ball_self hε)
  refine ⟨ε, τ, closure W₀, fun a => hG.toDiffeomorph (hτJ a) (hR a), hε, hτ, hτid,
    fun a => hTB (hG.times_subset (hτJ a)), hWV, isOpen_univ, mem_univ _, isClosed_closure,
    fun a _ p hp => hG.toDiffeomorph_mk (hτJ a) (hR a) fun h => hp (subset_closure h), ?_,
    fun a _ => hg _ (hTB (hG.times_subset (hτJ a))), ?_, ?_,
    hG.contDiffOn_coefficients ι hτ hτJ hR⟩
  · intro p
    have h1 : G' (τ t₀, SymmetricProductSpace.mk p) = SymmetricProductSpace.mk p := by
      rw [hτ₀, hG'₀]
    rw [SymFamily.IsComplexFamily.IsTrivialisation.toDiffeomorph_apply, h1,
      SymmetricProductSpace.map_mk]
    rfl
  · intro a _ x v w
    obtain ⟨p, rfl⟩ : ∃ p, h t₀ p = x := (h t₀).surjective x
    have hcomp : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ι a) (h t₀ p)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t₀) p u)) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h (τ a)) p u := fun u => by
      have h1 := mfderiv_comp p (((ι a).contMDiff (h t₀ p)).mdifferentiableAt (by simp))
        (((h t₀).contMDiff p).mdifferentiableAt (by simp))
      have h2 : ι a ∘ h t₀ = h (τ a) :=
        funext fun q => congrArg (h (τ a)) ((h t₀).symm_apply_apply q)
      rw [h2] at h1
      exact (ContinuousLinearMap.ext_iff.1 h1 u).symm
    obtain ⟨v, rfl⟩ := ModuliTransport.mfderiv_surjective (h t₀) p v
    obtain ⟨w, rfl⟩ := ModuliTransport.mfderiv_surjective (h t₀) p w
    have key : ∀ (y : R (τ a)) (_ : y = h (τ a) p) (u u' : ℂ),
        (g (τ a)).inner y u u' = (g (τ a)).inner (h (τ a) p) u u' := by
      rintro _ rfl u u'
      rfl
    refine (key _ (congrArg (h (τ a)) ((h t₀).symm_apply_apply p)) _ _).trans ?_
    rw [hcomp v, hcomp w]
    exact (harea (τ a) (hTB (hG.times_subset (hτJ a))) p v w).trans (harea t₀ ht₀ p v w).symm
  · refine ((hG.contMDiff_comp_mk hτ hτJ).congr fun q => ?_).contMDiffOn.of_le (by simp)
    show G (τ q.1, SymmetricProductSpace.map (ι q.1).symm
      (SymmetricProductSpace.mk fun k => ι q.1 (q.2 k))) = _
    rw [SymmetricProductSpace.map_mk]
    exact congrArg (fun x => G (τ q.1, x)) (congrArg SymmetricProductSpace.mk
      (funext fun k => (ι q.1).symm_apply_apply (q.2 k)))

end FurtherTheory.FloerNaturality.IsSurfaceFamily
