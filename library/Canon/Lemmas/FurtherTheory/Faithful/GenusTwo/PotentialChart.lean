/-
Frames of the prequantum line bundle near irreducible classes.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PotentialFrame
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveFrame
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.PotentialFrame

/-!
# Frames of the prequantum line bundle near irreducible classes

## Main results

* `FurtherTheory.Faithful.exists_isFrameFamily_of_family`: one-forms with the curvature of the
  prequantum line bundle are the connection forms of frames near every irreducible class.
* `FurtherTheory.Faithful.exists_isPotentialFrame_of_family`: the same for one one-form.
-/

open FlatConnection QuantumRep.SUn Disproofs Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

attribute [local instance] irrAction

section Family

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] (Q : QuantumModuli g n d)
  {F : EuclideanSpace ℝ (Fin (moduliDim g n)) → IrreducibleRep g n d}
  {x₀ : EuclideanSpace ℝ (Fin (moduliDim g n))}
  (hF : ∀ᶠ x in 𝓝 x₀, IsSmoothFamilyAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) F x)
  {D : EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n)) →
    EuclideanSpace ℝ (Fin (moduliDim g n))}
  (hD : letI := Q.charted; ∀ᶠ x in 𝓝 x₀, ∀ v, D x v =
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) (𝓡 (moduliDim g n))
      (fun x => (F x).toModuli) x v)
  (hD₀ : Function.Bijective (D x₀))
include hF hD hD₀

/-- **One-forms with the curvature of the line bundle are locally the connection forms of frames**
over the irreducible locus.  The one-forms depend on a parameter; they are given along a smooth
family of representations that parametrises the irreducible locus near a point. -/
theorem exists_isFrameFamily_of_family {U : Set T}
    {β : T → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    {a : T × EuclideanSpace ℝ (Fin (moduliDim g n)) →
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (ha : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ U, ContDiffAt ℝ ∞ a (z, x))
    (haβ : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ U, ∀ v, a (z, x) v = β z (F x).toModuli (D x v))
    (hd : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ U, ∀ u v,
      fderiv ℝ (fun x => a (z, x)) x u v - fderiv ℝ (fun x => a (z, x)) x v u =
        -(2 * Real.pi * Complex.I) * Q.form (F x).toModuli (D x u) (D x v)) :
    ∃ O, IsOpen O ∧ (F x₀).toModuli.1 ∈ O ∧ ∃ s, IsFrameFamily Q U O β s := by
  classical
  let := Q.charted
  have := Q.isManifold
  have hg := zero_lt_two.trans_le Q.two_le_genus
  have hD' : ∀ᶠ x in 𝓝 x₀, ∀ v, D x v = rawDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n)))
      (𝓡 (moduliDim g n)) (fun x => (F x).toModuli) x v := hD
  obtain ⟨s, hs⟩ := (isCircleConnection Q.toPrequantumModuli).exists_potentialFrame (by simp)
    (surjective_projIrr Q) (Ω := Q.form) Q.curvature (f := fun x => (F x).toModuli) (x₀ := x₀)
    (hF.mono fun x hx => IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg hx)
    (by rwa [← funext hD'.self_of_nhds]) (U := U) (β := β) ha (by
      filter_upwards [haβ, hD'] with x hx hx' z hz v using (hx z hz v).trans (by rw [hx'])) (by
      filter_upwards [hd, hD'] with x hx hx' z hz u v
      rw [hx z hz, hx', hx']
      rfl)
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hs
  let s' : T → Q.Total → ℂ := fun z p =>
    if hp : Q.proj p ∈ irreducibleModuli g n d then s z ⟨p, hp⟩ else 0
  have hs' : ∀ z, (fun q : IrrTotal Q => s' z q.1) = s z := fun z => funext fun q => dif_pos q.2
  have hOp : ∀ p, Q.proj p ∈ Subtype.val '' O → ∃ hp : Q.proj p ∈ irreducibleModuli g n d,
      (⟨Q.proj p, hp⟩ : irreducibleModuli g n d) ∈ O := by
    rintro p ⟨m, hm, hmp⟩
    exact ⟨hmp ▸ m.2, by simpa only [← hmp] using hm⟩
  have hc : ∀ z ∈ U, ∀ p : IrrTotal Q, Q.projIrr p ∈ O →
      ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (s z) p := fun z hz p hp =>
    ContMDiffAt.comp (g := fun y : T × IrrTotal Q => s y.1 y.2) p (hO _ hp p rfl z hz).2.2.1
      (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨Subtype.val '' O, isOpen_irreducibleModuli.isOpenMap_subtype_val _ hOo, ⟨_, hxO, rfl⟩, s',
    fun z hz => ⟨fun p hp => ?_, fun p hp => ?_, fun c p hp => ?_, fun p hp => ?_,
      fun p hp v => ?_⟩, fun z hz p hp => ?_⟩
  · obtain ⟨hp, hpO⟩ := hOp p hp
    have h1 := (hc z hz ⟨p, hp⟩ hpO).continuousAt
    rw [← hs'] at h1
    exact ((isOpen_irreducibleModuli.preimage Q.isQuotientMap_proj.continuous
      ).isOpenEmbedding_subtypeVal.continuousAt_iff (g := s' z)).1 h1 |>.continuousWithinAt
  · obtain ⟨hp, hpO⟩ := hOp p hp
    exact (dif_pos hp).trans_ne (hO _ hpO ⟨p, hp⟩ rfl z hz).1
  · obtain ⟨hp, hpO⟩ := hOp p hp
    have h1 := (hO _ hpO ⟨p, hp⟩ rfl z hz).2.1 c
    rw [← hs'] at h1
    exact h1
  · rw [hs']
    exact hc z hz p (hOp p.1 hp).2
  · obtain ⟨_, hpO⟩ := hOp p.1 hp
    have h1 := (hO _ hpO p rfl z hz).2.2.2 v
    rw [← hs'] at h1
    exact h1
  · have h1 : (fun y : T × IrrTotal Q => s' y.1 y.2.1) = fun y => s y.1 y.2 :=
      funext fun y => dif_pos y.2.2
    rw [h1]
    exact (hO _ (hOp p.1 hp).2 p rfl z hz).2.2.1

/-- **A one-form with the curvature of the line bundle is locally the connection form of a frame**
over the irreducible locus. -/
theorem exists_isPotentialFrame_of_family
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    {a : EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (ha : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ a x)
    (haβ : ∀ᶠ x in 𝓝 x₀, ∀ v, a x v = β (F x).toModuli (D x v))
    (hd : ∀ᶠ x in 𝓝 x₀, ∀ u v, fderiv ℝ a x u v - fderiv ℝ a x v u =
      -(2 * Real.pi * Complex.I) * Q.form (F x).toModuli (D x u) (D x v)) :
    ∃ O, IsOpen O ∧ (F x₀).toModuli.1 ∈ O ∧ ∃ s, IsPotentialFrame Q O β s := by
  obtain ⟨O, hO, hxO, s, hs⟩ := exists_isFrameFamily_of_family Q hF hD hD₀ (T := ℝ) (U := Set.univ)
    (β := fun _ => β) (a := fun y => a y.2)
    (ha.mono fun x hx z _ => ContDiffAt.comp (z, x) hx contDiffAt_snd)
    (haβ.mono fun x hx _ _ => hx) (hd.mono fun x hx _ _ => hx)
  exact ⟨O, hO, hxO, s 0, hs.isPotentialFrame 0 (Set.mem_univ _)⟩

end Family

end FurtherTheory.Faithful
