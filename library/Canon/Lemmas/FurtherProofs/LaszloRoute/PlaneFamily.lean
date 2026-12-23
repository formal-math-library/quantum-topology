/-
Smooth families of local diffeomorphisms of the plane and their inverses.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyDensity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Homotopy.Lifting

/-!
# Families of local diffeomorphisms

A smooth family of maps of the plane with positive Jacobian is, with the parameter kept, a local
diffeomorphism, so the inverses of its members are smooth in parameter and point together.  A local
homeomorphism of simply connected coverings of compact spaces is one-to-one and onto.

## Main results

* `LaszloRoute.exists_familyHomeomorph`: the local diffeomorphism.
* `LaszloRoute.contDiffOn_inverse_family`: the inverses.
* `LaszloRoute.bijective_of_covers`: maps of coverings.
-/

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace LaszloRoute

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- **A smooth family of plane maps with positive Jacobian**, the parameter kept, is a local
diffeomorphism. -/
theorem exists_familyHomeomorph [FiniteDimensional ℝ T] {O : Set (T × ℂ)} (hO : IsOpen O)
    {w : T → ℂ → ℂ} (hw : ContDiffOn ℝ ∞ (fun q : T × ℂ => w q.1 q.2) O)
    (hdet : ∀ q ∈ O, 0 < (fderiv ℝ (w q.1) q.2).det) {q : T × ℂ} (hq : q ∈ O) :
    ∃ Φ : OpenPartialHomeomorph (T × ℂ) (T × ℂ), q ∈ Φ.source ∧ Φ.source ⊆ O ∧
      (∀ p ∈ Φ.source, Φ p = (p.1, w p.1 p.2)) ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target := by
  let G : T × ℂ → T × ℂ := fun p => (p.1, w p.1 p.2)
  have hG : ∀ p ∈ O, ContDiffAt ℝ ∞ G p := fun p hp =>
    contDiffAt_fst.prodMk (hw.contDiffAt (hO.mem_nhds hp))
  have hG' : ∀ p ∈ O, ∃ A : (T × ℂ) ≃L[ℝ] T × ℂ, HasFDerivAt G (A : T × ℂ →L[ℝ] T × ℂ) p := by
    intro p hp
    have hF : DifferentiableAt ℝ (fun q : T × ℂ => w q.1 q.2) p :=
      (hw.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
    let L := (ContinuousLinearMap.fst ℝ T ℂ).prod (fderiv ℝ (fun q : T × ℂ => w q.1 q.2) p)
    have hinj : Injective L.toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ha
      have ha' : a = ((0 : T), a.2) := Prod.ext h1 rfl
      refine ha'.trans (Prod.ext rfl ?_)
      have h3 : fderiv ℝ (w p.1) p.2 a.2 = 0 := by
        rw [FarTopology.Beltrami.fderiv_slice hF, ← ha']
        exact h2
      by_contra hne
      exact (hdet p hp).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2
        ((Submodule.ne_bot_iff _).2 ⟨a.2, h3, hne⟩))
    exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv,
      hasFDerivAt_fst.prodMk hF.hasFDerivAt⟩
  obtain ⟨A, hA⟩ := hG' q hq
  let Φ := ((hG q hq).toOpenPartialHomeomorph G hA (by simp)).restrOpen O hO
  refine ⟨Φ, ⟨(hG q hq).mem_toOpenPartialHomeomorph_source hA (by simp), hq⟩, fun p hp => hp.2,
    fun p _ => rfl, fun p hp => ?_⟩
  obtain ⟨B, hB⟩ := hG' _ (Φ.map_target hp).2
  exact (Φ.contDiffAt_symm hp hB (hG _ (Φ.map_target hp).2)).contDiffWithinAt

/-- **The inverses of a smooth family** of diffeomorphisms of an open part of the plane are smooth
in parameter and point together. -/
theorem contDiffOn_inverse_family [FiniteDimensional ℝ T] {U : Set T} {Ω : Set ℂ} (hU : IsOpen U)
    (hΩ : IsOpen Ω) {w v : T → ℂ → ℂ}
    (hw : ContDiffOn ℝ ∞ (fun q : T × ℂ => w q.1 q.2) (U ×ˢ Ω))
    (hdet : ∀ t ∈ U, ∀ z ∈ Ω, 0 < (fderiv ℝ (w t) z).det) (hinj : ∀ t ∈ U, InjOn (w t) Ω)
    (hv : ∀ t ∈ U, ∀ z ∈ Ω, v t z ∈ Ω ∧ w t (v t z) = z) :
    ContDiffOn ℝ ∞ (fun q : T × ℂ => v q.1 q.2) (U ×ˢ Ω) := by
  intro q hq
  obtain ⟨hvq, hwv⟩ := hv q.1 hq.1 q.2 hq.2
  obtain ⟨Φ, hmem, hsub, hΦ, hs⟩ := exists_familyHomeomorph (hU.prod hΩ) hw
    (fun p hp => hdet p.1 hp.1 p.2 hp.2) (q := (q.1, v q.1 q.2)) ⟨hq.1, hvq⟩
  have hq' : q ∈ Φ.target := by
    have h := Φ.map_source hmem
    rwa [hΦ _ hmem, hwv] at h
  refine ((contDiff_snd.contDiffAt.comp q (hs.contDiffAt (Φ.open_target.mem_nhds hq')))
    |>.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Φ.open_target.mem_nhds hq', (hU.prod hΩ).mem_nhds hq] with p hp hpU
  have h1 := Φ.map_target hp
  have h2 := hΦ _ h1
  rw [Φ.right_inv hp] at h2
  have h3 := hsub h1
  obtain ⟨h4, h5⟩ := hv p.1 hpU.1 p.2 hpU.2
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h2
  rw [← show p.1 = (Φ.symm p).1 from e1] at e2
  exact hinj p.1 hpU.1 h4 h3.2 (h5.trans e2)

/-- **A local homeomorphism of simply connected coverings** over a map of a compact space is
one-to-one and onto. -/
theorem bijective_of_covers {X Y B B' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace B'] [ConnectedSpace X] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] [CompactSpace B] [T2Space B] [T2Space B'] {q : X → B}
    {q' : Y → B'} (hq : IsCoveringMap q) (hqs : Surjective q) (hq' : IsCoveringMap q') {w : X → Y}
    (hw : IsLocalHomeomorph w) {b : B → B'} (hb : b ∘ q = q' ∘ w) : Bijective w := by
  have hb' : IsCoveringMap b := by
    refine isLocalHomeomorph_iff_isCoveringMap.1
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 ?_)
    rw [← image_univ_of_surjective hqs]
    refine IsLocalHomeomorphOn.of_comp_right ?_ hq.isLocalHomeomorph.isLocalHomeomorphOn
    rw [hb]
    exact (hq'.isLocalHomeomorph.comp hw).isLocalHomeomorphOn
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨r, ⟨hr₀, hr⟩, -⟩ := hb'.existsUnique_continuousMap_lifts ⟨q', hq'.continuous⟩ (w x₀)
    (q x₀) (congrFun hb x₀)
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ := hq.existsUnique_continuousMap_lifts r (w x₀) x₀ hr₀.symm
  have hrw : r ∘ w = q := hb'.eq_of_comp_eq (r.continuous.comp hw.continuous) hq.continuous
    (by rw [← comp_assoc, hr, hb]; rfl) x₀ hr₀
  have hsw : s ∘ w = id := hq.eq_of_comp_eq (s.continuous.comp hw.continuous) continuous_id
    (by rw [← comp_assoc, hs, hrw]; rfl) x₀ hs₀
  have hws : w ∘ s = id := hq'.eq_of_comp_eq (hw.continuous.comp s.continuous) continuous_id
    (by rw [← comp_assoc, ← hb, comp_assoc, hs, hr]; rfl) (w x₀) (congrArg w hs₀)
  exact ⟨LeftInverse.injective (congrFun hsw), RightInverse.surjective (congrFun hws)⟩

end LaszloRoute

end
