/-
The cone angle `π` along a link with a Hopf link in a ball.
-/
import Canon.Lemmas.Manifold.EquationSystem.Parts
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeIsotopy
import Canon.Lemmas.FurtherProofs.TightWeb.Equation
import Canon.Lemmas.FurtherProofs.WebHomology.HopfFunctions

/-!
# The cone angle along a link is unique

A link in a closed 3-manifold and a Hopf link in a ball off it have an equation.  So all manifolds
with the cone angle `π` along them are isotopic, by isotopies which keep the ball.

## Main results

* `FurtherProofs.WebHomology.isEquationSystem_hopf`
* `FurtherProofs.WebHomology.IsHopfBall.exists_diffeomorph_cone`
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Manifold

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold TightWeb
open InstantonWeb (hopfLink)

/-- The Hopf link in the unit ball of a chart has an equation. -/
theorem isEquationSystem_hopf {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    {φ : OpenPartialHomeomorph N Space} (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source)
    (hφ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target) (hb : closedBall 0 1 ⊆ φ.target) :
    IsEquationSystem (𝓡 3) (φ.symm '' hopfLink 1) (fun _ : Unit => unitPart φ)
      fun _ x => (hopfFunctions (φ x)).1 * (hopfFunctions (φ x)).2 := by
  have h := isHopfMap_hopfFunctions
  have hd {x} (hx : x ∈ unitPart φ) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x :=
    ⟨⟨φ.toPartialEquiv, φ.open_source, φ.open_target, hφ, hφ'⟩, hx.1, fun _ _ => rfl⟩
  have hs (L : ℂ × ℂ →L[ℝ] ℂ) {x} (hx : x ∈ unitPart φ) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => L (hopfFunctions (φ x))) x :=
    (L.contMDiff.comp h.contMDiff).contMDiffAt.comp x (hd hx).contMDiffAt
  have hs' (L : ℂ × ℂ →L[ℝ] ℂ) {x} (hx : x ∈ unitPart φ) :
      ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => L (hopfFunctions (φ x))) y := by
    filter_upwards [(unitPart φ).isOpen.mem_nhds hx] with y hy using hs L hy
  have hc {f : Space → ℂ} {x} (hx : x ∈ unitPart φ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f)
      (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (φ x))) :
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (f ∘ φ) x) := by
    rw [mfderiv_comp x (hf.mdifferentiableAt (by simp))
      ((hd hx).contMDiffAt.mdifferentiableAt (by simp))]
    exact h.comp ((hd hx).mfderivToContinuousLinearEquiv (by simp)).surjective
  have hS {x} (hx : x ∈ unitPart φ) : φ x ∈ hopfLink 1 ↔ x ∈ φ.symm '' hopfLink 1 := by
    refine ⟨fun h => ⟨_, h, φ.left_inv hx.1⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    rwa [φ.right_inv (hb (mem_closedBall_zero_iff.2 ((norm_lt_of_mem_hopfLink hv).le.trans
      (by norm_num))))]
  exact
  { isOpen := fun _ => (unitPart φ).isOpen
    contMDiffOn := fun _ x hx => (contMDiffAt_complex_mul (hs (.fst ℝ ℂ ℂ) hx)
      (hs (.snd ℝ ℂ ℂ) hx)).contMDiffWithinAt
    eq_zero_iff := fun hx => (mul_eq_zero.trans mem_hopfLink_iff.symm).trans (hS hx)
    surjective := fun {_ x} hx hxS => by
      obtain h0 | h0 := mem_hopfLink_iff.1 ((hS hx).2 hxS)
      · exact IsConformalAt.surjective_mfderiv ⟨_, hs' (.snd ℝ ℂ ℂ) hx, fun h2 =>
          h.ne_zero (φ x) (Prod.ext h0 h2), .inl (.of_forall fun y => mul_comm _ _)⟩
            (hs (.fst ℝ ℂ ℂ) hx) h0
              (hc hx (contDiff_fst.contMDiff.comp h.contMDiff) (h.surjective_fst h0))
      · exact IsConformalAt.surjective_mfderiv ⟨_, hs' (.fst ℝ ℂ ℂ) hx, fun h2 =>
          h.ne_zero (φ x) (Prod.ext h2 h0), .inl (.of_forall fun y => rfl)⟩
            (hs (.snd ℝ ℂ ℂ) hx) h0
              (hc hx (contDiff_snd.contMDiff.comp h.contMDiff) (h.surjective_snd h0))
    isConformalAt := fun _ _ => .refl _ _ }

/-- **The cone angle along a link is unique** up to isotopy.  The isotopy keeps the points of the
link and the ball with the Hopf link. -/
theorem IsHopfBall.exists_diffeomorph_cone {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) N} {L : Set N} {φ : OpenPartialHomeomorph N Space}
    (hφ : IsHopfBall o L φ) (hw : IsWeb L ∅) {C C' : ConeStructure (𝓡 3) N}
    (hC : C.zeros = φ.symm '' hopfLink 1 ∪ L) (hC' : C'.zeros = C.zeros) :
    ∃ g : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, o.Preserves o g ∧ (∀ x ∈ C.zeros, g x = x) ∧
      (∀ x, g x ∈ unitPart φ ↔ x ∈ unitPart φ) ∧ ∀ k l x, x ∈ C.source k → g x ∈ C'.source l →
        IsConformalAt (𝓡 3) (C'.equation l ∘ g) (C.equation k) x := by
  obtain ⟨O, e, hLO, he⟩ := hw.exists_isEquationSystem o
  have hB := isEquationSystem_hopf hφ.contMDiffOn hφ.contMDiffOn_symm hφ.closedBall_subset
  have hball : IsCompact (φ.symm '' closedBall (0 : Space) 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (φ.continuousOn_symm.mono hφ.closedBall_subset)
  have hO : IsOpen (O \ φ.symm '' closedBall (0 : Space) 1) := (he.isOpen ()).sdiff hball.isClosed
  have hU {x} (hx : x ∈ unitPart φ) : x ∈ φ.symm '' closedBall (0 : Space) 1 :=
    ⟨_, ball_subset_closedBall hx.2, φ.left_inv hx.1⟩
  have hlink : φ.symm '' hopfLink 1 ⊆ unitPart φ := by
    rintro _ ⟨v, hv, rfl⟩
    have h1 : v ∈ ball 0 1 :=
      mem_ball_zero_iff.2 ((norm_lt_of_mem_hopfLink hv).trans (by norm_num))
    have h2 := hφ.closedBall_subset (ball_subset_closedBall h1)
    exact ⟨φ.map_target h2, by rwa [mem_preimage, φ.right_inv h2]⟩
  set V := O \ φ.symm '' closedBall (0 : Space) 1
  have hUV : Disjoint (unitPart φ : Set N) V := disjoint_left.2 fun x hx hx' => hx'.2 (hU hx)
  obtain ⟨k, hk⟩ := hB.exists_union (he.mono (V := fun _ => V) (fun _ => hO) fun _ => sdiff_subset)
    hUV (hφ.disjoint.mono_left fun x => hU) (hUV.symm.mono_right hlink)
  have hCO : C.zeros ⊆ unitPart φ ∪ V := hC ▸ union_subset_union hlink fun x hx =>
    ⟨hLO hx, disjoint_right.1 hφ.disjoint hx⟩
  have hc : IsCompact C.zeros := by
    have h1 : IsClosed (hopfLink 1 : Set Space) := by
      have h2 : hopfLink 1 = {x | (hopfFunctions x).1 = 0} ∪ {x | (hopfFunctions x).2 = 0} :=
        Set.ext fun x => mem_hopfLink_iff
      have h3 := isHopfMap_hopfFunctions.contMDiff.continuous
      exact h2 ▸ (isClosed_eq h3.fst continuous_const).union (isClosed_eq h3.snd continuous_const)
    have h2 : hopfLink 1 ⊆ closedBall (0 : Space) 1 := fun x hx =>
      mem_closedBall_zero_iff.2 ((norm_lt_of_mem_hopfLink hx).le.trans (by norm_num))
    exact hC ▸ (((isCompact_closedBall _ _).of_isClosed_subset h1 h2).image_of_continuousOn
      (φ.continuousOn_symm.mono (h2.trans hφ.closedBall_subset))).union hw.isClosed.isCompact
  obtain ⟨ψ, hψ, hψO, hψC⟩ := ConeStructure.exists_isotopy hC' hc (hk.isOpen ()) hCO
    (hk.contMDiffOn ()) (fun x hx => hC ▸ hk.eq_zero_iff (i := ()) hx)
    fun x hx => hk.surjective (i := ()) (hCO hx) (hC ▸ hx)
  have h1 {x} (hx : x ∈ (unitPart φ : Set N) ∪ V) :
      (range fun t => ψ t x) ⊆ (unitPart φ : Set N) ∪ V := by
    rintro _ ⟨t, rfl⟩
    by_contra h2
    have h3 : ψ t x = x := (ψ t).injective (hψO t _ (.inl h2))
    exact h2 (mem_of_eq_of_mem h3 hx)
  have h2 (x) : IsPreconnected (range fun t => ψ t x) :=
    isPreconnected_range (hψ.1.continuous.comp (Continuous.prodMk_left x))
  have h3 (x) : x ∈ range fun t => ψ t x := ⟨0, by simp [hψ.2.1]⟩
  refine ⟨ψ 1, o.preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1, fun x hx => hψO 1 x (.inr hx),
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩, hψC⟩
  · by_contra h4
    by_cases h5 : x ∈ V
    · exact disjoint_left.1 hUV hx ((h2 x).subset_right_of_subset_union (unitPart φ).isOpen hO hUV
        (h1 (.inr h5)) ⟨x, h3 x, h5⟩ ⟨1, rfl⟩)
    · exact h4 (hψO 1 x (.inl fun h6 => h6.elim h4 h5) ▸ hx)
  · exact (h2 x).subset_left_of_subset_union (unitPart φ).isOpen hO hUV (h1 (.inl hx))
      ⟨x, h3 x, hx⟩ ⟨1, rfl⟩

end FurtherProofs.WebHomology
