/-
The pairing of polar parts with the regular differentials as a linear form.
-/
import Canon.Lemmas.GromovWitten.Functions.PairingLimits
import Canon.Lemmas.GromovWitten.Functions.Existence
import Canon.Lemmas.GromovWitten.Hodge.Map

/-!
# The pairing as a linear form

The pairing of given polar parts at the marks of a stable curve with the regular differentials is a
linear form on these.  It vanishes exactly when there is a function with the polar parts, and it is
kept by isomorphisms of curves.

## Main definitions

* `GromovWitten.pairingForm`.

## Main results

* `GromovWitten.pairingForm_eq_zero_iff`: the form vanishes when there is a function.
* `GromovWitten.polarPairing_regularMap`: isomorphisms of curves.
-/

open Set Filter Topology RiemannSurface TopologicalRecursion StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C D : StableNodalCurve g n}

/-- A regular differential is holomorphic at the marks. -/
theorem analyticAt_mark {θ : atlas ℂ C.carrier → ℂ → ℂ} (hθ : θ ∈ regularOneForms C.node)
    (i : Fin n) : AnalyticAt ℂ (θ ⟨chartAt ℂ (C.mark i), chart_mem_atlas ℂ (C.mark i)⟩)
      (chartAt ℂ (C.mark i) (C.mark i)) :=
  analyticAt_of_mem_regularOneForms hθ ⟨chartAt ℂ (C.mark i), chart_mem_atlas ℂ (C.mark i)⟩
    (mem_chart_target ℂ (C.mark i)) fun k => by
      change _ ≠ (chartAt ℂ _).symm (chartAt ℂ _ _) ∧ _ ≠ (chartAt ℂ _).symm (chartAt ℂ _ _)
      rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)]
      exact ⟨(C.mark_ne_branch i (k, false)).symm, (C.mark_ne_branch i (k, true)).symm⟩

/-- **The pairing of polar parts with the regular differentials**, as a linear form. -/
def pairingForm {R : Fin n → C.carrier → ℂ}
    (hR : ∀ i, RiemannSurface.MeromorphicAt (R i) (C.mark i)) :
    Module.Dual ℂ (regularOneForms C.node) where
  toFun θ := polarPairing C R θ
  map_add' θ η := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_add_distrib
    have h := residue_add ((hR i).mul (analyticAt_mark θ.2 i).meromorphicAt)
      ((hR i).mul (analyticAt_mark η.2 i).meromorphicAt)
    refine (congrArg (residue · _) (funext fun w => ?_)).trans h
    exact mul_add _ _ _
  map_smul' c θ := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (Finset.mul_sum _ _ _).symm
    have h := residue_const_mul ((hR i).mul (analyticAt_mark θ.2 i).meromorphicAt) c
    refine (congrArg (residue · _) (funext fun w => ?_)).trans h
    exact mul_left_comm _ _ _

/-- The values of the form. -/
theorem pairingForm_apply {R : Fin n → C.carrier → ℂ}
    (hR : ∀ i, RiemannSurface.MeromorphicAt (R i) (C.mark i)) (θ : regularOneForms C.node) :
    pairingForm hR θ = polarPairing C R θ :=
  rfl

/-- **The form vanishes** exactly when there is a function with these polar parts. -/
theorem pairingForm_eq_zero_iff {R : Fin n → C.carrier → ℂ}
    (hR : ∀ i, RiemannSurface.MeromorphicAt (R i) (C.mark i)) :
    pairingForm hR = 0 ↔ ∃ f, IsPolarFunction C R f := by
  rw [exists_isPolarFunction_iff hR, LinearMap.ext_iff, Subtype.forall]
  rfl

/-- **Isomorphisms** of curves keep the pairing. -/
theorem polarPairing_regularMap {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    {R : Fin n → C.carrier → ℂ} {R' : Fin n → D.carrier → ℂ}
    (hR : ∀ i, RiemannSurface.MeromorphicAt (R i) (C.mark i))
    (hR' : ∀ i, RiemannSurface.MeromorphicAt (R' i) (D.mark i))
    (hd : ∀ i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => R' i (e.toEquiv y) - R i y) (C.mark i))
    (θ : regularOneForms C.node) :
    polarPairing D R' (regularMap e he θ) = polarPairing C R θ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  set φ := chartAt ℂ (D.mark i)
  set χ := chartAt ℂ (C.mark i)
  set ψ := comapCoordinate e φ
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.carrier := IsManifold.chart_mem_maximalAtlas _
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier := IsManifold.chart_mem_maximalAtlas _
  have hψ := comapCoordinate_mem e hφ
  have hyφ : D.mark i ∈ φ.source := mem_chart_source ℂ _
  have hxχ : C.mark i ∈ χ.source := mem_chart_source ℂ _
  have hxψ : C.mark i ∈ ψ.source := by
    change e.toEquiv (C.mark i) ∈ φ.source
    rwa [← he.2]
  have hψx : ψ (C.mark i) = φ (D.mark i) := by
    rw [he.2]
    rfl
  have hlaw : ∀ {E : StableNodalCurve g n} (θ : regularOneForms E.node) (e e' : atlas ℂ E.carrier),
      ∀ z ∈ (e'.1.symm.trans e.1).source, (θ : atlas ℂ E.carrier → ℂ → ℂ) e' z =
        (θ : atlas ℂ E.carrier → ℂ → ℂ) e ((e'.1.symm.trans e.1) z) *
          deriv (e'.1.symm.trans e.1) z := fun θ e e' => (θ.2.1 e e').2.2
  rw [residueAt_mul_eq_residue (hlaw _) hφ hyφ ((hR' i).mul (analyticAt_mark (Subtype.property _)
    i).meromorphicAt), residueAt_mul_eq_residue (hlaw θ) hψ hxψ ((hR i).mul (analyticAt_mark θ.2
      i).meromorphicAt), hψx]
  set c := φ (D.mark i)
  set G : ℂ → ℂ := fun ζ => coefficient ψ (ψ.symm ζ) (θ : atlas ℂ C.carrier → ℂ → ℂ)
  have hG : AnalyticAt ℂ G c := hψx ▸ analyticAt_coefficient (hlaw θ) hψ hxψ (analyticAt_mark θ.2 i)
  have hφc : φ.symm c = D.mark i := φ.left_inv hyφ
  have hct : c ∈ φ.target := φ.map_source hyφ
  have hψc : ψ.symm c = C.mark i := by rw [← hψx, ψ.left_inv hxψ]
  have hb : D.mark i ∉ branches D.node := by
    rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    exacts [D.mark_ne_branch i (k, false) hk.symm, D.mark_ne_branch i (k, true) hk.symm]
  have hfin : (branches D.node).Finite := (finite_range _).union (finite_range _)
  have h1 : (fun ζ => R' i (φ.symm ζ) * coefficient φ (φ.symm ζ)
      (regularMap e he θ : atlas ℂ D.carrier → ℂ → ℂ)) =ᶠ[𝓝 c] fun ζ => R' i (φ.symm ζ) * G ζ := by
    filter_upwards [φ.open_target.mem_nhds hct, (φ.continuousAt_symm hct).eventually_mem
      (hfin.isClosed.isOpen_compl.mem_nhds (hφc ▸ hb))] with ζ h1 h2
    rw [coefficient_regularMap he θ hφ (φ.map_target h1) h2]
    rfl
  have hψt : ContinuousAt ψ.symm c := hψx ▸ ψ.continuousAt_symm (ψ.map_source hxψ)
  have hR1 : _root_.MeromorphicAt (fun ζ => R' i (φ.symm ζ)) c := hR' i
  have hR2 : _root_.MeromorphicAt (fun ζ => R i (ψ.symm ζ)) c := by
    have h2 := analyticAt_coordinate hψ hχ hxψ hxχ
    rw [hψx] at h2
    have h3 : _root_.MeromorphicAt (R i ∘ χ.symm) ((χ ∘ ψ.symm) c) := by
      rw [Function.comp_apply, hψc]
      exact hR i
    refine (h3.comp_analyticAt h2).congr
      (Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds)
    filter_upwards [hψt.eventually_mem (χ.open_source.mem_nhds (hψc ▸ hxχ))] with ζ hζ
    exact congrArg (R i) (χ.left_inv hζ)
  have hD : AnalyticAt ℂ (fun ζ => R' i (φ.symm ζ) - R i (ψ.symm ζ)) c := by
    refine (hR1.sub hR2).analyticAt (ContinuousAt.congr (f := fun ζ => R' i (e.toEquiv (ψ.symm ζ)) -
      R i (ψ.symm ζ)) (ContinuousAt.comp (hψc ▸ (hd i).continuousAt) hψt) ?_)
    exact Eventually.of_forall fun ζ => congrArg (R' i · - R i (ψ.symm ζ))
      (e.toEquiv.apply_symm_apply (φ.symm ζ))
  refine (residue_congr (h1.filter_mono nhdsWithin_le_nhds)).trans (sub_eq_zero.1 ?_)
  refine (residue_sub (hR1.mul hG.meromorphicAt) (hR2.mul hG.meromorphicAt)).symm.trans ?_
  refine (congrArg (residue · c) (funext fun ζ => (sub_mul _ _ _).symm)).trans
    (residue_eq_zero_of_analyticAt (hD.mul hG))

end GromovWitten
