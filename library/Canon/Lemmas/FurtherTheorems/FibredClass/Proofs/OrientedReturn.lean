/-
The return map of a flow to a fibre over the circle preserves orientation.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.SetupFibre
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# The orientation of the fibre and the return map

Let a map from an oriented 3-manifold to the circle turn at unit speed along a smooth flow.  The
flow preserves the orientation of the manifold and its own direction, so the return map to a
connected fibre preserves the orientations of the fibre.  So does every homeomorphism of the fibre
isotopic to it.

## Main results

* `FurtherTheorems.FibredClass.preserves_return`: the return map.
* `FurtherTheorems.FibredClass.homeomorphPreserves_of_isotopic`: the maps isotopic to it.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Real Topology unitInterval

namespace FurtherTheorems.FibredClass

attribute [local instance] finrank_real_complex_fact'

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N]

/-- **The return map preserves orientation.** -/
theorem preserves_return (o : Manifold.Orientation (𝓡∂ 3) N) {f : N → Circle}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ)) {Θ : ℝ → N → N}
    (hΘ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun p : ℝ × N => Θ p.1 p.2)
    (hΘ0 : ∀ x, Θ 0 x = x) (hΘadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hΘf : ∀ t x, f (Θ t x) = f x * Circle.exp (2 * π * t)) {b : Circle}
    [ChartedSpace (EuclideanHalfSpace 2) ↥(f ⁻¹' {b})] [IsManifold (𝓡∂ 2) ∞ ↥(f ⁻¹' {b})]
    [ConnectedSpace ↥(f ⁻¹' {b})]
    (hι : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ (Subtype.val : ↥(f ⁻¹' {b}) → N))
    (hfac : ∀ (g : N → ↥(f ⁻¹' {b})) (O : Set N), IsOpen O →
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (fun x => (g x : N)) O → ContMDiffOn (𝓡∂ 3) (𝓡∂ 2) ∞ g O)
    (oS : Manifold.Orientation (𝓡∂ 2) ↥(f ⁻¹' {b}))
    {h : ↥(f ⁻¹' {b}) ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ↥(f ⁻¹' {b})} (hh : ∀ z, (h z : N) = Θ 1 z) :
    oS.Preserves oS h := by
  obtain ⟨s, prj, hss, hprj, hsb, hprjΘ, hs⟩ := exists_flow_coordinates hf hΘ hΘf b hfac
  have hb : b ≠ -b := fun h => Circle.coe_ne_zero b (self_eq_neg.1 (Circle.ext_iff.1 h))
  have hfs : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ f :=
    ContMDiff.codRestrict_sphere (n := 1) hf fun x => (f x).2
  -- the flow as a map from the product of the fibre with the line
  let K : ↥(f ⁻¹' {b}) × ℝ → N := fun p => Θ p.2 p.1
  have hK : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ 3) ∞ K :=
    hΘ.comp (contMDiff_snd.prodMk (hι.comp contMDiff_fst))
  have hKf : ∀ p, f (K p) = b * Circle.exp (2 * π * p.2) := fun p => by
    rw [hΘf, p.1.2]
  have hbij : ∀ z, Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ 3) K (z, 0)) := fun z => by
    have hz : f (K (z, 0)) ≠ -b := by simpa [hKf] using hb
    refine bijective_mfderiv_of_inverse (g := fun x => (prj x, s (f x)))
      (hK.mdifferentiable (by simp) _) ?_ ?_ (.of_forall fun x => ?_)
    · refine MDifferentiableAt.prodMk ?_ ?_
      · exact (hprj.contMDiffAt ((isOpen_ne.preimage hfs.continuous).mem_nhds hz)).mdifferentiableAt
          (by simp)
      · exact ((hss.contMDiffAt (isOpen_ne.mem_nhds hz)).comp _ hfs.contMDiffAt).mdifferentiableAt
          (by simp)
    · have h1 : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 / 2 :=
        (continuous_abs.tendsto' 0 0 abs_zero).eventually_lt_const (by norm_num)
      filter_upwards [continuous_snd.continuousAt.eventually h1] with p hp
      have h2 : s (f (K p)) = p.2 := by rw [hKf, hs _ hp]
      refine Prod.ext (Subtype.ext ?_) h2
      rw [hprjΘ, h2, ← hΘadd, neg_add_cancel, hΘ0]
    · show Θ (s (f x)) (prj x) = x
      rw [hprjΘ, ← hΘadd, add_neg_cancel, hΘ0]
  -- the flow preserves the orientation of the manifold
  let ψ : ℝ → N ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ N := fun t =>
    { toFun := Θ t
      invFun := Θ (-t)
      left_inv := fun x => by rw [← hΘadd, neg_add_cancel, hΘ0]
      right_inv := fun x => by rw [← hΘadd, add_neg_cancel, hΘ0]
      contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) }
  have hψ : ∀ o' : Manifold.Orientation (𝓡∂ 3) N, o'.Preserves o' (Θ 1) := fun o' =>
    Orientation.preserves_of_diffeomorph_family o' ψ hΘ (Diffeomorph.ext hΘ0) 1
  -- it carries the product orientation to that of the manifold or to the opposite one
  let oK := oS.prod lineOrientation
  have key : ∀ o' : Manifold.Orientation (𝓡∂ 3) N, (∀ z, oK.PreservesAt o' K (z, 0)) →
      oS.Preserves oS h := fun o' ho' z => by
    have h1 : oK.PreservesAt o' (Θ 1 ∘ K) (z, 0) := (hψ o' _).comp (ho' z)
      ((ψ 1).mdifferentiable (by simp) _) (hK.mdifferentiable (by simp) _)
    have h2 : Θ 1 ∘ K = K ∘ Prod.map h id := funext fun p => by
      show Θ 1 (Θ p.2 p.1) = Θ p.2 (h p.1)
      rw [hh, ← hΘadd, ← hΘadd, add_comm]
    rw [h2] at h1
    have h3 : oK.PreservesAt oK (Prod.map h id) (z, 0) := Orientation.PreservesAt.of_comp_left
      (ho' (h z)) h1 (hK.mdifferentiable (by simp) _)
      (((h.mdifferentiable (by simp)).prodMap mdifferentiable_id) _)
    exact h3.fst_of_prodMap (Orientation.preservesAt_id _ _)
      ((h.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)).bijective
      (h.mdifferentiable (by simp) _) mdifferentiable_id.mdifferentiableAt
  have hU : IsPreconnected (range fun z : ↥(f ⁻¹' {b}) => (z, (0 : ℝ))) :=
    isPreconnected_range (by fun_prop)
  obtain ⟨z₀⟩ := (inferInstance : Nonempty ↥(f ⁻¹' {b}))
  have hall : ∀ o' : Manifold.Orientation (𝓡∂ 3) N, oK.PreservesAt o' K (z₀, 0) →
      ∀ z, oK.PreservesAt o' K (z, 0) := fun o' h0 z =>
    h0.of_isPreconnected hU (fun p _ => (hK p).of_le (by simp))
      (by rintro _ ⟨w, rfl⟩; exact hbij w) ⟨z₀, rfl⟩ ⟨z, rfl⟩
  exact (Orientation.preservesAt_or_neg oK o (hbij z₀)).elim (fun h0 => key o (hall o h0))
    fun h0 => key (-o) (hall (-o) h0)

/-- A homeomorphism of a surface that is isotopic to an orientation preserving diffeomorphism
preserves orientation. -/
theorem homeomorphPreserves_of_isotopic {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {oS : Manifold.Orientation (𝓡∂ 2) S} {h : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hh : oS.Preserves oS h)
    {G : I → S ≃ₜ S} (hG : Continuous fun q : I × S => G q.1 q.2) (hG0 : G 0 = .refl S)
    {p : S ≃ₜ S} (hp : ∀ x, p x = G 1 (h x)) : oS.HomeomorphPreserves oS p := by
  have hint : ∀ (e : S ≃ₜ S) x, (𝓡∂ 2).IsInteriorPoint x → (𝓡∂ 2).IsInteriorPoint (e x) :=
    fun e x hx => by
      rw [← Surface.isPlanarAt_iff_isInteriorPoint _ finrank_euclideanSpace_fin] at hx ⊢
      exact (Surface.isPlanarAt_homeomorph_iff e).2 hx
  have h1 : oS.HomeomorphPreserves oS h.toHomeomorph :=
    Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => h.mdifferentiable (by simp) x) fun x _ => hh x
  rw [show p = h.toHomeomorph.trans (G 1) from Homeomorph.ext hp]
  exact h1.trans_of_isInteriorPoint
    (Surface.homeomorphPreserves_of_isotopy hG hG0 (fun s => hint (G s)) 1) (hint _)

end FurtherTheorems.FibredClass
