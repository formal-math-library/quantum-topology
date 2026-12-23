import Canon.Bridge.Proofs.Sutured.PieceBridge.DoubleLevel
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.Lemmas.Links2.Proofs.Sutured.LevelSurface
import Canon.Lemmas.Links2.Proofs.TautSlab.Levels
import Canon.Lemmas.Links2.Proofs.TautSlab.Surface
import Canon.Lemmas.Surface.ChiMinusParts

/-!
# Copies of thin slabs

A thin slab off the level one of a map to the circle has a copy that is an official sutured
manifold without annuli and tori. The set `R(γ)` is the whole boundary and consists of two copies of
the level.

## Main definitions

* `Published2.Links.TautSlab.IsSlabCopy`

## Main results

* `Published2.Links.TautSlab.IsSlabCopy.mem_rPlus_iff`,
  `Published2.Links.TautSlab.IsSlabCopy.mem_rMinus_iff`
* `Published2.Links.TautSlab.IsSlabCopy.exists_hasChiMinus`
* `Published2.Links.TautSlab.exists_isSlabCopy`
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace Published2.Links.TautSlab

open Canon.Sutured Published2.Links.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {φ : N → ℂ} {δ : ℝ} {e : M → N}

/-- The sutured manifold `γ` is a copy of the slab of width `δ` off the level one of `φ`. The part
`R₊` consists of the points where the imaginary part is negative. -/
abbrev IsSlabCopy (γ : _root_.Sutured.SuturedManifold o) (o₀ : Manifold.Orientation (𝓡 3) N)
    (φ : N → ℂ) (δ : ℝ) (e : M → N) : Prop :=
  γ.IsSideCopy o₀ (fun y => Complex.normSq (φ y - 1) - δ) (fun y => -(φ y).im) e

namespace IsSlabCopy

/-- The boundary of a copy of a slab. -/
theorem mem_boundary_iff (hc : IsSlabCopy γ o₀ φ δ e) (x : M) :
    x ∈ (𝓡∂ 3).boundary M ↔ Complex.normSq (φ (e x) - 1) = δ :=
  (Sutured.mem_boundary_iff hc x).trans sub_eq_zero

/-- A copy of a thin slab has no annuli. -/
theorem isEmpty_annuli (hc : IsSlabCopy γ o₀ φ δ e) (hφ : ∀ y, ‖φ y‖ = 1) (h0 : 0 < δ)
    (h1 : δ ≤ 1) : IsEmpty (Fin γ.numAnnuli) := ⟨fun i => by
  obtain ⟨η, -, hη, -⟩ := hc.exists_width
  have h := hη i 1 0 (by norm_num)
  rw [mul_zero, neg_eq_zero] at h
  exact im_ne_zero (hφ _) ((hc.mem_boundary_iff _).1 (γ.collar_subset i (mem_range_self (1, 0)))) h0
    h1 h⟩

/-- The part `R₊` of a copy of a thin slab. -/
theorem mem_rPlus_iff (hc : IsSlabCopy γ o₀ φ δ e) (hφ : ∀ y, ‖φ y‖ = 1) (h0 : 0 < δ)
    (h1 : δ ≤ 1) (x : M) :
    x ∈ γ.rPlus ↔ Complex.normSq (φ (e x) - 1) = δ ∧ (φ (e x)).im < 0 := by
  have := hc.isEmpty_annuli hφ h0 h1
  obtain ⟨η, hη, -, hP, hm⟩ := hc.exists_width
  rw [← hc.mem_boundary_iff]
  refine ⟨fun h => ⟨γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl h))), by
    linarith [hP x h, hη.1]⟩, fun ⟨hb, hi⟩ => ?_⟩
  rw [γ.boundary_eq, hc.tori_eq, union_empty, iUnion_of_empty, union_empty] at hb
  exact hb.resolve_right fun h => by linarith [hm x h, hη.1]

/-- The part `R₋` of a copy of a thin slab. -/
theorem mem_rMinus_iff (hc : IsSlabCopy γ o₀ φ δ e) (hφ : ∀ y, ‖φ y‖ = 1) (h0 : 0 < δ)
    (h1 : δ ≤ 1) (x : M) :
    x ∈ γ.rMinus ↔ Complex.normSq (φ (e x) - 1) = δ ∧ 0 < (φ (e x)).im := by
  have := hc.isEmpty_annuli hφ h0 h1
  obtain ⟨η, hη, -, hP, hm⟩ := hc.exists_width
  rw [← hc.mem_boundary_iff]
  refine ⟨fun h => ⟨γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr h))), by
    linarith [hm x h, hη.1]⟩, fun ⟨hb, hi⟩ => ?_⟩
  rw [γ.boundary_eq, hc.tori_eq, union_empty, iUnion_of_empty, union_empty] at hb
  exact hb.resolve_left fun h => by linarith [hP x h, hη.1]

/-- The set `R(γ)` of a copy of a thin slab is the whole boundary. -/
theorem surfaceR_eq (hc : IsSlabCopy γ o₀ φ δ e) (hφ : ∀ y, ‖φ y‖ = 1) (h0 : 0 < δ)
    (h1 : δ ≤ 1) : γ.surfaceR = (𝓡∂ 3).boundary M := by
  have := hc.isEmpty_annuli hφ h0 h1
  rw [γ.boundary_eq, hc.tori_eq, union_empty, iUnion_of_empty, union_empty]
  rfl

/-- A set in the slab and its copy. -/
def homeomorph (hc : IsSlabCopy γ o₀ φ δ e) {A : Set N}
    (hA : ∀ y ∈ A, δ ≤ Complex.normSq (φ y - 1)) : ↥(e ⁻¹' A) ≃ₜ A :=
  (hc.isEmbedding.homeomorphImage _).trans <| Homeomorph.setCongr <| image_preimage_eq_of_subset
    fun y hy => hc.range_eq.superset (sub_nonneg.2 (hA y hy))

/-- The set `R(γ)` of a copy of a thin slab consists of two copies of the level. -/
theorem nonempty_homeomorph (hc : IsSlabCopy γ o₀ φ δ e) (hφ : ∀ y, ‖φ y‖ = 1) (hδ : IsThin φ δ) :
    Nonempty (γ.surfaceR ≃ₜ ↥{y | φ y = 1} × Bool) := by
  obtain ⟨k, -⟩ := hδ.exists_homeomorph
  have hR : γ.surfaceR = e ⁻¹' {y | Complex.normSq (φ y - 1) = δ} := by
    rw [hc.surfaceR_eq hφ hδ.pos hδ.lt_one.le]
    exact ext hc.mem_boundary_iff
  exact ⟨(Homeomorph.setCongr hR).trans ((hc.homeomorph fun y hy => hy.ge).trans k.symm)⟩

/-- The complexity of `R(γ)` is twice that of the level. -/
theorem hasChiMinus_surfaceR (hc : IsSlabCopy γ o₀ φ δ e) (hφ : ∀ y, ‖φ y‖ = 1) (hδ : IsThin φ δ)
    {a : ℕ} (ha : Surface.HasChiMinus ↥{y | φ y = 1} a) :
    Surface.HasChiMinus γ.surfaceR (2 * a) := by
  obtain ⟨k⟩ := hc.nonempty_homeomorph hφ hδ
  exact ha.prod_bool.of_homeomorph k.symm

/-- **The complexity of the level.** If a wider slab is thin too, the level is a surface with a
complexity. -/
theorem exists_hasChiMinus (hc : IsSlabCopy γ o₀ φ δ e) (hδ : IsThin φ δ) {ε : ℝ} (hε : IsThin φ ε)
    (hδε : δ < ε) : ∃ a, Surface.HasChiMinus ↥{y | φ y = 1} a := by
  obtain ⟨k, -⟩ := hε.exists_homeomorph
  let G : M → ℝ := fun x => Complex.normSq (φ (e x) - 1) - ε
  have hG : _root_.Sutured.NotTaut.IsRegularHeight G := by
    refine ⟨hε.isCompactSide.contMDiff.comp hc.contMDiff, fun x hx => ?_⟩
    refine exists_mfderiv_comp_ne_zero hc hδ.isCompactSide
      ((hε.isCompactSide.contMDiff _).mdifferentiableAt (by simp)) (hε.isCompactSide.regular _ hx)
      fun h => ?_
    have h1 : Complex.normSq (φ (e x) - 1) - ε = 0 := hx
    have h2 : Complex.normSq (φ (e x) - 1) - δ = 0 := h
    linarith
  obtain ⟨c, hcG⟩ := hG.exists_hasChiMinus o
  have hGe : G ⁻¹' {0} = e ⁻¹' {y | Complex.normSq (φ y - 1) = ε} := ext fun x => sub_eq_zero
  have hk : Surface.HasChiMinus (↥{y | φ y = 1} × Bool) c := hcG.of_homeomorph
    ((Homeomorph.setCongr hGe).trans ((hc.homeomorph fun y hy => hδε.le.trans_eq
      (show Complex.normSq (φ y - 1) = ε from hy).symm).trans k.symm))
  obtain ⟨a, b, ha, -⟩ := hk.exists_parts
    (A := Prod.snd ⁻¹' {true}) (B := Prod.snd ⁻¹' {false})
    ((isClopen_discrete _).preimage continuous_snd) ((isClopen_discrete _).preimage continuous_snd)
    (Disjoint.preimage _ (by simp))
  exact ⟨a, ha.of_homeomorph
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, true), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.2.symm)
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩

end IsSlabCopy

/-- Every thin slab has a copy. -/
theorem exists_isSlabCopy [T2Space N] [SigmaCompactSpace N] (o₀ : Manifold.Orientation (𝓡 3) N)
    (hφ : IsCircleSheet φ) (hδ : IsThin φ δ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : _root_.Sutured.SuturedManifold o) (e : M → N),
      IsSlabCopy γ o₀ φ δ e := by
  have hs : 0 < δ - δ ^ 2 / 4 := by nlinarith [hδ.pos, hδ.lt_one]
  have hs1 : √(δ - δ ^ 2 / 4) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [hδ.lt_one])
  obtain ⟨k, hk, hks⟩ := exists_between (Real.sqrt_pos.2 hs)
  obtain ⟨M, _, _, _, _, _, o, γ, e, he⟩ := _root_.Sutured.exists_sideCopy o₀
    (s := fun y => k⁻¹ * -(φ y).im) hδ.isCompactSide
    (contMDiff_const.mul (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff).neg) fun y hy h => by
      have h1 := (re_eq_and_im_sq (hφ.norm_eq_one y) (sub_eq_zero.1 hy)).2
      rw [abs_mul, abs_neg, ← Real.sqrt_sq_eq_abs (φ y).im, h1, abs_of_pos (inv_pos.2 hk),
        inv_mul_le_iff₀ hk, mul_one] at h
      exact absurd hks h.not_gt
  obtain ⟨η, hη, hA, hP, hm⟩ := he.exists_width
  refine ⟨M, _, _, _, _, _, o, γ, e, { he with exists_width := ⟨k * η,
    ⟨mul_pos hk hη.1, mul_le_one₀ (hks.le.trans hs1) hη.1.le hη.2⟩, fun i z t ht => ?_,
      fun x hx => ?_, fun x hx => ?_⟩ }⟩
  · rw [mul_assoc, ← hA i z t ht, mul_inv_cancel_left₀ hk.ne']
  · exact (le_inv_mul_iff₀ hk).1 (hP x hx)
  · have := hm x hx
    rw [inv_mul_le_iff₀ hk] at this
    linarith

end Published2.Links.TautSlab
