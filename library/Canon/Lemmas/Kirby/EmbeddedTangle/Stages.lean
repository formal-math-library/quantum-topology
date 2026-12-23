/-
Motions of the levels of Kirby tangles in the cube.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Heights
import Canon.Lemmas.FurtherNotions.KirbySteps.BoxMotion

/-!
# Motions of the levels of Kirby tangles

At every height a Kirby tangle in the cube is moved by a stage of one motion of the rectangle, and
then the heights change.  If nothing moves near the bottom and the top, the result is isotopic to
the first Kirby tangle.

## Main results

* `Kirby.CubeTangle.isIsotopic_of_stages`: motions of the levels.
-/

open Function Manifold Set TangleB FurtherNotions.KirbySteps
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ} {K K' : CubeTangle X Y} {φ : ℝ → ℝ × ℝ → ℝ × ℝ} {a b ψ : ℝ → ℝ}

/-- **Motions of the levels.**  The points of `K` arise from the points of `V` by the stages `a` of
a motion of the rectangle, those of `K'` by the stages `b` and a change `ψ` of the heights. -/
theorem isIsotopic_of_stages (hφ : IsSupportedFamily (Ioo 0 1 ×ˢ Ioo (-1) 1) φ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hψ : IsIncrDiffeo ψ) {δ : ℝ} (hδ : 0 < δ)
    (hfix : ∀ z ∉ Icc δ (1 - δ), a z = b z ∧ ψ z = z) {V : Set (ℝ × ℝ × ℝ)}
    (hu : K.undotted = boxMotion φ a '' V)
    (hu' : K'.undotted = (fun v => ((boxMotion φ b v).1, (boxMotion φ b v).2.1, ψ v.2.2)) '' V)
    (hd : ∀ Δ ∈ K.disks, ∀ p ∈ Δ, a p.2.2 = 0)
    (hd' : K'.disks =
      ((fun v => ((boxMotion φ b v).1, (boxMotion φ b v).2.1, ψ v.2.2)) '' ·) '' K.disks)
    (hv : ∀ v ∈ V, ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      fderiv ℝ (boxMotion φ a) v (0, -1, 0) = α • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ∧
        fderiv ℝ (boxMotion φ b) v (0, -1, 0) = β • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) :
    K.IsIsotopic K' := by
  obtain ⟨φ', hφ', hinv⟩ := hφ.exists_inverse
  let g : ℝ → ℝ → ℝ := fun s z => z + s * (ψ z - z)
  let D : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s p => (p.1, p.2.1, g s p.2.2)
  let σ : ℝ → ℝ → ℝ := fun s z => a z + s * (b z - a z)
  let f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s p => D s (boxMotion φ (σ s) (boxMotion φ' a p))
  have hσ : ∀ s, ContDiff ℝ ∞ (σ s) := fun s => ha.add (contDiff_const.mul (hb.sub ha))
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, IsIncrDiffeo (g s) := fun s hs => hψ.lerp_id hs.1 hs.2
  have hback : ∀ p, boxMotion φ' a (boxMotion φ a p) = p ∧ boxMotion φ a (boxMotion φ' a p) = p :=
    fun p => by
      have h := hinv (a p.2.2) (p.1, p.2.1)
      exact ⟨Prod.ext (Prod.ext_iff.1 h.1).1 (Prod.ext (Prod.ext_iff.1 h.1).2 rfl),
        Prod.ext (Prod.ext_iff.1 h.2).1 (Prod.ext (Prod.ext_iff.1 h.2).2 rfl)⟩
  have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.2 := contDiff_snd.snd.snd
  have hq : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ =>
      φ (σ q.1 q.2.2.2) (φ' (a q.2.2.2) (q.2.1, q.2.2.1)) :=
    hφ.1.comp (((ha.comp hz).add (contDiff_fst.mul ((hb.comp hz).sub (ha.comp hz)))).prodMk
      (hφ'.1.comp ((ha.comp hz).prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst))))
  have hf : ContDiff ℝ ∞ (uncurry f) :=
    hq.fst.prodMk (hq.snd.prodMk (hz.add (contDiff_fst.mul ((hψ.contDiff.comp hz).sub hz))))
  have hfs : ∀ s, ContDiff ℝ ∞ (f s) := fun s => hf.comp (contDiff_const.prodMk contDiff_id)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the family has a smooth left inverse
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∃ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Ψ ∧
      LeftInverse Ψ (f s) := fun s hs => by
    obtain ⟨Ψ, hΨ, h⟩ := exists_inverse_boxMotion hφ (hσ s)
    obtain ⟨Ψ', hΨ', h'⟩ := exists_inverse_boxMotion hφ' ha
    refine ⟨fun p => Ψ' (Ψ (p.1, p.2.1, invFun (g s) p.2.2)), hΨ'.comp (hΨ.comp
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        ((hg s hs).invFun.contDiff.comp contDiff_snd.snd)))), fun p => ?_⟩
    simp only [f, D, (hg s hs).invFun_apply, Prod.mk.eta, h _, h' _]
  have h1 : ∀ v, f 1 (boxMotion φ a v) = ((boxMotion φ b v).1, (boxMotion φ b v).2.1, ψ v.2.2) := by
    intro v
    have e1 : σ 1 = b := funext fun z => by simp [σ]
    have e2 : g 1 v.2.2 = ψ v.2.2 := by simp [g]
    simp only [f, D, (hback v).1, e1]
    exact Prod.ext rfl (Prod.ext rfl e2)
  refine isIsotopic_of_family hf (fun p => ?_) hδ (fun s p hp => ?_) (fun s hs => ?_)
    (fun s hs p _ => ?_) (fun s hs p hp => ?_) ?_ ?_ fun p hp => ?_
  · have e : σ 0 = a := funext fun z => by simp [σ]
    simp [f, D, g, e, (hback p).2]
  · obtain ⟨h2, h3⟩ := hfix _ hp
    have e1 : σ s p.2.2 = a p.2.2 := by simp [σ, h2]
    have e2 : g s p.2.2 = p.2.2 := by simp [g, h3]
    show ((φ (σ s p.2.2) (φ' (a p.2.2) (p.1, p.2.1))).1,
      (φ (σ s p.2.2) (φ' (a p.2.2) (p.1, p.2.1))).2, g s p.2.2) = p
    rw [e1, e2, (hinv _ _).2]
  · obtain ⟨Ψ, -, h⟩ := hinj s hs
    exact h.injective.injOn
  · obtain ⟨Ψ, hΨ, h⟩ := hinj s hs
    have e : (fderiv ℝ Ψ (f s p)).comp (fderiv ℝ (f s) p) = .id ℝ _ := by
      rw [← fderiv_comp p (hΨ.differentiable hn _)
        ((hfs s).differentiable hn p), h.comp_eq_id, fderiv_id]
    have hi : Injective (fderiv ℝ (f s) p) :=
      LeftInverse.injective (g := fderiv ℝ Ψ (f s p)) fun v => DFunLike.congr_fun e v
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  · obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hp
    have h8 : φ (σ s p.2.2) (φ' (a p.2.2) (p.1, p.2.1)) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
      hφ.mapsTo _ (hφ'.mapsTo _ ⟨⟨h2, h3⟩, h4, h5⟩)
    have h9 := (hg s hs).strictMono h6
    have h10 := (hg s hs).strictMono h7
    have e0 : ψ 0 = 0 := (hfix 0 fun h => hδ.not_ge h.1).2
    have e1 : ψ 1 = 1 := (hfix 1 fun h => by linarith [h.2]).2
    simp only [g, e0, e1, sub_self, mul_zero, add_zero] at h9 h10
    exact ⟨h8.1.1, h8.1.2, h8.2.1, h8.2.2, h9, h10⟩
  · rw [hu', hu, image_image]
    exact image_congr fun v _ => (h1 v).symm
  · rw [hd']
    refine image_congr fun Δ hΔ => image_congr fun p hp => ?_
    rw [← h1, boxMotion_of_eq]
    rw [hd Δ hΔ p hp, hφ.2.1]
  · rw [hu] at hp
    obtain ⟨v, hvV, rfl⟩ := hp
    obtain ⟨α, β, hα, hβ, h2, h3⟩ := hv v hvV
    refine ⟨α⁻¹ * β, by positivity, ?_⟩
    have h4 := ((contDiff_boxMotion hφ.1 hb).differentiable hn v).hasFDerivAt
    have h5 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2) (.snd ℝ ℝ (ℝ × ℝ)) v := hasFDerivAt_snd
    have h6 := h4.fst.prodMk (h4.snd.fst.prodMk
      ((hψ.hasDerivAt v.2.2).comp_hasFDerivAt v h5.snd))
    have h7 := (((hfs 1).differentiable hn _).hasFDerivAt.comp v
      ((contDiff_boxMotion hφ.1 ha).differentiable hn v).hasFDerivAt)
    have h8 := DFunLike.congr_fun
      ((h7.congr_of_eventuallyEq (.of_forall fun v => (h1 v).symm)).unique h6) (0, -1, 0)
    have h9 : fderiv ℝ (f 1) (boxMotion φ a v) (α • (0, -1, 0)) = β • (0, -1, 0) := by
      simpa [h2, h3] using h8
    rw [map_smul] at h9
    rw [mul_smul, ← h9, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]

end Kirby.CubeTangle

end
