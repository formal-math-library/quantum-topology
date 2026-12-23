/-
The windows passed on a horizontal circle of the band of the meridian.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedPassages

/-!
# No windows are passed on a free circle

The strands of a fractional curve are distinct at every height and repeat every `q` with a full
turn, so a horizontal circle in the band of the meridian meets each residue once a period.  If the
other members of a family and a second family leave it free, a domain of the two families has one
value on going once round, so its edge on the curve passes no window there in sum.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.crossCount_eq_zero_of_circle`: no window is passed.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Manifold3.TunnelFilling
  FloerAnalysis FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
  {A C : Fin (t + 1) → Circle → S} {θ₁ : ℝ}

namespace IsFractionalSystem

variable (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ) (hfam : IsCurveFamily A)
  (hμ : A F.μ = γ) (hfree : ∀ j, j ≠ F.μ → ∀ u r, A j u ≠ F.band F.μ (r, θ₁))
  (hC : IsCurveFamily C) (hθ₁ : |θ₁| < 3 / 4) (hline : ∀ r, F.band F.μ (r, θ₁) ∉ circleSet C)

include D hfam hμ hfree hC hθ₁ hline

/-- **No window is passed on the circle.** -/
theorem crossCount_eq_zero_of_circle {g : S → ℤ}
    (hg : ∀ u ∈ (circleSet A ∪ circleSet C)ᶜ, ∀ v ∈ connectedComponentIn
      (circleSet A ∪ circleSet C)ᶜ u, g v = g u) {s₁ s₂ : ℝ}
    (hjump : ∀ y, (∀ l, γ (Circle.exp y) ∉ range (C l)) → HasJump g γ y (crossCount y s₁ s₂)) :
    crossCount (a₀ - δ₀ * θ₁) ((q : ℝ) * s₁) ((q : ℝ) * s₂) = 0 := by
  classical
  have hq := D.strands.pos
  have hπ := Real.pi_pos
  have hθ1 : |θ₁| < 1 := hθ₁.trans (by norm_num)
  set A₀ : ℝ := (L (-1) θ₁ + L 0 θ₁) / 2 with hA
  set lev : Fin q → ℝ := fun r => L (r : ℕ) θ₁ with hlev
  have hinj : Injective lev := fun r r' e => Fin.ext (by
    exact_mod_cast (D.strands.strictMono θ₁).injective e)
  have hin : ∀ r : Fin q, lev r ∈ Ioo A₀ (A₀ + 2 * π) := fun r => by
    have hm := (D.strands.strictMono θ₁).monotone
    have hs := D.strands.strictMono θ₁ (show (-1 : ℤ) < 0 by omega)
    have h0 := hm (show (0 : ℤ) ≤ (r : ℕ) by omega)
    have h1 := hm (show ((r : ℕ) : ℤ) ≤ -1 + q by omega)
    simp only [D.strands.add_q] at h1
    simp only [hlev, hA]
    constructor <;> linarith
  -- the points of the family on the line
  have hmem : ∀ r, F.band F.μ (r, θ₁) ∈ circleSet A → ∃ l, r = L l θ₁ :=
    fun r h => by
      obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
      rcases eq_or_ne j F.μ with rfl | hj
      · rw [hμ] at hu
        exact (D.curve.band_mem_middle_iff D.strands D.frame D.injective hθ₁.le).1 ⟨u, hu⟩
      · exact absurd hu (hfree j hj u r)
  set f : ℝ → ℤ := fun s => g (F.band F.μ (s, θ₁))
  set J : Fin q → ℤ := fun r =>
    crossCount ((a₀ + strandWindow q N (r : ℕ) * (2 * π) - δ₀ * θ₁) / q) s₁ s₂
  set J' : ℝ → ℤ := Function.extend lev J 0
  have hseg : ∀ u v, A₀ ≤ u → u ≤ v → v ≤ A₀ + 2 * π →
      (∀ e ∈ Finset.univ.image lev, e ∉ Icc u v) → f v = f u := by
    intro u v hu huv hv he
    have hsub : (fun r => F.band F.μ (r, θ₁)) '' Icc u v ⊆
        (circleSet A ∪ circleSet C)ᶜ := by
      rintro _ ⟨r, hr, rfl⟩ hrC
      obtain ⟨l, rfl⟩ := hmem r (hrC.resolve_right (hline r))
      have hqz : (0 : ℤ) < q := by exact_mod_cast hq
      have hr0 := Int.emod_nonneg l hqz.ne'
      have hr1 := Int.emod_lt_of_pos l hqz
      set r₀ : Fin q := ⟨(l % q).toNat, by omega⟩
      have hr₀ : ((r₀ : ℕ) : ℤ) = l % q := Int.toNat_of_nonneg hr0
      have hl : L l θ₁ = lev r₀ + ((l / q : ℤ) : ℝ) * (2 * π) := by
        simp only [hlev]
        rw [← D.strands.add_mul, hr₀,
          show l % q + l / q * q = l by linarith [Int.mul_ediv_add_emod l q]]
      obtain ⟨h1, h2⟩ := hin r₀
      rw [hl] at hr
      have hk0 : (-1 : ℝ) < (l / q : ℤ) := by nlinarith [hr.1]
      have hk1 : ((l / q : ℤ) : ℝ) < 1 := by nlinarith [hr.2]
      have hk0' : (-1 : ℤ) < l / q := by exact_mod_cast hk0
      have hk1' : l / q < 1 := by exact_mod_cast hk1
      rw [show l / q = 0 by omega, Int.cast_zero, zero_mul, add_zero] at hr
      exact he _ (Finset.mem_image_of_mem _ (Finset.mem_univ r₀)) hr
    exact hg _ (hsub (mem_image_of_mem _ (left_mem_Icc.2 huv))) _
      ((isPreconnected_Icc.image _ ((F.isBand F.μ).contMDiff.continuous.comp
        (by fun_prop)).continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ (left_mem_Icc.2 huv)) hsub
          (mem_image_of_mem _ (right_mem_Icc.2 huv)))
  have hcl : IsClosed (circleSet C) := DomainBoundary.isClosed_curves hC
  have key := sub_eq_sum_jumps (f := f) (J := J') (Finset.univ.image lev)
    (A := A₀) (B := A₀ + 2 * π) (by linarith)
    (fun e he => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 he
      exact hin r) hseg
    (fun e he => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 he
      rw [show J' (lev r) = J r from hinj.extend_apply _ _ r]
      have hpt : γ (Circle.exp ((a₀ + strandWindow q N (r : ℕ) * (2 * π) - δ₀ * θ₁) / q)) =
          F.band F.μ (L (r : ℕ) θ₁, θ₁) := D.apply_strandParam _ hθ₁.le
      have hj : HasJump g γ ((a₀ + strandWindow q N (r : ℕ) * (2 * π) - δ₀ * θ₁) / q) (J r) :=
        hjump _ fun l h => hline (L (r : ℕ) θ₁) (mem_iUnion.2 ⟨l, hpt ▸ h⟩)
      refine D.eventually_sub_eq hfam hμ
        ((DomainBoundary.isClosed_curves hfam).union hcl) hg hθ₁ hj ?_
      obtain ⟨V, hV, hpV, hVc⟩ := exists_isOpen_arc hfam F.μ
        ((a₀ + strandWindow q N (r : ℕ) * (2 * π) - δ₀ * θ₁) / q) (A := univ) univ_mem
      rw [hμ, hpt] at hpV
      filter_upwards [hV.mem_nhds hpV, hcl.isOpen_compl.mem_nhds (hline _)] with p hpV' hpc hp
      obtain ⟨j, u, rfl⟩ := mem_iUnion.1 (hp.resolve_right hpc)
      obtain rfl := (hVc j u hpV').1
      exact ⟨u, (congrFun hμ u).symm⟩)
  rw [show f (A₀ + 2 * π) = f A₀ from congrArg g ((F.isBand F.μ).periodic A₀ θ₁), sub_self,
    Finset.sum_image fun r _ r' _ e => hinj e] at key
  rw [← sum_crossCount_windows hq D.strands.coprime]
  refine (Finset.sum_congr rfl fun r _ => ?_).trans key.symm
  rw [show J' (lev r) = J r from hinj.extend_apply _ _ r]
  simp only [J]
  ring_nf

end IsFractionalSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
