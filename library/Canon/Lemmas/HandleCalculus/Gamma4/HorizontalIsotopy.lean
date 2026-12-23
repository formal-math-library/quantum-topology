/-
A family of functions on ℂ × ℝ whose zeros are horizontally regular is followed by an isotopy
which preserves every level.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.SignFlow
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Complex.Basic

/-!
# Level-preserving isotopies following a family of functions

Let `Ψ (s, ·)` be functions on `ℂ × ℝ` whose zeros over a closed set `S` of levels lie, for
`s ∈ [0, 1]`, in a compact set, and are either horizontally regular or stationary in `s`. Then a
compactly supported isotopy that preserves every level follows their signs over `S`.

## Main result

* `HandleCalculus.Gamma4.exists_horizontal_isotopy`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace HandleCalculus.Gamma4

/-- The derivative of a family in time. -/
def timePartial (Ψ : ℝ × (ℂ × ℝ) → ℝ) (q : ℝ × (ℂ × ℝ)) : ℝ := fderiv ℝ Ψ q (1, 0)

/-- The first horizontal partial derivative. -/
def horizPartial (Ψ : ℝ × (ℂ × ℝ) → ℝ) (q : ℝ × (ℂ × ℝ)) : ℝ := fderiv ℝ Ψ q (0, (1, 0))

/-- The second horizontal partial derivative. -/
def horizPartial' (Ψ : ℝ × (ℂ × ℝ) → ℝ) (q : ℝ × (ℂ × ℝ)) : ℝ :=
  fderiv ℝ Ψ q (0, (Complex.I, 0))

/-- The squared length of the horizontal gradient. -/
def horizSq (Ψ : ℝ × (ℂ × ℝ) → ℝ) (q : ℝ × (ℂ × ℝ)) : ℝ :=
  horizPartial Ψ q ^ 2 + horizPartial' Ψ q ^ 2

/-- **A family with horizontally regular zeros is carried along by a level-preserving isotopy.** -/
theorem exists_horizontal_isotopy {Ψ : ℝ × (ℂ × ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {S : Set ℝ}
    (hS : IsClosed S) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hout : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, p.2 ∈ S → Ψ (s, p) = 0 → p ∈ K)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, p.2 ∈ S → Ψ (s, p) = 0 →
      horizSq Ψ (s, p) ≠ 0 ∨ ∀ᶠ q in 𝓝 (s, p), timePartial Ψ q = 0) :
    ∃ θ θi : ℝ → ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => θ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => θi q.1 q.2) ∧ (∀ s p, θi s (θ s p) = p) ∧
      (∀ s p, θ s (θi s p) = p) ∧ (∀ p, θ 0 p = p) ∧ (∀ s p, (θ s p).2 = p.2) ∧
      (∃ L, IsCompact L ∧ ∀ s, ∀ p ∉ L, θ s p = p) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, p.2 ∈ S →
        (Ψ (0, p) = 0 ↔ Ψ (s, θ s p) = 0) ∧ (Ψ (0, p) < 0 ↔ Ψ (s, θ s p) < 0) := by
  set d := fderiv ℝ Ψ
  have hd : ContDiff ℝ ∞ d := hΨ.fderiv_right (by simp)
  have hd1 : ∀ v, ContDiff ℝ ∞ fun q => d q v := fun v => hd.clm_apply contDiff_const
  set W₁ : Set (ℝ × (ℂ × ℝ)) := {q | horizSq Ψ q ≠ 0}
  have hsq : ContDiff ℝ ∞ (horizSq Ψ) :=
    ((hd1 _).pow 2).add ((hd1 _).pow 2)
  have hW₁ : IsOpen W₁ := isOpen_ne_fun hsq.continuous continuous_const
  set W₀ : Set (ℝ × (ℂ × ℝ)) := interior {q | timePartial Ψ q = 0}
  set Z : Set (ℝ × (ℂ × ℝ)) := ((Icc (0 : ℝ) 1 ×ˢ K) ∩ {q | q.2.2 ∈ S ∧ Ψ q = 0}) \ W₀
  have hZ : IsCompact Z := (((isCompact_Icc.prod hK).inter_right
    ((hS.preimage (continuous_snd.comp continuous_snd)).inter
      (isClosed_eq hΨ.continuous continuous_const))).diff isOpen_interior)
  have hZW : Z ⊆ W₁ := fun q hq => (hreg q.1 hq.1.1.1 q.2 hq.1.2.1 hq.1.2.2).resolve_right
    fun h => hq.2 (mem_interior_iff_mem_nhds.2 h)
  obtain ⟨η, hη, -, hη1, C, hC, hCW, hη0⟩ := Manifold.exists_contDiff_eq_one_near hZ hW₁ hZW
  let w : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun q => (-(η q * timePartial Ψ q / horizSq Ψ q)) •
    (horizPartial Ψ q • ((1, 0) : ℂ × ℝ) + horizPartial' Ψ q • (Complex.I, 0))
  have hcoef : ContDiff ℝ ∞ fun q => η q * timePartial Ψ q / horizSq Ψ q := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : horizSq Ψ q = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hCW h hq] with r hr
      simp [hη0 r hr]
    · exact ((hη.mul (hd1 _)).contDiffAt).div hsq.contDiffAt hq
  have hw : ContDiff ℝ ∞ w :=
    hcoef.neg.smul (((hd1 _).smul contDiff_const).add ((hd1 _).smul contDiff_const))
  have hwc : HasCompactSupport w := HasCompactSupport.intro hC fun q hq => by simp [w, hη0 q hq]
  obtain ⟨θ, θi, hθ, hθi, hl, hr, h0, -, hlin, hfix, hsign⟩ := exists_isotopy_keeping_sign hw hwc
  have hlev : ∀ s p, (θ s p).2 = p.2 :=
    hlin (ContinuousLinearMap.snd ℝ ℂ ℝ) fun q => by simp [w]
  refine ⟨θ, θi, hθ, hθi, hl, hr, h0, hlev, ⟨Prod.snd '' C, hC.image continuous_snd,
    fun s p hp => hfix p (fun u => by simp [w, hη0 (u, p) fun h => hp ⟨_, h, rfl⟩]) s⟩,
    fun s hs p hp => ?_⟩
  suffices hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, p.2 ∈ S → Ψ (s, p) = 0 →
      ∀ᶠ q in 𝓝 (s, p), fderiv ℝ Ψ q (1, w q) = 0 by
    simpa [h0] using hsign Ψ (hΨ.differentiable (by simp)) {p | p.2 ∈ S}
      (fun s p hp => by simpa [hlev] using hp) 0 1 hz 0 ⟨le_rfl, zero_le_one⟩ s hs p hp
  clear hs hp s p
  intro s hs p hp hz
  have key : ∀ q, fderiv ℝ Ψ q (1, w q) =
      timePartial Ψ q - η q * timePartial Ψ q / horizSq Ψ q * horizSq Ψ q := fun q => by
    have e : ((1 : ℝ), w q) = (1, 0) + (-(η q * timePartial Ψ q / horizSq Ψ q)) •
        (horizPartial Ψ q • ((0 : ℝ), ((1 : ℂ), (0 : ℝ))) +
          horizPartial' Ψ q • ((0 : ℝ), (Complex.I, (0 : ℝ)))) := by
      ext <;> simp [w]
    rw [e]
    simp only [map_add, map_smul, smul_eq_mul, timePartial, horizSq, horizPartial, horizPartial']
    ring
  by_cases hq : (s, p) ∈ W₀
  · filter_upwards [mem_interior_iff_mem_nhds.1 hq] with r hr
    simp [key, show timePartial Ψ r = 0 from hr]
  · have hqZ : (s, p) ∈ Z := ⟨⟨⟨hs, hout s hs p hp hz⟩, hp, hz⟩, hq⟩
    filter_upwards [hη1.filter_mono (nhds_le_nhdsSet hqZ), hW₁.mem_nhds (hZW hqZ)] with r h1 h2
    rw [key, h1, one_mul, div_mul_cancel₀ _ h2, sub_self]

end HandleCalculus.Gamma4
