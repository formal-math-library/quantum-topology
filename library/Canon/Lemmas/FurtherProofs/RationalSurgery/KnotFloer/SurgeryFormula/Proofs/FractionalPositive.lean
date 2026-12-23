/-
Triangle domains at a fractional family without passage of the cuts, outside the half bands.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.RadialPositive
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalIdentity

/-!
# Selected domains of a fractional family

Let a triangle domain start at the point of the strand `j` at a height of at most a half over a
generator of the knot's diagram, pass the common point of the residue of `j` and not jump across
the curve at one cut.  Then its edge on the curve is the short path between these two points, so
outside the half bands it does not jump across the family: it extends over it, and the extension is
a domain of the knot's diagram seen from the far points.

## Main definitions

* `KnotFloer.SurgeryFormula.IsSelectedDomain`: the domains.

## Main results

* `KnotFloer.SurgeryFormula.IsSelectedDomain.hasJump_family`: the jumps across the curve.
* `KnotFloer.SurgeryFormula.IsSelectedDomain.exists_extension`: the extension.
* `KnotFloer.SurgeryFormula.IsSelectedDomain.isRadialDomain`: its first corner is radial.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Manifold3.TunnelFilling
  FloerAnalysis FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
  FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- An angle passed by a path has a lift between its ends. -/
theorem exists_mem_uIcc_of_crossCount_ne_zero {φ s t : ℝ} (h : crossCount φ s t ≠ 0) :
    ∃ k : ℤ, φ + k * (2 * π) ∈ uIcc s t := by
  have hπ := Real.two_pi_pos
  simp only [crossCount, sub_ne_zero] at h
  have key : ∀ a b : ℝ, ⌊(a - φ) / (2 * π)⌋ < ⌊(b - φ) / (2 * π)⌋ →
      φ + ⌊(b - φ) / (2 * π)⌋ * (2 * π) ∈ Icc a b := fun a b hlt => by
    have h1 := Int.floor_le ((b - φ) / (2 * π))
    have h2 := Int.lt_floor_add_one ((a - φ) / (2 * π))
    have h3 : (⌊(a - φ) / (2 * π)⌋ : ℝ) + 1 ≤ ⌊(b - φ) / (2 * π)⌋ := by exact_mod_cast hlt
    rw [le_div_iff₀ hπ] at h1
    rw [div_lt_iff₀ hπ] at h2
    constructor <;> nlinarith
  rcases lt_or_gt_of_ne h with h' | h'
  · exact ⟨_, Icc_subset_uIcc' (key _ _ h')⟩
  · exact ⟨_, Icc_subset_uIcc (key _ _ h')⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t₀ : ℕ} {T : Knot.Tube K} {φ : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
  {a : ℕ} {x₀ : ℝ}

/-- *A selected domain*: a non-negative triangle domain from the point of the strand `j` at the
height `θ` over the generator `ρ` of the knot through a common point over the residue of `j` to
`v`, without jump across the curve at some cut. -/
structure IsSelectedDomain (F : WindingFrame S (t₀ + 1)) (a₀ δ₀ : ℝ) (q : ℕ) (N : ℤ)
    (L : ℤ → ℝ → ℝ) (γ : Circle → S) (a : ℕ) (x₀ : ℝ) (ρ : Fin (t₀ + 1) → Circle) (j : ℤ) (θ : ℝ)
    (v : SymmetricProductSpace S (t₀ + 1)) (f : S → ℤ) : Prop where
  /-- The generator of the knot. -/
  crossing : IsCrossingTuple (range ∘ F.lower) F.core ρ
  /-- The height is at most a half. -/
  height : |θ| ≤ 1 / 2
  /-- The strand takes the level of the generator there. -/
  level : L j θ = coreLevel F.s₀ (ρ F.μ)
  /-- It is the domain of a triangle through the residue of the strand. -/
  domain : ∃ y ∈ torus (range ∘ fractionalFamily F γ),
    torusParam (fractionalFamily F γ) y F.μ = strandParam a₀ δ₀ q N (q * a + j % q) 0 ∧
    HS.IsTriangleDomain F.lower (fractionalFamily F γ) F.core
      (SymmetricProductSpace.mk fun k => fractionalFamily F γ k
        (update ρ F.μ (strandParam a₀ δ₀ q N j θ) k)) y v f
  /-- It is non-negative on the regions. -/
  nonneg : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F γ))) \
    circleSet F.core, 0 ≤ f u
  /-- It does not jump across the curve at a cut. -/
  no_jump : ∃ i, γ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.lower ∧
    HasJump f γ (cutPosition x₀ q i) 0

namespace IsSelectedDomain

variable [RiemannSurface S] (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ)
  (hx₀ : x₀ ∈ Ioo (a₀ + δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4)))
  {ρ : Fin (t₀ + 1) → Circle} {j : ℤ} {θ : ℝ} {v : SymmetricProductSpace S (t₀ + 1)}
  {f : S → ℤ} (h : IsSelectedDomain F a₀ δ₀ q N L γ a x₀ ρ j θ v f)

include D h

/-- The first corner is on the radii of the generator of the knot. -/
theorem isRadialDomain :
    WindingFrame.IsRadialDomain F (fractionalFamily F γ) ρ v f where
  isCurveFamily := D.isCurveFamily_family
  crosses := D.curve.crosses_lower_family D.strands D.frame D.injective D.gap D.slots D.steep
  domain := by
    obtain ⟨y, -, -, hd⟩ := h.domain
    refine ⟨_, y, fun k => ?_, hd⟩
    rcases eq_or_ne k F.μ with rfl | hk
    · refine ⟨coreLevel F.s₀ (ρ F.μ), θ, h.height, ?_, ?_⟩
      · conv_lhs => rw [← exp_coreLevel F.s₀ (ρ F.μ), F.core_exp]
      · rw [update_self, fractionalFamily_self,
          D.apply_strandParam _ (h.height.trans (by norm_num)), h.level]
    · obtain ⟨s, hs⟩ := Circle.exp_surjective (ρ k)
      refine ⟨s, translateHeight s, (translateHeight_spec.2.2 s).trans (by norm_num), ?_, ?_⟩
      · rw [← hs, F.core_exp]
      · rw [update_of_ne hk, ← hs, fractionalFamily_exp γ hk]

include hx₀

/-- **The jumps across the curve** are those of the short path from the common point. -/
theorem hasJump_family {ψ : ℝ}
    (hψ : γ (Circle.exp ψ) ∉ circleSet F.lower ∪ circleSet F.core) :
    HasJump f γ ψ (crossCount ψ ((a₀ + strandWindow q N (q * a + j % q) * (2 * π)) / q)
      ((a₀ + strandWindow q N (q * a + j % q) * (2 * π) - δ₀ * θ) / q)) := by
  have hq := D.strands.pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hδ := D.frame.pos
  set j₀ := (q : ℤ) * a + j % q
  set w : ℤ := strandWindow q N j₀
  obtain ⟨y, hy, hu, hd⟩ := h.domain
  obtain ⟨s, s₁, hs, hs₁, hjump⟩ := hd.upper
  have hfam := D.isCurveFamily_family
  have hpar : ∀ {p : Fin (t₀ + 1) → ℝ} {τ : Fin (t₀ + 1) → Circle},
      SymmetricProductSpace.mk (fun k => fractionalFamily F γ k (Circle.exp (p k))) =
        SymmetricProductSpace.mk (fun k => fractionalFamily F γ k (τ k)) →
      Circle.exp (p F.μ) = τ F.μ := fun {p τ} e =>
    congrFun ((isClosedEmbedding_mk_curves hfam).injective
      (a₁ := fun k => Circle.exp (p k)) (a₂ := τ) e) F.μ
  have es : Circle.exp (s F.μ) = Circle.exp ((a₀ + w * (2 * π)) / q) := by
    rw [hpar (hs.trans (mk_torusParam hy).symm), hu, strandParam, mul_zero, sub_zero]
  have et : Circle.exp (s₁ F.μ) = Circle.exp ((a₀ + w * (2 * π) - δ₀ * θ) / q) := by
    rw [hpar hs₁, update_self, show j = j₀ + (j / q - a) * q by
      simp only [j₀]; linarith [Int.mul_ediv_add_emod j q], D.strandParam_add_mul, strandParam]
  obtain ⟨i, hiA, hi0⟩ := h.no_jump
  have hiC := D.cut_notMem_core (by simpa using D.mem_period hx₀ (θ := 0) (by norm_num)) i
  have hji := hjump F.μ (cutPosition x₀ q i)
    (by rw [fractionalFamily_self]; exact not_or.2 ⟨hiA, hiC⟩)
  rw [fractionalFamily_self] at hji
  have hshort : crossCount (cutPosition x₀ q i) ((a₀ + w * (2 * π)) / q)
      ((a₀ + w * (2 * π) - δ₀ * θ) / q) = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := exists_mem_uIcc_of_crossCount_ne_zero hne
    obtain ⟨hθ1, hθ2⟩ := abs_le.1 h.height
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ((cutPosition x₀ q i + k * (2 * π)) * q =
        x₀ + m * (2 * π) + w * (2 * π)) :=
      ⟨i + k * q - w, by simp only [cutPosition]; field_simp; push_cast; ring⟩
    have hb : |x₀ + m * (2 * π) - a₀| ≤ δ₀ / 2 := by
      rcases mem_uIcc.1 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [div_le_iff₀ hqr] at h1 <;> rw [le_div_iff₀ hqr] at h2 <;>
          exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    have hlo : (-1 : ℝ) < m := by nlinarith [hx₀.2, Real.pi_pos]
    have hhi : (m : ℝ) < 0 := by nlinarith [hx₀.1, Real.pi_pos]
    have : -1 < m := by exact_mod_cast hlo
    have : m < 0 := by exact_mod_cast hhi
    omega
  have hj := hjump F.μ ψ (by rw [fractionalFamily_self]; exact hψ)
  rw [fractionalFamily_self] at hj
  rw [← HS.crossCount_eq_of_eq_zero es et hshort (hji.unique hi0) ψ]
  exact hj

/-- **Extension over the family.** -/
theorem exists_extension :
    ∃ g, WindingFrame.IsOutsideExtension F (fractionalFamily F γ) f g := by
  obtain ⟨y, -, -, hd⟩ := h.domain
  have hq := D.strands.pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hδ := D.frame.pos
  refine F.exists_extension_of_noJump D.isCurveFamily_family hd h.nonneg fun u hu huB => ?_
  obtain ⟨k, z, rfl⟩ := mem_iUnion.1 huB
  rcases eq_or_ne k F.μ with rfl | hk
  · obtain ⟨ψ, rfl⟩ := Circle.exp_surjective z
    refine ⟨F.μ, ψ, rfl, ?_⟩
    rw [fractionalFamily_self] at hu ⊢
    convert h.hasJump_family D hx₀ hu.1.2 using 1
    refine (by_contra fun hne => hu.2 ?_ : (0 : ℤ) = _)
    obtain ⟨l, hl⟩ := exists_mem_uIcc_of_crossCount_ne_zero (Ne.symm hne)
    set j₀ := (q : ℤ) * a + j % q
    set w : ℤ := strandWindow q N j₀
    set θ' : ℝ := (a₀ + w * (2 * π) - q * (ψ + l * (2 * π))) / δ₀ with hθ'
    obtain ⟨hθ1, hθ2⟩ := abs_le.1 h.height
    have hθ'le : |θ'| ≤ 1 / 2 := by
      rw [hθ', abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
      rcases mem_uIcc.1 hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [div_le_iff₀ hqr] at h1 <;> rw [le_div_iff₀ hqr] at h2 <;>
          exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hz : Circle.exp ψ = strandParam a₀ δ₀ q N j₀ θ' := by
      rw [strandParam, show (a₀ + w * (2 * π) - δ₀ * θ') / q = ψ + l * (2 * π) by
        rw [hθ']; field_simp; ring, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    rw [hz, D.apply_strandParam _ (hθ'le.trans (by norm_num)),
      F.band_mem_halfBands_iff (hθ'le.trans_lt (by norm_num))]
    exact hθ'le
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine absurd ?_ hu.2
    rw [fractionalFamily_exp γ hk,
      F.band_mem_halfBands_iff ((translateHeight_spec.2.2 s).trans_lt (by norm_num))]
    exact (translateHeight_spec.2.2 s).trans (by norm_num)

end IsSelectedDomain

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
