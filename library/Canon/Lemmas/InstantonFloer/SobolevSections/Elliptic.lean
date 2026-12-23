/-
The weighted Sobolev space of sections over the cylinder on the 3-sphere is the domain of the
closure of every elliptic operator of first order.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.ClosedGradient
import Canon.Lemmas.InstantonFloer.SobolevSections.Complete

/-!
# The Sobolev space is the domain of the closure

The Sobolev space `exp(-ε t) L²₁` is the completion of the smooth sections with compact support in
the norm of a section and its covariant derivative.  An operator on these sections is elliptic of
first order when its values and the covariant derivative bound each other up to the section itself.
Then the closure of the operator in `exp(-ε t) L²` is defined on the Sobolev space, and it is the
extension by continuity.

## Main definitions

* `SingularInstanton.SobolevData.sobolevSpace`: the space `exp(-ε t) L²₁`.
* `SingularInstanton.SobolevData.IsElliptic`: the elliptic operators of first order.

## Main results

* `SingularInstanton.SobolevData.IsElliptic.domain_eq`: **the domain of the closure** is
  `exp(-ε t) L²₁`.
* `SingularInstanton.SobolevData.IsElliptic.tendsto_extend`: **the closure** is the extension by
  continuity.
* `SingularInstanton.SobolevData.IsElliptic.eq_zero_of_isImage_zero`: for a Riemannian metric on an
  open part the operator is closable.
-/

open scoped ENNReal NNReal Quaternion Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

/-- Passing to the class respects differences of measurable paths. -/
theorem toClass_sub {u w : PairPath} (hu : AEStronglyMeasurable (valueAt u) cylinderMeasure)
    (hw : AEStronglyMeasurable (valueAt w) cylinderMeasure) :
    toClass (u - w) = toClass u - toClass w := by
  have h := toClass_add_smul hu hw (-1)
  rwa [show u + (-1 : ℝ) • w = u - w by module,
    show toClass u + (-1 : ℝ) • toClass w = toClass u - toClass w by module] at h

namespace SobolevData

variable (S : SobolevData) {N : PairPath → ℝ → ℍ[ℝ] → ℝ} (G : Gram4) (A : PairPath) (ε : ℝ)

/-- The smooth sections `φ n` with compact support tend to the section `u` in `exp(-ε t) L²₁`, for
the metric `G` and the connection `A`: they tend to it in `exp(-ε t) L²`, and their covariant
derivatives form a Cauchy sequence there. -/
structure TendsToSobolev (φ : ℕ → PairPath) (u : SectionClass) : Prop where
  mem_testSections (n : ℕ) : φ n ∈ S.testSections
  tendsto_normSq : Tendsto (fun n => S.normSq S.norm ε (toClass (φ n) - u)) atTop (𝓝 0)
  tendsto_gradientEnergy :
    Tendsto (fun n : ℕ × ℕ => S.gradientEnergy G A ε (φ n.1 - φ n.2)) atTop (𝓝 0)

/-- The Sobolev space `exp(-ε t) L²₁`: the completion of the smooth sections with compact support in
the norm with the square `∫ exp(2 ε t) (|φ|² + |∇φ|²)`, for the metric `G` and the connection `A`.
Its elements are the sections in `exp(-ε t) L²` which are limits of such sections. -/
def sobolevSpace : Set SectionClass :=
  {u | u ∈ S.squareIntegrable S.norm ε ∧ ∃ φ, S.TendsToSobolev G A ε φ u}

/-- The operator `D` is elliptic of first order for the weight `ε`: on smooth sections `φ` with
compact support it is additive, with values in `exp(-ε t) L²`, and there is one constant with which
the norms of `D φ` and of the covariant derivative of `φ` bound each other, up to that of `φ`. -/
structure IsElliptic (D : PairPath → PairPath) : Prop where
  toClass_sub {φ ψ : PairPath} : φ ∈ S.testSections → ψ ∈ S.testSections →
    toClass (D (φ - ψ)) = toClass (D φ) - toClass (D ψ)
  toClass_mem {φ : PairPath} : φ ∈ S.testSections → toClass (D φ) ∈ S.values ε
  exists_le : ∃ C : ℝ≥0, ∀ φ ∈ S.testSections,
    S.normSq S.valueNorm ε (toClass (D φ)) ≤
        C * (S.normSq S.norm ε (toClass φ) + S.gradientEnergy G A ε φ) ∧
      S.gradientEnergy G A ε φ ≤
        C * (S.normSq S.norm ε (toClass φ) + S.normSq S.valueNorm ε (toClass (D φ)))

variable {S G A ε}

/-- Differences of smooth sections with compact support. -/
theorem sub_mem_testSections {φ ψ : PairPath} (hφ : φ ∈ S.testSections) (hψ : ψ ∈ S.testSections) :
    φ - ψ ∈ S.testSections := by
  have h := add_smul_mem_testSections hφ hψ (-1)
  rwa [show φ + (-1 : ℝ) • ψ = φ - ψ by module] at h

private theorem tendsto_zero_of_le {α : Type*} {l : Filter α} {f g k : α → ℝ≥0∞} {C : ℝ≥0}
    (h : ∀ n, f n ≤ C * (g n + k n)) (hg : Tendsto g l (𝓝 0)) (hk : Tendsto k l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) h
  simpa using ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (hg.add hk) (Or.inr ENNReal.coe_ne_top)

namespace IsQuadratic

variable (h : S.IsQuadratic N)
include h

/-- The square of the norm of a difference. -/
theorem normSq_sub_le {u w : SectionClass} (hu : S.IsSupported u) (hw : S.IsSupported w) (ε : ℝ) :
    S.normSq N ε (u - w) ≤ 2 * (S.normSq N ε u + S.normSq N ε w) := by
  have e := h.normSq_add_smul_le hu hw (-1) ε
  rwa [show u + (-1 : ℝ) • w = u - w by module, neg_one_sq, mul_one, ENNReal.ofReal_ofNat,
    ← mul_add] at e

/-- A convergent sequence is a Cauchy sequence. -/
theorem tendsto_normSq_sub {a : ℕ → SectionClass} {u : SectionClass}
    (ha : ∀ n, S.IsSupported (a n)) (hu : S.IsSupported u)
    (h1 : Tendsto (fun n => S.normSq N ε (a n - u)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ × ℕ => S.normSq N ε (a n.1 - a n.2)) atTop (𝓝 0) := by
  refine tendsto_zero_of_le (C := 2) (fun n => ?_) ((h1.comp tendsto_fst).mono_left
    prod_atTop_atTop_eq.ge) ((h1.comp tendsto_snd).mono_left prod_atTop_atTop_eq.ge)
  have h3 := h.normSq_sub_le ((ha n.1).sub hu) ((ha n.2).sub hu) ε
  rwa [sub_sub_sub_cancel_right] at h3

/-- Limits of differences. -/
theorem tendsto_sub {a b : ℕ → SectionClass} {u w : SectionClass} (ha : ∀ n, S.IsSupported (a n))
    (hb : ∀ n, S.IsSupported (b n)) (hu : S.IsSupported u) (hw : S.IsSupported w)
    (h1 : Tendsto (fun n => S.normSq N ε (a n - u)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => S.normSq N ε (b n - w)) atTop (𝓝 0)) :
    Tendsto (fun n => S.normSq N ε (a n - b n - (u - w))) atTop (𝓝 0) := by
  refine (h.tendsto_add_smul ha hb hu hw h1 h2 (-1)).congr fun n => congrArg _ ?_
  module

end IsQuadratic

namespace IsElliptic

variable {D : PairPath → PairPath} (h : S.IsElliptic G A ε D) (hN : S.IsQuadratic S.norm)
  (hV : S.IsQuadratic S.valueNorm) {u w : SectionClass} {φ : ℕ → PairPath}

/-- The class of a smooth section with compact support vanishes off the part. -/
private theorem isSupported {ψ : PairPath} (hψ : ψ ∈ S.testSections) :
    S.IsSupported (toClass ψ) :=
  isSupported_toClass (aestronglyMeasurable_of_test hψ) fun _ => valueAt_eq_zero_of_test hψ

private theorem toClass_sub_of_test {ψ χ : PairPath} (hψ : ψ ∈ S.testSections)
    (hχ : χ ∈ S.testSections) : SingularInstanton.toClass (ψ - χ) = toClass ψ - toClass χ :=
  SingularInstanton.toClass_sub (aestronglyMeasurable_of_test hψ) (aestronglyMeasurable_of_test hχ)

include hN in
private theorem tendsto_normSq_toClass_sub (hφ : ∀ n, φ n ∈ S.testSections) (hu : S.IsSupported u)
    (h3 : Tendsto (fun n => S.normSq S.norm ε (toClass (φ n) - u)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ × ℕ => S.normSq S.norm ε (toClass (φ n.1 - φ n.2))) atTop (𝓝 0) :=
  (hN.tendsto_normSq_sub (fun n => isSupported (hφ n)) hu h3).congr fun n => by
    rw [toClass_sub_of_test (hφ n.1) (hφ n.2)]

include h hN hV

/-- Smooth sections whose images converge tend to their limit in the Sobolev space. -/
theorem tendsToSobolev (hφ : ∀ n, φ n ∈ S.testSections) (hu : S.IsSupported u)
    (hw : S.IsSupported w)
    (h3 : Tendsto (fun n => S.normSq S.norm ε (toClass (φ n) - u)) atTop (𝓝 0))
    (h4 : Tendsto (fun n => S.normSq S.valueNorm ε (toClass (D (φ n)) - w)) atTop (𝓝 0)) :
    S.TendsToSobolev G A ε φ u := by
  obtain ⟨C, hC⟩ := h.exists_le
  refine ⟨hφ, h3, tendsto_zero_of_le (fun n => (hC _ (sub_mem_testSections (hφ n.1) (hφ n.2))).2)
    (tendsto_normSq_toClass_sub hN hφ hu h3) ?_⟩
  exact (hV.tendsto_normSq_sub (fun n => isSupported_of_mem (h.toClass_mem (hφ n))) hw h4).congr
    fun n => by rw [h.toClass_sub (hφ n.1) (hφ n.2)]

/-- The images of smooth sections that tend to a limit in the Sobolev space converge. -/
theorem exists_isImage (hS : S.IsOpenPart) (hu : u ∈ S.squareIntegrable S.norm ε)
    (hφ : S.TendsToSobolev G A ε φ u) : ∃ w, S.IsImage D ε u w ∧
      Tendsto (fun n => S.normSq S.valueNorm ε (toClass (D (φ n)) - w)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.exists_le
  obtain ⟨hφ, h3, h4⟩ := hφ
  have h5 := tendsto_zero_of_le
    (fun n : ℕ × ℕ => (hC _ (sub_mem_testSections (hφ n.1) (hφ n.2))).1)
    (tendsto_normSq_toClass_sub hN hφ (isSupported_of_mem hu) h3) h4
  obtain ⟨w, hw, h6⟩ := hV.exists_tendsto hS (fun n => h.toClass_mem (hφ n))
    (h5.congr fun n => by rw [h.toClass_sub (hφ n.1) (hφ n.2)])
  exact ⟨w, ⟨hu, hw, φ, hφ, h3, h6⟩, h6⟩

/-- **The domain of the closure** of an elliptic operator of first order is the Sobolev space
`exp(-ε t) L²₁`. -/
theorem domain_eq (hS : S.IsOpenPart) : S.domain D ε = S.sobolevSpace G A ε := by
  ext u
  constructor
  · rintro ⟨w, hu, hw, φ, hφ, h3, h4⟩
    exact ⟨hu, φ, h.tendsToSobolev hN hV hφ (isSupported_of_mem hu) (isSupported_of_mem hw) h3 h4⟩
  · rintro ⟨hu, φ, hφ⟩
    obtain ⟨w, hw, -⟩ := h.exists_isImage hN hV hS hu hφ
    exact ⟨w, hw⟩

/-- Two images of a section differ by an image of zero. -/
private theorem isImage_sub {w' : SectionClass} (h1 : S.IsImage D ε u w)
    (h2 : S.IsImage D ε u w') : S.IsImage D ε 0 (w - w') := by
  obtain ⟨hu, hw, φ, hφ, h3, h4⟩ := h1
  obtain ⟨-, hw', ψ, hψ, h5, h6⟩ := h2
  have h7 := hV.add_smul_mem hw hw' (-1)
  rw [show w + (-1 : ℝ) • w' = w - w' by module] at h7
  refine ⟨hN.zero_mem ε, h7, fun n => φ n - ψ n, fun n => sub_mem_testSections (hφ n) (hψ n), ?_,
    ?_⟩
  · refine (hN.tendsto_sub (fun n => isSupported (hφ n)) (fun n => isSupported (hψ n))
      (isSupported_of_mem hu) (isSupported_of_mem hu) h3 h5).congr fun n => ?_
    rw [toClass_sub_of_test (hφ n) (hψ n), sub_self]
  · refine (hV.tendsto_sub (fun n => isSupported_of_mem (h.toClass_mem (hφ n)))
      (fun n => isSupported_of_mem (h.toClass_mem (hψ n))) (isSupported_of_mem hw)
        (isSupported_of_mem hw') h4 h6).congr fun n => ?_
    rw [h.toClass_sub (hφ n) (hψ n)]

/-- **The closure** of an elliptic operator of first order is its extension by continuity: when
smooth sections `φ n` with compact support tend to `u` in `exp(-ε t) L²₁`, their images tend to that
of `u` in `exp(-ε t) L²`. -/
theorem tendsto_extend (hS : S.IsOpenPart) (h0 : ∀ w, S.IsImage D ε 0 w → w = 0)
    (hu : u ∈ S.squareIntegrable S.norm ε) (hφ : S.TendsToSobolev G A ε φ u) :
    Tendsto (fun n => S.normSq S.valueNorm ε (toClass (D (φ n)) - S.extend D ε u)) atTop
      (𝓝 0) := by
  obtain ⟨w, hw, h1⟩ := h.exists_isImage hN hV hS hu hφ
  have h2 : ∃! w, S.IsImage D ε u w :=
    ⟨w, hw, fun w' hw' => sub_eq_zero.1 (h0 _ (h.isImage_sub hN hV hw' hw))⟩
  rwa [extend, dif_pos h2, h2.unique h2.choose_spec.1 hw]

omit hN hV in
/-- For a Riemannian metric on an open part an elliptic operator of first order is closable: the
zero section has only the image zero. -/
theorem eq_zero_of_isImage_zero (hS : S.IsRiemannian G) (hA : IsSmoothSection S.slice A)
    (h0 : S.IsImage D ε 0 w) : w = 0 := by
  have hV := hS.isQuadratic_valueNorm
  obtain ⟨C, hC⟩ := h.exists_le
  obtain ⟨hz, hw, φ, hφ, h3, h4⟩ := h0
  have h5 := (h.tendsToSobolev hS.isQuadratic_norm hV hφ (isSupported_of_mem hz)
    (isSupported_of_mem hw) h3 h4).tendsto_gradientEnergy
  simp only [sub_zero] at h3
  have h6 := tendsto_zero_of_le (fun n => (hC _ (hφ n)).1) h3
    (tendsto_gradientEnergy hS hA hφ h3 h5)
  refine hV.eq_zero_of_normSq_eq_zero (ε := ε) (isSupported_of_mem hw)
    (tendsto_nhds_unique tendsto_const_nhds (tendsto_zero_of_le (C := 2) (fun n => ?_) h6 h4))
  have h7 := hV.normSq_sub_le (isSupported_of_mem (h.toClass_mem (hφ n)))
    ((isSupported_of_mem (h.toClass_mem (hφ n))).sub (isSupported_of_mem hw)) ε
  rwa [sub_sub_cancel] at h7

end IsElliptic

end SobolevData

end SingularInstanton
