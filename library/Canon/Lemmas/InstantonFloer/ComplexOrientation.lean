/-
The I-orientation of a cobordism of links with an arc that an almost complex structure gives.
-/
import Canon.InstantonFloer.CobordismMap
import Canon.Lemmas.InstantonFloer.FramingSigns

/-!
# The I-orientation of an almost complex structure

The framings of the linearised operator of a connection between the base points of the two ends fall
into two classes, the I-orientations.  When these framings and those of the base points have signs
which transport compares, an almost complex structure and framings of the base points give one of
them, and for it the sign of a solution compares the orientations of its limits alone.

## Main results

* `SingularInstanton.HasBaseSigns.complexOrientation_mem`: an almost complex structure gives an
  I-orientation.
* `SingularInstanton.HasBaseSigns.isCobordismSign_iff`: the signs of solutions for it.
-/

open scoped Quaternion

noncomputable section

namespace SingularInstanton

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {S : Set (ℝ × ℍ[ℝ])} {c : CobordismData S a₁ a₀}
  {j : AlmostComplexStructure S J₁ J₀}
  {σ₀₁ σ₀₀ ρ : Border PairPath PairPath → ℤ}

namespace HasBaseSigns

variable (h : HasBaseSigns c j σ₀₁ σ₀₀ ρ)
  (h₁ : (cylinderData Γ₁.complement a₁.metric).HasFramingSigns (endOperator Γ₁.complement a₁.metric
    a₁.perturbation (unitField a₁.metric J₁.toFun) a₁.basepoint) σ₀₁)
  (h₀ : (cylinderData Γ₀.complement a₀.metric).HasFramingSigns (endOperator Γ₀.complement a₀.metric
    a₀.perturbation (unitField a₀.metric J₀.toFun) a₀.basepoint) σ₀₀)
  {τ₁ τ₀ : Border PairPath PairPath}
  (hτ₁ : (cylinderData Γ₁.complement a₁.metric).IsFraming (endOperator Γ₁.complement a₁.metric
    a₁.perturbation (unitField a₁.metric J₁.toFun) a₁.basepoint) τ₁)
  (hτ₀ : (cylinderData Γ₀.complement a₀.metric).IsFraming (endOperator Γ₀.complement a₀.metric
    a₀.perturbation (unitField a₀.metric J₀.toFun) a₀.basepoint) τ₀)
include h h₁ h₀ hτ₁ hτ₀

/-- The framings of the I-orientation of an almost complex structure have one sign. -/
theorem mem_complexOrientation {b : Border PairPath PairPath} :
    b ∈ c.complexOrientation j c.baseConnection τ₁ τ₀ ↔
      (cobordismSpaces c.complement c.metric).IsFraming
        (cobordismOperator c.complement c.metric c.perturbation c.baseConnection) b ∧
          ρ b = σ₀₁ τ₁ * σ₀₀ τ₀ := by
  have h1 := Int.isUnit_mul_self ((h₁.isUnit hτ₁).mul (h₀.isUnit hτ₀))
  refine and_congr_right fun hb => ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have h3 := (h.hasTransportSign_iff hb hτ₁ hτ₀).1 (h2 _ rfl _ rfl _ rfl)
    have h4 := mul_left_cancel₀ (pow_ne_zero _ (by decide)) h3
    linear_combination -σ₀₁ τ₁ * σ₀₀ τ₀ * h4 - ρ b * h1
  · rintro _ rfl _ rfl _ rfl
    rw [h.hasTransportSign_iff hb hτ₁ hτ₀, h2, h1]

/-- **The I-orientation of an almost complex structure** is one of the two. -/
theorem complexOrientation_mem :
    c.complexOrientation j c.baseConnection τ₁ τ₀ ∈ c.orientations := by
  obtain ⟨b, hb, hbρ⟩ := h.exists_isFraming ((h₁.isUnit hτ₁).mul (h₀.isUnit hτ₀))
  refine ⟨b, hb, Set.ext fun b' => ?_⟩
  rw [h.mem_complexOrientation h₁ h₀ hτ₁ hτ₀, ← hbρ]
  refine and_congr_right fun hb' => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h2 := h.hasRelSign hb hb'
    rwa [h1, Int.isUnit_mul_self (h.isUnit hb)] at h2
  · linear_combination ρ b * (h.hasRelSign hb hb').unique h1 -
      ρ b' * Int.isUnit_mul_self (h.isUnit hb)

omit hτ₁ hτ₀ in
/-- **The I-orientation of an almost complex structure** carries the orientation of the incoming
base point that `τ₁` gives to the orientation of the outgoing base point that `τ₀` gives. -/
theorem hasProductSign_complexOrientation {o₁ o₀ : Set (Border PairPath PairPath)}
    (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint)
    (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint) (hτ₁ : τ₁ ∈ o₁) (hτ₀ : τ₀ ∈ o₀) :
    c.HasProductSign j c.baseConnection (c.complexOrientation j c.baseConnection τ₁ τ₀) o₁ o₀
      1 := by
  have h1 := h₁.eq_of_mem ho₁.1 hτ₁ hτ₁
  have h2 := h₀.eq_of_mem ho₀.1 hτ₀ hτ₀
  intro b hb b₁ hb₁ b₀ hb₀
  obtain ⟨h3, h4⟩ := (h.mem_complexOrientation h₁ h₀ h1.1 h2.1).1 hb
  obtain ⟨h5, h6⟩ := h₁.eq_of_mem ho₁.1 hb₁ hτ₁
  obtain ⟨h7, h8⟩ := h₀.eq_of_mem ho₀.1 hb₀ hτ₀
  rw [h.hasTransportSign_iff h3 h5 h7, h4, h6, h8,
    Int.isUnit_mul_self ((h₁.isUnit h1.1).mul (h₀.isUnit h2.1))]

omit hτ₁ hτ₀ in
/-- For the I-orientation of an almost complex structure **the sign of a solution** compares the
orientations of its limits, when the framings of the base points are those given. -/
theorem isCobordismSign_iff {β₁ β₀ : Form} {A : PairPath} {σ : ℤ}
    {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
    (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁)
    (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀)
    (hτ₁ : τ₁ ∈ o₁.1) (hτ₀ : τ₀ ∈ o₀.1) :
    IsCobordismSign c j (c.complexOrientation j c.baseConnection τ₁ τ₀) β₁ β₀ o₁ o₀ A σ ↔
      (β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation ∧
        β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) ∧
      (c.IsInstanton β₁ β₀ A ∧
        IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A) ∧
      c.HasProductSign j A {b | b.m = 0 ∧ b.n = 0} o₁.2 o₀.2 σ := by
  have h1 := h₁.eq_of_mem ho₁.1.1 hτ₁ hτ₁
  have h2 := h₀.eq_of_mem ho₀.1.1 hτ₀ hτ₀
  have h3 := Int.isUnit_mul_self ((h₁.isUnit h1.1).mul (h₀.isUnit h2.1))
  rw [h.hasProductSigns]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h4 => ?_⟩
  · rintro ⟨-, -, -, s, s', rfl, h6, h7⟩
    obtain ⟨b, hb, hbρ⟩ := h.exists_isFraming ((h₁.isUnit h1.1).mul (h₀.isUnit h2.1))
    have h8 := (h.hasTransportSign_iff hb h1.1 h2.1).1 (h7 b
      ((h.mem_complexOrientation h₁ h₀ h1.1 h2.1).2 ⟨hb, hbρ⟩) _ hτ₁ _ hτ₀)
    rw [hbρ, h3] at h8
    rwa [mul_left_cancel₀ (pow_ne_zero _ (by decide)) h8, mul_one]
  · exact ⟨h.complexOrientation_mem h₁ h₀ h1.1 h2.1, ho₁, ho₀, σ, 1, (mul_one σ).symm, h4,
      h.hasProductSign_complexOrientation h₁ h₀ ho₁.1 ho₀.1 hτ₁ hτ₀⟩

end HasBaseSigns

end SingularInstanton
